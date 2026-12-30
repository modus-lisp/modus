;;;; translate-arm32.lisp - MVM to ARM32 (ARMv5) Translator
;;;;
;;;; Translates MVM virtual ISA bytecode to native ARM32 (A32) machine code.
;;;; Targets ARMv5 (ARM mode, 32-bit fixed-width instructions).
;;;;
;;;; Key characteristics:
;;;;   - Every instruction is 32 bits, little-endian
;;;;   - Condition code in bits 31:28 on every instruction
;;;;   - 16 registers (r0-r15), r13=SP, r14=LR, r15=PC
;;;;   - No hardware divide (ARMv5 lacks UDIV/SDIV) — uses software divide
;;;;   - Rotated-immediate encoding: 8-bit value rotated by even number
;;;;   - Branch offsets relative to PC+8 (2-stage pipeline legacy)
;;;;
;;;; Register mapping:
;;;;   V0-V3  -> r0-r3  (args, caller-saved)
;;;;   V4-V7  -> r4-r7  (callee-saved)
;;;;   V8-V15 -> stack spill
;;;;   VR     -> r0     (return value, aliases V0)
;;;;   VA     -> r9     (alloc pointer, callee-saved)
;;;;   VL     -> r10    (alloc limit, callee-saved)
;;;;   VN     -> r8     (NIL constant, callee-saved)
;;;;   VSP    -> r13    (stack pointer)
;;;;   VFP    -> r11    (frame pointer)
;;;;
;;;; Scratch registers: r12 (IP), r14 (LR, after saving in prologue)
;;;;
;;;; QEMU target: versatilepb -cpu arm926
;;;;   PL011 UART at 0x101F1000

(in-package :modus.mvm)

;;; ============================================================
;;; ARMv5/ARMv7 Mode Selection
;;; ============================================================

(defvar *arm32-v7* nil
  "When T, emit ARMv7-A instructions (SDIV, MOVW/MOVT, DMB, LDREX/STREX).
   When NIL (default), emit ARMv5 instructions (software divide, SWP, MCR fence).")

(defvar *arm32-hw-divide* t
  "With *ARM32-V7*: T emits SDIV for division (the Cortex-A7 and -A15 have it, and QEMU virt's);
   NIL calls the software divide routine, as ARMv5 does -- the Cortex-A9 has no hardware divide
   (QEMU's cortex-a9 makes SDIV an undefined instruction, as the chip does), so an ARMv7 image for
   one (board kindle: the i.MX6SLL) must not use it.  Set from the board's :IDIV.")

(defun arm32-hw-div-p () (and *arm32-v7* *arm32-hw-divide*))

(defvar *arm32-uart-override* nil
  "When non-NIL, use this UART base address instead of the default.")

(defvar *arm32-uart-kind* :pl011
  "The bare console UART's register layout:
   :PL011    data at +0, UARTFR at +#x18 (RXFE bit 4), no transmit wait.
   :SAMSUNG  the S3C/S5L UART of the iPhone's S5L8900: UTRSTAT at +#x10 -- bit 0 a byte received,
             bit 1 the transmit buffer empty -- UTXH at +#x20, URXH at +#x24, and the transmitter
             waited for, as the real chip needs with its FIFO off.
   :IMX      NXP i.MX (the Kindle's i.MX6SLL; QEMU's sabrelite): UTXD at +#x40 (a word store),
             URXD at +0 (data in bits 0-7), USR2 at +#x98 (RDR bit 0), UTS at +#xB4 (TXFULL bit 4):
             an i.MX UART drops what is written while its FIFO is full, so writes wait for room.
   :PXA      Intel PXA2xx (the Palm Tungsten|E2's PXA255): a 16550 a register a word -- RBR/THR at
             +0, LSR at +#x14 (DR bit 0, TDRQ bit 5); writes wait for TDRQ.")

(defconstant +arm32-mmio-scratch+ #x1300
  "Bare arm32: MMIO-DO-READ32 / -WRITE32's words, the address at +0 and the value at +8, in the
   boot stub's variable page (boot-arm32-cl's +ARM32-CL-VARS-VA+ #x1000, past its variables).")

;;; CONSTANTS COME BEFORE THEIR FIRST USE in this file.  The native tier bakes it into the
;;; image, whose compiler reads it once, in order: a constant used above its DEFCONSTANT
;;; is compiled as a read of a global nothing sets -- NIL.  SBCL never notices.  (The object
;;; tag sat below ARM32-FLOAT-BOX, and every function with a generic AREF was refused.)
;;; test/forward-constants.lisp checks it.

;;; ============================================================
;;; ARM32 Condition Codes
;;; ============================================================

(defconstant +arm-cc-eq+ #x0)   ; Z=1 (equal)
(defconstant +arm-cc-ne+ #x1)   ; Z=0 (not equal)
(defconstant +arm-cc-cs+ #x2)   ; C=1 (unsigned >=)
(defconstant +arm-cc-cc+ #x3)   ; C=0 (unsigned <)
(defconstant +arm-cc-mi+ #x4)   ; N=1 (negative)
(defconstant +arm-cc-pl+ #x5)   ; N=0 (positive/zero)
(defconstant +arm-cc-hi+ #x8)   ; C=1 & Z=0 (unsigned >)
(defconstant +arm-cc-ls+ #x9)   ; C=0 | Z=1 (unsigned <=)
(defconstant +arm-cc-ge+ #xA)   ; N=V (signed >=)
(defconstant +arm-cc-lt+ #xB)   ; N!=V (signed <)
(defconstant +arm-cc-gt+ #xC)   ; Z=0 & N=V (signed >)
(defconstant +arm-cc-le+ #xD)   ; Z=1 | N!=V (signed <=)
(defconstant +arm-cc-al+ #xE)   ; always

;;; Data-processing opcodes
(defconstant +arm-dp-and+ #b0000)
(defconstant +arm-dp-eor+ #b0001)
(defconstant +arm-dp-sub+ #b0010)
(defconstant +arm-dp-rsb+ #b0011)
(defconstant +arm-dp-add+ #b0100)
(defconstant +arm-dp-tst+ #b1000)
(defconstant +arm-dp-cmp+ #b1010)
(defconstant +arm-dp-orr+ #b1100)
(defconstant +arm-dp-mov+ #b1101)
(defconstant +arm-dp-bic+ #b1110)
(defconstant +arm-dp-mvn+ #b1111)

;;; THE IN-PLACE COLLECTOR's words (ARM32-EMIT-INPLACE-COLLECTOR).  Here, ahead of every use:
;;; the in-image translator, baked from this file, reads a DEFCONSTANT it has not seen as NIL.
(defvar *arm32-inplace-gc* nil
  "T: the hosted collector is the IN-PLACE one: one heap, not two semispaces, swept, and slid
   together only when no run fits.  MODUS_ARM32_INPLACE=0: the copying one, as on every board.")
(defconstant +arm32-igc-block+ #x10000E50
  "ppc32's block (fixed-addresses.lisp :PPC-IGC-BLOCK), and its words, stride 4.")
(defconstant +arm32-igc-gap-end+   0)     ; VL as the collector left it
(defconstant +arm32-igc-cursor+    1)     ; swept below, not yet above
(defconstant +arm32-igc-hint+      2)     ; where the last big search ended
(defconstant +arm32-igc-stash-va+  3)     ; the small gap set aside, or 0
(defconstant +arm32-igc-stash-vl+  4)
(defconstant +arm32-igc-stash-obj+ 5)     ; the big object it was set aside for
(defconstant +arm32-igc-ms-base+   6)
(defconstant +arm32-igc-ms-end+    7)
(defconstant +arm32-igc-live+      8)     ; bytes the last marking found
(defconstant +arm32-igc-deferred+  9)     ; the mark stack overflowed
(defconstant +arm32-igc-done+     10)     ; this call has collected (1), compacted (2)
(defconstant +arm32-igc-request+  11)     ; nonzero: the next collection compacts
(defconstant +arm32-igc-run-end+  19)     ; the run the last big object came off still ends here
(defconstant +arm32-igc-big+ 512)

;;; ============================================================
;;; Object tag
;;; ============================================================

(defconstant +arm32-object-tag+ 9
  "Low-nibble tag on an object pointer: 9, +TAG-OBJECT+, as on every other port.

   arm32 used 2.  The shared compiler needs every pointer tag ODD: it tests for
   a fixnum with the low bit alone (compile-integerp is `test x, 1') and for an
   array or string by comparing OBJ-TAG with a baked +TAG-OBJECT+ of 9.  With
   tag 2, (integerp <string>) was T and (stringp <string>) NIL for every object
   -- r28-object-predicates answered 12 here, exactly as it did on RISC-V before
   that port moved to 9.  Tag 9 needs 16-byte objects; arm32 already rounds
   objects to 16 and advances conses by 16, so nothing else had to change.")

;;; ARM EABI system call numbers (see *ARM32-LINUX-MODE*)
(defconstant +arm-linux-sys-exit+  1)
(defconstant +arm-linux-sys-read+  3)
(defconstant +arm-linux-sys-write+ 4)
(defconstant +arm-linux-sys-mmap2+ 192
  "mmap2, whose 6th argument is the offset in 4096-byte PAGES, not bytes.
   Harmless at offset 0, which is all an anonymous mapping needs.")

(defun arm32-uart-tx-off ()
  (case *arm32-uart-kind* (:samsung #x20) (:imx #x40) (t 0)))

(defun arm32-emit-uart-tx-wait (buf base scratch)
  "Wait until the UART at BASE can take a byte (SCRATCH clobbered); nothing for a PL011."
  (case *arm32-uart-kind*
    (:samsung
     (let ((top (mvm-make-label)))
       (arm32-emit-label buf top)
       (arm32-ldr buf scratch base #x10)                         ; UTRSTAT
       (arm32-dp-imm buf +arm-dp-tst+ 0 scratch 0 2 :s 1)        ; transmit buffer empty?
       (arm32-b-cond buf +arm-cc-eq+ top)))
    (:imx
     (let ((top (mvm-make-label)))
       (arm32-emit-label buf top)
       (arm32-ldr buf scratch base #xB4)                         ; UTS
       (arm32-dp-imm buf +arm-dp-tst+ 0 scratch 0 #x10 :s 1)     ; TXFULL?
       (arm32-b-cond buf +arm-cc-ne+ top)))
    (:pxa
     (let ((top (mvm-make-label)))
       (arm32-emit-label buf top)
       (arm32-ldr buf scratch base #x14)                         ; LSR
       (arm32-dp-imm buf +arm-dp-tst+ 0 scratch 0 #x20 :s 1)     ; TDRQ: room?
       (arm32-b-cond buf +arm-cc-eq+ top)))))

(defvar *arm32-labels-ht* nil
  "Global hash table for ARM32 label positions (avoids buf corruption).")

(defvar *arm32-fn-labels* nil
  "Reusable array for per-function branch target labels (avoids hash table GC pressure).")

(defvar *arm32-code-bytes* nil
  "Pre-allocated byte array for ARM32 code output (1048576 bytes).")

(defun arm32-uart-base ()
  "Return the UART base address for the current mode.
   ARMv5 versatilepb: PL011 at 0x101F1000
   ARMv7 virt:        PL011 at 0x09000000
   ARMv7 RPi:         PL011 at 0x3F201000"
  (or *arm32-uart-override*
      (if *arm32-v7* #x09000000 #x101F1000)))

;;; ============================================================
;;; ARM32 Physical Register Constants
;;; ============================================================

(defconstant +arm-r0+   0)
(defconstant +arm-r1+   1)
(defconstant +arm-r2+   2)
(defconstant +arm-r3+   3)
(defconstant +arm-r4+   4)
(defconstant +arm-r5+   5)
(defconstant +arm-r6+   6)
(defconstant +arm-r7+   7)
(defconstant +arm-r8+   8)    ; VN (NIL)
(defconstant +arm-r9+   9)    ; VA (alloc pointer)
(defconstant +arm-r10+ 10)    ; VL (alloc limit)
(defconstant +arm-r11+ 11)    ; VFP (frame pointer)
(defconstant +arm-r12+ 12)    ; IP (scratch 0)
(defconstant +arm-sp+  13)    ; Stack pointer
(defconstant +arm-lr+  14)    ; Link register (scratch 1 after save)
(defconstant +arm-pc+  15)    ; Program counter

;;; ============================================================
;;; Virtual -> Physical Register Mapping
;;; ============================================================

(defparameter *arm32-vreg-map*
  (vector +arm-r0+  +arm-r1+  +arm-r2+  +arm-r3+    ; V0-V3
          +arm-r4+  +arm-r5+  +arm-r6+  +arm-r7+    ; V4-V7
          nil nil nil nil                              ; V8-V11 (spill)
          nil nil nil nil                              ; V12-V15 (spill)
          +arm-r0+                                     ; VR (aliases V0)
          +arm-r9+                                     ; VA
          +arm-r10+                                    ; VL
          +arm-r8+                                     ; VN
          +arm-sp+                                     ; VSP
          +arm-r11+                                    ; VFP
          nil))                                        ; VPC

(defun arm32-phys-reg (vreg)
  "Return the physical ARM register for a virtual register, or NIL if spilled."
  (and (< vreg (length *arm32-vreg-map*))
       (aref *arm32-vreg-map* vreg)))

(defconstant +arm32-max-inline+ 8
  "Virtual registers V0-V7 have dedicated physical registers.")

(defconstant +arm32-frame-size+ 512
  "Stack frame: 512 bytes (8-byte aligned).
   Layout from SP: frame slots 0-119 at SP+0..SP+476 (via OBJ-REF VFP),
   spill V8-V15 at SP+480..SP+508.
   Previous 192-byte frame caused spill/slot overlap for 32+ param functions
   (e.g., fe-mul-4 with 31 params: let bindings at slot 32 = SP+128
   collided with V8 spill at SP+128).")

(defconstant +arm32-spill-base+ 482
  "Spill slots start at VFP+482 = SP+480, safely past max frame slot 119 at SP+476.
   Spills V8-V15 use SP+480..SP+508 (8 slots * 4 bytes).")

(defvar *arm32-frame-bytes* +arm32-frame-size+
  "Frame of the function being translated, set by its FRAME-ENTER.  Slots sit
   at SP+4N, the eight spill words in the top 32 bytes, and the caller's
   overflow arguments 28 bytes (the pushed registers) above the frame.")

(defun arm32-frame-bytes (slots)
  "Frame for SLOTS slots plus the 32-byte spill area, in 64-byte steps so
   SUB/ADD sp can encode it as imm8 ROR 26.  The unsized frame keeps 512."
  (if (= slots +frame-legacy-slots+)
      +arm32-frame-size+
      (* 64 (ash (+ (* 4 slots) 32 63) -6))))

(defun arm32-emit-frame-alloc (buf)
  "SUB sp, sp, #*arm32-frame-bytes*."
  (if (= *arm32-frame-bytes* +arm32-frame-size+)
      (arm32-sub-imm buf +arm-sp+ +arm-sp+ 12 2)
      (arm32-sub-imm buf +arm-sp+ +arm-sp+ 13 (ash *arm32-frame-bytes* -6))))

(defun arm32-emit-frame-free (buf)
  "sp := the saved registers' address, which is VFP + 2 + the frame.  FROM VFP, NEVER FROM
   SP: bytecode compiled before 2026-12-25 (an older pea) leaves a call's evaluated arguments
   pushed at a RETURN-FROM of the function, (list b (return-from f 17)), and an SP-relative
   epilogue returned through them.  One instruction for a frame of up to 192 bytes, whose
   offset is an immediate; two above."
  (let ((n (+ *arm32-frame-bytes* 2)))
    (cond ((< n 256) (arm32-add-imm buf +arm-sp+ +arm-r11+ 0 n))
          (t (arm32-add-imm buf +arm-sp+ +arm-r11+ 0 2)
             (if (= *arm32-frame-bytes* +arm32-frame-size+)
                 (arm32-add-imm buf +arm-sp+ +arm-sp+ 12 2)
                 (arm32-add-imm buf +arm-sp+ +arm-sp+ 13 (ash *arm32-frame-bytes* -6)))))))

(defun arm32-spill-offset (vreg)
  "Compute the frame offset for a spilled virtual register."
  (let ((slot (- vreg +arm32-max-inline+)))
    (+ (- +arm32-spill-base+ (- +arm32-frame-size+ *arm32-frame-bytes*)) (* slot 4))))

;;; ============================================================
;;; ARM32 Code Buffer
;;; ============================================================
;;;
;;; ARM32 instructions are 32-bit, little-endian.  The buffer keeps each as two 16-bit halves (word I
;;; at 2I, low, and 2I+1, high), because this file also runs INSIDE an arm32 image (the native tier),
;;; where a 32-bit word is a bignum: making, storing and splitting them was over half of loading
;;; cl-ppcre from a pea.  Positions, labels and fixups count instructions.

(defstruct arm32-buffer
  (code (make-array 524288))            ; two halves a word; arm32-emit-halves doubles on overflow
  (labels (make-hash-table :test 'eql))
  (fixups nil)
  (div-label nil)    ; label ID for software divide routine
  (position 0))      ; current instruction index (word count)

(defun arm32-emit-halves (buf hi lo)
  "Emit the instruction whose upper and lower 16 bits are HI and LO, doubling the code array on
   overflow: every instruction goes through here.

   The fixed 262144-entry array was not a budget, it was a cliff: the SSH
   image overran it and the translator aborted mid-emit with `Invalid index
   262144`, so the build produced a PARTIAL image (caught only because
   check-compiler-warns refuses a degraded build)."
  (let* ((pos (arm32-buffer-position buf))
         (code (arm32-buffer-code buf))
         (at (* 2 pos)))
    (declare (type fixnum pos at))
    (when (>= at (length code))
      (let ((new (make-array (* 2 (length code)))))
        (replace new code)
        (setf (arm32-buffer-code buf) new)
        (setf code new)))
    (setf (aref code at) lo)
    (setf (aref code (+ at 1)) hi)
    (setf (arm32-buffer-position buf) (+ pos 1))))

(defun arm32-hi16 (value) "Bits 31..16 of VALUE, of either sign." (logand (ash value -16) #xFFFF))
(defun arm32-lo16 (value) "Bits 15..0." (logand value #xFFFF))

(defun arm32-emit-word (buf word)
  "Emit WORD, an integer known only at run time."
  (arm32-emit-halves buf (arm32-hi16 word) (arm32-lo16 word)))

(defmacro arm32-emit (buf word)
  "Emit a 32-bit ARM instruction.  WORD is a literal or (LOGIOR FIELD...), a field being a literal
   or (ASH X N), and is split into halves here, so that no whole word is ever made; any other form
   is split when it runs.  (LOGAND X MASK) says how wide X is; a wider field is put in both halves."
  (let ((bind nil))
    (labels ((plain-p (x)               ; safe to evaluate twice
               (or (atom x)
                   (and (member (car x) '(logand ash)) (every #'plain-p (cdr x)))))
             (once (x)
               (if (plain-p x) x
                   (let ((g (gensym "F"))) (push (list g x) bind) g)))
             (width (x)
               (if (and (consp x) (eq (car x) 'logand) (integerp (third x)) (>= (third x) 0))
                   (integer-length (third x))
                   32))
             (shifted (x n) (cond ((eql n 0) x) ((integerp x) (ash x n)) (t (list 'ash x n))))
             ;; a field's part of the high half and of the low one, NIL for none
             (split (f)
               (let ((x f) (n 0))
                 (when (and (consp f) (eq (car f) 'ash) (integerp (third f)) (<= 0 (third f) 31))
                   (setq x (second f) n (third f)))
                 (cond ((integerp x)
                        (let ((w (ash x n))) (list (logand (ash w -16) #xFFFF) (logand w #xFFFF))))
                       ((>= n 16) (list (shifted x (- n 16)) nil))
                       ((<= (+ n (width x)) 16) (list nil (shifted x n)))
                       (t (let ((x (once x)))
                            (list (list 'logand (shifted x (- n 16)) #xFFFF)
                                  (list 'logand (shifted x n) #xFFFF)))))))
             (join (parts)
               (let ((k 0) (rest nil))
                 (dolist (p parts) (cond ((null p)) ((integerp p) (setq k (logior k p))) (t (push p rest))))
                 (setq rest (nreverse rest))
                 (cond ((null rest) k)
                       ((and (eql k 0) (null (cdr rest))) (car rest))
                       ((eql k 0) (cons 'logior rest))
                       (t (list* 'logior k rest))))))
      (if (or (integerp word) (and (consp word) (eq (car word) 'logior)))
          (let* ((halves (mapcar #'split (if (integerp word) (list word) (cdr word))))
                 (form (list 'arm32-emit-halves buf (join (mapcar #'first halves))
                             (join (mapcar #'second halves)))))
            (if bind (list 'let (nreverse bind) form) form))
          (list 'arm32-emit-word buf word)))))

(defun arm32-set-code-word (code index value)
  "Word INDEX of CODE becomes VALUE mod 2^32."
  (setf (aref code (* 2 index)) (arm32-lo16 value)
        (aref code (+ (* 2 index) 1)) (arm32-hi16 value)))

(defun arm32-add-to-code-word (code index value)
  (let ((lo (+ (aref code (* 2 index)) (arm32-lo16 value))))
    (declare (type fixnum lo))
    (setf (aref code (* 2 index)) (logand lo #xFFFF)
          (aref code (+ (* 2 index) 1))
          (logand (+ (aref code (+ (* 2 index) 1)) (arm32-hi16 value) (ash lo -16)) #xFFFF))))

(defun arm32-set-code-branch (code index offset &optional top)
  "The 24-bit field of the branch at word INDEX becomes OFFSET; its top byte TOP, or as it is."
  (let ((h (+ (* 2 index) 1)))
    (setf (aref code (* 2 index)) (logand offset #xFFFF)
          (aref code h) (logior (if top (ash top 8) (logand (aref code h) #xFF00))
                                (logand (ash offset -16) #xFF)))))

(defun arm32-emit-alloc-zero-tail (buf)
  "Zero an allocation's payload, then bump the allocation pointer: with R9 the
   new object's base and LR its 16-byte-rounded size, store zero at every word
   in [R9 + 4, R9 + LR), then R9 += LR.  R12 is the cursor and LR becomes the
   end; R0 supplies the zero and is saved around the loop, so a result already
   stored to a vreg living in R0 survives.  The payload is at least three
   words, so the loop runs at least once.

   x64, aarch64 and i386 hand out zeroed arrays, and Lisp code relies on it:
   the bignum kernel's digit vectors (8ce31cc, `(make-array n)' with no
   :initial-element because 'the inline allocation is zeroed') and the
   compact hash-table index (0 = empty slot).  Unzeroed, once a collection had
   reused memory, every bignum on arm32 read garbage digits and a fresh table
   index had no empty slot -- the arm32 CLI evaluated nothing from 10-15."
  (arm32-push buf (ash 1 +arm-r0+))
  (arm32-mov-imm buf +arm-r0+ 0 0)
  (arm32-add buf +arm-lr+ +arm-r9+ +arm-lr+)        ; end
  (arm32-add-imm buf +arm-r12+ +arm-r9+ 0 4)        ; cursor: past the header
  (let ((top (arm32-current-index buf)))
    (arm32-str buf +arm-r0+ +arm-r12+ 0)
    (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 4)
    (arm32-cmp buf +arm-r12+ +arm-lr+)
    ;; BCC top: offset in words from this branch's PC+8
    (let ((off (- top (+ (arm32-current-index buf) 2))))
      (arm32-emit buf (logior (ash +arm-cc-cc+ 28) (ash #b101 25)
                              (logand off #xFFFFFF)))))
  (arm32-mov buf +arm-r9+ +arm-lr+)
  (arm32-pop buf (ash 1 +arm-r0+)))

(defun arm32-current-index (buf)
  "Current instruction index (word count)."
  (arm32-buffer-position buf))

;;; ============================================================
;;; Convention slots (nargs / cenv / mv-count)
;;; ============================================================
;;;
;;; ARM32 did not implement :set-nargs / :get-nargs / :set-cenv / :get-cenv /
;;; :set-mv-count at all.  It got away with it because this translator's
;;; unknown-opcode case emitted a NOP -- so a missing opcode was not a
;;; failure, it was SILENCE.  Simple direct calls survived (nothing reads
;;; nargs), but anything using &optional/&rest, a closure environment, or
;;; multiple values read a slot nobody had ever written.
;;;
;;; Same absolute-slot shape as i386/ppc/68k.  The base is per-variant because
;;; the three ARM32 targets load at different addresses; R12 (IP) is the
;;; translator scratch and is outside the vreg map, so it is safe here.
(defparameter *arm32-globals-base* #x00600000
  "Base of the ARM32 absolute-address convention slot block; set per variant
   by install-arm32-translator / -armv7- / -armv7-rpi-.")
;;; The MV-count slot is +MV-COUNT-ADDR+, set per target in mvm/target.lisp and
;;; injected into every compilation.  ARM32's value is the historical
;;; #x10000090: on raspi2b RAM starts at 0, so that address really is memory.
;;; (The plain `virt' board puts RAM at #x40000000 and would need its own entry
;;; in MV-SLOT-ADDRS-FOR before a CL image could run there.)
(defun arm32-nargs-addr ()   (+ *arm32-globals-base* #x00))
(defun arm32-cenv-addr ()    (+ *arm32-globals-base* #x08))
(defun arm32-mvcount-addr () +mv-count-addr+)

(defun arm32-abs-base (buf reg addr)
  "Put a base for absolute ADDR in REG and return the offset to use with it:
   the page base (ADDR less its low 12 bits) when ONE MOV makes it, as for
   every runtime slot at #x10000000 + a little (MV count, nargs, globals) --
   one instruction instead of MOVW/MOVT (ARMv7) or MOV + up to three ORRs
   (ARMv5).  Else ADDR itself, offset 0."
  (let* ((off (logand addr #xFFF))
         (enc (and (/= off 0)
                   (arm32-encode-halves (arm32-hi16 addr) (logand addr #xF000)))))
    (cond (enc (arm32-mov-imm buf reg (car enc) (cdr enc))
               off)
          (t (arm32-load-imm32 buf reg addr)
             0))))

(defun arm32-dense-p ()
  "The denser code shapes (*ARM32-SHARED*), of every CL image since 2026-12-27 and of the bare one
   before that: results computed straight into a register destination, compares against an
   immediate, no LR save around an absolute store.  Off, every arm emits as before."
  (and *arm32-shared* (or *arm32-cl-bare* *arm32-linux-mode*)))

(defun arm32-stub-stores-p ()
  "Set NARGS and the MV count through a shared stub, 4 bytes a site: smaller, and slower than the
   three instructions, so for the bare image alone."
  (and *arm32-shared* *arm32-cl-bare*))

(defun arm32-dest-reg (vd)
  "Where an arm computes VD's value: VD's own register when it has one and
   ARM32-DENSE-P, else r12 (ARM32-STORE-VREG then moves or spills it)."
  (or (and (arm32-dense-p) (arm32-phys-reg vd)) +arm-r12+))

(defun arm32-emit-store-abs (buf src-reg addr)
  "Store SRC-REG to absolute ADDR.

   LR holds the address, but LR is also the LINK REGISTER, so it is saved and
   restored around the store.  Parking the address in LR bare cost recursion:
   `(down (1- n))` returned into a slot address instead of its caller.  R12 is
   the other scratch and is already carrying the value."
  (if (arm32-dense-p)
      ;; LR is per-op scratch in a body: every prologue pushed it, and
      ;; :gc-check's BLCS and the shared routines' BLs clobber it anyway
      (let ((off (arm32-abs-base buf +arm-lr+ addr)))
        (arm32-str buf src-reg +arm-lr+ off))
      (progn
        (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)          ; push LR
        (let ((off (arm32-abs-base buf +arm-lr+ addr)))
          (arm32-str buf src-reg +arm-lr+ off))
        (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4))))       ; pop LR

(defun arm32-emit-load-abs (buf rd addr)
  "Load from absolute ADDR into RD.  LR saved/restored — see the store above."
  (if (arm32-dense-p)
      (let ((off (arm32-abs-base buf +arm-lr+ addr)))
        (arm32-ldr buf rd +arm-lr+ off))
      (progn
        (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
        (let ((off (arm32-abs-base buf +arm-lr+ addr)))
          (arm32-ldr buf rd +arm-lr+ off))
        (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4))))

(defun arm32-emit-label (buf label-id)
  "Record that LABEL-ID is at the current code position."
  (setf (gethash label-id (arm32-buffer-labels buf))
        (arm32-current-index buf)))

(defun arm32-emit-fixup (buf label-id fixup-type)
  "Record a fixup at the current position for LABEL-ID."
  (push (list (1- (arm32-current-index buf)) label-id fixup-type)
        (arm32-buffer-fixups buf)))

(defun arm32-buffer-to-bytes (buf)
  "Convert ARM32 word buffer to little-endian byte vector."
  (let* ((nhalves (* 2 (arm32-buffer-position buf)))
         (code (arm32-buffer-code buf))
         (bytes (make-array (* nhalves 2))))
    (dotimes (i nhalves bytes)
      (let ((h (aref code i)))
        ;; Little-endian: LSB first
        (setf (aref bytes (* i 2))       (logand h #xFF)
              (aref bytes (+ (* i 2) 1)) (ash h -8))))))

;;; THE BRANCH ISLAND.  B / BL reach +-2^23 instructions (+-32 MB), and a CLI
;;; image's native code outgrew that (main's 33.4 MB built only because its
;;; far calls happened to fall short; with native68k merged in, 34+ MB did not:
;;; `BL branch offset -8560931 out of range').  So the translation leaves an
;;; ISLAND at the first function boundary past +ARM32-ISLAND-AT+ (16 MB): a word
;;; per function, UDF until used.  A branch that cannot reach its target goes
;;; to the target's VENEER in the island instead -- one word, B target -- and a
;;; BL's link register is the caller's, as without it.  No scratch register is
;;; needed (r12 carries helper arguments).  An island at 16 MB reaches every
;;; caller and target of an image up to 48 MB; past that, still the error.
(defconstant +arm32-island-at+ (ash 1 22) "Instructions: 16 MB.")
(defvar *arm32-island* nil "The island's first instruction index, or NIL.")
(defvar *arm32-island-cap* 0 "Its words.")
(defvar *arm32-island-used* 0 "Veneers allocated.")
(defvar *arm32-island-veneers* nil "Target index -> its veneer's index.")

(defun arm32-maybe-emit-island (buf nfns)
  "At a function boundary: the island, once, past +ARM32-ISLAND-AT+."
  (when (and (null *arm32-island*) (>= (arm32-current-index buf) +arm32-island-at+))
    (setq *arm32-island* (arm32-current-index buf)
          *arm32-island-cap* (* 4 (ceiling (max nfns 64) 4))
          *arm32-island-used* 0
          *arm32-island-veneers* (make-hash-table :test 'eql))
    (dotimes (i *arm32-island-cap*) (arm32-emit buf #xE7F000F0))))   ; UDF

(defun arm32-island-veneer (code index target)
  "The veneer for TARGET that the branch at INDEX can reach, or NIL."
  (when *arm32-island*
    (let ((v (gethash target *arm32-island-veneers*)))
      (unless v
        (when (>= *arm32-island-used* *arm32-island-cap*)
          (error "ARM32: the branch island's ~D veneers are all used" *arm32-island-cap*))
        (setq v (+ *arm32-island* *arm32-island-used*))
        (let ((off (- target v 2)))
          (unless (<= (- (ash 1 23)) off (1- (ash 1 23)))
            (return-from arm32-island-veneer nil))
          (arm32-set-code-branch code v off #xEA))  ; B target
        (incf *arm32-island-used*)
        (setf (gethash target *arm32-island-veneers*) v))
      (and (<= (- (ash 1 23)) (- v index 2) (1- (ash 1 23))) v))))

(defun arm32-resolve-fixups (buf)
  "Resolve all branch fixups.  Asserts the signed 24-bit imm fits
   before encoding (±2^23 instructions = ±32 MB).  Without the assert
   an over-range branch silently truncates to a wild jump."
  (let ((code (arm32-buffer-code buf)))
    (dolist (fixup (arm32-buffer-fixups buf))
      (destructuring-bind (index label-id type) fixup
        (let ((target (gethash label-id (arm32-buffer-labels buf))))
          (unless target
            (error "ARM32: undefined label ~D" label-id))
          ;; ARM branch offset: (target - source - 2) in instruction units
          ;; because PC reads as current_instruction + 8 at execution time
          (let ((offset (- target index 2)))
            (ecase type
              (:pcrel-word
               ;; A literal word holding TARGET - PC, where PC is what the ADD
               ;; right after the literal reads: (literal+1)*4 + 8.  OFFSET is
               ;; already target - literal - 2 in words, so that is OFFSET - 1.
               (arm32-set-code-word code index (* 4 (- offset 1))))
              (:pcrel-add
               ;; a pool word preset to (tag - ADD's PC): add the target's address
               (arm32-add-to-code-word code index (* 4 target)))
              ((:b :bl :b-cond)
               (unless (<= (- (ash 1 23)) offset (1- (ash 1 23)))
                 (let ((v (arm32-island-veneer code index target)))
                   (when v (setq offset (- v index 2)))))
               (unless (<= (- (ash 1 23)) offset (1- (ash 1 23)))
                 (error "ARM32 ~A branch offset ~D out of range ~
                         [-2^23, 2^23-1] at index ~D — would silently truncate"
                        type offset index))
               ;; Patch bits [23:0] with signed 24-bit offset
               (arm32-set-code-branch code index offset)))))))))

;;; ============================================================
;;; ARM32 Instruction Encoders
;;; ============================================================

;;; --- Data Processing (register operand) ---
;;; cond[31:28] | 00 | 0[25] | opcode[24:21] | S[20] | Rn[19:16] | Rd[15:12] | shift[11:7] | shtype[6:5] | 0[4] | Rm[3:0]


(defconstant +arm-shift-lsl+ 0)
(defconstant +arm-shift-lsr+ 1)
(defconstant +arm-shift-asr+ 2)
(defconstant +arm-shift-ror+ 3)

(defun arm32-dp-reg (buf opcode rd rn rm &key (s 0) (shift-type 0) (shift-amt 0) (cond +arm-cc-al+))
  "Emit data-processing instruction with register operand."
  (arm32-emit buf (logior (ash cond 28)
                          (ash opcode 21)
                          (ash s 20)
                          (ash (logand rn #xF) 16)
                          (ash (logand rd #xF) 12)
                          (ash (logand shift-amt #x1F) 7)
                          (ash (logand shift-type #x3) 5)
                          (logand rm #xF))))

;;; --- Data Processing (immediate operand) ---
;;; cond[31:28] | 00 | 1[25] | opcode[24:21] | S[20] | Rn[19:16] | Rd[15:12] | rotate[11:8] | imm8[7:0]

(defun arm32-dp-imm (buf opcode rd rn rotate imm8 &key (s 0) (cond +arm-cc-al+))
  "Emit data-processing instruction with rotated immediate."
  (arm32-emit buf (logior (ash cond 28)
                          (ash 1 25)
                          (ash opcode 21)
                          (ash s 20)
                          (ash (logand rn #xF) 16)
                          (ash (logand rd #xF) 12)
                          (ash (logand rotate #xF) 8)
                          (logand imm8 #xFF))))

;;; --- Data Processing (register-shifted register) ---
;;; cond[31:28] | 00 | 0[25] | opcode[24:21] | S[20] | Rn[19:16] | Rd[15:12] | Rs[11:8] | 0[7] | shtype[6:5] | 1[4] | Rm[3:0]

(defun arm32-dp-reg-shift (buf opcode rd rn rm shift-type rs &key (s 0) (cond +arm-cc-al+))
  "Emit data-processing with register-controlled shift in operand2."
  (arm32-emit buf (logior (ash cond 28)
                          (ash opcode 21)
                          (ash s 20)
                          (ash (logand rn #xF) 16)
                          (ash (logand rd #xF) 12)
                          (ash (logand rs #xF) 8)
                          (ash (logand shift-type #x3) 5)
                          (ash 1 4)
                          (logand rm #xF))))

;;; --- Convenience wrappers ---

(defun arm32-add (buf rd rn rm)
  (arm32-dp-reg buf +arm-dp-add+ rd rn rm))

(defun arm32-sub (buf rd rn rm)
  (arm32-dp-reg buf +arm-dp-sub+ rd rn rm))

(defun arm32-rsb-imm (buf rd rn rotate imm8)
  "RSB Rd, Rn, #imm  (Rd = imm - Rn, for NEG: RSB Rd, Rm, #0)"
  (arm32-dp-imm buf +arm-dp-rsb+ rd rn rotate imm8))

(defun arm32-and-r (buf rd rn rm)
  (arm32-dp-reg buf +arm-dp-and+ rd rn rm))

(defun arm32-orr (buf rd rn rm)
  (arm32-dp-reg buf +arm-dp-orr+ rd rn rm))

(defun arm32-eor (buf rd rn rm)
  (arm32-dp-reg buf +arm-dp-eor+ rd rn rm))

(defun arm32-bic-imm (buf rd rn rotate imm8)
  "BIC Rd, Rn, #imm  (Rd = Rn AND NOT imm)"
  (arm32-dp-imm buf +arm-dp-bic+ rd rn rotate imm8))

(defun arm32-mov (buf rd rm)
  "MOV Rd, Rm"
  (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm))

(defun arm32-mov-cond (buf cond rd rm)
  "MOV<cond> Rd, Rm"
  (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm :cond cond))

(defun arm32-mov-imm (buf rd rotate imm8)
  "MOV Rd, #imm"
  (arm32-dp-imm buf +arm-dp-mov+ rd 0 rotate imm8))

(defun arm32-mov-imm-cond (buf cond rd rotate imm8)
  "MOV<cond> Rd, #imm"
  (arm32-dp-imm buf +arm-dp-mov+ rd 0 rotate imm8 :cond cond))

(defun arm32-mvn (buf rd rm)
  "MVN Rd, Rm  (bitwise NOT)"
  (arm32-dp-reg buf +arm-dp-mvn+ rd 0 rm))

(defun arm32-cmp (buf rn rm)
  "CMP Rn, Rm  (SUBS with Rd discarded)"
  (arm32-dp-reg buf +arm-dp-cmp+ 0 rn rm :s 1))

(defun arm32-cmp-imm (buf rn rotate imm8)
  "CMP Rn, #imm"
  (arm32-dp-imm buf +arm-dp-cmp+ 0 rn rotate imm8 :s 1))

(defun arm32-cmp-imm-cond (buf cond rn rotate imm8)
  "CMP<cond> Rn, #imm"
  (arm32-dp-imm buf +arm-dp-cmp+ 0 rn rotate imm8 :s 1 :cond cond))

(defun arm32-tst (buf rn rm)
  "TST Rn, Rm  (AND with result discarded, sets flags)"
  (arm32-dp-reg buf +arm-dp-tst+ 0 rn rm :s 1))

(defun arm32-add-imm (buf rd rn rotate imm8)
  "ADD Rd, Rn, #imm"
  (arm32-dp-imm buf +arm-dp-add+ rd rn rotate imm8))

(defun arm32-sub-imm (buf rd rn rotate imm8)
  "SUB Rd, Rn, #imm"
  (arm32-dp-imm buf +arm-dp-sub+ rd rn rotate imm8))

(defun arm32-orr-imm (buf rd rn rotate imm8)
  "ORR Rd, Rn, #imm"
  (arm32-dp-imm buf +arm-dp-orr+ rd rn rotate imm8))

(defun arm32-and-imm (buf rd rn rotate imm8)
  "AND Rd, Rn, #imm"
  (arm32-dp-imm buf +arm-dp-and+ rd rn rotate imm8))

;;; --- Shift by immediate (via MOV with shifted operand2) ---

(defun arm32-lsl-imm (buf rd rm amount)
  "LSL Rd, Rm, #amount"
  (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm :shift-type +arm-shift-lsl+ :shift-amt amount))

(defun arm32-lsr-imm (buf rd rm amount)
  "LSR Rd, Rm, #amount"
  (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm :shift-type +arm-shift-lsr+ :shift-amt amount))

(defun arm32-asr-imm (buf rd rm amount)
  "ASR Rd, Rm, #amount"
  (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm :shift-type +arm-shift-asr+ :shift-amt amount))

;;; --- Shift by register ---

(defun arm32-lsl-reg (buf rd rm rs)
  "LSL Rd, Rm, Rs  (MOV Rd, Rm, LSL Rs)"
  (arm32-dp-reg-shift buf +arm-dp-mov+ rd 0 rm +arm-shift-lsl+ rs))

(defun arm32-lsr-reg (buf rd rm rs)
  "LSR Rd, Rm, Rs"
  (arm32-dp-reg-shift buf +arm-dp-mov+ rd 0 rm +arm-shift-lsr+ rs))

(defun arm32-asr-reg (buf rd rm rs)
  "ASR Rd, Rm, Rs"
  (arm32-dp-reg-shift buf +arm-dp-mov+ rd 0 rm +arm-shift-asr+ rs))

;;; --- Multiply ---
;;; cond[31:28] | 000000 | A[21] | S[20] | Rd[19:16] | Rn[15:12] | Rs[11:8] | 1001[7:4] | Rm[3:0]

(defun arm32-mul (buf rd rm rs)
  "MUL Rd, Rm, Rs -> Rd = Rm * Rs  (Rd must not equal Rm on ARMv5!)"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash (logand rd #xF) 16)
                          (ash (logand rs #xF) 8)
                          (ash #b1001 4)
                          (logand rm #xF))))

(defun arm32-umull (buf rdlo rdhi rm rs)
  "UMULL RdLo, RdHi, Rm, Rs -> RdHi:RdLo = Rm * Rs (unsigned 64-bit).
   Constraints (ARMv5): RdHi != RdLo, RdHi != Rm, RdLo != Rm."
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b100 21)
                          (ash (logand rdhi #xF) 16)
                          (ash (logand rdlo #xF) 12)
                          (ash (logand rs #xF) 8)
                          (ash #b1001 4)
                          (logand rm #xF))))

;;; --- Load/Store (word/byte, 12-bit immediate offset) ---
;;; cond[31:28] | 01 | 0[25] | P[24] | U[23] | B[22] | W[21] | L[20] | Rn[19:16] | Rd[15:12] | offset[11:0]

(defun arm32-mem (buf rd rn offset &key (load t) (byte nil) (writeback nil) (post nil))
  "General LDR/STR with immediate offset."
  (let* ((u (if (>= offset 0) 1 0))
         (abs-off (min (abs offset) #xFFF))
         (p (if post 0 1))
         (w (if writeback 1 0))
         (l (if load 1 0))
         (b (if byte 1 0)))
    (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                            (ash #b01 26)
                            (ash p 24)
                            (ash u 23)
                            (ash b 22)
                            (ash w 21)
                            (ash l 20)
                            (ash (logand rn #xF) 16)
                            (ash (logand rd #xF) 12)
                            abs-off))))

(defun arm32-ldr (buf rd rn offset)
  "LDR Rd, [Rn, #offset]"
  (arm32-mem buf rd rn offset :load t))

(defun arm32-str (buf rd rn offset)
  "STR Rd, [Rn, #offset]"
  (arm32-mem buf rd rn offset :load nil))

(defun arm32-ldrb (buf rd rn offset)
  "LDRB Rd, [Rn, #offset]"
  (arm32-mem buf rd rn offset :load t :byte t))

(defun arm32-strb (buf rd rn offset)
  "STRB Rd, [Rn, #offset]"
  (arm32-mem buf rd rn offset :load nil :byte t))

;; Pre-decrement store: STR Rd, [Rn, #-off]!
(defun arm32-str-pre (buf rd rn offset)
  "STR Rd, [Rn, #offset]!  (pre-indexed with writeback)"
  (arm32-mem buf rd rn offset :load nil :writeback t))

;; Post-increment load: LDR Rd, [Rn], #off
(defun arm32-ldr-post (buf rd rn offset)
  "LDR Rd, [Rn], #offset  (post-indexed)"
  (arm32-mem buf rd rn offset :load t :post t))

;;; --- Halfword Load/Store ---
;;; cond[31:28] | 000 | P[24] | U[23] | 1[22] | W[21] | L[20] | Rn[19:16] | Rd[15:12] | imm4H[11:8] | 1011[7:4] | imm4L[3:0]

(defun arm32-ldrh (buf rd rn offset)
  "LDRH Rd, [Rn, #offset]  (unsigned halfword load)"
  (let* ((u (if (>= offset 0) 1 0))
         (abs-off (min (abs offset) #xFF)))
    (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                            (ash 1 24)          ; P=1
                            (ash u 23)
                            (ash 1 22)          ; I=1 (imm offset)
                            (ash 1 20)          ; L=1 (load)
                            (ash (logand rn #xF) 16)
                            (ash (logand rd #xF) 12)
                            (ash (logand (ash abs-off -4) #xF) 8)
                            (ash #b1011 4)      ; unsigned halfword
                            (logand abs-off #xF)))))

(defun arm32-strh (buf rd rn offset)
  "STRH Rd, [Rn, #offset]  (halfword store)"
  (let* ((u (if (>= offset 0) 1 0))
         (abs-off (min (abs offset) #xFF)))
    (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                            (ash 1 24)
                            (ash u 23)
                            (ash 1 22)
                            (ash 0 20)          ; L=0 (store)
                            (ash (logand rn #xF) 16)
                            (ash (logand rd #xF) 12)
                            (ash (logand (ash abs-off -4) #xF) 8)
                            (ash #b1011 4)
                            (logand abs-off #xF)))))

;;; --- Branch ---
;;; cond[31:28] | 101 | L[24] | offset[23:0]

(defun arm32-b (buf &optional label-id)
  "B label  (unconditional branch)"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b101 25)))
  (when label-id
    (arm32-emit-fixup buf label-id :b)))

(defun arm32-bl (buf &optional label-id)
  "BL label  (branch with link)"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b101 25)
                          (ash 1 24)))
  (when label-id
    (arm32-emit-fixup buf label-id :bl)))

(defun arm32-b-cond (buf cond &optional label-id)
  "B<cond> label  (conditional branch)"
  (arm32-emit buf (logior (ash cond 28)
                          (ash #b101 25)))
  (when label-id
    (arm32-emit-fixup buf label-id :b-cond)))

(defun arm32-bx (buf rm)
  "BX Rm  (branch and exchange, used for return: BX LR)"
  ;; cond | 0001 0010 1111 1111 1111 0001 | Rm
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          #x012FFF10
                          (logand rm #xF))))

;;; --- PUSH / POP ---
;;; PUSH = STMDB SP!, {regs}:  cond | 1001 0010 1101 | reglist[15:0]
;;; POP  = LDMIA SP!, {regs}:  cond | 1000 1011 1101 | reglist[15:0]

(defun arm32-push (buf reglist)
  "PUSH {regs}  (STMDB SP!, {regs})"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28) #x092D0000 reglist)))

(defun arm32-pop (buf reglist)
  "POP {regs}  (LDMIA SP!, {regs})"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28) #x08BD0000 reglist)))

;;; --- NOP ---

(defun arm32-nop (buf)
  "NOP = MOV r0, r0"
  (arm32-mov buf +arm-r0+ +arm-r0+))

;;; --- SWI ---

(defun arm32-swi (buf imm)
  "SWI #imm  (software interrupt)"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b1111 24)
                          (logand imm #xFFFFFF))))

;;; --- SWP (atomic swap, ARMv5) ---

(defun arm32-swp (buf rd rm rn)
  "SWP Rd, Rm, [Rn]  (atomic word swap)"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b00010000 20)
                          (ash (logand rn #xF) 16)
                          (ash (logand rd #xF) 12)
                          (ash #b1001 4)
                          (logand rm #xF))))

;;; --- MRS / MSR (for CLI/STI) ---

(defun arm32-mrs (buf rd)
  "MRS Rd, CPSR"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          #x010F0000
                          (ash (logand rd #xF) 12))))

(defun arm32-msr-c (buf rm)
  "MSR CPSR_c, Rm  (write control field)"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          #x0129F000
                          (logand rm #xF))))

;;; --- MCR (for FENCE on ARMv5) ---

(defun arm32-fence (buf)
  "Data memory barrier.
   ARMv5: MCR p15, 0, r0, c7, c10, 4 (drain write buffer).
   ARMv7: DMB SY (proper data memory barrier)."
  (if *arm32-v7*
      (arm32-dmb buf)
      (arm32-emit buf #xEE070F9A)))

;;; --- ARMv7 Instructions ---

(defun arm32-movw (buf rd imm16)
  "MOVW Rd, #imm16  (ARMv7: load bits 0-15, zero bits 16-31)
   Encoding: cond 0011 0000 imm4 Rd imm12"
  (let ((imm4  (logand (ash imm16 -12) #xF))
        (imm12 (logand imm16 #xFFF)))
    (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                            (ash #b00110000 20)
                            (ash imm4 16)
                            (ash (logand rd #xF) 12)
                            imm12))))

(defun arm32-movt (buf rd imm16)
  "MOVT Rd, #imm16  (ARMv7: load bits 16-31, preserving 0-15)
   Encoding: cond 0011 0100 imm4 Rd imm12"
  (let ((imm4  (logand (ash imm16 -12) #xF))
        (imm12 (logand imm16 #xFFF)))
    (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                            (ash #b00110100 20)
                            (ash imm4 16)
                            (ash (logand rd #xF) 12)
                            imm12))))

(defun arm32-sdiv (buf rd rn rm)
  "SDIV Rd, Rn, Rm  (ARMv7-A: signed divide)
   Encoding: cond 0111 0001 Rd 1111 Rm 0001 Rn"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b01110001 20)
                          (ash (logand rd #xF) 16)
                          (ash #xF 12)
                          (ash (logand rm #xF) 8)
                          (ash #b0001 4)
                          (logand rn #xF))))

(defun arm32-udiv (buf rd rn rm)
  "UDIV Rd, Rn, Rm  (ARMv7-A: unsigned divide)
   Encoding: cond 0111 0011 Rd 1111 Rm 0001 Rn"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b01110011 20)
                          (ash (logand rd #xF) 16)
                          (ash #xF 12)
                          (ash (logand rm #xF) 8)
                          (ash #b0001 4)
                          (logand rn #xF))))

(defun arm32-dmb (buf)
  "DMB SY  (ARMv7: full system data memory barrier)
   Encoding: #xF57FF050 (unconditional, NV condition space)"
  (arm32-emit buf #xF57FF050))

(defun arm32-ldrex (buf rd rn)
  "LDREX Rd, [Rn]  (ARMv7: exclusive load word)
   Encoding: cond 0001 1001 Rn Rd 1111 1001 1111"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b00011001 20)
                          (ash (logand rn #xF) 16)
                          (ash (logand rd #xF) 12)
                          #xF9F)))

(defun arm32-strex (buf rd rm rn)
  "STREX Rd, Rm, [Rn]  (ARMv7: exclusive store word)
   Rd = status (0=success), Rm = value, Rn = address
   Encoding: cond 0001 1000 Rn Rd 1111 1001 Rm"
  (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                          (ash #b00011000 20)
                          (ash (logand rn #xF) 16)
                          (ash (logand rd #xF) 12)
                          (ash #xF9 4)
                          (logand rm #xF))))

(defun arm32-sev (buf)
  "SEV  (ARMv7: Send Event hint)
   Encoding: cond 0011 0010 0000 1111 0000 0000 0100"
  (arm32-emit buf #xE320F004))

(defun arm32-wfe (buf)
  "WFE  (ARMv7: Wait For Event hint)
   Encoding: cond 0011 0010 0000 1111 0000 0000 0010"
  (arm32-emit buf #xE320F002))

;;; ============================================================
;;; Immediate Encoding
;;; ============================================================

(defun arm32-encode-imm (value)
  "Try to encode VALUE as an ARM rotated immediate.
   Returns (VALUES rotate_imm imm8) or NIL if not encodable.
   The actual value is imm8 ROR (rotate_imm * 2)."
  (arm32-encode-halves (arm32-hi16 value) (arm32-lo16 value)))

(defun arm32-encode-halves (hi lo)
  "ARM32-ENCODE-IMM of the word HI:LO, turned left two bits at a time (undoing the ROR) until it
   fits a byte."
  (declare (type fixnum hi lo))
  (dotimes (rot 16 nil)
    (when (and (eql hi 0) (<= lo 255)) (return (cons rot lo)))
    (let ((h (logior (ash (logand hi #x3FFF) 2) (ash lo -14))))
      (setq lo (logior (ash (logand lo #x3FFF) 2) (ash hi -14))
            hi h))))

(defun arm32-load-imm32 (buf rd value)
  "Load an arbitrary 32-bit immediate into Rd.
   ARMv5: MOV if encodable, else MOV + up to 3 ORR (1-4 instructions).
   ARMv7: MOV if encodable, else MOVW + optional MOVT (1-2 instructions)."
  (let* ((hi (arm32-hi16 value)) (lo (arm32-lo16 value))
         ;; Try direct MOV (1 instruction, works on all ARM)
         (enc (arm32-encode-halves hi lo)))
    (when enc
      (arm32-mov-imm buf rd (car enc) (cdr enc))
      (return-from arm32-load-imm32))
    ;; Try MVN (1 instruction, works on all ARM)
    (setq enc (arm32-encode-halves (logxor hi #xFFFF) (logxor lo #xFFFF)))
    (when enc
      (arm32-dp-imm buf +arm-dp-mvn+ rd 0 (car enc) (cdr enc))
      (return-from arm32-load-imm32))
    ;; Multi-instruction path diverges by mode
    (if *arm32-v7*
        ;; ARMv7: MOVW + MOVT (always <= 2 instructions)
        (progn
          (arm32-movw buf rd lo)
          (when (plusp hi)
            (arm32-movt buf rd hi)))
        ;; ARMv5: MOV byte0 + ORR byte1 + ORR byte2 + ORR byte3
        (let ((b1 (ash lo -8)) (b2 (logand hi #xFF)) (b3 (ash hi -8)))
          (arm32-mov-imm buf rd 0 (logand lo #xFF))
          (when (plusp b1)
            (arm32-orr-imm buf rd rd 12 b1))    ; rotate=12 -> ROR 24 -> byte at bits 8-15
          (when (plusp b2)
            (arm32-orr-imm buf rd rd 8 b2))     ; rotate=8 -> ROR 16 -> byte at bits 16-23
          (when (plusp b3)
            (arm32-orr-imm buf rd rd 4 b3))))))  ; rotate=4 -> ROR 8 -> byte at bits 24-31

;;; ============================================================
;;; Vreg Load / Store Helpers
;;; ============================================================

(defun arm32-load-vreg (buf phys-dst vreg)
  "Load virtual register VREG into physical register PHYS-DST."
  (let ((phys (arm32-phys-reg vreg)))
    (if phys
        (unless (= phys phys-dst)
          (arm32-mov buf phys-dst phys))
        ;; Spilled: load from frame
        (arm32-ldr buf phys-dst +arm-r11+ (arm32-spill-offset vreg)))))

(defun arm32-store-vreg (buf phys-src vreg)
  "Store physical register PHYS-SRC into virtual register VREG."
  (let ((phys (arm32-phys-reg vreg)))
    (if phys
        (unless (= phys phys-src)
          (arm32-mov buf phys phys-src))
        ;; Spilled: store to frame
        (arm32-str buf phys-src +arm-r11+ (arm32-spill-offset vreg)))))

(defun arm32-resolve-src (buf vreg scratch)
  "Ensure VREG is in a physical register. Returns the physical reg."
  (let ((phys (arm32-phys-reg vreg)))
    (if phys phys
        (progn (arm32-ldr buf scratch +arm-r11+ (arm32-spill-offset vreg))
               scratch))))

;;; ============================================================
;;; Software Division Routine
;;; ============================================================
;;;
;;; ARMv5 has no hardware divide. This emits a small subroutine
;;; at the start of native code. Called via BL for div/mod ops.
;;;
;;; Input:  r0 = dividend (tagged fixnum), r1 = divisor (tagged fixnum)
;;; Output: r0 = quotient (tagged fixnum), r1 = remainder (tagged fixnum)
;;; Clobbers: r2, r3, r12

;;; Second version (correct) follows:

(defun arm32-emit-divmod (buf)
  "Emit the software signed division subroutine.
   Input:  r0 = tagged dividend, r1 = tagged divisor
   Output: r0 = tagged quotient, r1 = tagged remainder
   Clobbers: r2, r3, r12
   Uses the pre-allocated div-label from the buffer if set."
  (let ((div-label (or (arm32-buffer-div-label buf) (mvm-make-label)))
        (shift-label (mvm-make-label))
        (shift-done (mvm-make-label))
        (loop-label (mvm-make-label)))

    (arm32-emit-label buf div-label)

    ;; Untag both: ASR #1
    (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)
    (arm32-asr-imm buf +arm-r1+ +arm-r1+ 1)

    ;; Save signs: EOR r12, r0, r1 -- bit 31 = the quotient's sign; BIC #1, and
    ;; bit 0 set below when the DIVIDEND is negative: the remainder's sign.
    (arm32-eor buf +arm-r12+ +arm-r0+ +arm-r1+)
    (arm32-bic-imm buf +arm-r12+ +arm-r12+ 0 1)

    ;; Abs(dividend): CMP r0, #0; RSBLT r0, r0, #0; ORRLT r12, r12, #1
    (arm32-cmp-imm buf +arm-r0+ 0 0)
    (arm32-dp-imm buf +arm-dp-rsb+ +arm-r0+ +arm-r0+ 0 0 :cond +arm-cc-lt+)
    (arm32-dp-imm buf +arm-dp-orr+ +arm-r12+ +arm-r12+ 0 1 :cond +arm-cc-lt+)

    ;; Abs(divisor): CMP r1, #0; RSBLT r1, r1, #0
    (arm32-cmp-imm buf +arm-r1+ 0 0)
    (arm32-dp-imm buf +arm-dp-rsb+ +arm-r1+ +arm-r1+ 0 0 :cond +arm-cc-lt+)

    ;; r2 = quotient = 0; r3 = shifted divisor
    (arm32-mov-imm buf +arm-r2+ 0 0)
    (arm32-mov buf +arm-r3+ +arm-r1+)

    ;; Shift r3 up until r3 > r0 or overflow
    (arm32-emit-label buf shift-label)
    (arm32-cmp buf +arm-r3+ +arm-r0+)
    (arm32-b-cond buf +arm-cc-hi+ shift-done)
    ;; Check overflow: TST r3, #0x80000000
    (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r3+ 1 2 :s 1)
    (arm32-b-cond buf +arm-cc-ne+ shift-done)
    (arm32-lsl-imm buf +arm-r3+ +arm-r3+ 1)
    (arm32-b buf shift-label)

    ;; Subtract loop
    (arm32-emit-label buf shift-done)
    (arm32-emit-label buf loop-label)
    (arm32-cmp buf +arm-r0+ +arm-r3+)
    (arm32-dp-reg buf +arm-dp-sub+ +arm-r0+ +arm-r0+ +arm-r3+ :cond +arm-cc-cs+)
    ;; ADC r2, r2, r2 (double quotient, add carry)
    (arm32-emit buf (logior (ash +arm-cc-al+ 28) (ash #b0101 21)
                            (ash +arm-r2+ 16) (ash +arm-r2+ 12) +arm-r2+))
    (arm32-cmp buf +arm-r3+ +arm-r1+)
    (arm32-lsr-imm buf +arm-r3+ +arm-r3+ 1)
    (arm32-b-cond buf +arm-cc-hi+ loop-label)

    ;; Now: r0 = unsigned remainder, r2 = unsigned quotient
    ;; Fix quotient sign: TST r12, #0x80000000; RSBNE r2, r2, #0
    (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r12+ 1 2 :s 1)
    (arm32-dp-imm buf +arm-dp-rsb+ +arm-r2+ +arm-r2+ 0 0 :cond +arm-cc-ne+)
    ;; Fix the REMAINDER's sign -- the dividend's, as truncation leaves it:
    ;; TST r12, #1; RSBNE r0, r0, #0.  It was left unsigned, so on every ARMv5 /
    ;; ARMv4 image (versatilepb, the Psion) (MOD -9 8) was 1 and (FLOOR -7 16)
    ;; was 0 7: the FLOOR/CEILING/MOD adjustments read the remainder's sign.
    (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r12+ 0 1 :s 1)
    (arm32-dp-imm buf +arm-dp-rsb+ +arm-r0+ +arm-r0+ 0 0 :cond +arm-cc-ne+)

    ;; Re-tag and arrange: r0 = quotient << 1, r1 = remainder << 1
    (arm32-lsl-imm buf +arm-r1+ +arm-r0+ 1)    ; r1 = remainder << 1 (safe, r0 not yet overwritten)
    (arm32-lsl-imm buf +arm-r0+ +arm-r2+ 1)    ; r0 = quotient << 1

    ;; Return
    (arm32-bx buf +arm-lr+)

    div-label))

;;; ============================================================
;;; Prologue / Epilogue
;;; ============================================================

;;; ============================================================
;;; Addresses through inline literals
;;; ============================================================
;;;
;;; `LDR rd,[pc,#0]; B over; .word X; over:' -- version-independent (no
;;; MOVW/MOVT), one fixed shape for both a PC-relative displacement (fn-addr,
;;; the SETJMP resume address: a :pcrel-word fixup, then ADD rd,pc,rd) and an
;;; absolute address cross.lisp patches after layout (li-const).  PC reads as
;;; the instruction's address + 8, so LDR ...[pc,#0] loads the word two slots on,
;;; which is the literal; the B with a zero offset field lands just past it.

(defvar *arm32-li-const-patches* nil
  "List of (NATIVE-BYTE-OFFSET . POOL-INDEX): at that offset is the literal
   word of an li-const, which cross.lisp's apply-li-const-patches fills with the
   constant-pool slot's tagged address.  Reset at the start of every
   translation.")

(defun arm32-emit-literal-load (buf rd)
  "LDR RD,[pc,#0]; B over; <literal>.  Returns the literal's word index."
  (arm32-ldr buf rd +arm-pc+ 0)
  (arm32-emit buf (logior (ash +arm-cc-al+ 28) (ash #b101 25)))    ; B .+8
  (arm32-emit buf 0)
  (1- (arm32-current-index buf)))

;;; LITERAL POOLS (*ARM32-LITERAL-POOLS*).  An inline literal costs a branch
;;; around it: LI-CONST was LDR, B, word, ADD, MOV = 20 bytes a site and FN-ADDR
;;; 24 (the MODUS_ARM32_OP_BYTES census of the Nokia image: 21,600 sites, 463 KB).
;;; Pooled, the LDR reads a word placed after the function (or, in a function
;;; longer than an LDR reaches, after a B over it), and the load goes straight to
;;; the destination's register: LDR, ADD (+ a store if it is spilled) and the
;;; word -- 12 bytes.  The words are PC-RELATIVE to the ADD, as before, so the
;;; image stays position-independent; FN-ADDR's tag 3 is in its word (no ORR).
;;; Each pending entry is (LDR-INDEX . FILL): FILL is called with the word's
;;; index once it is placed.
(defvar *arm32-literal-pools*
  (not (equal (sb-ext:posix-getenv "MODUS_ARM32_POOLS") "0")))
(defvar *arm32-pool-pending* nil)
(defvar *arm32-keep-nops* (equal (sb-ext:posix-getenv "MODUS_ARM32_NOPS") "1"))

(defconstant +arm32-pool-reach+ 900
  "Words from the oldest pending LDR past which a pool is placed mid-function
   (LDR's reach is 1023 words; the rest is headroom for one instruction's code
   and the pool itself).")

(defun arm32-pool-load (buf rd fill)
  "LDR RD,[pc,#?] whose word FILL will produce; returns nothing.  FILL is a
   function of the word's index, or (:VALUE . V) for a plain constant, which
   shares one word with every other V in the same pool."
  (push (cons (arm32-current-index buf) fill) *arm32-pool-pending*)
  (arm32-emit buf (logior #xE59F0000 (ash rd 12))))

(defun arm32-imm32-cost (value)
  "Instructions ARM32-LOAD-IMM32 takes for VALUE."
  (let ((hi (arm32-hi16 value)) (lo (arm32-lo16 value)))
    (cond ((arm32-encode-halves hi lo) 1)
          ((arm32-encode-halves (logxor hi #xFFFF) (logxor lo #xFFFF)) 1)
          (*arm32-v7* (if (plusp hi) 2 1))
          (t (+ 1 (count-if #'plusp (list (ash lo -8) (logand hi #xFF) (ash hi -8))))))))

(defun arm32-pool-value-pending-p (value)
  (find-if (lambda (e) (and (consp (cdr e)) (eql (cddr e) value))) *arm32-pool-pending*))

(defun arm32-pool-flush (buf &optional branch-over)
  "Place the pending words here (after a B over them when BRANCH-OVER)."
  (when *arm32-pool-pending*
    (let* ((entries (reverse *arm32-pool-pending*))
           (code nil))
      (setq *arm32-pool-pending* nil)
      (when branch-over
        (arm32-emit buf (logior #xEA000000 (logand (1- (length entries)) #xFFFFFF))))
      (let ((values (make-hash-table :test 'eql)))
        (when branch-over          ; the B's offset: the number of distinct words - 1
          (let ((n 0) (seen (make-hash-table :test 'eql)))
            (dolist (e entries)
              (if (consp (cdr e))
                  (unless (gethash (cddr e) seen) (setf (gethash (cddr e) seen) t) (incf n))
                  (incf n)))
            (setq code (arm32-buffer-code buf))
            (let ((b (1- (arm32-current-index buf))))
              (arm32-set-code-branch code b (1- n) #xEA))))
        (dolist (e entries)
          (let* ((ldr (car e)) (fill (cdr e))
                 (shared (and (consp fill) (gethash (cdr fill) values)))
                 (w (or shared (arm32-current-index buf)))
                 (off (* 4 (- w ldr 2))))
            (unless (<= 0 off 4095)
              (error "ARM32 literal pool: word ~D is ~D bytes from its LDR at ~D" w off ldr))
            (unless shared
              (arm32-emit buf (if (consp fill) (cdr fill) 0)))
            (setq code (arm32-buffer-code buf))
            (setf (aref code (* 2 ldr)) (logior (aref code (* 2 ldr)) off))
            (cond ((not (consp fill)) (funcall fill w))
                  ((not shared) (setf (gethash (cdr fill) values) w)))))))))

(defun arm32-pool-check (buf)
  "Before an instruction: place the pool if its oldest LDR is near its reach."
  (when (and *arm32-pool-pending*
             (> (- (arm32-current-index buf) (car (car (last *arm32-pool-pending*))))
                +arm32-pool-reach+))
    (arm32-pool-flush buf t)))

(defun arm32-emit-pcrel-addr (buf rd label)
  "RD = the absolute address of LABEL."
  (let ((lit (arm32-emit-literal-load buf rd)))
    (push (list lit label :pcrel-word) (arm32-buffer-fixups buf))
    (arm32-add buf rd +arm-pc+ rd)))

;;; ============================================================
;;; Double floats through VFP (D registers, ARM encoding)
;;; ============================================================
;;;
;;; A boxed double is four TAGGED 16-bit chunks, slot k holding bits
;;; (63-16k)..(48-16k).  ARM is little-endian, so chunk k is the halfword at
;;; byte 6-2k of the IEEE double: unbox STRHs the untagged chunks into a 16-byte
;;; stack scratch and does one VLDR; box is VSTR plus LDRH x4 -- the route RV32
;;; takes.  Only D0/D1 and S2 are used.

(defun arm32-float-unbox (buf ptr dd)
  "Load the double whose TAGGED pointer is in PTR (not r12) into Dd."
  (arm32-sub-imm buf +arm-sp+ +arm-sp+ 0 16)
  (loop for k from 0 to 3
        do (arm32-ldr buf +arm-r12+ ptr (- (* 4 (1+ k)) +arm32-object-tag+))
           (arm32-lsr-imm buf +arm-r12+ +arm-r12+ 1)          ; untag
           (arm32-strh buf +arm-r12+ +arm-sp+ (- 6 (* 2 k))))
  (arm32-emit buf (logior #xED900B00 (ash +arm-sp+ 16) (ash dd 12)))   ; VLDR Dd,[sp]
  (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 16))

(defun arm32-float-box (buf dd &optional (header (logior #x60 (ash 4 8))))
  "Box Dd as a fresh four-chunk double; its TAGGED pointer lands in r12.
   Header (4<<8)|#x60 (or HEADER: #x464 boxes a SINGLE-FLOAT), five words
   rounded to 32 bytes (16-aligned heap)."
  (arm32-emit-alloc-mark buf 1 32)
  (arm32-sub-imm buf +arm-sp+ +arm-sp+ 0 16)
  (arm32-emit buf (logior #xED800B00 (ash +arm-sp+ 16) (ash dd 12)))   ; VSTR Dd,[sp]
  (arm32-load-imm32 buf +arm-r12+ header)
  (arm32-str buf +arm-r12+ +arm-r9+ 0)                                ; header at VA
  (loop for k from 0 to 3
        do (arm32-ldrh buf +arm-r12+ +arm-sp+ (- 6 (* 2 k)))
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)          ; tag
           (arm32-str buf +arm-r12+ +arm-r9+ (* 4 (1+ k))))
  (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 16)
  (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)
  (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 32))

;;; ============================================================
;;; handler-case: SETJMP (#x0510) / LONGJMP (#x0511) / CLEAR-HANDLER (#x0512)
;;; ============================================================
;;;
;;; The protocol of translate-riscv / -ppc / -68k: one live jmpbuf, a stack of
;;; saved outer jmpbufs so handler-cases nest, a depth cap (46 here) past which
;;; a push stores nothing and its pop is absorbed, LONGJMP copying the jmpbuf aside
;;; before the pop.  JMPBUF = 7 words: sp, r11 (VFP), resume address, r4..r7
;;; (V4..V7, callee-saved).  VA/VL/VN (r9/r10/r8) deliberately absent.  Frames
;;; are 8 words (32 bytes) so a frame address is a shift.
;;;
;;; Only r12 and LR are free scratch on ARM, so push and pop save r1..r3 around
;;; themselves (r0 is V0, the handler-case's result at a CLEAR-HANDLER).
;;; LONGJMP never returns, so it uses r1..r3 freely.
;;;
;;; WHERE: hosted, the shared contract block at the heap base (#x10000180 ...;
;;; 46 frames end at #x100009C8, clear of the globals at #x10000A00); bare, the
;;; same offsets in *arm32-globals-base*'s block, which otherwise uses #x00-#x0F.

(defconstant +arm32-jmpbuf-words+ 7)
(defparameter *arm32-hstack-max-depth* 46
  "Bare metal: as many 32-byte frames as fit below the globals at #x10000A00
   (+#x408 .. +#x9C8 of the block).  It was 21, and that was the whole of
   `fresh-FASL-cache loads are broken on arm32': boot already holds 5 frames,
   a library load RECORDING the cache nests past the other 16, the excess
   pushes were absorbed, and a throw then landed on the wrong frame --
   alexandria's first load failed all 30 probes with 57 throws escaping as
   %THROW-IN-FLIGHT.  At 46: 30 of 30, no errors, recording and replay alike.
   The 47th push is now the LOUD overflow (THE HANDLER-FRAME STACK HAS NO
   SILENT CEILING below), never a dropped frame.")
(defun arm32-hbase ()           (if (arm32-hosted-layout-p) #x10000000 *arm32-globals-base*))
(defun arm32-jmpbuf-addr ()     (+ (arm32-hbase) #x180))
(defun arm32-lj-scratch-addr () (+ (arm32-hbase) #x300))
(defun arm32-hdepth-addr ()     (+ (arm32-hbase) #x400))
;;; HOSTED, 46 was not enough either: the upstream ANSI suite's own loader
;;; (COMPILE-AND-LOAD* of each aux file, inside LOAD inside LOAD) nests deeper,
;;; and every aux file's %FASL-REJECT / COMPILE-FILE throw escaped as
;;; %THROW-IN-FLIGHT -- the suite never finished loading on arm32 (all 28
;;; shards timed out with zero tests run).  The hosted layout keeps its frames
;;; in their own region at heap+#x20000, below the allocator's start (#x28000,
;;; boot-linux-arm32), so the collector's scan of the low block still covers
;;; them -- RISC-V's layout.  255 IN MEMORY because the depth compare takes an
;;; 8-bit immediate; hosted Linux continues in the extension past them.
(defun arm32-hstack-max-depth () (if (arm32-hosted-layout-p) 255 *arm32-hstack-max-depth*))
(defun arm32-hframes-addr ()    (+ (arm32-hbase) (if (arm32-hosted-layout-p) #x20000 #x408)))
(defconstant +arm32-r1-r3+ (logior (ash 1 1) (ash 1 2) (ash 1 3)))

;;; ------------------------------------------------------------------
;;; THE HANDLER-FRAME STACK HAS NO SILENT CEILING (ARM32)
;;; ------------------------------------------------------------------
;;;
;;; The ARM32 twin of translate-x64's section of the same name (read that one
;;; first).  The frame stack was BALANCED-CAP: a push past the in-memory frames
;;; stored nothing, bumped a "capped" count at block +#x360, the SETJMP site
;;; skipped arming, and the matching pop absorbed it -- so a LONGJMP from below
;;; the cap went straight to the deepest STORED frame and every cleanup past
;;; the cap was silently skipped (arch-ladder r36: 254 of 301 cleanups hosted).
;;;
;;; HOSTED LINUX: frames 0..254 stay at heap+#x20000 (the fast path: the old
;;; code plus one CMP and a never-taken BLGE); frame 255 and up go to an
;;; EXTENSION that the out-of-line push helper reserves itself on first use
;;; (mmap2 MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, +ARM32-HSTACK-EXT-FRAMES+
;;; frames = 8 MB of address space, pages touched on demand), its address in
;;; the word +ARM32-HSTACK-EXT-ADDR+ -- in the free gap between the in-memory
;;; frames (#x20000-#x21FDF) and the allocator's start (#x28000), which the
;;; fresh anonymous heap mapping zeroes.  arm32 has no threads, so one
;;; process-global extension serves.  A push that still cannot be stored --
;;; past the extension, past the test-only limit, or the reservation refused --
;;; is LOUD: it records #x0F0F at #x10000CB0 and longjmps to the armed frame
;;; (the one enclosing the form whose push failed) exactly as TRAP #x0511 does,
;;; and that frame's HANDLER-CASE receives HANDLER-STACK-EXHAUSTED from
;;; %TAKE-PENDING-FAULT.  The failed frame was never stored, so the stack stays
;;; balanced and every enclosing cleanup runs.  Nothing armed: a message on
;;; stderr and exit_group(70), never a branch through a zero frame.
;;;
;;; THE FRAMES ARE GC ROOTS: a jmpbuf holds r4..r7 (V4..V7, heap pointers),
;;; and LONGJMP restores them.  The in-memory frames lie in the low block the
;;; collector scans whole; the extension's LIVE frames, [ext, ext +
;;; (depth-255)*32), are scanned explicitly (ARM32-EMIT-GC-COLLECTOR).
;;;
;;; THE BARE CL IMAGE (hosted layout, bare traps) has no mmap: its 256th push
;;; is the loud overflow (#x0F0F at #x10000CB0, mapped there).  BARE METAL keeps
;;; its 46 frames and its 47th push is the same loud overflow; it records the
;;; code in the block's word +#x360 (the old capped count, now free) rather
;;; than at #x10000CB0, which is device space on versatilepb/virt.  Its
;;; nothing-armed case is UDF.
;;;
;;; PUSH and POP stay INLINE at each site (they are the fast path); the slow
;;; paths are two helpers emitted once per translated module, after the
;;; collector: ARM32-EMIT-HSTACK-HELPERS.

(defconstant +arm32-hstack-ext-addr+ #x10021FF0
  "Hosted Linux: ABSOLUTE address of the handler-frame extension (frames 255
   and up), 0 until the first push past 255 reserves it.")
(defconstant +arm32-hstack-ext-limit-addr+ #x10021FF4
  "Hosted Linux: 0, or a TEST-ONLY lower limit on extension frames.")
(defconstant +arm32-hstack-ext-frames+ #x40000
  "Frames in the extension: 256K x 32 bytes = 8 MB of reserved address space.
   The native stack (8 MB, >= 540 bytes per nesting function) runs out first.")
(defconstant +arm32-hstack-overflow-code+ #x0F0F
  "Recorded by an overflowing push; %TAKE-PENDING-FAULT turns it into
   HANDLER-STACK-EXHAUSTED.")

(defvar *arm32-hstack-push-slow-label* nil
  "While translating: the out-of-line push helper (a frame past the in-memory
   ones: the extension, or the loud overflow).")
(defvar *arm32-hstack-pop-ext-label* nil
  "While translating a hosted Linux module: the pop helper that addresses an
   extension frame.")

(defun arm32-hstack-overflow-word ()
  (if (arm32-hosted-layout-p) #x10000CB0 (+ (arm32-hbase) #x360)))

(defun arm32-emit-copy-words (buf from to)
  "Copy the 7 jmpbuf words from [FROM] to [TO] through LR."
  (dotimes (i +arm32-jmpbuf-words+)
    (arm32-ldr buf +arm-lr+ from (* 4 i))
    (arm32-str buf +arm-lr+ to (* 4 i))))

(defun arm32-emit-frame-addr (buf dst depth)
  "DST = frames-base + DEPTH*32."
  (arm32-load-imm32 buf dst (arm32-hframes-addr))
  (arm32-dp-reg buf +arm-dp-add+ dst dst depth :shift-type +arm-shift-lsl+ :shift-amt 5))

(defun arm32-emit-handler-push (buf)
  "Stack the CURRENT jmpbuf.  Always stores it (in memory, or past the
   in-memory frames through the helper); a frame that cannot be stored does
   not return here (the loud overflow).  Preserves r0..r3."
  (arm32-push buf +arm32-r1-r3+)
  (arm32-load-imm32 buf +arm-r3+ (arm32-hdepth-addr))
  (arm32-ldr buf +arm-r2+ +arm-r3+ 0)
  (arm32-emit-frame-addr buf +arm-r1+ +arm-r2+)
  ;; SIGNED, as before: a real depth is never negative.
  (arm32-cmp-imm buf +arm-r2+ 0 (arm32-hstack-max-depth))
  (arm32-emit buf (logior (ash +arm-cc-ge+ 28) #x0B000000))      ; BLGE slow
  (arm32-emit-fixup buf *arm32-hstack-push-slow-label* :bl)
  (arm32-load-imm32 buf +arm-r12+ (arm32-jmpbuf-addr))
  (arm32-emit-copy-words buf +arm-r12+ +arm-r1+)
  (arm32-add-imm buf +arm-r2+ +arm-r2+ 0 1)
  (arm32-str buf +arm-r2+ +arm-r3+ 0)
  (arm32-pop buf +arm32-r1-r3+))

(defun arm32-emit-handler-pop (buf)
  "Restore the top stacked frame into the jmpbuf, or zero the jmpbuf when
   empty.  Preserves r0..r3."
  (let ((empty (mvm-make-label)) (done (mvm-make-label)))
    (arm32-push buf +arm32-r1-r3+)
    (arm32-load-imm32 buf +arm-r3+ (arm32-hdepth-addr))
    (arm32-ldr buf +arm-r2+ +arm-r3+ 0)
    (arm32-load-imm32 buf +arm-r12+ (arm32-jmpbuf-addr))
    (arm32-cmp-imm buf +arm-r2+ 0 0)
    (arm32-b-cond buf +arm-cc-eq+ empty)
    (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 1)
    (arm32-str buf +arm-r2+ +arm-r3+ 0)
    (arm32-emit-frame-addr buf +arm-r1+ +arm-r2+)
    (when *arm32-hstack-pop-ext-label*
      ;; a frame past the in-memory ones is in the extension
      (arm32-cmp-imm buf +arm-r2+ 0 (arm32-hstack-max-depth))
      (arm32-emit buf (logior (ash +arm-cc-ge+ 28) #x0B000000))  ; BLGE ext
      (arm32-emit-fixup buf *arm32-hstack-pop-ext-label* :bl))
    (arm32-emit-copy-words buf +arm-r1+ +arm-r12+)
    (arm32-b buf done)
    (arm32-emit-label buf empty)
    (arm32-mov-imm buf +arm-lr+ 0 0)
    (dotimes (i +arm32-jmpbuf-words+)
      (arm32-str buf +arm-lr+ +arm-r12+ (* 4 i)))
    (arm32-emit-label buf done)
    (arm32-pop buf +arm32-r1-r3+)))

(declaim (special *arm32-cl-bare*))   ; defined with the bare-mode switches below
(defun arm32-emit-fatal (buf msg status)
  "Hosted Linux: MSG on stderr, then exit_group(STATUS).  Never returns; the
   text follows an unreachable UDF."
  (let* ((bytes (map 'vector #'char-code msg))
         (n (length bytes))
         (text (mvm-make-label)))
    ;; BARE (the CL image): no system call to make -- an SVC is an unhandled
    ;; SWI and the machine just stops, silently.  MSG goes to the UART and the
    ;; core spins (boot-i386-cl's "says so and stops").
    (when *arm32-cl-bare*
      (let ((top (mvm-make-label)) (stop (mvm-make-label)))
        (arm32-emit-pcrel-addr buf +arm-r0+ text)
        (arm32-load-imm32 buf +arm-r1+ (arm32-uart-base))
        (arm32-load-imm32 buf +arm-r2+ n)
        (arm32-emit-label buf top)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (arm32-b-cond buf +arm-cc-eq+ stop)
        (arm32-emit-uart-tx-wait buf +arm-r1+ +arm-r3+)
        (arm32-mem buf +arm-r3+ +arm-r0+ 1 :load t :byte t :post t)
        (arm32-str buf +arm-r3+ +arm-r1+ (arm32-uart-tx-off))
        (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 1)
        (arm32-b buf top)
        (arm32-emit-label buf stop)
        ;; a :FATAL-FB board (the Palm) has no UART to read: an SWI there has its stub draw
        ;; the stop on the screen (why #x12, the pc just past this SWI)
        (when (and (fboundp 'arm32-cl-board) (funcall 'arm32-cl-board :fatal-fb))
          (arm32-load-imm32 buf +arm-r0+ status)
          (arm32-emit buf (logior #xEF000000 status)))         ; SWI #STATUS
        (arm32-b buf stop)
        (arm32-emit-label buf text)
        (loop for i from 0 below n by 4
              do (arm32-emit buf (loop for k from 0 below 4
                                       sum (ash (if (< (+ i k) n) (aref bytes (+ i k)) 0)
                                                (* 8 k)))))
        (return-from arm32-emit-fatal nil)))
    (arm32-mov-imm buf +arm-r0+ 0 2)
    (arm32-emit-pcrel-addr buf +arm-r1+ text)
    (arm32-load-imm32 buf +arm-r2+ n)
    (arm32-load-imm32 buf +arm-r7+ +arm-linux-sys-write+)
    (arm32-svc buf)
    (arm32-load-imm32 buf +arm-r0+ status)
    (arm32-load-imm32 buf +arm-r7+ 248)               ; exit_group
    (arm32-svc buf)
    (arm32-emit buf #xE7F000F0)                       ; UDF, unreachable
    (arm32-emit-label buf text)
    (loop for i from 0 below n by 4
          do (arm32-emit buf (loop for k from 0 below 4
                                   sum (ash (if (< (+ i k) n) (aref bytes (+ i k)) 0)
                                            (* 8 k)))))))

(defun arm32-emit-hstack-fatal (buf)
  "Nothing armed at an overflowing push: hosted Linux writes why to stderr and
   exit_group(70); otherwise UDF.  Never a branch through a zero frame."
  (if *arm32-linux-mode*
      (arm32-emit-fatal buf (format nil "~%modus: the handler-frame stack is exhausted (CATCH / UNWIND-PROTECT / HANDLER-CASE nested too deep) and no handler is armed; stopping.~%") 70)
      (arm32-emit buf #xE7F000F0)))                       ; UDF

;;; A HARDWARE FAULT WITH NO HANDLER ARMED SAYS WHAT IT WAS (translate-x64's
;;; story): it was exit_group(139) and not a word.  The signal is in the word
;;; the stub just wrote (#x10000CB0); one line names it, exit 70 as on x86-64
;;; and AArch64.  No address or PC: this port's fault record is that one word.
(defun arm32-emit-uncaught-fault-report (buf)
  (arm32-load-imm32 buf +arm-r12+ #x10000CB0)
  (arm32-ldr buf +arm-r12+ +arm-r12+ 0)
  (dolist (k '((11 . "memory fault (SIGSEGV)") (7 . "bus error (SIGBUS)")
               (8 . "arithmetic fault (SIGFPE)") (4 . "illegal instruction (SIGILL)")))
    (let ((next (mvm-make-label)))
      (arm32-cmp-imm buf +arm-r12+ 0 (car k))
      (arm32-b-cond buf +arm-cc-ne+ next)
      (arm32-emit-fatal buf (format nil "~%modus: ~A with no handler armed; stopping.~%" (cdr k)) 70)
      (arm32-emit-label buf next)))
  (arm32-emit-fatal buf (format nil "~%modus: hardware fault with no handler armed; stopping.~%") 70))

(defun arm32-emit-hstack-helpers (buf)
  "The out-of-line slow paths of ARM32-EMIT-HANDLER-PUSH / -POP; see THE
   HANDLER-FRAME STACK HAS NO SILENT CEILING (ARM32).
     push-slow: entered by BLGE with r2 = depth (>= the in-memory frames),
       r3 = &depth, r1 (dead); returns r1 = the frame's address, every other
       register but r12 and LR preserved -- or does not return (overflow).
     pop-ext (hosted Linux): r2 = the frame's index (>= 255); returns
       r1 = [ext] + (r2-255)*32, every other register but LR preserved."
  (let ((cap (arm32-hstack-max-depth))
        (overflow (mvm-make-label)))
    (arm32-emit-label buf *arm32-hstack-push-slow-label*)
    (when *arm32-linux-mode*
      (let ((have (mvm-make-label)) (nolim (mvm-make-label)))
        (arm32-push buf (logior (ash 1 +arm-r0+) (ash 1 +arm-lr+)))
        (arm32-load-imm32 buf +arm-r12+ +arm32-hstack-ext-addr+)
        (arm32-ldr buf +arm-r1+ +arm-r12+ 0)
        (arm32-cmp-imm buf +arm-r1+ 0 0)
        (arm32-b-cond buf +arm-cc-ne+ have)
        ;; first push past the in-memory frames: reserve the extension.
        ;; mmap2(0, frames*32, PROT_READ|PROT_WRITE,
        ;;       MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0)
        (let ((saved (logior (ash 1 +arm-r2+) (ash 1 +arm-r3+) (ash 1 +arm-r4+)
                             (ash 1 +arm-r5+) (ash 1 +arm-r7+))))
          (arm32-push buf saved)
          (arm32-mov-imm buf +arm-r0+ 0 0)
          (arm32-load-imm32 buf +arm-r1+ (* 32 +arm32-hstack-ext-frames+))
          (arm32-mov-imm buf +arm-r2+ 0 3)
          (arm32-load-imm32 buf +arm-r3+ #x4022)
          (arm32-load-imm32 buf +arm-r4+ #xFFFFFFFF)
          (arm32-mov-imm buf +arm-r5+ 0 0)
          (arm32-load-imm32 buf +arm-r7+ +arm-linux-sys-mmap2+)
          (arm32-svc buf)
          (arm32-mov buf +arm-r1+ +arm-r0+)
          (arm32-pop buf saved))
        (arm32-load-imm32 buf +arm-r12+ #xFFFFF000)
        (arm32-cmp buf +arm-r1+ +arm-r12+)
        (arm32-b-cond buf +arm-cc-hi+ overflow)            ; -errno: refused
        (arm32-load-imm32 buf +arm-r12+ +arm32-hstack-ext-addr+)
        (arm32-str buf +arm-r1+ +arm-r12+ 0)
        (arm32-emit-label buf have)
        (arm32-sub-imm buf +arm-r0+ +arm-r2+ 0 cap)        ; extension index
        (arm32-load-imm32 buf +arm-r12+ +arm32-hstack-ext-frames+)
        (arm32-cmp buf +arm-r0+ +arm-r12+)
        (arm32-b-cond buf +arm-cc-cs+ overflow)
        ;; the test-only lower limit, when one is set
        (arm32-load-imm32 buf +arm-r12+ +arm32-hstack-ext-limit-addr+)
        (arm32-ldr buf +arm-r12+ +arm-r12+ 0)
        (arm32-cmp-imm buf +arm-r12+ 0 0)
        (arm32-b-cond buf +arm-cc-eq+ nolim)
        (arm32-cmp buf +arm-r0+ +arm-r12+)
        (arm32-b-cond buf +arm-cc-cs+ overflow)
        (arm32-emit-label buf nolim)
        (arm32-dp-reg buf +arm-dp-add+ +arm-r1+ +arm-r1+ +arm-r0+
                      :shift-type +arm-shift-lsl+ :shift-amt 5)
        (arm32-pop buf (logior (ash 1 +arm-r0+) (ash 1 +arm-pc+)))))
    ;; ---- the loud overflow: record #x0F0F, longjmp to the armed frame ----
    (arm32-emit-label buf overflow)
    (arm32-load-imm32 buf +arm-r12+ (arm32-hstack-overflow-word))
    (arm32-load-imm32 buf +arm-lr+ +arm32-hstack-overflow-code+)
    (arm32-str buf +arm-lr+ +arm-r12+ 0)
    (arm32-emit-longjmp-to-armed buf (lambda () (arm32-emit-hstack-fatal buf)))
    (when *arm32-hstack-pop-ext-label*
      (arm32-emit-label buf *arm32-hstack-pop-ext-label*)
      (arm32-push buf (ash 1 +arm-r0+))
      (arm32-load-imm32 buf +arm-r0+ +arm32-hstack-ext-addr+)
      (arm32-ldr buf +arm-r1+ +arm-r0+ 0)
      (arm32-sub-imm buf +arm-r0+ +arm-r2+ 0 cap)
      (arm32-dp-reg buf +arm-dp-add+ +arm-r1+ +arm-r1+ +arm-r0+
                    :shift-type +arm-shift-lsl+ :shift-amt 5)
      (arm32-pop buf (ash 1 +arm-r0+))
      (arm32-bx buf +arm-lr+))))

(defun arm32-slot-base (vobj)
  "Byte offset from a TAGGED pointer to its slot 0.  Header word at raw+0,
   slots from raw+4, so slot 0 is at tagged + 4 - tag = tagged - 5.

   VFP IS NOT AN OBJECT.  The prologue sets VFP = SP - 2 so that the old
   tag-2 slot arithmetic (+2 + idx*4) lands on SP + idx*4, and the spill
   offsets (arm32-spill-offset, VFP+482 = SP+480) are built on that.  Frame
   slot access therefore keeps +2, exactly as translate-riscv special-cases
   VFP in its slot arms, and the frame layout is untouched."
  (if (= vobj +vreg-vfp+) 2 (- 4 +arm32-object-tag+)))

(defun arm32-emit-prologue (buf)
  "Emit function prologue: save callee-saved regs, set up frame.
   After this, r11 (VFP) = SP - 2 (tagged with object tag 2),
   pointing into the allocated frame area below saved registers.
   obj-ref slot 0 maps to [SP], slot 1 to [SP+4], etc."
  ;; PUSH {r4-r8, r11, lr}
  ;; Register list: bits 4-8, 11, 14
  ;; r9 (alloc ptr) and r10 (alloc limit) are global — must NOT be saved/restored
  (let ((reglist (logior (ash 1 4) (ash 1 5) (ash 1 6) (ash 1 7)
                         (ash 1 8) (ash 1 11)
                         (ash 1 14))))
    (arm32-push buf reglist))
  ;; SUB sp, sp, #frame (512 = 2 ROR 24 when unsized)
  (arm32-emit-frame-alloc buf)
  ;; SUB r11, sp, #2  (VFP = SP - 2, tagged with object tag 2)
  ;; This ensures obj-ref slots access the frame area, not saved registers.
  (arm32-sub-imm buf +arm-r11+ +arm-sp+ 0 2))

(defun arm32-emit-epilogue (buf)
  "Emit function epilogue: restore and return."
  (arm32-emit-frame-free buf)
  ;; POP {r4-r8, r11, pc}  (restore callee-saved, return via PC)
  ;; r9/r10 not restored — they are global alloc ptr/limit
  (let ((reglist (logior (ash 1 4) (ash 1 5) (ash 1 6) (ash 1 7)
                         (ash 1 8) (ash 1 11)
                         (ash 1 15))))   ; POP to PC = return
    (arm32-pop buf reglist)))

;;; ============================================================
;;; MVM Opcode Translation
;;; ============================================================

(defun arm32-soft-float-gap-p (opcode)
  "NO FPU (+TARGET-SOFT-FLOAT+, an ARMv5 board): the compiler lowers every
   float op to mvm/softfloat.lisp, so one reaching the translator is a gap --
   recorded and UDF, never a VFP instruction an ARM926 would trap on (the 68k's
   and i386's rule)."
  (and (eql +target-soft-float+ 1)
       (member opcode (list +op-fadd+ +op-fsub+ +op-fmul+ +op-fdiv+ +op-fsqrt+
                            +op-fround32+ +op-itof+ +op-ftoi+ +op-fcmp+
                            +op-f32-load+ +op-f32-store+))))

(defun arm32-translate-insn (buf opcode operands mvm-pc label-map function-table)
  "Translate a single MVM instruction to ARM32 native code."
  (declare (ignorable mvm-pc function-table))

  ;; Labels are emitted in the main loop at the correct PC position.
  ;; mvm-pc here is new-pc (position after this instruction), used for
  ;; branch offset computation.

  (flet ((vreg (n) (nth n operands))
         (ensure-label (target-pc)
           (or (gethash target-pc label-map)
               (let ((l (mvm-make-label)))
                 (setf (gethash target-pc label-map) l)
                 l))))

    (macrolet ((with-src ((name vreg-expr &optional (scratch '+arm-r12+)) &body body)
                 `(let ((,name (arm32-resolve-src buf ,vreg-expr ,scratch)))
                    ,@body))
               (with-src2 ((n1 v1 s1) (n2 v2 s2) &body body)
                 `(let ((,n1 (arm32-resolve-src buf ,v1 ,s1))
                        (,n2 (arm32-resolve-src buf ,v2 ,s2)))
                    ,@body)))

      (when (arm32-soft-float-gap-p opcode)
        (pushnew opcode *arm32-unimpl-opcodes*)
        (arm32-emit buf (logior #xE7F000F0 (ash (logand (ash opcode -4) #xFFF) 8)
                                (logand opcode #xF)))
        (return-from arm32-translate-insn nil))

      (case opcode

        ;;; --- Special ---

        (#.+op-nop+
         ;; Every function's bytecode ends in a NOP after its RET (20,294 of them,
         ;; 4 bytes each, in the Nokia image).  A NOP does nothing, so emit
         ;; nothing; a label on it lands on the next instruction.
         ;; MODUS_ARM32_NOPS=1 keeps them.
         (when *arm32-keep-nops* (arm32-nop buf)))

        (#.+op-break+
         ;; BKPT #0 = 0xE1200070
         (arm32-emit buf #xE1200070))

        (#.+op-trap+
         (let ((code (first operands)))
           (cond
             ((frame-enter-code-p code)
              ;; Frame-enter: emit function prologue (push regs, allocate frame)
              ;; A frame SIZED to 128 slots is not the unsized one: 512 bytes
              ;; hold slots 0..119 and the spill words sit at slot 120 -- the
              ;; word the #x0530 copy now writes (the tail list of a
              ;; +REST-TAIL-NARGS+ call), and 128 is the floor every function
              ;; with that copy gets.
              (setq *arm32-frame-bytes*
                    (if (>= code +frame-enter-sized+)
                        (* 64 (ash (+ (* 4 (frame-enter-slots code)) 32 63) -6))
                        +arm32-frame-size+))
              (arm32-emit-prologue buf)
              ;; Copy overflow args (params 5+) from caller's stack to frame slots.
              ;; After prologue: PUSH 7 regs (28 bytes) + SUB SP 512.
              ;; Overflow arg k is at [SP + 540 + k*4].
              ;; Compiler accesses param N (N>=4) via obj-ref VFP N → [SP + N*4].
              (when (> (frame-enter-nparams code) 4)
                (loop for param-idx from 4 below (frame-enter-nparams code)
                      for k from 0
                      do (let ((src-off (+ *arm32-frame-bytes* 28 (* k 4)))
                               (dst-off (* param-idx 4)))
                           (arm32-ldr buf +arm-r12+ +arm-sp+ src-off)
                           (arm32-str buf +arm-r12+ +arm-sp+ dst-off)))))
             ((< code #x0300)
              nil) ; frame-alloc/frame-free: NOP for now
             ((= code #x0510)
              ;; SETJMP: stack the outer jmpbuf, save sp / r11 / resume / r4..r7.
              ;; First return NIL (r8); LONGJMP re-enters at RESUME with r0 = T.
              ;; The push always stores (or does not return: the loud
              ;; overflow), so arming is unconditional.
              (let ((resume (mvm-make-label)))
                (arm32-emit-handler-push buf)
                (arm32-load-imm32 buf +arm-r12+ (arm32-jmpbuf-addr))
                (arm32-str buf +arm-sp+ +arm-r12+ 0)
                (arm32-str buf +arm-r11+ +arm-r12+ 4)
                (arm32-emit-pcrel-addr buf +arm-lr+ resume)
                (arm32-str buf +arm-lr+ +arm-r12+ 8)
                (loop for r in (list +arm-r4+ +arm-r5+ +arm-r6+ +arm-r7+)
                      for i from 3
                      do (arm32-str buf r +arm-r12+ (* 4 i)))
                (arm32-mov buf +arm-r0+ +arm-r8+)             ; first return: NIL
                (arm32-emit-label buf resume)))
             ((= code #x0511)
              ;; LONGJMP: copy the jmpbuf aside, pop,
              ;; restore, jump with r0 = T.  Nothing armed: UDF, not a jump to 0.
              (arm32-emit-longjmp-to-armed
               buf (lambda () (arm32-emit buf #xE7F000F0))))    ; UDF
             ((= code #x0512)
              ;; CLEAR-HANDLER: pop one frame; r0 (the result) untouched.
              (arm32-emit-handler-pop buf))
             ((= code #x0530)
              ;; COPY-OVERFLOW-ARGS, the &rest/&key prologue's RUNTIME copy of
              ;; arguments 4.. into frame slots 4.. (x64/i386/riscv/ppc/68k do
              ;; it).  Addressed from VFP, which is SP-2 as the prologue left it,
              ;; so it stays right even if the body has pushed: argument k is at
              ;; [SP+540+4k] = [r11+542+4k] and slot i at [r11+2+4i] -- the layout
              ;; the fixed-count copy above uses.  A LOOP, capped at 121
              ;; arguments as on x64: +APPLY-SPREAD-MAX+ positional and the
              ;; tail-list word of a +REST-TAIL-NARGS+ (254) call.  It was
              ;; unrolled to 32, so a 33..120-argument &rest call read slots
              ;; nothing had copied; unrolled to 121 it would be ~2 KB in every
              ;; &rest function.  r12 counts, lr carries the word, and r0/r1 --
              ;; V0/V1, still live -- are saved for the two pointers.
              (let ((done (mvm-make-label)) (top (mvm-make-label)))
                (arm32-emit-load-abs buf +arm-r12+ (arm32-nargs-addr))
                (arm32-cmp-imm buf +arm-r12+ 0 4)
                (arm32-b-cond buf +arm-cc-le+ done)
                (arm32-cmp-imm buf +arm-r12+ 0 121)
                (arm32-mov-imm-cond buf +arm-cc-gt+ +arm-r12+ 0 121)
                (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 4)        ; count = n - 4
                (arm32-push buf #b11)                              ; {r0, r1}
                (arm32-load-imm32 buf +arm-r0+ (+ *arm32-frame-bytes* 30))
                (arm32-add buf +arm-r0+ +arm-r11+ +arm-r0+)         ; src = argument 4
                (arm32-add-imm buf +arm-r1+ +arm-r11+ 0 18)         ; dst = slot 4
                (arm32-emit-label buf top)
                (arm32-ldr-post buf +arm-lr+ +arm-r0+ 4)
                (arm32-str buf +arm-lr+ +arm-r1+ 0)
                (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 4)
                (arm32-dp-imm buf +arm-dp-sub+ +arm-r12+ +arm-r12+ 0 1 :s 1)
                (arm32-b-cond buf +arm-cc-ne+ top)
                (arm32-pop buf #b11)
                (arm32-emit-label buf done)))
             ((and (= code #x0300) *arm32-linux-mode*)
              ;; HOSTED: serial write becomes write(1, &byte, 1).  write(2)
              ;; wants an address, so the byte goes on the stack; r0 must be
              ;; freed for the fd, so the char is untagged into r12 FIRST.
              ;; R7 IS ALSO V7 in *arm32-vreg-map*, so the syscall number
              ;; would clobber a live virtual register — save and restore it.
              ;; (The RISC-V arm needs no equivalent: a7 is outside its map.)
              (arm32-asr-imm buf +arm-r12+ +arm-r0+ 1)
              (arm32-str-pre buf +arm-r7+ +arm-sp+ -8)     ; save V7
              (arm32-str-pre buf +arm-r12+ +arm-sp+ -8)    ; the byte itself
              (arm32-mov buf +arm-r1+ +arm-sp+)            ; buf = sp
              (arm32-mov-imm buf +arm-r0+ 0 1)             ; fd = stdout
              (arm32-mov-imm buf +arm-r2+ 0 1)             ; count = 1
              (arm32-load-imm32 buf +arm-r7+ +arm-linux-sys-write+)
              (arm32-svc buf)
              (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 8)    ; drop the byte
              (arm32-ldr-post buf +arm-r7+ +arm-sp+ 8))    ; restore V7
             ((and (= code #x0301) *arm32-linux-mode*)
              ;; HOSTED: serial read becomes read(0, &byte, 1), returning the
              ;; byte TAGGED in r0 — same contract as the bare PL011 arm.
              (arm32-str-pre buf +arm-r7+ +arm-sp+ -8)     ; save V7 (see write)
              (arm32-sub-imm buf +arm-sp+ +arm-sp+ 0 8)
              (arm32-mov buf +arm-r1+ +arm-sp+)
              (arm32-mov-imm buf +arm-r0+ 0 0)             ; fd = stdin
              (arm32-mov-imm buf +arm-r2+ 0 1)
              (arm32-load-imm32 buf +arm-r7+ +arm-linux-sys-read+)
              (arm32-svc buf)
              (arm32-ldrb buf +arm-r0+ +arm-sp+ 0)
              (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 8)
              (arm32-ldr-post buf +arm-r7+ +arm-sp+ 8)     ; restore V7
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))     ; tag as fixnum
             ((and (= code #x0502) *arm32-linux-mode*)
              ;; GENERIC 3-ARG SYSCALL: V0 = number, V1..V3 = args, all TAGGED;
              ;; result TAGGED in V0.  EABI: number in r7, args r0..r2, svc #0.
              ;; r7 is V7, so it is saved (8-byte slot: EABI stack alignment).
              ;; No number remapping: the arch slot overrides the %sys-*
              ;; functions with ARM's own numbers, as i386's does.
              (arm32-str-pre buf +arm-r7+ +arm-sp+ -8)
              (arm32-asr-imm buf +arm-r7+ +arm-r0+ 1)
              (arm32-asr-imm buf +arm-r0+ +arm-r1+ 1)
              (arm32-asr-imm buf +arm-r1+ +arm-r2+ 1)
              (arm32-asr-imm buf +arm-r2+ +arm-r3+ 1)
              (arm32-svc buf)
              (arm32-ldr-post buf +arm-r7+ +arm-sp+ 8)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))
             ((and (= code #x0503) *arm32-linux-mode*)
              ;; RAW 3-ARG SYSCALL: number TAGGED, args and result RAW.
              (arm32-str-pre buf +arm-r7+ +arm-sp+ -8)
              (arm32-asr-imm buf +arm-r7+ +arm-r0+ 1)
              (arm32-mov buf +arm-r0+ +arm-r1+)
              (arm32-mov buf +arm-r1+ +arm-r2+)
              (arm32-mov buf +arm-r2+ +arm-r3+)
              (arm32-svc buf)
              (arm32-ldr-post buf +arm-r7+ +arm-sp+ 8))
             ((and (= code #x050B) *arm32-linux-mode*)
              ;; GENERIC 6-ARG SYSCALL: V0 = number, V1..V6 = args, TAGGED.
              ;; V4..V6 are r4..r6 and args 4..6 go in r3..r5, so every move
              ;; reads a register the previous one has finished with.  r4, r5
              ;; (V4, V5) and r7 (V7) are saved; r6 is only read.
              (arm32-str-pre buf +arm-r7+ +arm-sp+ -8)
              (arm32-str-pre buf +arm-r5+ +arm-sp+ -4)
              (arm32-str-pre buf +arm-r4+ +arm-sp+ -4)
              (arm32-asr-imm buf +arm-r7+ +arm-r0+ 1)
              (arm32-asr-imm buf +arm-r0+ +arm-r1+ 1)
              (arm32-asr-imm buf +arm-r1+ +arm-r2+ 1)
              (arm32-asr-imm buf +arm-r2+ +arm-r3+ 1)
              (arm32-asr-imm buf +arm-r3+ +arm-r4+ 1)
              (arm32-asr-imm buf +arm-r4+ +arm-r5+ 1)
              (arm32-asr-imm buf +arm-r5+ +arm-r6+ 1)
              (arm32-svc buf)
              (arm32-ldr-post buf +arm-r4+ +arm-sp+ 4)
              (arm32-ldr-post buf +arm-r5+ +arm-sp+ 4)
              (arm32-ldr-post buf +arm-r7+ +arm-sp+ 8)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))
             ((and (= code #x0520) *arm32-linux-mode*)
              (arm32-emit-install-signal-handlers buf))
             ((and (= code #x0310) *arm32-linux-mode*)
              (arm32-emit-rdtsc buf))
             ((and (= code #x0311) *arm32-linux-mode*)
              ;; CNTFRQ: #x0310's rate, TAGGED (1000 Hz: milliseconds).
              (arm32-load-imm32 buf +arm-r0+ 2000))
             ((and (= code #x0531) *arm32-linux-mode*)
              (arm32-emit-mmap-exec buf))
             ((and (= code #x0504) *arm32-linux-mode*)
              ;; %MMAP-SHARED-PAGE: #x0531 with PROT_RW, MAP_SHARED|ANONYMOUS.
              (arm32-emit-mmap-exec buf 3 #x21))
             ((and (= code #x0532) *arm32-linux-mode*)
              ;; %JIT-CALL entry: untag, BLX; the callee's value is in r0 = VR.
              ;; LR is the enclosing function's (saved by its prologue).
              (arm32-asr-imm buf +arm-r12+ +arm-r0+ 1)
              (arm32-emit buf (logior #xE12FFF30 +arm-r12+)))       ; BLX r12
             ((and (= code #x0533) *arm32-linux-mode*)
              ;; %JIT-ICACHE-FLUSH base len: ARM's cacheflush (#xF0002).
              (arm32-push buf (logior (ash 1 +arm-r1+) (ash 1 +arm-r2+)
                                      (ash 1 +arm-r7+) (ash 1 +arm-lr+)))
              (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)
              (arm32-asr-imm buf +arm-r1+ +arm-r1+ 1)
              (arm32-add buf +arm-r1+ +arm-r0+ +arm-r1+)
              (arm32-mov-imm buf +arm-r2+ 0 0)
              (arm32-load-imm32 buf +arm-r7+ #xF0002)
              (arm32-svc buf)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1)
              (arm32-pop buf (logior (ash 1 +arm-r1+) (ash 1 +arm-r2+)
                                     (ash 1 +arm-r7+) (ash 1 +arm-lr+))))
             ((and (= code #x0534) *arm32-linux-mode*)
              ;; %JIT-FREE-PAGE base len: munmap (91), result tagged.
              (arm32-push buf (logior (ash 1 +arm-r1+) (ash 1 +arm-r7+)))
              (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)
              (arm32-asr-imm buf +arm-r1+ +arm-r1+ 1)
              (arm32-load-imm32 buf +arm-r7+ 91)
              (arm32-svc buf)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1)
              (arm32-pop buf (logior (ash 1 +arm-r1+) (ash 1 +arm-r7+))))
             ((and (= code #x0500) *arm32-linux-mode*)
              ;; HOSTED: exit(status), status arriving TAGGED in r0.
              (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)
              (arm32-load-imm32 buf +arm-r7+ +arm-linux-sys-exit+)
              (arm32-svc buf))
             ((and (= code #x0310) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :windermere))
              ;; BARE CLOCK, the Psion 5mx's Windermere: its RTC counts seconds
              ;; (RTCDRL #xD00 / RTCDRU #xD04, 16 bits each) and PWRSR's low 6 bits
              ;; (#x400) the 64ths between them, so the count is seconds*64 + 64ths,
              ;; at 64 Hz -- 24 bits of seconds keep it a 30-bit fixnum (it wraps
              ;; after 194 days, as an SP804's count does after its own span).  The
              ;; 64ths are read twice: if they went DOWN, the second ticked over
              ;; between the reads and the pair is read again.  LR is scratch here.
              (let ((again (mvm-make-label)))
                (arm32-load-imm32 buf +arm-lr+ (second *arm32-cl-clock*))
                (arm32-emit-label buf again)
                (arm32-ldr buf +arm-r12+ +arm-lr+ #xD04)               ; RTCDRU
                (arm32-and-imm buf +arm-r12+ +arm-r12+ 0 #xFF)          ; 8 of its bits
                (arm32-ldr buf +arm-r0+ +arm-lr+ #xD00)                ; RTCDRL
                (arm32-bic-imm buf +arm-r0+ +arm-r0+ 8 #xFF)            ; to 16 bits
                (arm32-bic-imm buf +arm-r0+ +arm-r0+ 4 #xFF)
                (arm32-dp-reg buf +arm-dp-orr+ +arm-r12+ +arm-r0+ +arm-r12+
                              :shift-type 0 :shift-amt 16)              ; r12 = seconds (24 bits)
                (arm32-ldr buf +arm-r0+ +arm-lr+ #x400)                ; PWRSR
                (arm32-and-imm buf +arm-r0+ +arm-r0+ 0 #x3F)            ; 64ths
                (arm32-dp-reg buf +arm-dp-orr+ +arm-r0+ +arm-r0+ +arm-r12+
                              :shift-type 0 :shift-amt 6)               ; r0 = seconds*64 + 64ths
                (arm32-ldr buf +arm-r12+ +arm-lr+ #x400)               ; the 64ths again
                (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 26)
                (arm32-dp-reg buf +arm-dp-cmp+ 0 +arm-r12+ +arm-r0+
                              :s 1 :shift-type 0 :shift-amt 26)         ; now vs then, top 6 bits
                (arm32-b-cond buf +arm-cc-cc+ again))                   ; lower: rolled over
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))                  ; TAGGED
             ((and (= code #x0311) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :windermere))
              (arm32-load-imm32 buf +arm-r0+ (ash 64 1)))
             ((= code #x0533)
              ;; %JIT-ICACHE-FLUSH base len (TAGGED in r0, r1): freshly written code made
              ;; fetchable.  Each 32-byte line cleaned from the D-cache (c7,c10,1, on the
              ;; ARM926, the ARM1176 and ARMv7), the write buffer drained (c7,c10,4), the
              ;; whole I-cache invalidated (c7,c5,0); ARMv7 adds DSB and ISB.  r12, LR only.
              (let ((top (mvm-make-label)))
                (arm32-asr-imm buf +arm-r12+ +arm-r0+ 1)
                (arm32-asr-imm buf +arm-lr+ +arm-r1+ 1)
                (arm32-add buf +arm-lr+ +arm-r12+ +arm-lr+)
                (arm32-bic-imm buf +arm-r12+ +arm-r12+ 0 31)
                (arm32-emit-label buf top)
                (arm32-emit buf #xEE07CF3A)                        ; MCR p15,0,r12,c7,c10,1
                (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 32)
                (arm32-cmp buf +arm-r12+ +arm-lr+)
                (arm32-b-cond buf +arm-cc-cc+ top)
                (arm32-mov-imm buf +arm-r12+ 0 0)
                (arm32-emit buf #xEE07CF9A)                        ; MCR p15,0,r12,c7,c10,4
                (arm32-emit buf #xEE07CF15)                        ; MCR p15,0,r12,c7,c5,0
                (when *arm32-v7*
                  (arm32-emit buf #xF57FF04F)                      ; DSB SY
                  (arm32-emit buf #xF57FF06F))))                   ; ISB SY
             ((= code #x0303)
              ;; JUMP-TO-ADDRESS: V0 (r0) untagged, branched to -- with the return address in LR
              ;; (as a trap may), for the one routine that comes back: the boot stub's :PALM-SLEEP,
              ;; which keeps every register.  Was a SWI gap.
              (arm32-dp-reg buf +arm-dp-mov+ +arm-r12+ 0 +arm-r0+
                            :shift-type +arm-shift-asr+ :shift-amt +fixnum-shift+)
              (arm32-dp-reg buf +arm-dp-mov+ +arm-lr+ 0 +arm-pc+)     ; the instruction after the BX
              (arm32-bx buf +arm-r12+))
             ((and (= code #x0330) *arm32-cl-bare*)
              ;; MMIO-DO-READ32, bare: one word load from the raw address at VA #x1300 (the stub's
              ;; variable page, past its variables) into #x1308 -- i386's and the Mac's contract.
              ;; A :U32 MEM-REF store is two 16-bit halves (a u32 may be a bignum here), which a
              ;; device register takes as two whole writes.  LR is scratch here.
              (arm32-load-imm32 buf +arm-lr+ +arm32-mmio-scratch+)
              (arm32-ldr buf +arm-r12+ +arm-lr+ 0)
              (arm32-ldr buf +arm-r12+ +arm-r12+ 0)
              (arm32-str buf +arm-r12+ +arm-lr+ 8))
             ((and (= code #x0331) *arm32-cl-bare*)
              ;; MMIO-DO-WRITE32, bare: the word at #x1308 to the address at #x1300, one store
              (arm32-load-imm32 buf +arm-lr+ +arm32-mmio-scratch+)
              (arm32-ldr buf +arm-r12+ +arm-lr+ 0)
              (arm32-ldr buf +arm-lr+ +arm-lr+ 8)
              (arm32-str buf +arm-lr+ +arm-r12+ 0))
             ((and (= code #x0310) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :s5l-ticks))
              ;; BARE CLOCK, the S5L8900's 64-bit tick counter (timer block +#x80 high, +#x84
              ;; low; reading the high word latches the low one): ticks >> SHIFT, its low 30 bits,
              ;; TAGGED in r0 -- (high << (32-SHIFT)) | (low >> SHIFT).  LR is scratch here.
              ;; (:S5L-TICKS VA SHIFT HZ HIGH-OFF LOW-OFF): another SoC's offsets (the A4's).
              (let ((shift (third *arm32-cl-clock*))
                    (high-off (or (fifth *arm32-cl-clock*) #x80))
                    (low-off (or (sixth *arm32-cl-clock*) #x84)))
                (arm32-load-imm32 buf +arm-lr+ (second *arm32-cl-clock*))
                (arm32-ldr buf +arm-r12+ +arm-lr+ high-off)            ; high (latches low)
                (arm32-ldr buf +arm-r0+ +arm-lr+ low-off)              ; low
                (arm32-lsr-imm buf +arm-r0+ +arm-r0+ shift)
                (arm32-dp-reg buf +arm-dp-orr+ +arm-r0+ +arm-r0+ +arm-r12+
                              :shift-type +arm-shift-lsl+ :shift-amt (- 32 shift))
                (arm32-bic-imm buf +arm-r0+ +arm-r0+ 4 #xC0)            ; clear bits 31:30
                (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1)))
             ((and (= code #x0311) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :s5l-ticks))
              (arm32-load-imm32 buf +arm-r0+ (ash (fourth *arm32-cl-clock*) 1)))
             ((and (= code #x0310) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :oscr))
              ;; BARE CLOCK, a 32-bit up-counter that wraps within minutes (the PXA's OSCR,
              ;; 3.6864 MHz: every 19.4 min) beside a 1 Hz RTC that does not (RCNR): the count
              ;; carried to 64 bits with its wraps worked out afresh at every read, no state --
              ;; the RTC's seconds since boot times the counter's rate, plus the count at boot
              ;; (the stub's words +168 RTC / +172 count), less the count now, is a whole number
              ;; of wraps give or take a second's ticks: rounded, it is the high word.  (A wrap
              ;; counted when the count was seen to go down lost every wrap nobody read the
              ;; clock in: a REPL idle at its prompt for an hour.)  Then shifted down SHIFT, its
              ;; low 30 bits TAGGED in r0.  (:OSCR VA SHIFT HZ RTC-VA), HZ the shifted rate.
              (destructuring-bind (va shift hz rtc) (rest *arm32-cl-clock*)
                (arm32-push buf (logior (ash 1 +arm-r1+) (ash 1 +arm-r2+) (ash 1 +arm-r3+)))
                (arm32-load-imm32 buf +arm-lr+ va)
                (arm32-ldr buf +arm-r0+ +arm-lr+ 0)                    ; count now
                (arm32-load-imm32 buf +arm-lr+ rtc)
                (arm32-ldr buf +arm-r1+ +arm-lr+ 0)                    ; RTC now
                (arm32-load-imm32 buf +arm-lr+ (+ #x1000 168))
                (arm32-ldr buf +arm-r2+ +arm-lr+ 0)                    ; RTC at boot
                (arm32-sub buf +arm-r1+ +arm-r1+ +arm-r2+)             ; seconds since boot
                (arm32-load-imm32 buf +arm-r12+ (ash hz shift))        ; the count's rate
                (arm32-emit buf #xE0832C91)                            ; UMULL r2,r3,r1,r12
                (arm32-ldr buf +arm-r1+ +arm-lr+ 4)                    ; count at boot
                (arm32-emit buf #xE0922001)                            ; ADDS r2,r2,r1
                (arm32-emit buf #xE2A33000)                            ; ADC  r3,r3,#0
                (arm32-emit buf #xE0522000)                            ; SUBS r2,r2,r0
                (arm32-emit buf #xE2C33000)                            ; SBC  r3,r3,#0
                (arm32-emit buf #xE3120102)                            ; TST  r2,##x80000000
                (arm32-emit buf #x12833001)                            ; ADDNE r3,r3,#1: wraps
                (arm32-lsr-imm buf +arm-r0+ +arm-r0+ shift)
                (arm32-dp-reg buf +arm-dp-orr+ +arm-r0+ +arm-r0+ +arm-r3+
                              :shift-type +arm-shift-lsl+ :shift-amt (- 32 shift))
                (arm32-bic-imm buf +arm-r0+ +arm-r0+ 4 #xC0)            ; clear bits 31:30
                (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1)
                (arm32-pop buf (logior (ash 1 +arm-r1+) (ash 1 +arm-r2+) (ash 1 +arm-r3+)))))
             ((and (= code #x0311) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :oscr))
              (arm32-load-imm32 buf +arm-r0+ (ash (fourth *arm32-cl-clock*) 1)))
             ((and (= code #x0310) *arm32-cl-bare* (consp *arm32-cl-clock*)
                   (eq (first *arm32-cl-clock*) :up-counter))
              ;; BARE CLOCK, a free-running UP-counter register (the SC6531E's milliseconds):
              ;; its low 30 bits, TAGGED in r0.  #x0311's arm below reports its rate.
              (arm32-load-imm32 buf +arm-r0+ (second *arm32-cl-clock*))
              (arm32-ldr buf +arm-r0+ +arm-r0+ 0)
              (arm32-bic-imm buf +arm-r0+ +arm-r0+ 4 #xC0)   ; clear bits 31:30
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))
             ((and (= code #x0310) *arm32-cl-bare* (consp *arm32-cl-clock*))
              ;; BARE CLOCK, a board timer (boot-arm32-cl.lisp ARM32-CL-CLOCK):
              ;; an SP804 counting down from #xFFFFFFFF -- the elapsed count is
              ;; its complement -- as a 30-bit fixnum, TAGGED in r0.  The Pi
              ;; reads its BCM2835 system timer the same way.
              (arm32-load-imm32 buf +arm-r0+ (second *arm32-cl-clock*))
              (arm32-ldr buf +arm-r0+ +arm-r0+ 4)            ; Value
              (arm32-mvn buf +arm-r0+ +arm-r0+)
              (arm32-bic-imm buf +arm-r0+ +arm-r0+ 4 #xC0)   ; clear bits 31:30
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))
             ((and (= code #x0311) *arm32-cl-bare* (consp *arm32-cl-clock*))
              ;; ... and its rate, TAGGED
              (arm32-load-imm32 buf +arm-r0+ (ash (third *arm32-cl-clock*) 1)))
             ((and (= code #x0310) *arm32-cl-bare*)
              ;; BARE CLOCK: the generic timer's virtual count, CNTVCT >> 16, as a
              ;; 30-bit fixnum, TAGGED in r0 (953 Hz on QEMU virt's 62.5 MHz).
              ;; No division in a trap: #x0311 reports the matching rate.
              (arm32-push buf (ash 1 +arm-r1+))
              (arm32-emit buf #xEC510F1E)                    ; MRRC p15,1,r0,r1,c14 (CNTVCT)
              (arm32-lsr-imm buf +arm-r0+ +arm-r0+ 16)
              (arm32-dp-reg buf +arm-dp-orr+ +arm-r0+ +arm-r0+ +arm-r1+
                            :shift-type +arm-shift-lsl+ :shift-amt 16)
              (arm32-bic-imm buf +arm-r0+ +arm-r0+ 4 #xC0)   ; clear bits 31:30 (#xC0 ror 8)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1)
              (arm32-pop buf (ash 1 +arm-r1+)))
             ((and (= code #x0311) *arm32-cl-bare*)
              ;; ... and its rate: CNTFRQ >> 16, TAGGED.
              (arm32-emit buf #xEE1E0F10)                    ; MRC p15,0,r0,c14,c0,0 (CNTFRQ)
              (arm32-lsr-imm buf +arm-r0+ +arm-r0+ 16)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))
             ((= code #x0300)
              ;; BARE METAL: serial write: V0 (r0) has tagged fixnum char
              ;; ASR r12, r0, #1  (untag)
              ;; Load UART base into r14 (LR is scratch after prologue)
              ;; ARMv5 versatilepb: 0x101F1000, ARMv7 virt: 0x09000000
              (arm32-load-imm32 buf +arm-lr+ (arm32-uart-base))
              (arm32-emit-uart-tx-wait buf +arm-lr+ +arm-r12+)
              (arm32-asr-imm buf +arm-r12+ +arm-r0+ 1)
              ;; STRB r12, [r14, #0] (UTXH, +#x20, on a Samsung UART); an i.MX's UTXD takes a word
              (if (eq *arm32-uart-kind* :imx)
                  (arm32-str buf +arm-r12+ +arm-lr+ (arm32-uart-tx-off))
                  (arm32-strb buf +arm-r12+ +arm-lr+ (arm32-uart-tx-off))))
             ((= code #x0301)
              ;; Serial read: poll PL011 UART until byte available,
              ;; return tagged fixnum char in r0.
              ;; UARTFR at offset 0x18, RXFE = bit 4 (RX FIFO empty)
              ;; Load UART base into r14
              (arm32-load-imm32 buf +arm-lr+ (arm32-uart-base))
              ;; Poll loop: LDRB r12, [r14, #0x18]  (read UARTFR)
              (let ((poll-label (mvm-make-label)))
                (arm32-emit-label buf poll-label)
                (case *arm32-uart-kind*
                  (:samsung
                   ;; UTRSTAT bit 0: a byte received; loop while clear
                   (arm32-ldrb buf +arm-r12+ +arm-lr+ #x10)
                   (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r12+ 0 1 :s 1)
                   (arm32-b-cond buf +arm-cc-eq+ poll-label))
                  (:imx
                   ;; USR2 bit 0 (RDR): a byte received; loop while clear
                   (arm32-ldr buf +arm-r12+ +arm-lr+ #x98)
                   (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r12+ 0 #x01 :s 1)
                   (arm32-b-cond buf +arm-cc-eq+ poll-label))
                  (:pxa
                   ;; LSR bit 0 (DR): a byte received; loop while clear
                   (arm32-ldr buf +arm-r12+ +arm-lr+ #x14)
                   (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r12+ 0 #x01 :s 1)
                   (arm32-b-cond buf +arm-cc-eq+ poll-label))
                  (t
                   (arm32-ldrb buf +arm-r12+ +arm-lr+ #x18)
                   ;; TST r12, #0x10  (test RXFE bit 4)
                   (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r12+ 0 #x10 :s 1)
                   ;; BNE poll-label  (loop while RXFE set)
                   (arm32-b-cond buf +arm-cc-ne+ poll-label))))
              ;; Read data byte: LDRB r0, [r14, #0] (URXH, +#x24, on a Samsung UART; URXD's low
              ;; byte, +0, on an i.MX)
              (arm32-ldrb buf +arm-r0+ +arm-lr+ (if (eq *arm32-uart-kind* :samsung) #x24 0))
              ;; Tag as fixnum: LSL r0, r0, #1
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1))
             ((and (= code #x0304) (not *arm32-v7*) (eq *arm32-uart-kind* :pxa))
              ;; WFI on an XScale (a PXA console means a PXA CPU: the Palm Tungsten|E2's PXA255),
              ;; which has no WFI -- #xE320F003 is a no-op before ARMv6K: idle mode, PWRMODE
              ;; (CP14 c7) written 1.  The core's clock stops until an interrupt source asserts;
              ;; with ICCR DIM 0 any source does, masked in ICMR or not, the CPSR I bit regardless,
              ;; and execution goes on after the MCR.
              (arm32-emit buf #xE3A0C001)                ; MOV r12, #1
              (arm32-emit buf #xEE07CE10))               ; MCR p14, 0, r12, c7, c0, 0
             ((= code #x0304)
              ;; WFI: Wait For Interrupt
              ;; ARM encoding: 0xE320F003 (cond=AL, WFI hint)
              ;; Wakes on pending interrupt even with CPSR I-bit set
              (arm32-emit buf #xE320F003))
             ((= code #x0320)
              ;; SETUP-IRQ: init ARM virtual timer on ARMv7
              ;; CNTVTVAL = 62500 (1ms at 62.5MHz), CNTVCTL = 1 (enable)
              (when *arm32-v7*
                (arm32-movw buf +arm-r0+ #xF424)      ; r0 = 62500
                (arm32-emit buf #xEE0E0F13)            ; MCR p15, 0, r0, c14, c3, 0
                (arm32-movw buf +arm-r0+ 1)            ; r0 = 1
                (arm32-emit buf #xEE0E0F33)))          ; MCR p15, 0, r0, c14, c3, 1
             ((= code #x0321)
              ;; TIMER-REARM: re-arm virtual timer on ARMv7
              (when *arm32-v7*
                (arm32-movw buf +arm-r0+ #xF424)      ; r0 = 62500
                (arm32-emit buf #xEE0E0F13)))
             (*arm32-linux-mode*
              ;; HOSTED, UNIMPLEMENTED TRAP: UDF #code, loud and named, and
              ;; recorded for the build's census (as #x10000+code).  It was
              ;; `SWI code', which on Linux is a REAL system call numbered by
              ;; whatever r7 held -- the silent-garbage class that made RISC-V's
              ;; ENOSYS land in a live register.
              (pushnew (+ #x10000 code) *arm32-unimpl-opcodes*)
              (arm32-emit buf (logior #xE7F000F0
                                      (ash (ldb (byte 12 4) code) 8)
                                      (ldb (byte 4 0) code))))
             (t
              ;; Bare metal: SWI, for the machine-mode handler.  The CL image
              ;; has none, so a trap that reaches here is a gap: count it for
              ;; the build's census (it is otherwise a silent exception).
              (when *arm32-cl-bare* (pushnew (+ #x10000 code) *arm32-unimpl-opcodes*))
              (arm32-swi buf code)))))

        ;;; --- Data Movement ---

        (#.+op-mov+
         (let ((vd (vreg 0))
               (vs (vreg 1)))
           (let ((pd (arm32-phys-reg vd))
                 (ps (arm32-phys-reg vs)))
             (cond
               ((and pd ps)
                (unless (= pd ps)
                  (arm32-mov buf pd ps)))
               ((and pd (not ps))
                ;; Source spilled, dest in reg
                (arm32-ldr buf pd +arm-r11+ (arm32-spill-offset vs)))
               ((and (not pd) ps)
                ;; Source in reg, dest spilled
                (arm32-str buf ps +arm-r11+ (arm32-spill-offset vd)))
               (t
                ;; Both spilled
                (arm32-ldr buf +arm-r12+ +arm-r11+ (arm32-spill-offset vs))
                (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd))))
             ;; A limit set by hand is a collection asked for.  The in-place collector tells by
             ;; the limit differing from the one it left, and a full gap's does not: say so in
             ;; the word it compares with.
             (when (and *arm32-gc-label* *arm32-inplace-gc* (= vd +vreg-vl+))
               (arm32-load-imm32 buf +arm-r12+ +arm32-igc-block+)
               (arm32-mov-imm buf +arm-lr+ 0 0)
               (arm32-str buf +arm-lr+ +arm-r12+ (* 4 +arm32-igc-gap-end+))))))

        (#.+op-li+
         (let ((vd (vreg 0))
               (imm (vreg 1)))
           (let ((pd (arm32-phys-reg vd)))
             ;; a constant of 3-4 instructions (or 2, when the pool already has
             ;; its word) is one LDR from the literal pool
             (when (and *arm32-literal-pools*
                        (let ((c (arm32-imm32-cost imm)))
                          (or (>= c 3)
                              (and (= c 2) *arm32-pool-pending*
                                   (arm32-pool-value-pending-p (logand imm #xFFFFFFFF))))))
               (let ((rd (or pd +arm-r12+)))
                 (arm32-pool-load buf rd (cons :value (logand imm #xFFFFFFFF)))
                 (unless pd (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd)))
                 (return-from arm32-translate-insn nil)))
             (if pd
                 (arm32-load-imm32 buf pd imm)
                 (progn
                   (arm32-load-imm32 buf +arm-r12+ imm)
                   (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd)))))))

        (#.+op-push+
         (with-src (ps (vreg 0))
           ;; STR ps, [sp, #-4]!
           (arm32-str-pre buf ps +arm-sp+ -4)))

        (#.+op-pop+
         (let* ((vd (vreg 0))
                (pd (arm32-phys-reg vd)))
           (if pd
               ;; LDR pd, [sp], #4
               (arm32-ldr-post buf pd +arm-sp+ 4)
               (progn
                 (arm32-ldr-post buf +arm-r12+ +arm-sp+ 4)
                 (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd))))))

        ;;; --- Arithmetic ---

        ((#.+op-add+ #.+op-add-checked+ #.+op-adds+)
         ;; :ADD-CHECKED PROMOTES when the module has GENERIC-ADD (every CL
         ;; image): ADDS, and on V set call it.  It used to wrap silently.
         (let ((gen (and (= opcode +op-add-checked+)
                         (arm32-genarith-offset "GENERIC-ADD" function-table))))
           (when gen
             (let ((vd (vreg 0)) (ok (mvm-make-label)))
               (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
                 (arm32-dp-reg buf +arm-dp-add+ +arm-r12+ pa pb :s 1))
               (arm32-b-cond buf 7 ok)                          ; VC
               (arm32-emit-genarith-call buf (vreg 1) (vreg 2) (ensure-label gen))
               (arm32-emit-label buf ok)
               (arm32-store-vreg buf +arm-r12+ vd)
               (return-from arm32-translate-insn nil))))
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

         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-add buf pd pa pb)
               (arm32-store-vreg buf pd vd)))))

        ((#.+op-sub+ #.+op-sub-checked+ #.+op-subs+)
         ;; :SUB-CHECKED promotes like :ADD-CHECKED (SUBS, V set).
         (let ((gen (and (= opcode +op-sub-checked+)
                         (arm32-genarith-offset "GENERIC-SUBTRACT" function-table))))
           (when gen
             (let ((vd (vreg 0)) (ok (mvm-make-label)))
               (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
                 (arm32-dp-reg buf +arm-dp-sub+ +arm-r12+ pa pb :s 1))
               (arm32-b-cond buf 7 ok)                          ; VC
               (arm32-emit-genarith-call buf (vreg 1) (vreg 2) (ensure-label gen))
               (arm32-emit-label buf ok)
               (arm32-store-vreg buf +arm-r12+ vd)
               (return-from arm32-translate-insn nil))))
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

         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-sub buf pd pa pb)
               (arm32-store-vreg buf pd vd)))))

        ((#.+op-mul+ #.+op-mul-checked+)
         ;; :MUL-CHECKED promotes: untag(a) * tag(b) by SMULL; the 32x32
         ;; product fits iff the high word is the low word's sign
         ;; (CMP hi, lo, ASR #31).  ARMv7 permits RdLo == Rm (hosted is v7).
         (let ((gen (and (= opcode +op-mul-checked+)
                         (arm32-genarith-offset "GENERIC-MULTIPLY" function-table))))
           (when gen
             (let ((vd (vreg 0)) (ok (mvm-make-label)))
               (if *arm32-v7*
                   (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
                     (arm32-asr-imm buf +arm-r12+ pa 1)
                     ;; SMULL r12(lo), lr(hi), r12, pb
                     (arm32-emit buf (logior #xE0C00090 (ash +arm-lr+ 16) (ash +arm-r12+ 12)
                                             (ash pb 8) +arm-r12+)))
                   ;; ARMv5: RdHi, RdLo and Rm must all differ.  Rm is an
                   ;; operand's own register: b's if it has one (a untagged in
                   ;; r12), else a's (b untagged in r12), else r3, borrowed
                   ;; around the multiply (POP leaves the flags alone).
                   (let ((pa (arm32-phys-reg (vreg 1))) (pb (arm32-phys-reg (vreg 2))))
                     (flet ((smull (rm rs)
                              (arm32-emit buf (logior #xE0C00090 (ash +arm-lr+ 16)
                                                      (ash +arm-r12+ 12) (ash rs 8) rm))))
                       (cond (pb (arm32-load-vreg buf +arm-r12+ (vreg 1))
                                 (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
                                 (smull pb +arm-r12+))
                             (pa (arm32-load-vreg buf +arm-r12+ (vreg 2))
                                 (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
                                 (smull pa +arm-r12+))
                             (t (arm32-push buf (ash 1 +arm-r3+))
                                (arm32-load-vreg buf +arm-r12+ (vreg 1))
                                (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
                                (arm32-load-vreg buf +arm-r3+ (vreg 2))
                                (smull +arm-r3+ +arm-r12+)
                                (arm32-pop buf (ash 1 +arm-r3+)))))))
               (arm32-dp-reg buf +arm-dp-cmp+ 0 +arm-lr+ +arm-r12+ :s 1
                             :shift-type +arm-shift-asr+ :shift-amt 31)
               (arm32-b-cond buf +arm-cc-eq+ ok)
               (arm32-emit-genarith-call buf (vreg 1) (vreg 2) (ensure-label gen))
               (arm32-emit-label buf ok)
               (arm32-store-vreg buf +arm-r12+ vd)
               (return-from arm32-translate-insn nil))))
         ;; :MUL-CHECKED shares this clause.  The checked opcodes mean "tagged
         ;; arithmetic that promotes to a bignum on overflow"; implementing the
         ;; promotion needs the generic-arith slow path, which these back ends do
         ;; not have yet.  Falling back to plain WRAPPING arithmetic is exactly
         ;; what translate-x64 and translate-i386 do when a module has no
         ;; generic-arith entry (see *i386-checked-arith-slowpath*), so this is
         ;; the documented degrade rather than a new invention -- and it is a
         ;; large step up from the previous behaviour, which was to trap.

         ;; Tagged: (a<<1) * (b<<1) = (a*b)<<2, need (a*b)<<1
         ;; So: untag one, multiply, result is correctly tagged
         ;; ASR r12, Pa, #1 ; MUL rd, r12, Pb
         ;; Note: MUL Rd != Rm constraint on ARMv5 — use r12 as Rm, Pb as Rs
         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (arm32-asr-imm buf +arm-r12+ pa 1)  ; untag first operand
             ;; MUL dest, r12, pb — dest must != r12
             ;; Use LR as dest if vd maps to r12 (unlikely but safe)
             (let ((dest (or (arm32-phys-reg vd) +arm-lr+)))
               (if (= dest +arm-r12+)
                   (progn
                     (arm32-mul buf +arm-lr+ +arm-r12+ pb)
                     (arm32-store-vreg buf +arm-lr+ vd))
                   (progn
                     (arm32-mul buf dest +arm-r12+ pb)
                     (arm32-store-vreg buf dest vd)))))))

        (#.+op-div+
         (let ((vd (vreg 0))
               (va-reg (vreg 1))
               (vb-reg (vreg 2)))
           (arm32-load-vreg buf +arm-r0+ va-reg)
           (arm32-load-vreg buf +arm-r1+ vb-reg)
           (if (arm32-hw-div-p)
               ;; ARMv7: hardware SDIV
               (progn
                 (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)   ; untag dividend
                 (arm32-asr-imm buf +arm-r1+ +arm-r1+ 1)   ; untag divisor
                 (arm32-sdiv buf +arm-r12+ +arm-r0+ +arm-r1+)  ; r12 = r0 / r1
                 (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)    ; re-tag
                 (arm32-store-vreg buf +arm-r12+ vd))
               ;; ARMv5: software divide subroutine
               (progn
                 (arm32-bl buf (arm32-buffer-div-label buf))
                 (arm32-store-vreg buf +arm-r0+ vd)))))

        (#.+op-mod+
         (let ((vd (vreg 0))
               (va-reg (vreg 1))
               (vb-reg (vreg 2)))
           (arm32-load-vreg buf +arm-r0+ va-reg)
           (arm32-load-vreg buf +arm-r1+ vb-reg)
           (if (arm32-hw-div-p)
               ;; ARMv7: remainder = dividend - (dividend/divisor)*divisor
               (progn
                 (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)   ; untag dividend
                 (arm32-asr-imm buf +arm-r1+ +arm-r1+ 1)   ; untag divisor
                 (arm32-sdiv buf +arm-r12+ +arm-r0+ +arm-r1+)  ; r12 = quotient
                 (arm32-mul buf +arm-lr+ +arm-r12+ +arm-r1+)   ; lr = quot * divisor
                 (arm32-sub buf +arm-r12+ +arm-r0+ +arm-lr+)   ; r12 = dividend - lr
                 (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)    ; re-tag
                 (arm32-store-vreg buf +arm-r12+ vd))
               ;; ARMv5: software divide subroutine
               (progn
                 (arm32-bl buf (arm32-buffer-div-label buf))
                 (arm32-store-vreg buf +arm-r1+ vd)))))

        ;; ---- BULK-MOVE Vdst Vdi Vsrc Vsi Vn kind / BULK-FILL Varr Vi Vn Vval kind ----
        ;; REPLACE and FILL's inner loops (native-bulk.lisp), as i386's REP MOVS / STOS:
        ;; element I of a word vector is at Varr - 5 + 4I, byte I of a byte vector at
        ;; Varr - 5 + I; indices, counts and the fill value arrive TAGGED; KIND 0 words,
        ;; 1 bytes; the move is a memmove (backward only when the destination starts
        ;; inside the source).  r0-r4 are saved; the operands go through r12 onto the
        ;; stack (a vreg may live in r0-r4, or spilled off r11, which stays put) and are
        ;; popped into r0-r4.  No write barrier: arm32 has no generational collector.
        ;; Without these, REPLACE on arm32 was prelude.lisp's portable %BULK-COPY loop,
        ;; ~70 instructions a word: glass's station clock copies its 57,600-pixel dial
        ;; every frame, and that loop was 31% of a frame on the Psion.
        (#.+op-bulk-move+
         (if (eql (vreg 5) 2)
         ;; KIND 2 (x64's): N u32 elements SRC[SI..] -> raw memory at DST+DI (DST a fixnum
         ;; address, DI a byte offset), each with its top byte cleared -- a pixel row to a
         ;; frame buffer (the iPhone's, vessel kernel/iphone/iphone-lcd.lisp).  The words of a
         ;; u32 vector here are TAGGED (2v), so each is shifted down.  No object is written.
         (let ((top (mvm-make-label)) (done (mvm-make-label)))
           (arm32-push buf #x001F)
           (loop for i from 4 downto 0
                 do (arm32-load-vreg buf +arm-r12+ (vreg i))
                    (arm32-emit buf #xE52DC004))                      ; STR r12, [sp, #-4]!
           (arm32-pop buf #x001F)        ; r0 dst, r1 di, r2 src, r3 si, r4 n
           (arm32-asr-imm buf +arm-r0+ +arm-r0+ 1)
           (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r1+ :shift-type 2 :shift-amt 1) ; + di
           (arm32-dp-reg buf +arm-dp-add+ +arm-r2+ +arm-r2+ +arm-r3+ :shift-type 0 :shift-amt 1) ; + 4si
           (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 5)
           (arm32-dp-reg buf +arm-dp-mov+ +arm-r4+ 0 +arm-r4+ :s 1 :shift-type 2 :shift-amt 1)    ; n, Z if 0
           (arm32-b-cond buf +arm-cc-eq+ done)
           (arm32-emit-label buf top)
           (arm32-emit buf #xE492C004)                                ; LDR r12, [r2], #4
           (arm32-emit buf #xE1A0C0AC)                                ; MOV r12, r12, LSR #1
           (arm32-emit buf #xE3CCC4FF)                                ; BIC r12, r12, #xFF000000
           (arm32-emit buf #xE480C004)                                ; STR r12, [r0], #4
           (arm32-emit buf #xE2544001)                                ; SUBS r4, r4, #1
           (arm32-b-cond buf +arm-cc-ne+ top)
           (arm32-emit-label buf done)
           (arm32-pop buf #x001F))
         (let ((kind (vreg 5)) (top (mvm-make-label)) (back (mvm-make-label))
               (fwd (mvm-make-label)) (done (mvm-make-label)))
           (unless (member kind '(0 1))
             (error "MVM arm32: BULK-MOVE kind ~D not implemented" kind))
           (arm32-push buf #x001F)                                    ; r0-r4
           (loop for i from 4 downto 0                                ; the last pushed is popped into r0
                 do (arm32-load-vreg buf +arm-r12+ (vreg i))
                    (arm32-emit buf #xE52DC004))                      ; STR r12, [sp, #-4]!
           (arm32-pop buf #x001F)        ; r0 dst, r1 di, r2 src, r3 si, r4 n (POP: lowest reg, lowest address)
           (arm32-asr-imm buf +arm-r4+ +arm-r4+ 1)                    ; n
           (if (= kind 0)
               (progn
                 (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r1+ :shift-type 0 :shift-amt 1)
                 (arm32-dp-reg buf +arm-dp-add+ +arm-r2+ +arm-r2+ +arm-r3+ :shift-type 0 :shift-amt 1))
               (progn
                 (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r1+ :shift-type 2 :shift-amt 1)
                 (arm32-dp-reg buf +arm-dp-add+ +arm-r2+ +arm-r2+ +arm-r3+ :shift-type 2 :shift-amt 1)))
           (arm32-sub-imm buf +arm-r0+ +arm-r0+ 0 5)                  ; first element's address
           (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 5)
           (arm32-cmp-imm buf +arm-r4+ 0 0)
           (arm32-b-cond buf +arm-cc-eq+ done)
           ;; r3 = the source's end; backward when src < dst < end
           (arm32-dp-reg buf +arm-dp-add+ +arm-r3+ +arm-r2+ +arm-r4+ :shift-type 0 :shift-amt (if (= kind 0) 2 0))
           (arm32-cmp buf +arm-r0+ +arm-r2+)
           (arm32-b-cond buf +arm-cc-ls+ fwd)
           (arm32-cmp buf +arm-r0+ +arm-r3+)
           (arm32-b-cond buf +arm-cc-cs+ fwd)
           ;; backward, from the ends
           (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r4+ :shift-type 0 :shift-amt (if (= kind 0) 2 0))
           (arm32-mov buf +arm-r2+ +arm-r3+)
           (arm32-emit-label buf back)
           (if (= kind 0)
               (progn (arm32-emit buf #xE532C004) (arm32-emit buf #xE520C004))   ; LDR/STR r12, [rX, #-4]!
               (progn (arm32-emit buf #xE572C001) (arm32-emit buf #xE560C001)))  ; LDRB/STRB r12, [rX, #-1]!
           (arm32-emit buf #xE2544001)                                ; SUBS r4, r4, #1
           (arm32-b-cond buf +arm-cc-ne+ back)
           (arm32-b buf done)
           ;; forward
           (arm32-emit-label buf fwd)
           (arm32-emit-label buf top)
           (if (= kind 0)
               (progn (arm32-emit buf #xE492C004) (arm32-emit buf #xE480C004))   ; LDR/STR r12, [rX], #4
               (progn (arm32-emit buf #xE4D2C001) (arm32-emit buf #xE4C0C001)))  ; LDRB/STRB r12, [rX], #1
           (arm32-emit buf #xE2544001)                                ; SUBS r4, r4, #1
           (arm32-b-cond buf +arm-cc-ne+ top)
           (arm32-emit-label buf done)
           (arm32-pop buf #x001F))))
        (#.+op-bulk-fill+
         (let ((kind (vreg 4)) (top (mvm-make-label)) (done (mvm-make-label)))
           (unless (member kind '(0 1))
             (error "MVM arm32: BULK-FILL kind ~D not implemented" kind))
           (arm32-push buf #x001F)
           (loop for i from 3 downto 0
                 do (arm32-load-vreg buf +arm-r12+ (vreg i))
                    (arm32-emit buf #xE52DC004))
           (arm32-pop buf #x000F)        ; r0 arr, r1 i, r2 n, r3 val
           (arm32-asr-imm buf +arm-r2+ +arm-r2+ 1)
           (if (= kind 0)
               (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r1+ :shift-type 0 :shift-amt 1)
               (progn
                 (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r1+ :shift-type 2 :shift-amt 1)
                 (arm32-asr-imm buf +arm-r3+ +arm-r3+ 1)))            ; a byte: the value untagged
           (arm32-sub-imm buf +arm-r0+ +arm-r0+ 0 5)
           (arm32-cmp-imm buf +arm-r2+ 0 0)
           (arm32-b-cond buf +arm-cc-eq+ done)
           (arm32-emit-label buf top)
           (arm32-emit buf (if (= kind 0) #xE4803004 #xE4C03001))    ; STR / STRB r3, [r0], #4 / #1
           (arm32-emit buf #xE2522001)                                ; SUBS r2, r2, #1
           (arm32-b-cond buf +arm-cc-ne+ top)
           (arm32-emit-label buf done)
           (arm32-pop buf #x001F)))
        (#.+op-neg+
         (let ((vd (vreg 0)))
           (with-src (ps (vreg 1))
             ;; RSB rd, ps, #0  (rd = 0 - ps)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-rsb-imm buf pd ps 0 0)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-inc+
         (let* ((vd (vreg 0))
                (pd (arm32-phys-reg vd)))
           (if pd
               ;; ADD pd, pd, #2  (tagged fixnum 1 = 2)
               (arm32-add-imm buf pd pd 0 2)
               (progn
                 (arm32-ldr buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd))
                 (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 2)
                 (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd))))))

        (#.+op-dec+
         (let* ((vd (vreg 0))
                (pd (arm32-phys-reg vd)))
           (if pd
               (arm32-sub-imm buf pd pd 0 2)
               (progn
                 (arm32-ldr buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd))
                 (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 2)
                 (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd))))))

        ;;; --- Bitwise ---

        (#.+op-and+
         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-and-r buf pd pa pb)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-or+
         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-orr buf pd pa pb)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-xor+
         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-eor buf pd pa pb)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-shl+
         (let ((vd (vreg 0))
               (amount (vreg 2)))
           (with-src (ps (vreg 1))
             (let ((pd (arm32-dest-reg vd)))
               (if (>= amount 32)
                   (arm32-mov-imm buf pd 0 0)        ; wide shift: the result is 0
                   (arm32-lsl-imm buf pd ps amount))
               (arm32-store-vreg buf pd vd)))))

        (#.+op-shr+
         (let ((vd (vreg 0))
               (amount (vreg 2)))
           (with-src (ps (vreg 1))
             (let ((pd (arm32-dest-reg vd)))
               (if (>= amount 32)
                   (arm32-mov-imm buf pd 0 0)        ; wide shift: the result is 0
                   (arm32-lsr-imm buf pd ps amount))
               (arm32-store-vreg buf pd vd)))))

        (#.+op-sar+
         (let ((vd (vreg 0))
               (amount (vreg 2)))
           (with-src (ps (vreg 1))
             ;; A shift of 32 or more is the sign fill, i.e. ASR #31.  The old
             ;; (logand amount 31) turned `(ash x -32)' -- mvm-emit-u64's
             ;; high-word extract -- into a shift by 0.
             (let ((pd (arm32-dest-reg vd)))
               (arm32-asr-imm buf pd ps (min amount 31))
               (arm32-store-vreg buf pd vd)))))

        (#.+op-shlv+
         ;; (shlv Vd Vs Vc) — shift left by register
         (let ((vd (vreg 0)))
           (with-src2 (ps (vreg 1) +arm-r12+) (pc (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-lsl-reg buf pd ps pc)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-sarv+
         ;; (sarv Vd Vs Vc) — arithmetic shift right by register
         (let ((vd (vreg 0)))
           (with-src2 (ps (vreg 1) +arm-r12+) (pc (vreg 2) +arm-lr+)
             (let ((pd (arm32-dest-reg vd)))
               (arm32-asr-reg buf pd ps pc)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-ldb+
         ;; Extract bit field: (LDB (BYTE size pos) src)
         (let ((vd (vreg 0))
               (pos (vreg 2))
               (size (vreg 3)))
           (with-src (ps (vreg 1))
             ;; LSR r12, ps, #pos
             (arm32-lsr-imm buf +arm-r12+ ps (logand pos 31))
             ;; AND r12, r12, #((1<<size)-1)
             (let ((mask (1- (ash 1 size))))
               (let ((enc (arm32-encode-imm mask)))
                 (if enc
                     (let ((rot (car enc))
                           (imm (cdr enc)))
                       (arm32-and-imm buf +arm-r12+ +arm-r12+ rot imm))
                     (progn
                       (arm32-load-imm32 buf +arm-lr+ mask)
                       (arm32-and-r buf +arm-r12+ +arm-r12+ +arm-lr+)))))
             (arm32-store-vreg buf +arm-r12+ vd))))

        ;;; --- Comparison ---

        (#.+op-cmp+
         (with-src2 (pa (vreg 0) +arm-r12+) (pb (vreg 1) +arm-lr+)
           (arm32-cmp buf pa pb)))

        (#.+op-test+
         (with-src2 (pa (vreg 0) +arm-r12+) (pb (vreg 1) +arm-lr+)
           (arm32-tst buf pa pb)))

        ;; (cmp-imm / test-imm Va imm32): the immediate into LR, then as CMP / TST
        (#.+op-cmp-imm+
         (with-src (pa (vreg 0) +arm-r12+)
           (let* ((v (%imm32-signed (vreg 1)))
                  (enc (and (arm32-dense-p) (arm32-encode-imm v)))
                  (nenc (and (arm32-dense-p) (not enc)
                             (arm32-encode-imm (- v)))))
             (cond (enc (arm32-cmp-imm buf pa (car enc) (cdr enc)))
                   ;; CMN Rn, #-v sets the flags CMP Rn, #v would
                   (nenc (arm32-dp-imm buf #b1011 0 pa (car nenc) (cdr nenc) :s 1))
                   (t (arm32-load-imm32 buf +arm-lr+ v)
                      (arm32-cmp buf pa +arm-lr+))))))

        (#.+op-test-imm+
         (with-src (pa (vreg 0) +arm-r12+)
           (let* ((v (%imm32-signed (vreg 1)))
                  (enc (and (arm32-dense-p) (arm32-encode-imm v))))
             (if enc
                 (arm32-dp-imm buf +arm-dp-tst+ 0 pa (car enc) (cdr enc) :s 1)
                 (progn (arm32-load-imm32 buf +arm-lr+ v)
                        (arm32-tst buf pa +arm-lr+))))))

        ;;; --- Branches ---

        (#.+op-br+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b buf label)))

        (#.+op-beq+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b-cond buf +arm-cc-eq+ label)))

        (#.+op-bne+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b-cond buf +arm-cc-ne+ label)))

        (#.+op-blt+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b-cond buf +arm-cc-lt+ label)))

        (#.+op-bge+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b-cond buf +arm-cc-ge+ label)))

        (#.+op-ble+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b-cond buf +arm-cc-le+ label)))

        (#.+op-bgt+
         (let* ((off (vreg 0))
                (target-pc (+ mvm-pc off))
                (label (ensure-label target-pc)))
           (arm32-b-cond buf +arm-cc-gt+ label)))

        (#.+op-bnull+
         (with-src (ps (vreg 0))
           (arm32-cmp buf ps +arm-r8+)  ; compare with VN (NIL in r8)
           (let* ((off (vreg 1))
                  (target-pc (+ mvm-pc off))
                  (label (ensure-label target-pc)))
             (arm32-b-cond buf +arm-cc-eq+ label))))

        (#.+op-bnnull+
         (with-src (ps (vreg 0))
           (arm32-cmp buf ps +arm-r8+)
           (let* ((off (vreg 1))
                  (target-pc (+ mvm-pc off))
                  (label (ensure-label target-pc)))
             (arm32-b-cond buf +arm-cc-ne+ label))))

        ;;; --- List Operations ---

        (#.+op-car+
         ;; Cons cells tagged with low bit 1. CAR is first word.
         ;; LDR Rd, [Ps, #-1]  (untag: subtract 1)
         (let ((vd (vreg 0)))
           (with-src (ps (vreg 1))
             (let ((pd (arm32-dest-reg vd)))
               (arm32-ldr buf pd ps -1)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-cdr+
         ;; CDR is second word: offset = -1 + 4 = 3
         (let ((vd (vreg 0)))
           (with-src (ps (vreg 1))
             (let ((pd (arm32-dest-reg vd)))
               (arm32-ldr buf pd ps 3)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-cons+
         (when *arm32-cons-label*
           ;; SHARED: the cdr pushed, the car in r12, the cons back in r12.
           ;; The routine checks the heap first (a GC-CHECK just before is
           ;; dropped, ARM32-NEXT-IS-UNLABELLED-CONS-P), and a collection in
           ;; it scans both: r12 in the collector's saved registers, the cdr
           ;; on the stack.
           (let ((pa (arm32-phys-reg (vreg 1))) (pb (arm32-phys-reg (vreg 2))))
             (when (and *arm32-cons-stubs-on* pa pb (arm32-phys-reg (vreg 0)))
               (arm32-bl buf (arm32-reg-routine (list :cons pa pb (arm32-phys-reg (vreg 0)))))
               (return-from arm32-translate-insn nil))
             (when (and *arm32-cons-stubs-on* pa pb)
               (arm32-bl buf (arm32-cons-stub pa pb))
               (arm32-store-vreg buf +arm-r12+ (vreg 0))
               (return-from arm32-translate-insn nil)))
           (let ((pb (arm32-phys-reg (vreg 2))))
             (unless pb
               (arm32-load-vreg buf +arm-lr+ (vreg 2))
               (setf pb +arm-lr+))
             (arm32-str-pre buf pb +arm-sp+ -4))
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-bl buf *arm32-cons-label*)
           (arm32-store-vreg buf +arm-r12+ (vreg 0))
           (return-from arm32-translate-insn nil))
         (arm32-emit-alloc-mark buf 2 16)   ; FIRST: clobbers r12/LR
         ;; Allocate cons cell from alloc pointer (r9=VA)
         ;; STR car, [r9, #0]; STR cdr, [r9, #4]; ORR Rd, r9, #1; ADD r9, r9, #8
         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (pb (vreg 2) +arm-lr+)
             (arm32-str buf pa +arm-r9+ 0)        ; store car
             (arm32-str buf pb +arm-r9+ 4)         ; store cdr
             ;; Tag: ORR Rd, r9, #1
             (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 1)
             (arm32-store-vreg buf +arm-r12+ vd)
             ;; Bump alloc pointer: ADD r9, r9, #16
             ;; 16-byte alignment required: 4-bit tag uses low nibble.
             ;; Cons is 8 bytes (2 words) but we need 16-byte stride so
             ;; low 4 bits of alloc pointer stay 0x0 (not 0x8).
             (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 16))))

        (#.+op-setcar+
         ;; STR Vs, [Vd, #-1]
         (with-src2 (pd (vreg 0) +arm-r12+) (ps (vreg 1) +arm-lr+)
           (arm32-str buf ps pd -1)))

        (#.+op-setcdr+
         ;; STR Vs, [Vd, #3]
         (with-src2 (pd (vreg 0) +arm-r12+) (ps (vreg 1) +arm-lr+)
           (arm32-str buf ps pd 3)))

        (#.+op-consp+
         ;; Check low 4 bits == 1 (cons tag) -- AND EXCLUDE NIL FIRST.
         ;;
         ;; NIL's low nibble IS +tag-cons+ by design: that is what lets car/cdr
         ;; of NIL be a plain load into a NIL-filled page.  So the tag test
         ;; alone answers T for NIL, and translate-i386's comment records the
         ;; cost -- `(loop while (consp cur) ... (setq cur (cdr cur)))' never
         ;; terminates, because (car NIL) hands back NIL and the walk recurses
         ;; on NIL forever.  r24-nil-atom measured arm32 at 12: the four-bit
         ;; mask was already right, so (consp T) worked and (consp NIL) did not.
         ;;
         ;; Done by FORCING THE TAG TO ZERO when the value is NIL, rather than
         ;; by a second branch: the CMP goes first (AND does not touch flags,
         ;; being AND and not ANDS), so `ps' is read exactly once and the arm
         ;; still works when with-src hands back r12 itself as `ps'.
         (let ((vd (vreg 0)))
           (with-src (ps (vreg 1))
             ;; CMP ps, r8  (r8 = NIL) -- before ps's last use
             (arm32-cmp buf ps +arm-r8+)
             ;; AND r12, ps, #0xF
             (arm32-and-imm buf +arm-r12+ ps 0 #xF)
             ;; MOVEQ r12, #0 -- NIL's tag is forced to a non-cons value
             (arm32-mov-imm-cond buf +arm-cc-eq+ +arm-r12+ 0 0)
             ;; CMP r12, #1
             (arm32-cmp-imm buf +arm-r12+ 0 1)
             ;; MOVEQ rd, #2 (tagged true = fixnum 1 = 2)
             (arm32-mov-imm-cond buf +arm-cc-eq+ +arm-r12+ 0 2)
             ;; MOVNE rd, r8 (NIL)
             (arm32-mov-cond buf +arm-cc-ne+ +arm-r12+ +arm-r8+)
             (arm32-store-vreg buf +arm-r12+ vd))))

        (#.+op-atom+
         ;; The inverse of +op-consp+'s NIL exclusion: (atom NIL) is T.  Same
         ;; force-the-tag-to-zero trick, for the same reason.
         (let ((vd (vreg 0)))
           (with-src (ps (vreg 1))
             (arm32-cmp buf ps +arm-r8+)
             (arm32-and-imm buf +arm-r12+ ps 0 #xF)
             (arm32-mov-imm-cond buf +arm-cc-eq+ +arm-r12+ 0 0)
             (arm32-cmp-imm buf +arm-r12+ 0 1)
             ;; MOVNE rd, #2 (true if NOT cons)
             (arm32-mov-imm-cond buf +arm-cc-ne+ +arm-r12+ 0 2)
             ;; MOVEQ rd, r8 (NIL if cons)
             (arm32-mov-cond buf +arm-cc-eq+ +arm-r12+ +arm-r8+)
             (arm32-store-vreg buf +arm-r12+ vd))))

        ;;; --- Object Operations ---

        (#.+op-alloc-obj+
         (arm32-emit-alloc-mark buf 1 (logand (+ (* (1+ (vreg 1)) 4) 15) (lognot 15)))   ; FIRST: clobbers r12/LR
         ;; (alloc-obj Vd size subtag)
         ;; Header word: (size << 8) | subtag, stored at VA
         ;; Object pointer: VA + 4 (skip header), tagged with object tag
         (let ((vd (vreg 0))
               (size (vreg 1))
               (subtag (vreg 2)))
           ;; Build header in r12: (size << 8) | subtag
           (arm32-load-imm32 buf +arm-r12+ (logior (ash size 8) subtag))
           ;; STR r12, [r9, #0]  (store header at alloc ptr)
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           ;; Object tag = 2; pointer = alloc | tag (like i386 uses alloc | 0x09)
           ;; Header at alloc, slots at alloc+4+. OBJ-REF offset = 2 + idx*4.
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)
           (arm32-store-vreg buf +arm-r12+ vd)
           ;; Bump alloc: total = (1 + size) * 4 bytes (header + slots),
           ;; aligned to 16 -- AND ZERO THE SLOTS, as x64, aarch64 and i386
           ;; do and as this file already did for arrays and byte vectors.
           ;; Unzeroed, a fresh instance / struct / closure / condition held
           ;; whatever an earlier collection left in reused memory until its
           ;; slots were filled, and a small heap reuses memory constantly:
           ;; 150 rounds of DEFCLASS / DEFGENERIC / DEFMETHOD /
           ;; MAKE-INSTANCE in a 16 MB heap failed 22-36 rounds with
           ;; MEMORY-FAULT-ERROR, and 0 when the collector overwrote reused
           ;; memory with an inert value (MODUS_ARM32_GC_POISON) -- same tree.
           (let ((total (logand (+ (* (1+ size) 4) 15) (lognot 15))))
             (arm32-load-imm32 buf +arm-lr+ total)
             (arm32-emit-alloc-zero-tail buf))))

        (#.+op-alloc-array+
         (arm32-emit-alloc-mark buf 1 (cons :words (vreg 1)))   ; FIRST: clobbers r12/LR
         ;; (alloc-array Vd Vcount) — dynamic array allocation
         ;; Vcount: UNTAGGED element count (compiler SAR'd it already)
         ;; 32-bit: header = (count << 8) | 0x32, 4 bytes
         ;; Allocates (count+1)*4 bytes, aligned to 16
         ;; Result = VA | 2 (object tag)
         (let ((vd (vreg 0))
               (vcount (vreg 1)))
           ;; Load count into R12
           (arm32-load-vreg buf +arm-r12+ vcount)
           ;; Save count in LR (can't push — frame is set)
           (arm32-mov buf +arm-lr+ +arm-r12+)
           ;; Build header: R12 = (count << 8) | 0x32
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 8)
           (arm32-orr-imm buf +arm-r12+ +arm-r12+ 0 #x32)
           ;; Store header at [R9] (alloc pointer)
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           ;; Result: R12 = R9 | 2 (object tag)
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)
           (arm32-store-vreg buf +arm-r12+ vd)
           ;; Compute alloc size from saved count in LR
           ;; total = (count + 1) * 4, aligned to 16
           (arm32-add-imm buf +arm-lr+ +arm-lr+ 0 1)   ; count + 1
           (arm32-lsl-imm buf +arm-lr+ +arm-lr+ 2)     ; * 4
           (arm32-add-imm buf +arm-lr+ +arm-lr+ 0 15)  ; + 15
           (arm32-bic-imm buf +arm-lr+ +arm-lr+ 0 15)  ; & ~15 (align to 16)
           ;; Zero the payload and bump the alloc pointer: R9 += LR
           (arm32-emit-alloc-zero-tail buf)))

        (#.+op-obj-ref+
         ;; (obj-ref Vd Vobj idx)
         ;; Object tagged with 2 at low bits. Slot at (ptr - 2) + 4 + idx*4
         ;; Simplify: offset = -2 + 4 + idx*4 = 2 + idx*4
         (let ((vd (vreg 0))
               (idx (vreg 2)))
           (with-src (ps (vreg 1))
             (let ((off (+ (arm32-slot-base (vreg 1)) (* idx 4)))
                   (pd (arm32-dest-reg vd)))
               (arm32-ldr buf pd ps off)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-obj-set+
         ;; (obj-set Vobj idx Vs)
         (let ((idx (vreg 1)))
           (with-src2 (pobj (vreg 0) +arm-r12+) (ps (vreg 2) +arm-lr+)
             (let ((off (+ (arm32-slot-base (vreg 0)) (* idx 4))))
               (arm32-str buf ps pobj off)))))

        (#.+op-aref+
         ;; (aref Vd Vobj Vidx) — variable-index array load (tagged word)
         ;; Address = Vobj + Vidx*2 + 2 (matches OBJ-REF offset formula)
         (let ((vd (vreg 0)))
           (with-src2 (pidx (vreg 2) +arm-r12+) (pobj (vreg 1) +arm-lr+)
             ;; R12 = Vidx * 2 (tagged idx → slot byte offset)
             (arm32-lsl-imm buf +arm-r12+ pidx 1)
             ;; R12 = R12 + Vobj
             (arm32-add buf +arm-r12+ +arm-r12+ pobj)
             ;; LDR Vd, [R12, #slot-base]
             (let ((pd (arm32-dest-reg vd)))
               (arm32-ldr buf pd +arm-r12+ (arm32-slot-base (vreg 1)))
               (arm32-store-vreg buf pd vd)))))

        (#.+op-aset+
         ;; (aset Vobj Vidx Vs) — variable-index array store (tagged word)
         ;; Address = Vobj + Vidx*2 + 2 (matches OBJ-SET offset formula)
         (with-src (pval (vreg 2) +arm-lr+)
           ;; Load Vidx into R12
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           ;; R12 = Vidx * 2
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)
           ;; Save value on stack
           (arm32-str-pre buf pval +arm-sp+ -4)
           ;; Load Vobj into LR
           (arm32-load-vreg buf +arm-lr+ (vreg 0))
           ;; R12 = R12 + Vobj
           (arm32-add buf +arm-r12+ +arm-r12+ +arm-lr+)
           ;; Restore value from stack
           (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4)
           ;; STR value, [R12, #slot-base]
           (arm32-str buf +arm-lr+ +arm-r12+ (arm32-slot-base (vreg 0)))))

        (#.+op-array-len+
         ;; (array-len Vd Vobj) — extract element count from header
         ;; Header at Vobj - 2 (object tag = 2)
         ;; Header format: [subtag_half:8][count:24] — count = header >> 8
         (when (and *arm32-array-len-label* *arm32-cons-stubs-on*
                    (arm32-phys-reg (vreg 0)) (arm32-phys-reg (vreg 1)))
           (arm32-bl buf (arm32-reg-routine (list :array-len (arm32-phys-reg (vreg 1))
                                                  (arm32-phys-reg (vreg 0)))))
           (return-from arm32-translate-insn nil))
         (when *arm32-array-len-label*
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-bl buf *arm32-array-len-label*)
           (arm32-store-vreg buf +arm-r12+ (vreg 0))
           (return-from arm32-translate-insn nil))
         ;; Tag-safe, as OBJ-SUBTAG below and translate-x64: 0 for a word that is not an
         ;; object, or is T, so the bounds check of a non-array signals.
         (let ((vd (vreg 0))
               (done (mvm-make-label)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))            ; LR = value
           (arm32-load-imm32 buf +arm-r12+ +t-value+)
           (arm32-cmp buf +arm-lr+ +arm-r12+)                  ; T?
           (arm32-mov-imm-cond buf +arm-cc-al+ +arm-r12+ 0 0)  ; answer 0 (MOV keeps flags)
           (arm32-b-cond buf +arm-cc-eq+ done)
           (arm32-and-imm buf +arm-r12+ +arm-lr+ 0 #xF)
           (arm32-cmp-imm buf +arm-r12+ 0 +arm32-object-tag+)  ; an object?
           (arm32-mov-imm-cond buf +arm-cc-al+ +arm-r12+ 0 0)
           (arm32-b-cond buf +arm-cc-ne+ done)
           (arm32-ldr buf +arm-r12+ +arm-lr+ (- +arm32-object-tag+)) ; header
           (arm32-lsr-imm buf +arm-r12+ +arm-r12+ 8)           ; count = header >> 8
           (arm32-bic-imm buf +arm-r12+ +arm-r12+ 4 #xFF)      ; mask to 24 bits
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)           ; TAGGED
           (arm32-emit-label buf done)
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-obj-tag+
         ;; Low 4 bits, returned as a TAGGED fixnum -- translate-x64 and i386 both
         ;; AND #x0F then SHL 1, and the compiler compares the result against
         ;; (ash +tag-object+ +fixnum-shift+).  A raw nibble never matched it.
         (let ((vd (vreg 0)))
           (with-src (ps (vreg 1))
             (let ((pd (arm32-dest-reg vd)))
               (arm32-and-imm buf pd ps 0 #xF)
               (arm32-lsl-imm buf pd pd 1)
               (arm32-store-vreg buf pd vd)))))

        (#.+op-obj-subtag+
         ;; translate-x64's contract, which the compiler is written against: the
         ;; header's low byte as a TAGGED fixnum for a real heap object, and 0 for
         ;; anything else.  It used to return the RAW byte and dereference
         ;; whatever it was given -- a raw subtag never matches the compiler's
         ;; tagged constants, and an odd one looks like a pointer (on RISC-V,
         ;; keyword subtag #x53 read as a function and %IEEE-FLOAT-P faulted on
         ;; it).  T is excluded explicitly: +T-VALUE+ #xDEAD1009 carries the
         ;; object nibble but is an immediate, and T-9 is unmapped.
         (when (and *arm32-subtag-label* *arm32-cons-stubs-on*
                    (arm32-phys-reg (vreg 0)) (arm32-phys-reg (vreg 1)))
           (arm32-bl buf (arm32-reg-routine (list :subtag (arm32-phys-reg (vreg 1))
                                                  (arm32-phys-reg (vreg 0)))))
           (return-from arm32-translate-insn nil))
         (when *arm32-subtag-label*
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-bl buf *arm32-subtag-label*)
           (arm32-store-vreg buf +arm-r12+ (vreg 0))
           (return-from arm32-translate-insn nil))
         (let ((vd (vreg 0))
               (done (mvm-make-label)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))            ; LR = value
           (arm32-load-imm32 buf +arm-r12+ +t-value+)
           (arm32-cmp buf +arm-lr+ +arm-r12+)                  ; T?
           (arm32-mov-imm-cond buf +arm-cc-al+ +arm-r12+ 0 0)  ; answer 0 (MOV keeps flags)
           (arm32-b-cond buf +arm-cc-eq+ done)
           (arm32-and-imm buf +arm-r12+ +arm-lr+ 0 #xF)
           (arm32-cmp-imm buf +arm-r12+ 0 +arm32-object-tag+)  ; an object?
           (arm32-mov-imm-cond buf +arm-cc-al+ +arm-r12+ 0 0)
           (arm32-b-cond buf +arm-cc-ne+ done)
           (arm32-ldr buf +arm-r12+ +arm-lr+ (- +arm32-object-tag+)) ; header
           (arm32-and-imm buf +arm-r12+ +arm-r12+ 0 #xFF)
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)           ; TAGGED
           (arm32-emit-label buf done)
           (arm32-store-vreg buf +arm-r12+ vd)))

        ;;; --- Memory (raw) ---

        (#.+op-load+
         ;; (load Vd Vaddr width)
         ;; widths 4..15 are 0..3 with the thread-window / convention-region
         ;; marks (mvm/mvm.lisp), which a back-end without them MUST mask
         (let ((vd (vreg 0))
               (width (logand (vreg 2) 3)))
           (with-src (pa (vreg 1))
             (ecase width
               (0 (arm32-ldrb buf +arm-r12+ pa 0))   ; byte
               (1 (arm32-ldrh buf +arm-r12+ pa 0))    ; halfword
               (2 (arm32-ldr buf +arm-r12+ pa 0))     ; word
               (3 (arm32-ldr buf +arm-r12+ pa 0)))    ; word (32-bit arch)
             (arm32-store-vreg buf +arm-r12+ vd))))

        (#.+op-store+
         ;; (store Vaddr Vs width)
         (let ((width (logand (vreg 2) 3)))   ; the marks: see op-load
           (with-src2 (pa (vreg 0) +arm-r12+) (ps (vreg 1) +arm-lr+)
             (ecase width
               (0 (arm32-strb buf ps pa 0))
               (1 (arm32-strh buf ps pa 0))
               (2 (arm32-str buf ps pa 0))
               (3 (arm32-str buf ps pa 0))))))

        (#.+op-fence+
         ;; MCR p15, 0, r0, c7, c10, 4  (drain write buffer on ARMv5)
         (arm32-fence buf))

        ;;; --- Function Calling ---

        (#.+op-call+
         ;; (call target:imm32) - operand is bytecode offset of target function
         (let* ((target-pc (vreg 0))
                (label (ensure-label target-pc)))
           (arm32-bl buf label)))

        (#.+op-fn-addr+
         ;; (fn-addr Vd target) -- a function's address TAGGED 3.  PC-relative
         ;; through an inline literal (arm32-emit-pcrel-addr), then ORR 3; ARM
         ;; instructions are 4 bytes, so an entry's low two bits are free.
         ;; THE OPERAND IS THE TARGET'S BYTECODE OFFSET, not a function index
         ;; (compiler.lisp's :fn-addr lowering passes function-info-bytecode-
         ;; offset), and #xFFFFFFF0 is the compiler's sentinel for an undefined
         ;; name, which must load NIL so FUNCALL signals UNDEFINED-FUNCTION --
         ;; translate-x64's contract.  An index lookup passed r16 and r29 only
         ;; because each rung's target was the image's FIRST function, offset 0 =
         ;; index 0; the whole prelude, pushed through arm32 as a census, found it
         ;; ("no label for function index 37512").
         (let* ((vd (vreg 0))
                (target (vreg 1))
                (label (gethash target label-map)))
           (when (= target #xFFFFFFF0)                   ; undefined name: NIL
             (arm32-mov buf +arm-r12+ +arm-r8+)
             (arm32-store-vreg buf +arm-r12+ vd)
             (return-from arm32-translate-insn nil))
           (unless label
             (error "ARM32 fn-addr: no function at bytecode offset ~D" target))
           (when *arm32-literal-pools*
             (let* ((rd (or (arm32-phys-reg vd) +arm-r12+))
                    (add (1+ (arm32-current-index buf))))
               (arm32-pool-load buf rd
                                (lambda (w)
                                  (arm32-set-code-word (arm32-buffer-code buf) w
                                                       (- (+ (call-pad-bytes) +tag-function+)
                                                          (+ (* 4 add) 8)))
                                  (push (list w label :pcrel-add) (arm32-buffer-fixups buf))))
               (arm32-add buf rd +arm-pc+ rd)
               (arm32-store-vreg buf rd vd)
               (return-from arm32-translate-insn nil)))
           (arm32-emit-pcrel-addr buf +arm-r12+ label)
           ;; past the call pad; an entry is 16-aligned, so this is OR too
           (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 (+ (call-pad-bytes) +tag-function+))
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-li-const+
         ;; (li-const Vd idx) -- a constant-pool slot's TAGGED address.
         ;;
         ;; POSITION-INDEPENDENT: the literal holds the DISTANCE from the ADD
         ;; that follows it (PC = its address + 8) to the slot, and cross.lisp
         ;; patches that distance, computed from file offsets alone.  An absolute
         ;; address was wrong on the bare Pi target: the image is linked for
         ;; #x8000, where the Raspberry Pi firmware loads kernel7.img, but qemu's
         ;; raspi2b loads a raw -kernel image at #x10000.  Everything else in the
         ;; image is PC-relative and ran either way; this read zeros #x8000 bytes
         ;; off, and r17 answered 2^32-258 (a pooled string of length 0).  Now
         ;; the same image is right in both places.
         (let ((vd (vreg 0)))
           (when *arm32-literal-pools*
             ;; cross.lisp's patch computes slot - (word + 12), the inline shape
             ;; (ADD right after the word); the word is preset to the correction
             ;; (word + 12) - (ADD + 8), which the patch adds.
             (let* ((rd (or (arm32-phys-reg vd) +arm-r12+))
                    (add (1+ (arm32-current-index buf)))
                    (idx (vreg 1)))
               (arm32-pool-load buf rd
                                (lambda (w)
                                  (arm32-set-code-word (arm32-buffer-code buf) w
                                                       (- (+ (* 4 w) 12) (+ (* 4 add) 8)))
                                  (push (cons (* 4 w) idx) *arm32-li-const-patches*)))
               (arm32-add buf rd +arm-pc+ rd)
               (arm32-store-vreg buf rd vd)
               (return-from arm32-translate-insn nil)))
           (let ((lit (arm32-emit-literal-load buf +arm-r12+)))
             (push (cons (* 4 lit) (vreg 1)) *arm32-li-const-patches*))
           (arm32-add buf +arm-r12+ +arm-pc+ +arm-r12+)
           (arm32-store-vreg buf +arm-r12+ vd)))

        ((#.+op-fadd+ #.+op-fsub+ #.+op-fmul+ #.+op-fdiv+)
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))
           (arm32-float-unbox buf +arm-lr+ 0)
           (arm32-load-vreg buf +arm-lr+ (vreg 2))
           (arm32-float-unbox buf +arm-lr+ 1)
           (arm32-emit buf (logior (cond ((= opcode +op-fadd+) #xEE300B00)
                                         ((= opcode +op-fsub+) #xEE300B40)
                                         ((= opcode +op-fmul+) #xEE200B00)
                                         (t                    #xEE800B00))
                                   (ash 0 16) (ash 0 12) 1))   ; D0 = D0 op D1
           (arm32-float-box buf 0)
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-itof+
         ;; untag; VMOV S2,r12; VCVT.F64.S32 D0,S2.
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-emit buf #xEE01CA10)                   ; VMOV S2, r12
           (arm32-emit buf #xEEB80BC1)                   ; VCVT.F64.S32 D0, S2
           (arm32-float-box buf 0)
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-ftoi+
         ;; VCVT.S32.F64 with op=1 rounds toward zero -- the TRUNCATION :ftoi needs.
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))
           (arm32-float-unbox buf +arm-lr+ 0)
           (arm32-emit buf #xEEBD1BC0)                   ; VCVT.S32.F64 S2, D0 (RZ)
           (arm32-emit buf #xEE11CA10)                   ; VMOV r12, S2
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)     ; tag
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-call-ind+
         ;; Indirect call: BIC the function tag, then MOV LR, PC; BX.
         ;; A function value carries tag 3 (+op-fn-addr+), and BX to an address
         ;; with bit 0 set SWITCHES TO THUMB -- so the tag must go first.  BIC
         ;; rather than SUB so an untagged (4-aligned) target passes unchanged.
         ;; MOV LR, PC captures PC+8, which is the instruction after BX.
         (with-src (ps (vreg 0))
           (arm32-bic-imm buf +arm-r12+ ps 0 3)
           (arm32-mov buf +arm-lr+ +arm-pc+)
           (arm32-bx buf +arm-r12+)))

        (#.+op-ret+
         (arm32-emit-epilogue buf))

        (#.+op-tailcall+
         ;; (tailcall target:imm32) - operand is bytecode offset
         ;; Restore frame, then branch (not link)
         (let ((target-pc (vreg 0)))
           ;; the frame's own size: this freed 512 bytes whatever it was
           (arm32-emit-frame-free buf)
           ;; POP {r4-r8, r11, lr}  (restore callee-saved but DON'T return)
           ;; r9/r10 not restored — global alloc ptr/limit
           (let ((reglist (logior (ash 1 4) (ash 1 5) (ash 1 6) (ash 1 7)
                                  (ash 1 8) (ash 1 11)
                                  (ash 1 14))))
             (arm32-pop buf reglist))
           ;; B target
           (arm32-b buf (ensure-label target-pc))))

        ;;; --- GC / Allocation ---

        (#.+op-alloc-cons+
         (arm32-emit-alloc-mark buf 2 16)   ; FIRST: clobbers r12/LR
         ;; (alloc-cons Vd) — allocate cons cell without filling
         ;; 16-byte alignment for 4-bit tag (same as CONS)
         (let ((vd (vreg 0)))
           ;; Tag: ORR Rd, r9, #1
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 1)
           (arm32-store-vreg buf +arm-r12+ vd)
           ;; Bump: ADD r9, r9, #16
           (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 16)))

        ((#.+op-gc-check+ #.+op-gc-check-n+ #.+op-gc-check-r+)
         ;; in place, the allocation checks for itself, for its exact size
         (when (and *arm32-gc-label* *arm32-inplace-gc*)
           (return-from arm32-translate-insn nil))
         ;; a plain check just before a shared CONS: the routine checks
         (when (and (= opcode +op-gc-check+) (arm32-next-is-unlabelled-cons-p mvm-pc))
           (return-from arm32-translate-insn nil))
         ;; :GC-CHECK-N and :GC-CHECK-R share this clause.  They carry an
         ;; allocation SIZE (a constant, or a runtime value) so a back end can
         ;; check `VA + n < VL` rather than `VA < VL`.  None of x64, i386 or
         ;; aarch64 uses the size either -- translate-i386 routes all three to
         ;; the same plain VA-vs-VL comparison -- so doing the same here matches
         ;; the reference back ends exactly.  What it replaces is worse than an
         ;; imprecise check: RISC-V/PPC/68k TRAPPED on these opcodes, and
         ;; make-array emits :gc-check-n, so no array could be allocated at all.
         ;; HOSTED + SIZED: test the POST-allocation pointer.  The unsized
         ;; check below lets an allocation larger than the collector's margin
         ;; (min 1 MB, a quarter of a semispace) run past VL into the conses
         ;; the last collection copied to the top of the semispace -- live
         ;; data.  A big heap seldom sits near its limit; a small one nearly
         ;; always does, and cl-ppcre's 1.4 MB tarball vector is bigger than
         ;; the margin of any heap under 8 MB of semispace.
         (when (and *arm32-gc-label*
                    (or (= opcode +op-gc-check-n+) (= opcode +op-gc-check-r+)))
           (flet ((size+va ()
                    ;; r12 = VA + an OVERestimate of the bytes about to be
                    ;; allocated (the superset property: never under).
                    (if (= opcode +op-gc-check-n+)
                        (arm32-load-imm32 buf +arm-r12+ (vreg 0))
                        (progn
                          (arm32-load-vreg buf +arm-r12+ (vreg 0))
                          (if (eql (vreg 1) 1)
                              ;; KIND 1: TAGGED byte count -> n/... bytes + header
                              (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
                              ;; KIND 0: UNTAGGED slot count -> 4 bytes a slot
                              (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 2))
                          (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 32)))
                    (arm32-add buf +arm-r12+ +arm-r12+ +arm-r9+)))
             (let ((ok (mvm-make-label)))
               (size+va)
               (arm32-cmp buf +arm-r12+ +arm-r10+)
               (arm32-b-cond buf +arm-cc-cc+ ok)          ; fits below VL
               (arm32-bl buf *arm32-gc-label*)
               (size+va)
               (arm32-cmp buf +arm-r12+ +arm-r10+)
               (arm32-b-cond buf +arm-cc-cc+ ok)
               ;; Still does not fit after a collection: the heap is too small
               ;; for this object.  The collector's own exhausted signal --
               ;; on the bare image, said on the UART (a BKPT there is an
               ;; unhandled abort: the machine just stops).
               (if *arm32-exhausted-label*
                   (arm32-bl buf *arm32-exhausted-label*)
                   (arm32-emit-bkpt buf #xF0))
               (arm32-emit-label buf ok))
             (return-from arm32-translate-insn nil)))
         ;; CMP r9(VA), r10(VL); trap if VA >= VL
         (arm32-cmp buf +arm-r9+ +arm-r10+)
         ;; BKPTCS #1  (if unsigned >=)
         ;; Actually ARM BKPTcc doesn't exist; use: BLO .ok; BKPT #1; .ok:
         (if *arm32-gc-label*
             ;; HOSTED: BLCS to the collector (it preserves every register but
             ;; installs the new VA/VL).  LR is per-op scratch after the
             ;; prologue, so the BL's link costs nothing live.
             (progn
               (arm32-emit buf (logior (ash +arm-cc-cs+ 28) #x0B000000))
               (arm32-emit-fixup buf *arm32-gc-label* :bl))
             (let ((ok-label (mvm-make-label)))
               (arm32-b-cond buf +arm-cc-cc+ ok-label)  ; branch if VA < VL (unsigned)
               (arm32-emit buf #xE1200071)               ; BKPT #1
               (arm32-emit-label buf ok-label))))

        (#.+op-write-barrier+
         ;; Simplified: nothing on bare metal (a NOP with MODUS_ARM32_NOPS=1)
         (when *arm32-keep-nops* (arm32-nop buf)))

        ;;; --- Actor / Concurrency ---

        (#.+op-save-ctx+
         ;; Save arg regs to frame
         (arm32-str buf +arm-r0+ +arm-r11+ -4)
         (arm32-str buf +arm-r1+ +arm-r11+ -8)
         (arm32-str buf +arm-r2+ +arm-r11+ -12)
         (arm32-str buf +arm-r3+ +arm-r11+ -16))

        (#.+op-restore-ctx+
         ;; Restore arg regs from frame
         (arm32-ldr buf +arm-r0+ +arm-r11+ -4)
         (arm32-ldr buf +arm-r1+ +arm-r11+ -8)
         (arm32-ldr buf +arm-r2+ +arm-r11+ -12)
         (arm32-ldr buf +arm-r3+ +arm-r11+ -16))

        ((#.+op-yield+ #.+op-safepoint+)
         ;; NOP on all ARM32 variants (:SAFEPOINT, a pea layer's back-edge, too). WFE halts the CPU on QEMU raspi2b
         ;; with no wake event, causing 0% CPU hang in polling loops.  So it is
         ;; nothing at all (a NOP with MODUS_ARM32_NOPS=1).
         (when *arm32-keep-nops* (arm32-nop buf)))

        (#.+op-atomic-xchg+
         (let ((vd (vreg 0)))
           (with-src2 (pa (vreg 1) +arm-r12+) (ps (vreg 2) +arm-lr+)
             (if *arm32-v7*
                 ;; ARMv7: LDREX/STREX loop (proper exclusive monitor)
                 (let ((loop-label (mvm-make-label)))
                   (arm32-emit-label buf loop-label)
                   (arm32-ldrex buf +arm-r12+ pa)             ; r12 = old value at [pa]
                   (arm32-strex buf +arm-r3+ ps pa)           ; try store, r3 = status
                   (arm32-cmp-imm buf +arm-r3+ 0 0)          ; success?
                   (arm32-b-cond buf +arm-cc-ne+ loop-label)  ; retry if failed
                   (arm32-store-vreg buf +arm-r12+ vd))
                 ;; ARMv5: SWP (atomic swap)
                 (progn
                   (arm32-swp buf +arm-r12+ ps pa)
                   (arm32-store-vreg buf +arm-r12+ vd))))))

        ;;; --- System / Platform ---

        (#.+op-io-read+
         ;; (io-read Vd port width)
         (let ((vd (vreg 0))
               (port (vreg 1))
               (width (vreg 2)))
           (arm32-load-imm32 buf +arm-r12+ port)
           (ecase width
             (0 (arm32-ldrb buf +arm-lr+ +arm-r12+ 0))
             (1 (arm32-ldrh buf +arm-lr+ +arm-r12+ 0))
             (2 (arm32-ldr buf +arm-lr+ +arm-r12+ 0))
             (3 (arm32-ldr buf +arm-lr+ +arm-r12+ 0)))
           (arm32-store-vreg buf +arm-lr+ vd)))

        (#.+op-io-write+
         ;; (io-write port Vs width)
         (let ((port (vreg 0))
               (width (vreg 2)))
           (with-src (ps (vreg 1) +arm-lr+)
             (arm32-load-imm32 buf +arm-r12+ port)
             (ecase width
               (0 (arm32-strb buf ps +arm-r12+ 0))
               (1 (arm32-strh buf ps +arm-r12+ 0))
               (2 (arm32-str buf ps +arm-r12+ 0))
               (3 (arm32-str buf ps +arm-r12+ 0))))))

        (#.+op-halt+
         ;; B . (infinite loop)
         ;; ARM32 B with offset -2 instruction units = branch to self
         ;; offset field = 0xFFFFFE (signed -2)
         (arm32-emit buf (logior (ash +arm-cc-al+ 28)
                                 (ash #b101 25)
                                 (logand -2 #xFFFFFF))))

        (#.+op-cli+
         ;; MRS r12, CPSR; ORR r12, r12, #0xC0; MSR CPSR_c, r12
         (arm32-mrs buf +arm-r12+)
         (arm32-orr-imm buf +arm-r12+ +arm-r12+ 0 #xC0)
         (arm32-msr-c buf +arm-r12+))

        (#.+op-sti+
         ;; MRS r12, CPSR; BIC r12, r12, #0xC0; MSR CPSR_c, r12
         (arm32-mrs buf +arm-r12+)
         (arm32-bic-imm buf +arm-r12+ +arm-r12+ 0 #xC0)
         (arm32-msr-c buf +arm-r12+))

        (#.+op-percpu-ref+
         ;; No TPIDR on ARMv5. Use fixed location approach.
         ;; For now: LDR from a fixed base address
         (let ((vd (vreg 0))
               (offset (vreg 1)))
           ;; Use zero-based per-CPU area (single-core on versatilepb)
           (arm32-load-imm32 buf +arm-r12+ offset)
           (arm32-ldr buf +arm-r12+ +arm-r12+ 0)
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-percpu-set+
         (let ((offset (vreg 0)))
           (with-src (ps (vreg 1) +arm-lr+)
             (arm32-load-imm32 buf +arm-r12+ offset)
             (arm32-str buf ps +arm-r12+ 0))))

        ;; ---- W32 (docs/w32.md): see ARM32-TRANSLATE-W32 ----
        ((#.+op-w32-li+ #.+op-w32-add+ #.+op-w32-sub+ #.+op-w32-mul+ #.+op-w32-mulhu+
          #.+op-w32-and+ #.+op-w32-or+ #.+op-w32-xor+ #.+op-w32-not+
          #.+op-w32-shl+ #.+op-w32-shr+ #.+op-w32-sar+ #.+op-w32-rotl+
          #.+op-w32-ltu+ #.+op-w32-lts+ #.+op-w32-eq+ #.+op-w32-from-fix+
          #.+op-w32-hi16+ #.+op-w32-lo16+ #.+op-w32-join+ #.+op-w32-load+ #.+op-w32-store+)
         (arm32-translate-w32 buf opcode (vreg 0) (vreg 1) (vreg 2)))

        (#.+op-mul26lo+
         ;; (mul26lo Vd Va Vb) — low 26 bits of untag(Va)*untag(Vb), tagged
         ;; Uses UMULL for 32x32→64 unsigned multiply, extracts low 26 bits.
         ;; Needs 3 scratch regs: r12, lr, r4 (saved/restored via PUSH/POP).
         (let ((vd (vreg 0))
               (va (vreg 1))
               (vb (vreg 2)))
           ;; Save r4 (may hold V4)
           (arm32-push buf (ash 1 4))   ; PUSH {r4}
           ;; Load Va → r12, Vb → r4
           (arm32-load-vreg buf +arm-r12+ va)
           (arm32-load-vreg buf 4 vb)   ; r4
           ;; Untag both
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-asr-imm buf 4 4 1)    ; ASR r4, r4, #1
           ;; UMULL lr, r12, r4, r12 → r12:lr = r4 * r12
           ;; Constraints: RdLo(lr)!=Rm(r4) ✓, RdHi(r12)!=Rm(r4) ✓
           (arm32-umull buf +arm-lr+ +arm-r12+ 4 +arm-r12+)
           ;; Extract low 26 bits: BIC lr, lr, #0xFC000000
           ;; 0xFC000000 = 0xFC ROR 8, rotate=4, imm8=0xFC
           (arm32-bic-imm buf +arm-lr+ +arm-lr+ 4 #xFC)
           ;; Re-tag: LSL r12, lr, #1
           (arm32-lsl-imm buf +arm-r12+ +arm-lr+ 1)
           ;; Restore r4
           (arm32-pop buf (ash 1 4))    ; POP {r4}
           ;; Store result
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-mul26hi+
         ;; (mul26hi Vd Va Vb) — bits 26+ of untag(Va)*untag(Vb), tagged
         ;; UMULL then extract (RdHi << 6) | (RdLo >> 26).
         (let ((vd (vreg 0))
               (va (vreg 1))
               (vb (vreg 2)))
           ;; Save r4
           (arm32-push buf (ash 1 4))   ; PUSH {r4}
           ;; Load Va → r12, Vb → r4
           (arm32-load-vreg buf +arm-r12+ va)
           (arm32-load-vreg buf 4 vb)   ; r4
           ;; Untag both
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-asr-imm buf 4 4 1)    ; ASR r4, r4, #1
           ;; UMULL lr, r12, r4, r12 → r12:lr = r4 * r12
           (arm32-umull buf +arm-lr+ +arm-r12+ 4 +arm-r12+)
           ;; Extract bits 26+: (r12 << 6) | (lr >> 26)
           (arm32-lsr-imm buf +arm-lr+ +arm-lr+ 26)
           ;; ORR lr, lr, r12, LSL #6
           (arm32-dp-reg buf +arm-dp-orr+ +arm-lr+ +arm-lr+ +arm-r12+
                         :shift-type +arm-shift-lsl+ :shift-amt 6)
           ;; Re-tag: LSL r12, lr, #1
           (arm32-lsl-imm buf +arm-r12+ +arm-lr+ 1)
           ;; Restore r4
           (arm32-pop buf (ash 1 4))    ; POP {r4}
           ;; Store result
           (arm32-store-vreg buf +arm-r12+ vd)))

        ;;; --- Byte vectors and strings ---
        ;; Tag 2 and a 4-byte header, so the payload starts at obj - 2 + 4 =
        ;; obj + 2 -- the same +2 the existing :aref uses.  R12 and LR are the
        ;; translator scratch (LR is saved by the prologue, which is why the
        ;; existing :alloc-array already uses it here).
        (#.+op-fsqrt+
         ;; (fsqrt Vd Vs): VSQRT.F64 D0, D0 of the payload, boxed as a DOUBLE.
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))
           (arm32-float-unbox buf +arm-lr+ 0)
           (arm32-emit buf #xEEB10BC0)                ; VSQRT.F64 D0, D0
           (arm32-float-box buf 0 #x460)
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-fround32+
         ;; (fround32 Vd Vs): the double payload rounded to single precision,
         ;; boxed as a SINGLE-FLOAT (#x464).  VCVT.F32.F64 S2, D0 then
         ;; VCVT.F64.F32 D0, S2 -- x64's CVTSD2SS/CVTSS2SD.
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))
           (arm32-float-unbox buf +arm-lr+ 0)
           (arm32-emit buf #xEEB71BC0)                ; VCVT.F32.F64 S2, D0
           (arm32-emit buf #xEEB70AC1)                ; VCVT.F64.F32 D0, S2
           (arm32-float-box buf 0 #x464)
           (arm32-store-vreg buf +arm-r12+ vd)))

        ;; ---- Packed single-float vectors (subtag #x12) ----
        ;; Header (N << 8) | #x12, N 4-byte lanes at +4: lane i at
        ;; tagged + 4i - 5.  The collector's #x12 rule sizes it (4N + 4).
        ;; :f32-ref/:f32-set never reach a 30-bit tower (COMPILE-F32-REF
        ;; expands them into byte reads and generic arithmetic).
        (#.+op-alloc-f32+
         (arm32-emit-alloc-mark buf 1 (cons :f32 (vreg 1)))   ; FIRST: clobbers r12/LR
         (let ((vd (vreg 0)) (zl (mvm-make-label)) (zd (mvm-make-label)))
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)     ; N
           (arm32-mov buf +arm-lr+ +arm-r12+)
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 8)
           (arm32-orr-imm buf +arm-r12+ +arm-r12+ 0 #x12)
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)
           (arm32-store-vreg buf +arm-r12+ vd)
           ;; end = VA + align16(4N + 4); ZERO the lanes (a new vector reads
           ;; 0.0f0), walking VA itself up to the end, which is the new VA.
           (arm32-lsl-imm buf +arm-lr+ +arm-lr+ 2)
           (arm32-add-imm buf +arm-lr+ +arm-lr+ 0 19)
           (arm32-bic-imm buf +arm-lr+ +arm-lr+ 0 15)
           (arm32-add buf +arm-lr+ +arm-r9+ +arm-lr+)
           (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 4)
           (arm32-mov-imm buf +arm-r12+ 0 0)
           (arm32-emit-label buf zl)
           (arm32-cmp buf +arm-r9+ +arm-lr+)
           (arm32-b-cond buf +arm-cc-cs+ zd)
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 4)
           (arm32-b buf zl)
           (arm32-emit-label buf zd)
           (arm32-mov buf +arm-r9+ +arm-lr+)))

        (#.+op-f32-load+
         ;; (f32-load Vd Varr Vidx): lane -> VCVT.F64.F32 -> fresh boxed single.
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-r12+ (vreg 2))            ; tagged idx = 2i
           (arm32-load-vreg buf +arm-lr+ (vreg 1))
           (arm32-dp-reg buf +arm-dp-add+ +arm-r12+ +arm-lr+ +arm-r12+
                         :shift-type +arm-shift-lsl+ :shift-amt 1)   ; arr + 4i
           (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 5)
           (arm32-emit buf (logior #xED901A00 (ash +arm-r12+ 16)))  ; VLDR S2,[r12]
           (arm32-emit buf #xEEB70AC1)                         ; VCVT.F64.F32 D0, S2
           (arm32-float-box buf 0 #x464)
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-f32-store+
         ;; (f32-store Varr Vidx Vval): payload -> VCVT.F32.F64 (RNE) -> lane.
         ;; Unbox FIRST (it uses r12), then form the lane address in r12.
         (progn
           (arm32-load-vreg buf +arm-lr+ (vreg 2))
           (arm32-float-unbox buf +arm-lr+ 0)
           (arm32-emit buf #xEEB71BC0)                         ; VCVT.F32.F64 S2, D0
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-load-vreg buf +arm-lr+ (vreg 0))
           (arm32-dp-reg buf +arm-dp-add+ +arm-r12+ +arm-lr+ +arm-r12+
                         :shift-type +arm-shift-lsl+ :shift-amt 1)
           (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 5)
           (arm32-emit buf (logior #xED801A00 (ash +arm-r12+ 16)))))  ; VSTR S2,[r12]

        (#.+op-alloc-u8+
         (arm32-emit-alloc-mark buf 1 (cons :u8 (vreg 1)))   ; FIRST: clobbers r12/LR
         (let ((vd (vreg 0))
               (vcount (vreg 1)))
           (arm32-load-vreg buf +arm-r12+ vcount)
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)     ; N = count >> 1
           (arm32-mov buf +arm-lr+ +arm-r12+)            ; keep N
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 8)
           (arm32-orr-imm buf +arm-r12+ +arm-r12+ 0 #x11)  ; u8-vector subtag
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)    ; result = VA | 2
           (arm32-store-vreg buf +arm-r12+ vd)
           ;; bytes = align16(N + 4)
           (arm32-add-imm buf +arm-lr+ +arm-lr+ 0 19)    ; N + 4 + 15
           (arm32-bic-imm buf +arm-lr+ +arm-lr+ 0 15)
           (arm32-emit-alloc-zero-tail buf)))

        (#.+op-alloc-string+
         (arm32-emit-alloc-mark buf 1 (cons :words (vreg 1)))   ; FIRST: clobbers r12/LR
         ;; One character CODE per WORD; count already UNTAGGED.
         (let ((vd (vreg 0))
               (vcount (vreg 1)))
           (arm32-load-vreg buf +arm-r12+ vcount)
           (arm32-mov buf +arm-lr+ +arm-r12+)
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 8)
           (arm32-orr-imm buf +arm-r12+ +arm-r12+ 0 #x31)  ; string subtag
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)
           (arm32-store-vreg buf +arm-r12+ vd)
           ;; bytes = align16((count + 1) * 4)
           (arm32-add-imm buf +arm-lr+ +arm-lr+ 0 1)
           (arm32-lsl-imm buf +arm-lr+ +arm-lr+ 2)
           (arm32-add-imm buf +arm-lr+ +arm-lr+ 0 15)
           (arm32-bic-imm buf +arm-lr+ +arm-lr+ 0 15)
           (arm32-add buf +arm-r9+ +arm-r9+ +arm-lr+)))

        (#.+op-u8-ref+
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-r12+ (vreg 2))      ; idx (tagged)
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-load-vreg buf +arm-lr+ (vreg 1))       ; arr
           (arm32-add buf +arm-r12+ +arm-r12+ +arm-lr+)
           (arm32-ldrb buf +arm-r12+ +arm-r12+ (- 4 +arm32-object-tag+))
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)     ; tag as fixnum
           (arm32-store-vreg buf +arm-r12+ vd)))

        (#.+op-u8-set+
         ;; (u8-set Varr Vidx Vval) — Vidx and Vval both TAGGED.  The value is
         ;; parked on the stack while R12/LR build the address, the same way
         ;; the existing :aset does it.
         (progn
           (arm32-load-vreg buf +arm-r12+ (vreg 2))      ; value (tagged)
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-str-pre buf +arm-r12+ +arm-sp+ -4)
           (arm32-load-vreg buf +arm-r12+ (vreg 1))      ; idx (tagged)
           (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-load-vreg buf +arm-lr+ (vreg 0))       ; arr
           (arm32-add buf +arm-r12+ +arm-r12+ +arm-lr+)
           (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4)      ; value back
           (arm32-strb buf +arm-lr+ +arm-r12+ (- 4 +arm32-object-tag+))))

        ;;; --- System area pointers ---
        ;; One-slot object, subtag #x16: header (1<<8)|#x16 then the raw
        ;; address.  Tag 2 and a 4-byte header, so the slot reads at obj + 2.
        (#.+op-sap-new+
         (arm32-emit-alloc-mark buf 1 16)   ; FIRST: clobbers r12/LR
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-lr+ (vreg 1))       ; payload first
           (arm32-load-imm32 buf +arm-r12+ #x116)
           (arm32-str buf +arm-r12+ +arm-r9+ 0)
           (arm32-str buf +arm-lr+ +arm-r9+ 4)
           (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 +arm32-object-tag+)
           (arm32-store-vreg buf +arm-r12+ vd)
           (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 16)))

        (#.+op-sap-addr+
         ;; Raw address out, TAGGED as a fixnum (as on x64/i386).
         (let ((vd (vreg 0)))
           (arm32-load-vreg buf +arm-r12+ (vreg 1))
           (arm32-ldr buf +arm-r12+ +arm-r12+ (- 4 +arm32-object-tag+)) ; slot 0
           (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)
           (arm32-store-vreg buf +arm-r12+ vd)))

        ;;; --- Calling-convention slots ---
        ;; nargs is stored RAW; :get-nargs tags it (<<1) on the way out.
        (#.+op-set-nargs+
         (when (arm32-stub-stores-p)
           (arm32-bl buf (arm32-const-store-stub (arm32-nargs-addr) (logand (vreg 0) #xFF)))
           (return-from arm32-translate-insn nil))
         (let ((n (logand (vreg 0) #xFF)))
           (arm32-load-imm32 buf +arm-r12+ n)
           (arm32-emit-store-abs buf +arm-r12+ (arm32-nargs-addr))))

        (#.+op-get-nargs+
         (let* ((vd (vreg 0))
                (pd (or (arm32-phys-reg vd) +arm-r12+)))
           (arm32-emit-load-abs buf pd (arm32-nargs-addr))
           (arm32-lsl-imm buf pd pd 1)          ; tag as fixnum
           (unless (arm32-phys-reg vd)
             (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd)))))

        (#.+op-set-cenv+
         (let* ((vs (vreg 0))
                (ps (arm32-phys-reg vs)))
           (unless ps
             (arm32-ldr buf +arm-r12+ +arm-r11+ (arm32-spill-offset vs))
             (setf ps +arm-r12+))
           (arm32-emit-store-abs buf ps (arm32-cenv-addr))))

        (#.+op-get-cenv+
         (let* ((vd (vreg 0))
                (pd (or (arm32-phys-reg vd) +arm-r12+)))
           (arm32-emit-load-abs buf pd (arm32-cenv-addr))
           (unless (arm32-phys-reg vd)
             (arm32-str buf +arm-r12+ +arm-r11+ (arm32-spill-offset vd)))))

        (#.+op-set-mv-count+
         (when (arm32-stub-stores-p)
           (arm32-bl buf (arm32-const-store-stub (arm32-mvcount-addr) (ash (vreg 0) 1)))
           (return-from arm32-translate-insn nil))
         (let ((tagged (ash (vreg 0) 1)))
           (arm32-load-imm32 buf +arm-r12+ tagged)
           (arm32-emit-store-abs buf +arm-r12+ (arm32-mvcount-addr))))

        (otherwise
         ;; Unknown opcode: TRAP, with the opcode in the instruction.
         ;;
         ;; This used to be a SILENT NOP, the only translator where a gap was
         ;; not loud: an unimplemented opcode left its destination holding
         ;; whatever was there before, so the failure surfaced later and
         ;; elsewhere as a wrong value -- which is how arm32's doubles "worked"
         ;; and answered 48 and 1.  Now it is UDF #opcode: the permanently
         ;; undefined encoding, whose 16-bit immediate (imm12:imm4) carries the
         ;; MVM opcode, so a stopped machine names the gap, as riscv's
         ;; `li a7,op; ebreak', ppc's tw and 68k's ILLEGAL already do.  The build
         ;; also records it (arm32-unimplemented-report).
         (progn
           (pushnew opcode *arm32-unimpl-opcodes*)
           (arm32-emit buf (logior #xE7F000F0
                                   (ash (logand (ash opcode -4) #xFFF) 8)
                                   (logand opcode #xF)))))))))

;;; ============================================================
;;; W32: native 32-bit words (docs/w32.md, spec 4.4)
;;; ============================================================
;;; A W32 operand is the raw word in a 32-bit register, so every op is one or
;;; two ARM instructions.  Scratch: r12 and lr (ARM32-RESOLVE-SRC loads a
;;; spilled vreg into the scratch it is given); results go through r12.  The
;;; two multiplies take a third register by PUSHing r4, as MUL26LO/HI do, so
;;; MUL's and UMULL's destinations never overlap a source on any architecture
;;; version (pre-v6 forbids it).  Shift counts are 0..31 (the compiler
;;; guarantees it); a count of 0 is a MOV, because LSR/ASR #0 encode #32 and
;;; ROR #0 encodes RRX.
(defun arm32-translate-w32 (buf op o0 o1 o2)
  ;; RD: where the result is made (ARM32-DEST-REG), r12 for the ops that write it before they have
  ;; read both operands or need it as a scratch
  (let* ((r12 +arm-r12+) (lr +arm-lr+)
         (rd (if (or (= op +op-w32-mul+) (= op +op-w32-mulhu+)
                     (and (= op +op-w32-join+) (eql (arm32-phys-reg o0) (arm32-phys-reg o2))))
                 r12
                 (arm32-dest-reg o0))))
    (flet ((done () (arm32-store-vreg buf rd o0)))
      (cond
        ((= op +op-w32-li+)
         (arm32-load-imm32 buf rd o1) (done))
        ((= op +op-w32-load+)
         (let ((pa (arm32-resolve-src buf o1 r12)))
           (arm32-ldr buf rd pa o2) (done)))
        ((= op +op-w32-store+)
         ;; (w32-store Vaddr Vs off), Vaddr a RAW address
         (let ((pa (arm32-resolve-src buf o0 r12)) (pb (arm32-resolve-src buf o1 lr)))
           (arm32-str buf pb pa o2)))
        ((or (= op +op-w32-mul+) (= op +op-w32-mulhu+))
         (arm32-push buf (ash 1 4))                      ; PUSH {r4}
         (arm32-load-vreg buf r12 o1)
         (arm32-load-vreg buf 4 o2)
         (if (= op +op-w32-mul+)
             (arm32-mul buf lr 4 r12)                    ; lr = r4 * r12
             (arm32-umull buf lr r12 4 r12))             ; r12:lr = r4 * r12
         (when (= op +op-w32-mul+) (arm32-mov buf r12 lr))
         (arm32-pop buf (ash 1 4))                       ; POP {r4}
         (done))
        ((or (= op +op-w32-shl+) (= op +op-w32-shr+) (= op +op-w32-sar+)
             (= op +op-w32-rotl+))
         (let ((pa (arm32-resolve-src buf o1 r12)) (n o2))
           (cond ((= n 0) (arm32-mov buf rd pa))
                 ((= op +op-w32-shl+) (arm32-lsl-imm buf rd pa n))
                 ((= op +op-w32-shr+) (arm32-lsr-imm buf rd pa n))
                 ((= op +op-w32-sar+) (arm32-asr-imm buf rd pa n))
                 (t (arm32-dp-reg buf +arm-dp-mov+ rd 0 pa      ; ROR #(32-n)
                                  :shift-type +arm-shift-ror+ :shift-amt (- 32 n))))
           (done)))
        ((or (= op +op-w32-not+) (= op +op-w32-from-fix+)
             (= op +op-w32-hi16+) (= op +op-w32-lo16+))
         (let ((pa (arm32-resolve-src buf o1 r12)))
           (cond ((= op +op-w32-not+)      (arm32-mvn buf rd pa))
                 ((= op +op-w32-from-fix+) (arm32-asr-imm buf rd pa 1))       ; untag
                 ((= op +op-w32-hi16+)     (arm32-lsr-imm buf rd pa 16)
                                           (arm32-lsl-imm buf rd rd 1))      ; tag
                 (t                        (arm32-lsl-imm buf rd pa 16)       ; lo16:
                                           (arm32-lsr-imm buf rd rd 15)))    ; lo<<1
           (done)))
        ((= op +op-w32-join+)
         ;; o1, o2 tagged fixnums 0..65535: (hi<<1)<<15 | (lo<<1)>>1
         (let ((pa (arm32-resolve-src buf o1 r12)))
           (arm32-lsl-imm buf rd pa 15)
           (let ((pb (arm32-resolve-src buf o2 lr)))
             (arm32-dp-reg buf +arm-dp-orr+ rd rd pb
                           :shift-type +arm-shift-lsr+ :shift-amt 1)))
         (done))
        ((or (= op +op-w32-ltu+) (= op +op-w32-lts+) (= op +op-w32-eq+))
         (let ((pa (arm32-resolve-src buf o1 r12)) (pb (arm32-resolve-src buf o2 lr)))
           (arm32-cmp buf pa pb)
           (arm32-mov-imm buf rd 0 0)                   ; MOV does not set flags
           (arm32-mov-imm-cond buf (cond ((= op +op-w32-ltu+) +arm-cc-cc+)
                                         ((= op +op-w32-lts+) +arm-cc-lt+)
                                         (t +arm-cc-eq+))
                               rd 0 2)                  ; tagged 1
           (done)))
        (t
         (let ((pa (arm32-resolve-src buf o1 r12)) (pb (arm32-resolve-src buf o2 lr)))
           (cond ((= op +op-w32-add+) (arm32-add buf rd pa pb))
                 ((= op +op-w32-sub+) (arm32-sub buf rd pa pb))
                 ((= op +op-w32-and+) (arm32-and-r buf rd pa pb))
                 ((= op +op-w32-or+)  (arm32-orr buf rd pa pb))
                 (t                   (arm32-eor buf rd pa pb)))         ; xor
           (done)))))))

;;; ============================================================
;;; Main Translation Entry Point
;;; ============================================================

(defvar *arm32-unimpl-opcodes* nil
  "MVM opcodes that reached the unknown-opcode arm during the last translation.
   Each became a UDF that traps at run time; this list lets the build say so
   first.")

(defun arm32-unimplemented-report ()
  "Print, and return, the opcodes the last arm32 translation had no arm for."
  (when *arm32-unimpl-opcodes*
    (format t "~&  *** arm32 translator gaps (UDF emitted; #x1xxxx = trap xxxx): ~{#x~2,'0X~^ ~} ***~%"
            (sort (copy-list *arm32-unimpl-opcodes*) #'<)))
  *arm32-unimpl-opcodes*)

;;; ============================================================
;;; Hosted traps: longjmp body, signal handlers, clock, exec pages
;;; ============================================================

(defun arm32-emit-longjmp-to-armed (buf no-handler-fn)
  "Unwind to the innermost armed handler-case with r0 = T: TRAP #x0511's body,
   shared with the signal handler #x0520 installs.  Word 0 of the jmpbuf == 0
   is the \"nothing armed\" sentinel; NO-HANDLER-FN emits what happens then.
   Copies the jmpbuf aside, pops the handler stack,
   restores sp/fp/r4-r7 and jumps to the resume IP."
  (let ((nohandler (mvm-make-label)))
    (arm32-load-imm32 buf +arm-r12+ (arm32-jmpbuf-addr))
    (arm32-ldr buf +arm-lr+ +arm-r12+ 0)
    (arm32-cmp-imm buf +arm-lr+ 0 0)
    (arm32-b-cond buf +arm-cc-eq+ nohandler)
    (arm32-load-imm32 buf +arm-r1+ (arm32-lj-scratch-addr))
    (arm32-emit-copy-words buf +arm-r12+ +arm-r1+)
    (arm32-emit-handler-pop buf)
    (arm32-load-imm32 buf +arm-r12+ (arm32-lj-scratch-addr))
    (loop for r in (list +arm-r4+ +arm-r5+ +arm-r6+ +arm-r7+)
          for i from 3
          do (arm32-ldr buf r +arm-r12+ (* 4 i)))
    (arm32-ldr buf +arm-lr+ +arm-r12+ 8)
    (arm32-ldr buf +arm-r11+ +arm-r12+ 4)
    (arm32-ldr buf +arm-sp+ +arm-r12+ 0)
    (arm32-load-imm32 buf +arm-r0+ #xDEAD1009)     ; second return: T
    (arm32-bx buf +arm-lr+)
    (arm32-emit-label buf nohandler)
    (funcall no-handler-fn)))

(defun arm32-emit-install-signal-handlers (buf)
  "TRAP #x0520, hosted: SIGSEGV/SIGBUS/SIGFPE/SIGILL longjmp into the innermost
   handler-case, as on x64, aarch64, i386 and riscv; nothing armed ->
   exit_group(139).  The stub records the signal at #x10000CB0 for
   %TAKE-PENDING-FAULT (the handler-case dispatch builds the condition), and
   unblocks the four signals with rt_sigprocmask before leaving -- the handler
   never returns through sigreturn, and qemu-riscv64 was measured keeping the
   signal blocked despite SA_NODEFER.  rt_sigaction (174) takes ARM's old-style
   struct { handler; flags; restorer; mask[8] } with SA_SIGINFO|SA_NODEFER|
   SA_RESTORER; the restorer is rt_sigreturn (173), reached only if a handler
   ever returned."
  (let ((stub (mvm-make-label)) (restorer (mvm-make-label)) (past (mvm-make-label))
        (saved (logior (ash 1 +arm-r0+) (ash 1 +arm-r1+) (ash 1 +arm-r2+)
                       (ash 1 +arm-r3+) (ash 1 +arm-r7+) (ash 1 +arm-lr+))))
    (arm32-b buf past)
    ;; ---- the handler: r0 = signum (never returns) ----
    (arm32-emit-label buf stub)
    (arm32-load-imm32 buf +arm-r12+ #x10000CB0)
    (arm32-str buf +arm-r0+ +arm-r12+ 0)
    (arm32-sub-imm buf +arm-sp+ +arm-sp+ 0 8)
    (arm32-load-imm32 buf +arm-r12+ #x4C8)             ; SEGV|BUS|FPE|ILL bits
    (arm32-str buf +arm-r12+ +arm-sp+ 0)
    (arm32-mov-imm buf +arm-r12+ 0 0)
    (arm32-str buf +arm-r12+ +arm-sp+ 4)
    (arm32-mov-imm buf +arm-r0+ 0 1)                   ; SIG_UNBLOCK
    (arm32-mov buf +arm-r1+ +arm-sp+)
    (arm32-mov-imm buf +arm-r2+ 0 0)
    (arm32-mov-imm buf +arm-r3+ 0 8)
    (arm32-load-imm32 buf +arm-r7+ 175)                ; rt_sigprocmask
    (arm32-svc buf)
    (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 8)
    (arm32-emit-longjmp-to-armed
     buf (lambda () (arm32-emit-uncaught-fault-report buf)))
    ;; ---- sa_restorer ----
    (arm32-emit-label buf restorer)
    (arm32-load-imm32 buf +arm-r7+ 173)                ; rt_sigreturn
    (arm32-svc buf)
    ;; ---- install ----
    (arm32-emit-label buf past)
    (arm32-push buf saved)
    (arm32-sub-imm buf +arm-sp+ +arm-sp+ 0 24)
    (arm32-emit-pcrel-addr buf +arm-r12+ stub)
    (arm32-str buf +arm-r12+ +arm-sp+ 0)               ; sa_handler
    (arm32-load-imm32 buf +arm-r12+ #x44000004)
    (arm32-str buf +arm-r12+ +arm-sp+ 4)               ; sa_flags
    (arm32-emit-pcrel-addr buf +arm-r12+ restorer)
    (arm32-str buf +arm-r12+ +arm-sp+ 8)               ; sa_restorer
    (arm32-mov-imm buf +arm-r12+ 0 0)
    (arm32-str buf +arm-r12+ +arm-sp+ 12)              ; sa_mask
    (arm32-str buf +arm-r12+ +arm-sp+ 16)
    (dolist (sig '(11 7 8 4))
      (arm32-mov-imm buf +arm-r0+ 0 sig)
      (arm32-mov buf +arm-r1+ +arm-sp+)
      (arm32-mov-imm buf +arm-r2+ 0 0)
      (arm32-mov-imm buf +arm-r3+ 0 8)
      (arm32-load-imm32 buf +arm-r7+ 174)              ; rt_sigaction
      (arm32-svc buf))
    (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 24)
    (arm32-pop buf saved)))

(defun arm32-emit-rdtsc (buf)
  "TRAP #x0310, hosted: MILLISECONDS SINCE THE FIRST READ, TAGGED, in r0; rate
   1000 Hz (#x0311).  clock_gettime(CLOCK_MONOTONIC) (263, 32-bit timespec).  A
   30-bit fixnum holds 12.4 days of this and no absolute counter at all -- the
   RV32 and i386 answer.  The first read's seconds are kept tagged, +1 so 0
   means unset, at #x10000FB8.  r1-r3 and r7 are saved: this is not a call."
  (let ((have (mvm-make-label))
        (saved (logior (ash 1 +arm-r1+) (ash 1 +arm-r2+) (ash 1 +arm-r3+) (ash 1 +arm-r7+))))
    (arm32-push buf saved)
    (arm32-sub-imm buf +arm-sp+ +arm-sp+ 0 8)
    (arm32-mov-imm buf +arm-r0+ 0 1)                   ; CLOCK_MONOTONIC
    (arm32-mov buf +arm-r1+ +arm-sp+)
    (arm32-load-imm32 buf +arm-r7+ 263)
    (arm32-svc buf)
    (arm32-ldr buf +arm-r1+ +arm-sp+ 0)                ; tv_sec
    (arm32-ldr buf +arm-r2+ +arm-sp+ 4)                ; tv_nsec
    (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 8)
    (arm32-load-imm32 buf +arm-r12+ #x10000FB8)
    (arm32-ldr buf +arm-r3+ +arm-r12+ 0)
    (arm32-cmp-imm buf +arm-r3+ 0 0)
    (arm32-b-cond buf +arm-cc-ne+ have)
    (arm32-add-imm buf +arm-r3+ +arm-r1+ 0 1)
    (arm32-lsl-imm buf +arm-r3+ +arm-r3+ 1)
    (arm32-str buf +arm-r3+ +arm-r12+ 0)
    (arm32-emit-label buf have)
    (arm32-asr-imm buf +arm-r3+ +arm-r3+ 1)
    (arm32-sub-imm buf +arm-r3+ +arm-r3+ 0 1)          ; epoch seconds
    (arm32-sub buf +arm-r1+ +arm-r1+ +arm-r3+)         ; elapsed seconds
    (arm32-load-imm32 buf +arm-lr+ 1000)
    (arm32-mul buf +arm-r3+ +arm-r1+ +arm-lr+)         ; * 1000
    (arm32-load-imm32 buf +arm-lr+ 1000000)
    (arm32-udiv buf +arm-r2+ +arm-r2+ +arm-lr+)        ; ns -> ms
    (arm32-add buf +arm-r0+ +arm-r3+ +arm-r2+)
    (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 1)
    (arm32-pop buf saved)))

(defun arm32-emit-mmap-exec (buf &optional (prot 7) (flags #x22))
  "TRAP #x0531, hosted: %MMAP-EXEC-PAGE size -> mmap2(NULL, size, RWX,
   PRIVATE|ANON, -1, 0), address TAGGED in r0 (negative errno on failure).  An
   address at or above 2^30 has no fixnum here, so that mapping is given back
   (munmap 91) and -ENOMEM returned rather than a wrapped address."
  (let ((ok (mvm-make-label))
        (saved (logior (ash 1 +arm-r1+) (ash 1 +arm-r2+) (ash 1 +arm-r3+)
                       (ash 1 +arm-r4+) (ash 1 +arm-r5+) (ash 1 +arm-r7+))))
    (arm32-push buf saved)
    (arm32-asr-imm buf +arm-r1+ +arm-r0+ 1)            ; size
    (arm32-mov-imm buf +arm-r0+ 0 0)
    (arm32-mov-imm buf +arm-r2+ 0 prot)                ; RWX (#x0504: RW)
    (arm32-mov-imm buf +arm-r3+ 0 flags)               ; PRIVATE|ANON (#x0504: SHARED)
    (arm32-load-imm32 buf +arm-r4+ #xFFFFFFFF)         ; fd -1
    (arm32-mov-imm buf +arm-r5+ 0 0)
    (arm32-load-imm32 buf +arm-r7+ +arm-linux-sys-mmap2+)
    (arm32-svc buf)
    (arm32-lsl-imm buf +arm-r12+ +arm-r0+ 1)
    (arm32-dp-reg buf +arm-dp-cmp+ 0 +arm-r0+ +arm-r12+ :s 1
                  :shift-type +arm-shift-asr+ :shift-amt 1)
    (arm32-b-cond buf +arm-cc-eq+ ok)
    (arm32-load-imm32 buf +arm-r7+ 91)                 ; munmap(r0, r1)
    (arm32-svc buf)
    (arm32-load-imm32 buf +arm-r12+ #xFFFFFFE8)        ; tagged -ENOMEM
    (arm32-emit-label buf ok)
    (arm32-mov buf +arm-r0+ +arm-r12+)
    (arm32-pop buf saved)))

;;; ============================================================
;;; Checked arithmetic: overflow promotes to a bignum
;;; ============================================================

(defun arm32-genarith-offset (name function-table)
  "Bytecode offset of NAME (GENERIC-ADD / -SUBTRACT / -MULTIPLY) in the module
   being translated, or NIL -- the small ladder images have no generic
   arithmetic, and their checked ops keep wrapping as before."
  (second (find name function-table :key #'first :test #'string-equal)))

(defvar *arm32-stubs-emitted* nil
  "The stub labels already emitted in this translation (a boot-only tail
   splits them in two batches).")

(defvar *arm32-const-store-stubs* nil
  "ARM32-DENSE-P: an alist ((ADDR . VALUE) . label) of the stubs that store a
   constant at a fixed runtime slot -- SET-NARGS and SET-MV-COUNT, ~30,000
   sites a few distinct values cover -- emitted after the collector.")

(defun arm32-const-store-stub (addr value)
  "The label of the stub storing VALUE at ADDR (made on first use).  A site
   is one BL: 4 bytes instead of 12."
  (let ((key (cons addr value)))
    (or (cdr (assoc key *arm32-const-store-stubs* :test #'equal))
        (let ((l (mvm-make-label)))
          (push (cons key l) *arm32-const-store-stubs*)
          l))))

(defvar *arm32-cons-stubs* nil
  "An alist ((CAR-REG . CDR-REG) . label) of CONS entry stubs: a site whose car
   and cdr are both in registers calls one (BL, then the result from r12)
   instead of pushing the cdr and moving the car itself; the stub does that once
   (STR cdr,[sp,#-4]!; MOV r12,car; B the shared CONS routine).  8 bytes a site
   for 12 a register pair.  MODUS_ARM32_CONS_STUBS=0 off.")
(defvar *arm32-cons-stubs-on*
  (not (equal (sb-ext:posix-getenv "MODUS_ARM32_CONS_STUBS") "0")))

(defun arm32-cons-stub (car-reg cdr-reg)
  (let ((key (cons car-reg cdr-reg)))
    (or (cdr (assoc key *arm32-cons-stubs* :test #'equal))
        (let ((l (mvm-make-label)))
          (push (cons key l) *arm32-cons-stubs*)
          l))))

(defvar *arm32-reg-routines* nil
  "An alist (KEY . label) of shared routines specialised to registers, so a
   site is one BL (*ARM32-CONS-STUBS-ON*): (:CONS CAR CDR DEST) -- an entry stub
   (STR cdr; MOV r12,car; B the body for DEST); (:CONS-BODY DEST) -- the CONS
   routine answering in DEST; (:SUBTAG SRC DEST) and (:ARRAY-LEN SRC DEST).")

(defun arm32-reg-routine (key)
  (or (cdr (assoc key *arm32-reg-routines* :test #'equal))
      (let ((l (mvm-make-label)))
        (push (cons key l) *arm32-reg-routines*)
        l)))

(defun arm32-emit-cons-body (buf dest)
  "The shared CONS routine's body: car in r12, cdr pushed, the cons in DEST."
  (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)               ; [sp] ret, [sp+4] cdr
  (arm32-cmp buf +arm-r9+ +arm-r10+)
  (arm32-emit buf (logior (ash +arm-cc-cs+ 28) #x0B000000))   ; BLCS collector
  (arm32-emit-fixup buf *arm32-gc-label* :bl)
  (arm32-str buf +arm-r12+ +arm-r9+ 0)
  (arm32-ldr buf +arm-r12+ +arm-sp+ 4)
  (arm32-str buf +arm-r12+ +arm-r9+ 4)
  (arm32-emit-kind-addr buf +arm-lr+ +arm-r9+)
  (arm32-mov-imm buf +arm-r12+ 0 2)
  (arm32-strb buf +arm-r12+ +arm-lr+ 0)
  (arm32-orr-imm buf dest +arm-r9+ 0 1)
  (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 16)
  (arm32-ldr-post buf +arm-pc+ +arm-sp+ 8))               ; return, drop the cdr

(defun arm32-emit-reg-routine (buf key)
  (ecase (first key)
    (:cons
     (destructuring-bind (car-reg cdr-reg dest) (rest key)
       (arm32-str-pre buf cdr-reg +arm-sp+ -4)
       (arm32-mov buf +arm-r12+ car-reg)
       (arm32-b buf (arm32-reg-routine (list :cons-body dest)))))
    (:cons-body (arm32-emit-cons-body buf (second key)))
    (:subtag
     (destructuring-bind (src dest) (rest key)
       (let ((zero (mvm-make-label)))
         (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
         (arm32-load-imm32 buf +arm-lr+ +t-value+)
         (arm32-cmp buf src +arm-lr+)                       ; T?
         (arm32-b-cond buf +arm-cc-eq+ zero)
         (arm32-and-imm buf +arm-lr+ src 0 #xF)
         (arm32-cmp-imm buf +arm-lr+ 0 +arm32-object-tag+)   ; an object?
         (arm32-b-cond buf +arm-cc-ne+ zero)
         (arm32-ldr buf dest src (- +arm32-object-tag+))
         (arm32-and-imm buf dest dest 0 #xFF)
         (arm32-lsl-imm buf dest dest 1)
         (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4)
         (arm32-emit-label buf zero)
         (arm32-mov-imm buf dest 0 0)
         (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4))))
    (:array-len
     (destructuring-bind (src dest) (rest key)
       (let ((zero (mvm-make-label)))
         (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
         (arm32-load-imm32 buf +arm-lr+ +t-value+)
         (arm32-cmp buf src +arm-lr+)                       ; T?
         (arm32-b-cond buf +arm-cc-eq+ zero)
         (arm32-and-imm buf +arm-lr+ src 0 #xF)
         (arm32-cmp-imm buf +arm-lr+ 0 +arm32-object-tag+)   ; an object?
         (arm32-b-cond buf +arm-cc-ne+ zero)
         (arm32-ldr buf dest src (- +arm32-object-tag+))
         (arm32-lsr-imm buf dest dest 8)
         (arm32-bic-imm buf dest dest 4 #xFF)
         (arm32-lsl-imm buf dest dest 1)
         (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4)
         (arm32-emit-label buf zero)
         (arm32-mov-imm buf dest 0 0)
         (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4))))))

(defun arm32-emit-const-store-stubs (buf)
  ;; a :CONS stub can ask for a :CONS-BODY made after it: loop until none is new
  (loop
    (let ((new (remove-if (lambda (e) (member (cdr e) *arm32-stubs-emitted*))
                          (reverse *arm32-reg-routines*))))
      (unless new (return))
      (dolist (e new)
        (push (cdr e) *arm32-stubs-emitted*)
        (arm32-emit-label buf (cdr e))
        (arm32-emit-reg-routine buf (car e)))))
  (loop for ((car-reg . cdr-reg) . label) in (reverse *arm32-cons-stubs*)
        unless (member label *arm32-stubs-emitted*)
        do (push label *arm32-stubs-emitted*)
           (arm32-emit-label buf label)
           (arm32-str-pre buf cdr-reg +arm-sp+ -4)
           (arm32-mov buf +arm-r12+ car-reg)
           (arm32-b buf *arm32-cons-label*))
  (loop for ((addr . value) . label) in *arm32-const-store-stubs*
        unless (member label *arm32-stubs-emitted*)
        do (push label *arm32-stubs-emitted*)
           (arm32-emit-label buf label)
           (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
           (arm32-load-imm32 buf +arm-r12+ value)
           (let ((off (arm32-abs-base buf +arm-lr+ addr)))
             (arm32-str buf +arm-r12+ +arm-lr+ off))
           (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4)))

(defvar *arm32-genarith-stubs* nil
  "ARM32-DENSE-P: an alist (GENERIC-label . stub-label) of the shared overflow
   stubs this translation needs, emitted after the collector.")

(defun arm32-emit-genarith-stubs (buf)
  "One stub per GENERIC-xxx: VA in r12, VB pushed by the site; the result
   back in r12, VB popped.  The inline slow path's work, once."
  (loop for (gen . stub) in *arm32-genarith-stubs*
        unless (member stub *arm32-stubs-emitted*)
        do (push stub *arm32-stubs-emitted*)
           (arm32-emit-label buf stub)
           (arm32-push buf (logior #x000F (ash 1 +arm-lr+)))   ; r0-r3, lr: 20 bytes
           (arm32-mov buf +arm-r0+ +arm-r12+)
           (arm32-ldr buf +arm-r1+ +arm-sp+ 20)                ; VB, below them
           (arm32-mov-imm buf +arm-r12+ 0 2)
           (arm32-emit-store-abs buf +arm-r12+ (arm32-nargs-addr))
           (arm32-bl buf gen)
           (arm32-mov buf +arm-r12+ +arm-r0+)
           (arm32-pop buf (logior #x000F (ash 1 +arm-lr+)))
           (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 4)           ; VB
           (arm32-bx buf +arm-lr+)))

(defun arm32-emit-genarith-call (buf va vb label)
  "The overflow slow path: GENERIC-xxx(VA, VB) with the result in r12.  An
   arithmetic op is not a call to the compiler, so r0-r3 (V0-V3) are saved
   here; r4-r8/r11 are the callee's to save, r9/r10 are global.  The operands
   are staged in r12/LR first because VA/VB may themselves be r0-r3.
   ARM32-DENSE-P: VB pushed, VA in r12, a BL to the shared stub
   (ARM32-EMIT-GENARITH-STUBS) -- 4 instructions a site instead of 14; the
   pushed VB and the stub's saved r0-r3 are stack roots, as they were."
  (when (arm32-dense-p)
    (let ((stub (or (cdr (assoc label *arm32-genarith-stubs*))
                    (let ((l (mvm-make-label)))
                      (push (cons label l) *arm32-genarith-stubs*)
                      l)))
          (pb (arm32-phys-reg vb)))
      (unless pb
        (arm32-load-vreg buf +arm-lr+ vb)
        (setf pb +arm-lr+))
      (arm32-str-pre buf pb +arm-sp+ -4)
      (arm32-load-vreg buf +arm-r12+ va)
      (arm32-bl buf stub)
      (return-from arm32-emit-genarith-call nil)))
  (arm32-load-vreg buf +arm-r12+ va)
  (arm32-load-vreg buf +arm-lr+ vb)
  (arm32-push buf #x000F)                       ; r0-r3 (keeps 8-alignment)
  (arm32-mov buf +arm-r0+ +arm-r12+)
  (arm32-mov buf +arm-r1+ +arm-lr+)
  (arm32-mov-imm buf +arm-r12+ 0 2)
  (arm32-emit-store-abs buf +arm-r12+ (arm32-nargs-addr))
  (arm32-bl buf label)
  (arm32-mov buf +arm-r12+ +arm-r0+)
  (arm32-pop buf #x000F))

;;; ============================================================
;;; Hosted collector
;;; ============================================================
;;;
;;; A Cheney copying collector in native ARM, the port of translate-riscv's
;;; RV-EMIT-GC-COLLECTOR with ONE layout change: allocation marks are a KIND
;;; BYTE per 16-byte granule (1 = object start, 2 = cons) rather than two bit
;;; maps.  An ARM allocation site has only r12 and LR free, and a bit set is a
;;; read-modify-write that needs three; a byte store needs two:
;;;     lr = K ; ADD lr, lr, r9, LSR #4 ; MOV r12, #kind ; STRB r12, [lr]
;;; where K = KIND-MAP - (HEAP-BASE >> 4).  The map is SIZE/16 bytes past the
;;; heap guard; only native code touches it, so it may sit above 2^29.
;;;
;;; ROOTS: every register (the entry pushes r0-r12 and LR and the stack scan
;;; starts there, so a register holding a pointer is updated in place and
;;; restored updated), the stack up to stack_base, and the whole low block
;;; [#x10000000, heap + alloc-start) -- as on RISC-V.  A conservative root must
;;; name an address in from-space whose kind byte matches its tag (cons tag 1
;;; <-> 2, object tag 9 <-> 1), or it is left alone.
;;;
;;; TO-SPACE IS SPLIT BY SHAPE: objects copied UP from to_start, conses DOWN
;;; from to_end, so the Cheney scan always knows what it is looking at and can
;;; skip leaf payloads.  The mutator then allocates in the gap: VL = the cons
;;; frontier minus +arm32-gc-overshoot-margin+.  Failure is loud: BKPT #xF0
;;; (heap still full after a collection) / #xF1 (to-space overflow).
;;;
;;; Register plan inside the collector:  r4 from_start  r5 from_end
;;; r6 to_start  r7 to_end  r8 object free (up)  r9 cons low (down)
;;; r10/r11 loop cursors.  SCAN (r0 = slot address) uses r1-r3 and r12 only,
;;; preserves r4-r11, and returns with BX LR.

(defvar *arm32-gc-margin-shift*
  (let ((e (sb-ext:posix-getenv "MODUS_ARM32_GC_MARGIN_SHIFT")))
    (cond ((and e (> (length e) 0)) (parse-integer e))
          ((equal (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "nokia105") 4)
          (t 2)))
  "The margin below VL is min(1 MB, space_size >> this): 2, a quarter, everywhere it was.
   The Nokia 105's is 4, a sixteenth: its semispaces are ~224 KB at 1 MB of RAM, where a
   quarter kept 56 KB idle, and the margin only has to cover an UNSIZED check's allocation
   (a cons, a box) -- every array and object allocation is behind a sized check
   (:gc-check-n / -r), which tests VA + its size.  The boot stub's VL uses the same rule.")

(defconstant +arm32-gc-overshoot-margin+ #x100000
  "The MOST kept free below VL: :gc-check tests VA < VL before an allocation
   whose size it does not know.  The collector uses min(this, a quarter of a
   semispace), so a small heap sized at startup is not all margin.")

(defvar *arm32-gc-poison* nil
  "DEBUG: when true, every collection overwrites the semispace it evacuated
   with +ARM32-GC-POISON+, so a pointer the collector failed to update faults
   on its first read instead of silently reading the stale copy -- which
   otherwise stays intact until the next collection reuses that space.  Set by
   build-arm32-cli.lisp from MODUS_ARM32_GC_POISON=1.  Off: byte-identical.")

(defconstant +arm32-gc-poison+ #x00000BA9
  "Tag 9 (an object) at address #xBA0, which is never mapped: as a value it
   faults when dereferenced, as a header it is a nonsense subtag #xA9.")

(defvar *arm32-shared*
  (not (equal (sb-ext:posix-getenv "MODUS_ARM32_SHARED") "0"))
  "The bare CL image emits CONS, OBJ-SUBTAG and ARRAY-LEN as ONE shared routine
   each, after the collector, and CALLs it (translate-i386's MODUS_I386_SHARED,
   the 68k's MODUS_68K_SHARED): the MODUS_ARM32_OP_BYTES census of the shaken
   image had them at 36, 56 and 24 bytes a site over ~56,000 sites, 2.2 MB of
   15.7.  MODUS_ARM32_SHARED=0 builds them inline.")

(defvar *arm32-cons-label* nil
  "Bare CL image + *ARM32-SHARED*: the shared CONS routine (car in r12, cdr
   already stored at [r9+4]; the cons back in r12).")
(defvar *arm32-subtag-label* nil
  "... the shared OBJ-SUBTAG routine (value in r12, tagged subtag or 0 back in r12).")
(defvar *arm32-array-len-label* nil
  "... the shared ARRAY-LEN routine (object in r12, tagged length back in r12).")

(defvar *arm32-exhausted-label* nil
  "The label of the one routine that says an allocation does not fit and stops (on the
   UART of a bare CL image; hosted, exit 137), emitted after the collector -- one copy, not
   one per sized :gc-check site.  NIL elsewhere (BKPT #xF0 at the site).")

(defvar *arm32-gc-label* nil
  "Label of the hosted collector while translating a hosted module, else NIL
   (then :gc-check is the old BKPT and no allocation marks are emitted).")

(defvar *arm32-native-geometry* nil
  "In an image with the native tier: the geometry its translation used, as a list
   (ARM32-NATIVE-COINIT-TEXT) -- boot-linux-arm32.lisp is not in the image.")

(defun arm32-hosted-geometry ()
  "(values heap-base heap-size guard kind-map alloc-start midpoint), read from
   boot-linux-arm32.lisp so the translator and the boot stub cannot drift."
  (when (consp *arm32-native-geometry*)
    (return-from arm32-hosted-geometry (values-list *arm32-native-geometry*)))
  (flet ((c (name)
           (let ((sym (find-symbol name :modus.mvm)))
             (unless (and sym (boundp sym))
               (error "hosted ARM32: ~A is not defined -- boot file not loaded" name))
             (symbol-value sym))))
    (let ((base (c "+LINUX-ARM32-HEAP-ADDR+")) (size (c "+LINUX-ARM32-HEAP-SIZE+"))
          (guard (c "+LINUX-ARM32-GC-GUARD+")))
      (values base size guard (+ base size guard)
              (c "+LINUX-ARM32-HEAP-ALLOC-START+") (c "+LINUX-ARM32-GC-MIDPOINT+")))))

(defun arm32-kind-bias ()
  "K such that the kind byte of address A is at K + (A >> 4)."
  (multiple-value-bind (base size guard kind) (arm32-hosted-geometry)
    (declare (ignore size guard))
    (- kind (ash base -4))))

(defun arm32-emit-kind-addr (buf dst addr-reg)
  "DST = the kind-byte address of the granule at ADDR-REG (DST /= ADDR-REG)."
  (arm32-load-imm32 buf dst (arm32-kind-bias))
  (arm32-dp-reg buf +arm-dp-add+ dst dst addr-reg
                :shift-type +arm-shift-lsr+ :shift-amt 4))

(defun arm32-emit-alloc-room (buf size)
  "IN PLACE: leave room for SIZE bytes at VA, or call the collector with the size in r12.
   SIZE is a byte count (a multiple of 16), or (KIND . VREG) for a count in VREG: :WORDS
   untagged slots, :U8 a tagged byte count, :F32 a tagged lane count -- the sizes the arms
   compute.  Every allocation is exactly sized: a gap may be 16 bytes.  Clobbers r12/LR."
  (flet ((collect ()
           (arm32-emit buf (logior (ash +arm-cc-hi+ 28) #x0B000000))      ; BLHI
           (arm32-emit-fixup buf *arm32-gc-label* :bl)))
    (if (integerp size)
        (let ((enc (arm32-encode-imm size)))
          (cond (enc
                 (arm32-add-imm buf +arm-r12+ +arm-r9+ (car enc) (cdr enc))
                 (arm32-cmp buf +arm-r12+ +arm-r10+)
                 (arm32-mov-imm-cond buf +arm-cc-hi+ +arm-r12+ (car enc) (cdr enc)))
                (t
                 (arm32-load-imm32 buf +arm-r12+ size)
                 (arm32-sub buf +arm-lr+ +arm-r10+ +arm-r9+)
                 (arm32-cmp buf +arm-r12+ +arm-lr+))))
        (progn
          (arm32-load-vreg buf +arm-r12+ (cdr size))
          (ecase (car size)
            (:words (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 2))
            (:u8 (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1))
            (:f32 (arm32-asr-imm buf +arm-r12+ +arm-r12+ 1)
                  (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 2)))
          (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 19)        ; the header, rounded up
          (arm32-bic-imm buf +arm-r12+ +arm-r12+ 0 15)
          ;; against the room left, so a size near 2^32 cannot wrap past VL
          (arm32-sub buf +arm-lr+ +arm-r10+ +arm-r9+)
          (arm32-cmp buf +arm-r12+ +arm-lr+)))
    (collect)))

(defun arm32-emit-alloc-mark (buf kind size)
  "Mark the allocation about to start at VA (r9): KIND 1 = object, 2 = cons.
   Hosted with a collector only.  Clobbers r12 and LR, so it is emitted FIRST
   in every allocation arm, before either holds an operand.  SIZE is ARM32-EMIT-ALLOC-ROOM's;
   only the in-place collector asks for it (the copying one's room was made by the
   :GC-CHECK before)."
  (when *arm32-gc-label*
    (when *arm32-inplace-gc* (arm32-emit-alloc-room buf size))
    (arm32-emit-kind-addr buf +arm-lr+ +arm-r9+)
    (arm32-mov-imm buf +arm-r12+ 0 kind)
    (arm32-strb buf +arm-r12+ +arm-lr+ 0)))

(defun arm32-emit-bkpt (buf imm)
  (arm32-emit buf (logior #xE1200070 (ash (ldb (byte 12 4) imm) 8) (ldb (byte 4 0) imm))))

(defun arm32-emit-ldr-reg (buf rd rn rm)
  "LDR Rd, [Rn, Rm]"
  (arm32-emit buf (logior #xE7900000 (ash rn 16) (ash rd 12) rm)))

(defun arm32-emit-str-reg (buf rd rn rm)
  "STR Rd, [Rn, Rm]"
  (arm32-emit buf (logior #xE7800000 (ash rn 16) (ash rd 12) rm)))

(defun arm32-emit-object-size (buf dst header sub)
  "DST = the byte size of the object whose HEADER word is in HEADER, aligned to
   16.  SUB is clobbered with the subtag.  u8 vectors (#x11) and narrow
   strings (#x13) count bytes, f32
   vectors (#x12) 4-byte lanes, everything else words; all have the 4-byte
   header.  Mirrors every arm32 allocation site."
  (let ((n1 (mvm-make-label)) (n2 (mvm-make-label)) (al (mvm-make-label)))
    (arm32-lsr-imm buf dst header 8)
    (arm32-and-imm buf sub header 0 #xFF)
    (arm32-cmp-imm buf sub 0 #x12)
    (arm32-b-cond buf +arm-cc-ne+ n1)
    (arm32-lsl-imm buf dst dst 2)
    (arm32-add-imm buf dst dst 0 4)
    (arm32-b buf al)
    (arm32-emit-label buf n1)
    ;; u8 vectors and narrow strings (#x13, a u8 vector with its subtag
    ;; rewritten: MODUS_NARROW_STRINGS) count BYTES
    (arm32-cmp-imm buf sub 0 #x11)
    (arm32-cmp-imm-cond buf +arm-cc-ne+ sub 0 #x13)
    (arm32-b-cond buf +arm-cc-ne+ n2)
    (arm32-add-imm buf dst dst 0 4)
    (arm32-b buf al)
    (arm32-emit-label buf n2)
    (arm32-add-imm buf dst dst 0 1)
    (arm32-lsl-imm buf dst dst 2)
    (arm32-emit-label buf al)
    (arm32-add-imm buf dst dst 0 15)
    (arm32-bic-imm buf dst dst 0 15)))

(defun arm32-emit-gc-collector (buf)
  "Emit the hosted collector at *ARM32-GC-LABEL*.  Entered by BLCS from
   :gc-check (LR = return address); every register is preserved except the
   new VA/VL it installs."
  (multiple-value-bind (base size guard kind alloc-start) (arm32-hosted-geometry)
    (declare (ignore size guard kind))
    (let ((scan (mvm-make-label)) (meta #x10000040))
      (flet ((lbl () (mvm-make-label))
             (here (l) (arm32-emit-label buf l))
             (root-range (lo-reg hi-reg)
               ;; for (r10 = lo; r10 < hi; r10 += 4) scan(r10)
               (let ((top (mvm-make-label)) (out (mvm-make-label)))
                 (unless (= lo-reg +arm-r10+) (arm32-mov buf +arm-r10+ lo-reg))
                 (arm32-emit-label buf top)
                 (arm32-cmp buf +arm-r10+ hi-reg)
                 (arm32-b-cond buf +arm-cc-cs+ out)
                 (arm32-mov buf +arm-r0+ +arm-r10+)
                 (arm32-bl buf scan)
                 (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 4)
                 (arm32-b buf top)
                 (arm32-emit-label buf out))))
        (here *arm32-gc-label*)
        (arm32-push buf #x5FFF)                       ; r0-r12, lr
        ;; ---- geometry ----
        (arm32-load-imm32 buf +arm-r12+ meta)
        (arm32-ldr buf +arm-r4+ +arm-r12+ 0)           ; from_start
        (arm32-ldr buf +arm-r6+ +arm-r12+ 8)           ; to_start
        (arm32-ldr buf +arm-r1+ +arm-r12+ 16)          ; space_size
        (arm32-add buf +arm-r5+ +arm-r4+ +arm-r1+)     ; from_end
        (arm32-add buf +arm-r7+ +arm-r6+ +arm-r1+)     ; to_end
        (arm32-mov buf +arm-r8+ +arm-r6+)              ; object free
        (arm32-mov buf +arm-r9+ +arm-r7+)              ; cons low
        ;; ---- roots: the stack from the save frame, then the low block ----
        (arm32-ldr buf +arm-r11+ +arm-r12+ 24)         ; stack_base
        (root-range +arm-sp+ +arm-r11+)
        (arm32-load-imm32 buf +arm-r10+ #x10000000)
        (arm32-load-imm32 buf +arm-r11+ (+ base alloc-start))
        (root-range +arm-r10+ +arm-r11+)
        ;; ---- the handler-frame extension's live frames (hosted Linux) ----
        ;; [ext, ext + (depth - 255)*32): a jmpbuf holds r4..r7, which LONGJMP
        ;; restores (THE HANDLER-FRAME STACK HAS NO SILENT CEILING, ARM32).
        ;; The in-memory frames are in the low block just scanned.
        (when *arm32-linux-mode*
          (let ((none (lbl)))
            (arm32-load-imm32 buf +arm-r12+ +arm32-hstack-ext-addr+)
            (arm32-ldr buf +arm-r10+ +arm-r12+ 0)
            (arm32-cmp-imm buf +arm-r10+ 0 0)
            (arm32-b-cond buf +arm-cc-eq+ none)
            (arm32-load-imm32 buf +arm-r12+ (arm32-hdepth-addr))
            (arm32-ldr buf +arm-r11+ +arm-r12+ 0)
            (arm32-dp-imm buf +arm-dp-sub+ +arm-r11+ +arm-r11+ 0 (arm32-hstack-max-depth) :s 1)
            (arm32-b-cond buf +arm-cc-le+ none)
            (arm32-dp-reg buf +arm-dp-add+ +arm-r11+ +arm-r10+ +arm-r11+
                          :shift-type +arm-shift-lsl+ :shift-amt 5)
            (root-range +arm-r10+ +arm-r11+)
            (here none)))
        ;; ---- a saved core's STATIC span (boot-arm32-cl.lisp): the object run
        ;; and the cons run a restored core left below the semispaces, walked
        ;; every collection, never copied.  Granule by granule through the kind
        ;; map -- 1 an object (its slots, unless a leaf), 2 a cons, else skip --
        ;; because the object run holds conses too (allocated after the save's
        ;; collection).  The stub's variables at VA #x1000: +40 the core flag,
        ;; +32/+36 the object run, +48/+52 the cons run.
        (when *arm32-cl-bare*
          (let ((skip (lbl)))
            (arm32-load-imm32 buf +arm-r12+ #x1000)
            (arm32-ldr buf +arm-r0+ +arm-r12+ 40)
            (arm32-cmp-imm buf +arm-r0+ 0 0)
            (arm32-b-cond buf +arm-cc-eq+ skip)
            (loop for (lo hi) in '((32 36) (48 52))
                  do (let ((top (lbl)) (out (lbl)) (cons (lbl)) (obj (lbl))
                           (leaf (lbl)) (sl (lbl)) (sd (lbl)))
                       (arm32-load-imm32 buf +arm-r12+ #x1000)
                       (arm32-ldr buf +arm-r10+ +arm-r12+ lo)
                       (arm32-ldr buf +arm-r11+ +arm-r12+ hi)
                       (here top)
                       (arm32-cmp buf +arm-r10+ +arm-r11+)
                       (arm32-b-cond buf +arm-cc-cs+ out)
                       (arm32-emit-kind-addr buf +arm-r0+ +arm-r10+)
                       (arm32-ldrb buf +arm-r0+ +arm-r0+ 0)
                       (arm32-cmp-imm buf +arm-r0+ 0 1)
                       (arm32-b-cond buf +arm-cc-eq+ obj)
                       (arm32-cmp-imm buf +arm-r0+ 0 2)
                       (arm32-b-cond buf +arm-cc-eq+ cons)
                       (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 16)
                       (arm32-b buf top)
                       (here cons)
                       (arm32-mov buf +arm-r0+ +arm-r10+)
                       (arm32-bl buf scan)
                       (arm32-add-imm buf +arm-r0+ +arm-r10+ 0 4)
                       (arm32-bl buf scan)
                       (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 16)
                       (arm32-b buf top)
                       ;; one object at r10: the Cheney scan's rule below
                       (here obj)
                       (arm32-ldr buf +arm-r12+ +arm-r10+ 0)
                       (arm32-emit-object-size buf +arm-r1+ +arm-r12+ +arm-r2+)
                       (arm32-add buf +arm-r3+ +arm-r10+ +arm-r1+)
                       (arm32-push buf (ash 1 +arm-r3+))
                       (dolist (st '(#x10 #x11 #x12 #x13 #x14 #x16 #x60 #x64 #x65 #x66))
                         (arm32-cmp-imm buf +arm-r2+ 0 st)
                         (arm32-b-cond buf +arm-cc-eq+ leaf))
                       (arm32-lsr-imm buf +arm-r3+ +arm-r12+ 8)
                       (arm32-lsl-imm buf +arm-r3+ +arm-r3+ 2)
                       (arm32-add buf +arm-r3+ +arm-r3+ +arm-r10+)
                       (arm32-add-imm buf +arm-r3+ +arm-r3+ 0 4)
                       (arm32-push buf (ash 1 +arm-r3+))
                       (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 4)
                       (here sl)
                       (arm32-ldr buf +arm-r3+ +arm-sp+ 0)
                       (arm32-cmp buf +arm-r10+ +arm-r3+)
                       (arm32-b-cond buf +arm-cc-cs+ sd)
                       (arm32-mov buf +arm-r0+ +arm-r10+)
                       (arm32-bl buf scan)
                       (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 4)
                       (arm32-b buf sl)
                       (here sd)
                       (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 4)
                       (here leaf)
                       (arm32-pop buf (ash 1 +arm-r10+))
                       (arm32-b buf top)
                       (here out)))
            (here skip)))
        ;; ---- Cheney: r10 = object scan (up), r11 = cons scan (down) ----
        (arm32-mov buf +arm-r10+ +arm-r6+)
        (arm32-mov buf +arm-r11+ +arm-r7+)
        (let ((ch (lbl)) (obj (lbl)) (cons (lbl)) (cdone (lbl))
              (leaf (lbl)) (sl (lbl)) (sd (lbl)))
          (here ch)
          (arm32-cmp buf +arm-r10+ +arm-r8+)
          (arm32-b-cond buf +arm-cc-cc+ obj)
          (arm32-cmp buf +arm-r9+ +arm-r11+)
          (arm32-b-cond buf +arm-cc-cc+ cons)
          (arm32-b buf cdone)
          ;; -- one object at r10 --
          (here obj)
          (arm32-ldr buf +arm-r12+ +arm-r10+ 0)                  ; header
          (arm32-emit-object-size buf +arm-r1+ +arm-r12+ +arm-r2+)
          (arm32-add buf +arm-r3+ +arm-r10+ +arm-r1+)
          (arm32-push buf (ash 1 +arm-r3+))                      ; [sp] = next
          (dolist (st '(#x10 #x11 #x12 #x13 #x14 #x16 #x60 #x64 #x65 #x66))
            (arm32-cmp-imm buf +arm-r2+ 0 st)
            (arm32-b-cond buf +arm-cc-eq+ leaf))
          (arm32-lsr-imm buf +arm-r3+ +arm-r12+ 8)               ; count
          (arm32-lsl-imm buf +arm-r3+ +arm-r3+ 2)
          (arm32-add buf +arm-r3+ +arm-r3+ +arm-r10+)
          (arm32-add-imm buf +arm-r3+ +arm-r3+ 0 4)              ; slot end
          (arm32-push buf (ash 1 +arm-r3+))
          (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 4)
          (here sl)
          (arm32-ldr buf +arm-r3+ +arm-sp+ 0)
          (arm32-cmp buf +arm-r10+ +arm-r3+)
          (arm32-b-cond buf +arm-cc-cs+ sd)
          (arm32-mov buf +arm-r0+ +arm-r10+)
          (arm32-bl buf scan)
          (arm32-add-imm buf +arm-r10+ +arm-r10+ 0 4)
          (arm32-b buf sl)
          (here sd)
          (arm32-add-imm buf +arm-sp+ +arm-sp+ 0 4)              ; drop slot end
          (here leaf)
          (arm32-pop buf (ash 1 +arm-r10+))                      ; r10 = next
          (arm32-b buf ch)
          ;; -- one cons below r11 --
          (here cons)
          (arm32-sub-imm buf +arm-r11+ +arm-r11+ 0 16)
          (arm32-mov buf +arm-r0+ +arm-r11+)
          (arm32-bl buf scan)
          (arm32-add-imm buf +arm-r0+ +arm-r11+ 0 4)
          (arm32-bl buf scan)
          (arm32-b buf ch)
          (here cdone))
        ;; ---- clear the kind bytes of the evacuated semispace [r4, r5) ----
        (let ((zl (lbl)) (zd (lbl)))
          (arm32-emit-kind-addr buf +arm-r0+ +arm-r4+)
          (arm32-emit-kind-addr buf +arm-r1+ +arm-r5+)
          (arm32-mov-imm buf +arm-r2+ 0 0)
          (here zl)
          (arm32-cmp buf +arm-r0+ +arm-r1+)
          (arm32-b-cond buf +arm-cc-cs+ zd)
          (arm32-str buf +arm-r2+ +arm-r0+ 0)
          (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
          (arm32-b buf zl)
          (here zd))
        ;; ---- DEBUG: poison the evacuated semispace [r4, r5) ----
        (when *arm32-gc-poison*
          (let ((pl (lbl)) (pd (lbl)))
            (arm32-mov buf +arm-r0+ +arm-r4+)
            (arm32-load-imm32 buf +arm-r2+ +arm32-gc-poison+)
            (here pl)
            (arm32-cmp buf +arm-r0+ +arm-r5+)
            (arm32-b-cond buf +arm-cc-cs+ pd)
            (arm32-str buf +arm-r2+ +arm-r0+ 0)
            (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
            (arm32-b buf pl)
            (here pd)))
        ;; ---- swap the semispaces, count the collection ----
        (arm32-load-imm32 buf +arm-r12+ meta)
        (arm32-str buf +arm-r6+ +arm-r12+ 0)
        (arm32-str buf +arm-r4+ +arm-r12+ 8)
        (arm32-ldr buf +arm-r0+ +arm-r12+ 32)
        (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 1)
        (arm32-str buf +arm-r0+ +arm-r12+ 32)
        ;; ---- new VA = object free, VL = cons low - margin, into the frame ----
        (let ((exhausted (lbl)))
          ;; margin = min(1 MB, space_size / 4), 16-aligned -- computed, so a
          ;; heap sized at startup (boot-linux-arm32's stub) needs no stored
          ;; margin.  At the shipping 124 MB semispace this is the old constant.
          (arm32-ldr buf +arm-r0+ +arm-r12+ 16)
          (arm32-lsr-imm buf +arm-r0+ +arm-r0+ *arm32-gc-margin-shift*)
          (arm32-bic-imm buf +arm-r0+ +arm-r0+ 0 15)
          (arm32-load-imm32 buf +arm-r1+ +arm32-gc-overshoot-margin+)
          (arm32-cmp buf +arm-r0+ +arm-r1+)
          (arm32-mov-cond buf +arm-cc-hi+ +arm-r0+ +arm-r1+)
          (arm32-sub buf +arm-r1+ +arm-r9+ +arm-r0+)
          (arm32-cmp buf +arm-r8+ +arm-r1+)
          (arm32-b-cond buf +arm-cc-cs+ exhausted)
          (arm32-str buf +arm-r8+ +arm-sp+ 36)                   ; saved r9 (VA)
          (arm32-str buf +arm-r1+ +arm-sp+ 40)                   ; saved r10 (VL)
          (arm32-pop buf #x5FFF)
          (arm32-bx buf +arm-lr+)
          ;; HOSTED, SAY SO: this was a bare BKPT (SIGTRAP, exit 133, not a
          ;; word) -- what any runaway recursion ends in here, since the
          ;; interpreter keeps its frames on the heap.  x86-64's text and 137.
          (here exhausted)
          (cond (*arm32-linux-mode*
                 (arm32-emit-fatal buf (format nil "~%Modus: heap exhausted -- the live data does not fit the heap after a full collection~%") 137))
                (*arm32-cl-bare*
                 (arm32-emit-fatal buf (format nil "~%Modus: heap exhausted -- the live data does not fit the heap; this machine needs more RAM~%") 137))
                (t (arm32-emit-bkpt buf #xF0))))
        ;; ================= SCAN (r0 = slot address) =================
        (let ((ret (lbl)) (isptr (lbl)) (kobj (lbl)) (kok (lbl)) (notfwd (lbl))
              (obj (lbl)) (ovf (lbl)) (cl (lbl)))
          (here scan)
          (arm32-ldr buf +arm-r1+ +arm-r0+ 0)
          (arm32-and-imm buf +arm-r2+ +arm-r1+ 0 15)             ; tag
          (arm32-cmp-imm buf +arm-r2+ 0 1)
          (arm32-b-cond buf +arm-cc-eq+ isptr)
          (arm32-cmp-imm buf +arm-r2+ 0 9)
          (arm32-b-cond buf +arm-cc-ne+ ret)
          (here isptr)
          (arm32-bic-imm buf +arm-r3+ +arm-r1+ 0 15)             ; address
          (arm32-cmp buf +arm-r3+ +arm-r4+)
          (arm32-b-cond buf +arm-cc-cc+ ret)
          (arm32-cmp buf +arm-r3+ +arm-r5+)
          (arm32-b-cond buf +arm-cc-cs+ ret)
          ;; a real start of the right kind, or not a root at all
          (arm32-emit-kind-addr buf +arm-r12+ +arm-r3+)
          (arm32-ldrb buf +arm-r12+ +arm-r12+ 0)
          (arm32-cmp-imm buf +arm-r2+ 0 1)
          (arm32-b-cond buf +arm-cc-ne+ kobj)
          (arm32-cmp-imm buf +arm-r12+ 0 2)
          (arm32-b-cond buf +arm-cc-ne+ ret)
          (arm32-b buf kok)
          (here kobj)
          (arm32-cmp-imm buf +arm-r12+ 0 1)
          (arm32-b-cond buf +arm-cc-ne+ ret)
          (here kok)
          (arm32-ldr buf +arm-r12+ +arm-r3+ 0)                   ; first word
          (arm32-and-imm buf +arm-r1+ +arm-r12+ 0 15)
          (arm32-cmp-imm buf +arm-r1+ 0 15)
          (arm32-b-cond buf +arm-cc-ne+ notfwd)
          ;; ...AND it names a copy made THIS collection: an object in
          ;; [r6, r8) or a cons in [r9, r7).  A cons's car can be an odd RAW
          ;; word (the interpreter's operand stack holds raw machine words as
          ;; values), and a nibble-only test took one for a forward and never
          ;; copied the cons -- see translate-i386's I386-EMIT-GCNATIVE-FWD-TEST.
          (let ((isfwd (lbl)))
            (arm32-bic-imm buf +arm-r1+ +arm-r12+ 0 15)
            (arm32-cmp buf +arm-r1+ +arm-r6+)
            (arm32-b-cond buf +arm-cc-cc+ notfwd)                ; < to_start
            (arm32-cmp buf +arm-r1+ +arm-r8+)
            (arm32-b-cond buf +arm-cc-cc+ isfwd)                 ; < object free
            (arm32-cmp buf +arm-r1+ +arm-r9+)
            (arm32-b-cond buf +arm-cc-cc+ notfwd)                ; in the gap
            (arm32-cmp buf +arm-r1+ +arm-r7+)
            (arm32-b-cond buf +arm-cc-cs+ notfwd)                ; >= to_end
            (here isfwd))
          ;; already forwarded: (fwd & ~15) | tag
          (arm32-bic-imm buf +arm-r12+ +arm-r12+ 0 15)
          (arm32-orr buf +arm-r12+ +arm-r12+ +arm-r2+)
          (arm32-str buf +arm-r12+ +arm-r0+ 0)
          (arm32-bx buf +arm-lr+)
          (here notfwd)
          (arm32-cmp-imm buf +arm-r2+ 0 1)
          (arm32-b-cond buf +arm-cc-ne+ obj)
          ;; -- cons: 16 bytes down from r9 --
          (arm32-sub-imm buf +arm-r1+ +arm-r9+ 0 16)
          (arm32-cmp buf +arm-r1+ +arm-r8+)
          (arm32-b-cond buf +arm-cc-cc+ ovf)
          (arm32-mov buf +arm-r9+ +arm-r1+)
          (arm32-ldr buf +arm-r1+ +arm-r3+ 0)
          (arm32-str buf +arm-r1+ +arm-r9+ 0)
          (arm32-ldr buf +arm-r1+ +arm-r3+ 4)
          (arm32-str buf +arm-r1+ +arm-r9+ 4)
          (arm32-emit-kind-addr buf +arm-r12+ +arm-r9+)
          (arm32-mov-imm buf +arm-r1+ 0 2)
          (arm32-strb buf +arm-r1+ +arm-r12+ 0)
          (arm32-orr-imm buf +arm-r1+ +arm-r9+ 0 15)
          (arm32-str buf +arm-r1+ +arm-r3+ 0)                    ; forward
          (arm32-orr-imm buf +arm-r1+ +arm-r9+ 0 1)
          (arm32-str buf +arm-r1+ +arm-r0+ 0)                    ; update slot
          (arm32-bx buf +arm-lr+)
          ;; -- object: header in r12 --
          (here obj)
          (arm32-emit-object-size buf +arm-r1+ +arm-r12+ +arm-r2+)
          ;; a header whose object cannot lie inside from-space is a false root
          (arm32-add buf +arm-r2+ +arm-r3+ +arm-r1+)
          (arm32-cmp buf +arm-r2+ +arm-r5+)
          (arm32-b-cond buf +arm-cc-hi+ ret)
          (arm32-cmp buf +arm-r2+ +arm-r3+)
          (arm32-b-cond buf +arm-cc-cc+ ret)                     ; wrapped
          ;; room below the cons frontier, else to-space overflow
          (arm32-add buf +arm-r2+ +arm-r8+ +arm-r1+)
          (arm32-cmp buf +arm-r2+ +arm-r9+)
          (arm32-b-cond buf +arm-cc-hi+ ovf)
          (arm32-mov-imm buf +arm-r2+ 0 0)
          (here cl)
          (arm32-emit-ldr-reg buf +arm-r12+ +arm-r3+ +arm-r2+)
          (arm32-emit-str-reg buf +arm-r12+ +arm-r8+ +arm-r2+)
          (arm32-add-imm buf +arm-r2+ +arm-r2+ 0 4)
          (arm32-cmp buf +arm-r2+ +arm-r1+)
          (arm32-b-cond buf +arm-cc-cc+ cl)
          (arm32-emit-kind-addr buf +arm-r12+ +arm-r8+)
          (arm32-mov-imm buf +arm-r2+ 0 1)
          (arm32-strb buf +arm-r2+ +arm-r12+ 0)
          (arm32-orr-imm buf +arm-r2+ +arm-r8+ 0 15)
          (arm32-str buf +arm-r2+ +arm-r3+ 0)                    ; forward
          (arm32-orr-imm buf +arm-r2+ +arm-r8+ 0 9)
          (arm32-str buf +arm-r2+ +arm-r0+ 0)                    ; update slot
          (arm32-add buf +arm-r8+ +arm-r8+ +arm-r1+)
          (arm32-bx buf +arm-lr+)
          (here ret)
          (arm32-bx buf +arm-lr+)
          (here ovf)
          (if *arm32-linux-mode*
              (arm32-emit-fatal buf (format nil "~%Modus: collector to-space overflow~%") 137)
              (arm32-emit-bkpt buf #xF1)))))))

;;; ============================================================
;;; THE IN-PLACE COLLECTOR (*ARM32-INPLACE-GC*)
;;; ============================================================
;;; translate-ppc.lisp's, whose header says how it works: one undivided heap; allocation in
;;; GAPS, each exactly sized (ARM32-EMIT-ALLOC-ROOM); marking in bit #x80 of the kind byte, a
;;; lazy sweep from a cursor, big requests off the top of a run ahead of it, a bounded mark
;;; stack whose overflow is deferred (#x40), and sliding compaction (#x20, a table of one
;;; address per 512 bytes in the mark stack's memory) when no run fits or on request.  The same
;;; words, at +ARM32-IGC-BLOCK+.  What differs is the registers, sixteen:
;;;   r4 heap start, r5 its bytes, r6 K; r9/r10 VA/VL.  The bytes wanted are r12 in the frame.
;;;   MARKING: r7 mark stack pointer, r11 its end, r8 live bytes, r0 the value, r2/r3/r12 the
;;;     address, kind and kind byte's address of what CHECK found, r9/r10 the slots being
;;;     scanned.  The stack's first word is 0: popping it ends the scan.
;;;   ROOTS: a range's cursor and end lie on the stack, below the frame, so they are no roots.
;;;   COMPACTION: r7 the table, r8 #x01010101.

(defun arm32-emit-inplace-stack-bytes (buf dst size)
  "DST = the mark stack's bytes for a heap of SIZE (another register): heap / 128, in 64 KB
   steps, up."
  (arm32-load-imm32 buf dst #x7FFFFF)
  (arm32-add buf dst dst size)
  (arm32-lsr-imm buf dst dst 23)
  (arm32-lsl-imm buf dst dst 16))

(defun arm32-emit-inplace-init (buf size)
  "The entry stub's part: the first gap is the whole heap [VA, VL), so the sweep is over.
   SIZE: the register with the heap's bytes.  Clobbers r0-r3."
  (flet ((put (r i) (arm32-str buf r +arm-r1+ (* 4 i))))
    (arm32-load-imm32 buf +arm-r1+ +arm32-igc-block+)
    (put +arm-r10+ +arm32-igc-gap-end+)
    (put +arm-r10+ +arm32-igc-cursor+)
    (put +arm-r10+ +arm32-igc-hint+)
    (put +arm-r10+ +arm32-igc-run-end+)
    (arm32-mov-imm buf +arm-r0+ 0 0)
    (put +arm-r0+ +arm32-igc-stash-va+)
    (put +arm-r0+ +arm32-igc-live+)
    (put +arm-r0+ +arm32-igc-request+)
    (multiple-value-bind (b s g kind) (arm32-hosted-geometry)
      (declare (ignore b s g))
      (arm32-load-imm32 buf +arm-r0+ kind))
    (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ size
                  :shift-type +arm-shift-lsr+ :shift-amt 4)
    (put +arm-r0+ +arm32-igc-ms-base+)
    (arm32-emit-inplace-stack-bytes buf +arm-r2+ size)
    (arm32-add buf +arm-r0+ +arm-r0+ +arm-r2+)
    (put +arm-r0+ +arm32-igc-ms-end+)))

(defun arm32-emit-inplace-collector (buf)
  "Emit the in-place collector at *ARM32-GC-LABEL*.  Entered by BL with the bytes wanted in
   r12; returns with [VA, VL) at least that, every other register but LR as it was, or does
   not return."
  (let ((r0 0) (r1 1) (r2 2) (r3 3) (r4 4) (r5 5) (r6 6) (r7 7) (r8 8) (r9 9) (r10 10)
        (r11 11) (r12 12) (sp 13) (lr 14) (meta #x10000040)
        (zs +arm-cc-eq+) (ne +arm-cc-ne+) (hs +arm-cc-cs+) (lo +arm-cc-cc+)
        (hi +arm-cc-hi+) (ls +arm-cc-ls+)
        (scan (mvm-make-label)) (trace (mvm-make-label)) (trace-in (mvm-make-label))
        (sweep (mvm-make-label)) (measure (mvm-make-label))
        (mark-all (mvm-make-label)) (moved (mvm-make-label)))
    (labels ((lbl () (mvm-make-label))
             (here (l) (arm32-emit-label buf l))
             (b (l) (arm32-b buf l))
             (bc (c l) (arm32-b-cond buf c l))
             (bl (l) (arm32-bl buf l))
             (li (r v) (arm32-load-imm32 buf r v))
             (mov (d s) (arm32-mov buf d s))
             (ldr (r n off) (arm32-ldr buf r n off))
             (str (r n off) (arm32-str buf r n off))
             (ldrb (r n) (arm32-ldrb buf r n 0))
             (strb (r n) (arm32-strb buf r n 0))
             (add (d n m) (arm32-add buf d n m))
             (sub (d n m) (arm32-sub buf d n m))
             (add-lsl (d n m k)
               (arm32-dp-reg buf +arm-dp-add+ d n m :shift-type +arm-shift-lsl+ :shift-amt k))
             (addi (d n v) (arm32-add-imm buf d n 0 v))
             (subi (d n v) (arm32-sub-imm buf d n 0 v))
             (andi (d n v) (arm32-and-imm buf d n 0 v))
             (orri (d n v) (arm32-orr-imm buf d n 0 v))
             (cmp (n m) (arm32-cmp buf n m))
             (cmpi (n v) (arm32-cmp-imm buf n 0 v))
             (tsti (n v) (arm32-dp-imm buf +arm-dp-tst+ 0 n 0 v :s 1))
             (push1 (r) (arm32-push buf (ash 1 r)))
             (ret () (arm32-pop buf (ash 1 15)))
             ;; the collector's words, addressed by the loaded register itself, or LR
             (ld (r i) (li r +arm32-igc-block+) (ldr r r (* 4 i)))
             (put (r i) (li lr +arm32-igc-block+) (str r lr (* 4 i)))
             (want ()                            ; r11 = the bytes wanted, 16-aligned
               (ldr r11 sp 48)
               (addi r11 r11 15)
               (arm32-bic-imm buf r11 r11 0 15))
             (kind (d a)                         ; d = the kind byte's address of a
               (arm32-dp-reg buf +arm-dp-add+ d r6 a
                             :shift-type +arm-shift-lsr+ :shift-amt 4))
             (granule (d k)                      ; and back
               (sub d k r6)
               (arm32-lsl-imm buf d d 4))
             (size (dst a header)                ; HEADER = A's, DST = its bytes; clobbers r1
               (ldr header a 0)
               (arm32-emit-object-size buf dst header r1))
             (leaf-p (l)                         ; its subtag is in r1: a leaf goes to L
               (dolist (st '(#x10 #x11 #x12 #x13 #x14 #x16 #x60 #x64 #x65 #x66))
                 (cmpi r1 st)
                 (bc zs l)))
             (check (x fail)
               ;; X names an unmarked start of its own tag's kind -> r2 its address, r3 the
               ;; kind, r12 the kind byte's address; or to FAIL.  Clobbers r1.
               (let ((o (lbl)) (ok (lbl)))
                 (andi r1 x 15)
                 (cmpi r1 1)
                 (arm32-cmp-imm-cond buf ne r1 0 9)
                 (bc ne fail)
                 (arm32-bic-imm buf r2 x 0 15)
                 (sub r12 r2 r4)
                 (cmp r12 r5)
                 (bc hs fail)
                 (kind r12 r2)
                 (ldrb r3 r12)
                 (cmpi r1 1)
                 (bc ne o)
                 (cmpi r3 2)
                 (bc ne fail)
                 (b ok)
                 (here o)
                 (cmpi r3 1)
                 (bc ne fail)
                 (here ok)))
             (mark (bits) (orri r1 r3 bits) (strb r1 r12))
             (defer ()
               (mark #xC0)
               (arm32-mov-imm buf r1 0 1)
               (put r1 +arm32-igc-deferred+))
             (root-range (f)
               ;; for each word of [r0, r1): F with r0 its address
               (let ((top (lbl)) (out (lbl)))
                 (arm32-push buf 3)
                 (here top)
                 (ldr r0 sp 0)
                 (ldr r1 sp 4)
                 (cmp r0 r1)
                 (bc hs out)
                 (addi r1 r0 4)
                 (str r1 sp 0)
                 (bl f)
                 (b top)
                 (here out)
                 (addi sp sp 8)))
             (roots (f frame)
               ;; F on every root once; FRAME: the frame's offset from SP
               (addi r0 sp frame)
               (li r1 meta)
               (ldr r1 r1 24)                    ; stack_base
               (root-range f)
               (li r0 #x10000000)                ; the low block, to the heap's start
               ;; but the file code's pages (cstr, I/O, directory): bytes, and four of them
               ;; can name an object, which was kept, and moved -- the bytes rewritten
               (when *arm32-linux-mode*
                 (li r1 #x10001000)
                 (root-range f)
                 (li r0 #x10004000))
               (mov r1 r4)
               (root-range f)
               (let ((none (lbl)))               ; the handler extension's live frames
                 (li r12 +arm32-hstack-ext-addr+)
                 (ldr r0 r12 0)
                 (cmpi r0 0)
                 (bc zs none)
                 (li r12 (arm32-hdepth-addr))
                 (ldr r1 r12 0)
                 (arm32-dp-imm buf +arm-dp-sub+ r1 r1 0 (arm32-hstack-max-depth) :s 1)
                 (bc +arm-cc-le+ none)
                 (add-lsl r1 r0 r1 5)
                 (root-range f)
                 (here none)))
             (block-start (value no)
               ;; the table entry of the block starting at r0 = VALUE, unless none starts
               ;; there.  Clobbers r12, LR.
               (sub r12 r0 r4)
               (arm32-dp-imm buf +arm-dp-tst+ 0 r12 14 #x1F :s 1)      ; #x1F0
               (bc ne no)
               (arm32-lsr-imm buf r12 r12 9)
               (add-lsl r12 r7 r12 2)
               (str value r12 0)
               (here no))
             (finder (entry destructive)
               ;; from r0: the next run of r11 bytes or more -> r8 its start (0 none), r0 its
               ;; end.  DESTRUCTIVE sweeps as it goes.  Clobbers r1-r3, r7, r12, LR.
               (let ((top (lbl)) (run (lbl)) (cons (lbl)) (none (lbl)) (rl (lbl))
                     (byte (lbl)) (rend (lbl)))
                 (here entry)
                 (push1 lr)
                 (add r2 r4 r5)
                 (kind r3 r2)
                 (li r7 #x80808080)
                 (here top)
                 (cmp r0 r2)
                 (bc hs none)
                 (kind lr r0)
                 (ldrb r12 lr)
                 (tsti r12 #x80)
                 (bc zs run)
                 (andi r12 r12 3)
                 (when destructive (strb r12 lr))
                 (cmpi r12 2)
                 (bc zs cons)
                 (size lr r0 r12)
                 (add r0 r0 lr)
                 (b top)
                 (here cons)
                 (addi r0 r0 16)
                 (b top)
                 (here run)
                 (mov r8 r0)
                 (mov r1 lr)
                 (arm32-mov-imm buf lr 0 0)
                 (here rl)
                 (cmp r1 r3)
                 (bc hs rend)
                 (tsti r1 3)
                 (bc ne byte)
                 (ldr r12 r1 0)
                 (arm32-tst buf r12 r7)
                 (bc ne byte)
                 (when destructive (str lr r1 0))
                 (addi r1 r1 4)
                 (b rl)
                 (here byte)
                 (ldrb r12 r1)
                 (tsti r12 #x80)
                 (bc ne rend)
                 (when destructive (strb lr r1))
                 (addi r1 r1 1)
                 (b rl)
                 (here rend)
                 (granule r0 r1)
                 (sub r12 r0 r8)
                 (cmp r12 r11)
                 (bc lo top)
                 (ret)
                 (here none)
                 (arm32-mov-imm buf r8 0 0)
                 (ret))))
      (here *arm32-gc-label*)
      (arm32-push buf #x5FFF)                    ; r0-r12, LR: a root window
      (li r0 meta)
      (ldr r4 r0 0)
      (ldr r5 r0 16)
      (li r6 (arm32-kind-bias))
      (want)
      (let ((unstashed (lbl)) (below (lbl)) (collect (lbl)) (retry (lbl)) (big (lbl))
            (none (lbl)) (done (lbl)) (exhausted (lbl)) (take (lbl)) (compact (lbl)))
        (arm32-mov-imm buf r0 0 0)
        (put r0 +arm32-igc-done+)
        (ld r7 +arm32-igc-gap-end+)
        (sub r7 r10 r7)                          ; not 0: a forced collection
        ;; ---- the small gap set aside for a big object comes back ----
        (ld r0 +arm32-igc-stash-va+)
        (cmpi r0 0)
        (bc zs unstashed)
        (ld r1 +arm32-igc-stash-obj+)
        (ld r2 +arm32-igc-cursor+)
        (cmp r1 r2)
        (bc lo below)
        (kind r3 r1)
        (ldrb r12 r3)
        (cmpi r12 0)
        (bc zs below)                            ; never made (a fault unwound it)
        (orri r12 r12 #x80)
        (strb r12 r3)
        (here below)
        (mov r9 r0)
        (ld r10 +arm32-igc-stash-vl+)
        (put r10 +arm32-igc-gap-end+)
        (arm32-mov-imm buf r0 0 0)
        (put r0 +arm32-igc-stash-va+)
        (here unstashed)
        (cmpi r7 0)
        (bc ne collect)
        ;; ---- room? ----
        (here retry)
        (sub r1 r10 r9)
        (cmp r11 r1)
        (bc ls done)
        (li r1 +arm32-igc-big+)
        (cmp r11 r1)
        (bc hi big)
        ;; ---- small: sweep to the next gap that fits ----
        (ld r0 +arm32-igc-cursor+)
        (bl sweep)
        (put r0 +arm32-igc-cursor+)
        (cmpi r8 0)
        (bc zs none)
        (mov r9 r8)
        (mov r10 r0)
        (put r10 +arm32-igc-gap-end+)
        (b done)
        ;; ---- big: a run ahead of the cursor, from the hint, then from the cursor; its top
        ;; becomes the gap ----
        (here big)
        (ld r0 +arm32-igc-hint+)
        (ld r1 +arm32-igc-cursor+)
        (cmp r0 r1)
        (arm32-mov-cond buf ls r0 r1)
        ;; what is left of the run the last one came off, [r0, RUN-END), without walking it
        (let ((walk (lbl)))
          (ld r1 +arm32-igc-run-end+)
          (cmp r1 r0)
          (bc ls walk)
          (sub r2 r1 r0)
          (cmp r2 r11)
          (bc lo walk)
          (mov r8 r0)
          (mov r0 r1)
          (b take)
          (here walk))
        (bl measure)
        (cmpi r8 0)
        (bc ne take)
        (ld r0 +arm32-igc-cursor+)
        (bl measure)
        (cmpi r8 0)
        (bc zs none)
        (here take)
        (put r8 +arm32-igc-hint+)
        (put r9 +arm32-igc-stash-va+)
        (put r10 +arm32-igc-stash-vl+)
        (mov r10 r0)
        (sub r9 r0 r11)
        (put r9 +arm32-igc-stash-obj+)
        (put r9 +arm32-igc-run-end+)
        (put r10 +arm32-igc-gap-end+)
        (let ((top (lbl)))                       ; the dead starts under it
          (kind r1 r9)
          (kind r2 r10)
          (arm32-mov-imm buf r0 0 0)
          (here top)
          (strb r0 r1)
          (addi r1 r1 1)
          (cmp r1 r2)
          (bc lo top))
        (b done)
        (here none)
        (ld r0 +arm32-igc-done+)
        (cmpi r0 1)
        (bc zs compact)
        (bc hi exhausted)
        ;; ================= COLLECT =================
        (here collect)
        (bl mark-all)
        ;; ---- a new cycle: nothing swept, no gap ----
        (put r8 +arm32-igc-live+)
        (mov r9 r4)
        (mov r10 r4)
        (put r4 +arm32-igc-cursor+)
        (put r4 +arm32-igc-hint+)
        (put r4 +arm32-igc-run-end+)
        (put r4 +arm32-igc-gap-end+)
        (arm32-mov-imm buf r0 0 1)
        (put r0 +arm32-igc-done+)
        ;; under min(1 MB, a sixteenth) free is exhausted: it would collect at every other
        ;; allocation
        (arm32-lsr-imm buf r1 r5 4)
        (li r2 +arm32-gc-overshoot-margin+)
        (cmp r1 r2)
        (arm32-mov-cond buf hi r1 r2)
        (sub r2 r5 r8)
        (cmp r2 r1)
        (bc lo exhausted)
        (ld r0 +arm32-igc-request+)
        (cmpi r0 0)
        (bc zs retry)
        ;; ================= COMPACT =================
        (here compact)
        (bl mark-all)
        (put r8 +arm32-igc-live+)
        (ld r7 +arm32-igc-ms-base+)
        ;; ---- 1. every live granule gets #x20, every dead start 0, and the table each
        ;; block's destination: r0 the granule, r2 its kind byte's address, r3 the
        ;; destination, r10 the heap's end, r8 the object's
        (let ((top (lbl)) (free (lbl)) (cons (lbl)) (gran (lbl)) (over (lbl)) (sized (lbl)))
          (mov r0 r4)
          (kind r2 r4)
          (mov r3 r4)
          (add r10 r4 r5)
          (arm32-mov-imm buf r9 0 0)
          (here top)
          (cmp r0 r10)
          (bc hs over)
          (ldrb r12 r2)
          (tsti r12 #x80)
          (bc zs free)
          (andi r12 r12 3)
          (cmpi r12 2)
          (bc zs cons)
          (size r8 r0 r12)
          (b sized)
          (here cons)
          (arm32-mov-imm buf r8 0 16)
          (here sized)
          (add r8 r8 r0)
          (here gran)
          (block-start r3 (lbl))
          (ldrb r12 r2)
          (orri r12 r12 #x20)
          (strb r12 r2)
          (addi r2 r2 1)
          (addi r0 r0 16)
          (addi r3 r3 16)
          (cmp r0 r8)
          (bc lo gran)
          (b top)
          (here free)
          (block-start r3 (lbl))
          (strb r9 r2)
          (addi r2 r2 1)
          (addi r0 r0 16)
          (b top)
          (here over))
        ;; ---- 2. every pointer: the roots', then the live objects' ----
        (li r8 #x01010101)
        (roots moved 0)
        (let ((top (lbl)) (cons (lbl)) (over (lbl)) (slot (lbl)) (byte (lbl)) (words (lbl)))
          (kind r1 r4)
          (add r2 r4 r5)
          (kind r2 r2)
          (arm32-push buf 6)                     ; [sp] the kind byte next, [sp+4] the end
          (here top)
          (ldr r1 sp 0)
          (ldr r2 sp 4)
          (here words)
          (cmp r1 r2)
          (bc hs over)
          (tsti r1 3)
          (bc ne byte)
          (ldr r12 r1 0)
          (li r3 #x80808080)
          (arm32-tst buf r12 r3)
          (bc ne byte)
          (addi r1 r1 4)
          (b words)
          (here byte)
          (ldrb r12 r1)
          (addi r1 r1 1)
          (tsti r12 #x80)
          (bc zs words)
          (str r1 sp 0)
          (subi r1 r1 1)
          (granule r0 r1)
          (andi r12 r12 3)
          (cmpi r12 2)
          (bc zs cons)
          (ldr r12 r0 0)
          (andi r1 r12 #xFF)
          (leaf-p top)
          (arm32-lsr-imm buf r11 r12 8)
          (addi r0 r0 4)
          (add-lsl r11 r0 r11 2)
          (b slot)
          (here cons)
          (addi r11 r0 8)
          (here slot)
          (cmp r0 r11)
          (bc hs top)
          (bl moved)
          (addi r0 r0 4)
          (b slot)
          (here over)
          (addi sp sp 8))
        ;; ---- 3. the objects, upwards: each lands at or below itself, over granules already
        ;; done with.  r1 / r2 kind byte and end, r3 the destination
        (let ((top (lbl)) (cons (lbl)) (sized (lbl)) (clear (lbl)) (copy (lbl)) (over (lbl)))
          (kind r11 r4)
          (add r2 r4 r5)
          (kind r2 r2)
          (mov r3 r4)
          (arm32-mov-imm buf lr 0 0)
          (here top)
          (cmp r11 r2)
          (bc hs over)
          (ldrb r12 r11)
          (addi r11 r11 1)
          (tsti r12 #x80)
          (bc zs top)
          (subi r11 r11 1)
          (granule r0 r11)
          (andi r7 r12 3)
          (cmpi r7 2)
          (bc zs cons)
          (size r8 r0 r12)
          (b sized)
          (here cons)
          (arm32-mov-imm buf r8 0 16)
          (here sized)
          (arm32-dp-reg buf +arm-dp-add+ r9 r11 r8 :shift-type +arm-shift-lsr+ :shift-amt 4)
          (here clear)
          (strb lr r11)
          (addi r11 r11 1)
          (cmp r11 r9)
          (bc lo clear)
          (kind r12 r3)
          (strb r7 r12)
          (add r9 r3 r8)
          (here copy)
          (ldr r12 r0 0)
          (str r12 r3 0)
          (addi r0 r0 4)
          (addi r3 r3 4)
          (cmp r3 r9)
          (bc lo copy)
          (b top)
          (here over))
        ;; ---- one gap, as at the start ----
        (mov r9 r3)
        (add r10 r4 r5)
        (put r10 +arm32-igc-gap-end+)
        (put r10 +arm32-igc-cursor+)
        (put r10 +arm32-igc-hint+)
        (put r10 +arm32-igc-run-end+)
        (arm32-mov-imm buf r0 0 0)
        (put r0 +arm32-igc-request+)
        (arm32-mov-imm buf r0 0 2)
        (put r0 +arm32-igc-done+)
        (want)
        (b retry)
        (here done)
        (str r9 sp 36)                           ; VA and VL, into the frame
        (str r10 sp 40)
        (arm32-pop buf #x5FFF)
        (arm32-bx buf lr)
        (here exhausted)
        (arm32-emit-fatal buf (format nil "~%Modus: heap exhausted (raise --dynamic-space-size)~%") 137))
      ;; ================= everything reachable: marked, and counted in r8 =========
      (here mark-all)
      (push1 lr)
      (ld r0 +arm32-igc-cursor+)                 ; the sweep's rest: no marks left
      (li r11 #xFFFFFFFF)
      (bl sweep)
      (ld r7 +arm32-igc-ms-base+)
      (ld r11 +arm32-igc-ms-end+)
      (arm32-mov-imm buf r0 0 0)
      (str r0 r7 0)                              ; the bottom
      (addi r7 r7 4)
      (put r0 +arm32-igc-deferred+)
      (mov r8 r0)
      (roots scan 4)
      ;; ---- the deferred children, until a pass defers none ----
      (let ((again (lbl)) (word (lbl)) (next (lbl)) (byte (lbl)) (hit (lbl)) (out (lbl))
            (over (lbl)))
        (here again)
        (ld r0 +arm32-igc-deferred+)
        (cmpi r0 0)
        (bc zs over)
        (arm32-mov-imm buf r0 0 0)
        (put r0 +arm32-igc-deferred+)
        (kind r0 r4)
        (add r1 r4 r5)
        (kind r1 r1)
        (arm32-push buf 3)                       ; [sp] the word of kinds, [sp+4] the end
        (here word)
        (ldr r0 sp 0)
        (ldr r1 sp 4)
        (li r3 #x40404040)
        (here next)
        (cmp r0 r1)
        (bc hs out)
        (ldr r2 r0 0)
        (arm32-tst buf r2 r3)
        (addi r0 r0 4)
        (bc zs next)
        (subi r0 r0 4)
        (str r0 sp 0)                            ; this word again after the trace
        (here byte)
        (ldrb r3 r0)
        (tsti r3 #x40)
        (bc ne hit)
        (addi r0 r0 1)
        (b byte)
        (here hit)
        (arm32-bic-imm buf r3 r3 0 #x40)
        (strb r3 r0)
        (granule r2 r0)
        (bl trace-in)
        (b word)
        (here out)
        (addi sp sp 8)
        (b again)
        (here over))
      (li r1 meta)
      (ldr r0 r1 32)
      (addi r0 r0 1)
      (str r0 r1 32)                             ; count it
      (arm32-pop buf (ash 1 lr))
      (want)
      (arm32-bx buf lr)
      ;; ================= MOVED: the slot at r0 names an object's new place ====
      ;; r7 the table, r8 #x01010101.  Keeps r0, r11; clobbers r1-r3, r9, r10, r12.
      (let ((ret (lbl)) (o (lbl)) (ok (lbl)) (word (lbl)) (part (lbl)) (sum (lbl)))
        (here moved)
        (ldr r1 r0 0)
        (andi r2 r1 15)
        (cmpi r2 1)
        (arm32-cmp-imm-cond buf ne r2 0 9)
        (bc ne ret)
        (arm32-bic-imm buf r1 r1 0 15)
        (sub r3 r1 r4)
        (cmp r3 r5)
        (bc hs ret)
        (kind r12 r1)
        (ldrb r10 r12)
        (cmpi r2 1)
        (bc ne o)
        (cmpi r10 #xA2)
        (bc ne ret)
        (b ok)
        (here o)
        (cmpi r10 #xA1)
        (bc ne ret)
        (here ok)
        ;; r1 = its block's destination; r3 its block's first kind byte's address
        (arm32-lsr-imm buf r3 r3 9)
        (add-lsl r1 r7 r3 2)
        (ldr r1 r1 0)
        (add-lsl r3 r4 r3 9)
        (kind r3 r3)
        (arm32-mov-imm buf r9 0 0)               ; four byte sums
        (here word)
        (sub r10 r12 r3)                         ; bytes left before it
        (cmpi r10 4)
        (bc lo part)
        (ldr r10 r3 0)
        (addi r3 r3 4)
        (arm32-dp-reg buf +arm-dp-and+ r10 r8 r10 :shift-type +arm-shift-lsr+ :shift-amt 5)
        (add r9 r9 r10)
        (b word)
        (here part)
        (cmp r3 r12)
        (bc hs sum)
        (ldrb r10 r3)
        (addi r3 r3 1)
        (arm32-lsr-imm buf r10 r10 5)
        (andi r10 r10 1)
        (add r9 r9 r10)
        (b part)
        (here sum)
        (arm32-mul buf r10 r9 r8)
        (arm32-lsr-imm buf r10 r10 24)
        (add-lsl r1 r1 r10 4)
        (arm32-orr buf r1 r1 r2)
        (str r1 r0 0)
        (here ret)
        (arm32-bx buf lr))
      ;; ================= the sweep, and the look ahead =================
      (finder sweep t)
      (finder measure nil)
      ;; ================= MARK: r0 = a slot's address =================
      (let ((value (lbl)) (pop (lbl)) (out (lbl)) (obj (lbl)) (slots (lbl)) (car-go (lbl))
            (cdr-full (lbl)) (slot-full (lbl)) (slot-go (lbl)))
        (here trace-in)                          ; r2 marked, r3 its kind
        (push1 lr)
        (b trace)
        (here scan)
        (push1 lr)
        (ldr r0 r0 0)
        (here value)
        (check r0 pop)
        (mark #x80)
        ;; -- r2 is marked; r3's low bits its kind: what it points at --
        (here trace)
        (andi r1 r3 3)
        (cmpi r1 2)
        (bc ne obj)
        (addi r8 r8 16)
        (ldr r9 r2 0)                            ; car
        (ldr r0 r2 4)                            ; cdr
        (check r9 value)
        (andi r1 r0 7)
        (cmpi r1 1)
        (bc ne car-go)                           ; the cdr is no pointer
        (cmp r7 r11)
        (bc hs cdr-full)
        (str r0 r7 0)
        (addi r7 r7 4)
        (here car-go)
        (mark #x80)
        (b trace)
        (here cdr-full)
        (defer)
        (b value)
        (here obj)
        (size lr r2 r12)
        (add r8 r8 lr)
        (leaf-p pop)
        (arm32-lsr-imm buf lr r12 8)
        (addi r9 r2 4)
        (add-lsl r10 r9 lr 2)
        (here slots)
        (cmp r9 r10)
        (bc hs pop)
        (ldr r0 r9 0)
        (addi r9 r9 4)
        (check r0 slots)
        (cmp r9 r10)
        (bc hs slot-go)                          ; its last slot
        (addi lr r7 8)
        (cmp lr r11)
        (bc hi slot-full)
        (str r9 r7 0)
        (str r10 r7 4)
        (mov r7 lr)
        (here slot-go)
        (mark #x80)
        (b trace)
        (here slot-full)
        (defer)
        (b slots)
        (here pop)
        (ldr r0 r7 -4)
        (cmpi r0 0)
        (bc zs out)
        (subi r7 r7 4)
        (andi r1 r0 7)
        (cmpi r1 1)
        (bc zs value)
        (mov r10 r0)
        (subi r7 r7 4)
        (ldr r9 r7 0)
        (b slots)
        (here out)
        (ret)))))

;;; MODUS_ARM32_OP_BYTES=FILE (build host only; the image is unchanged): the
;;; native bytes the translation emits per MVM opcode, with the number of
;;; instructions, written to FILE sorted by bytes -- translate-i386's census,
;;; for finding the inline sequences worth sharing.
(defvar *arm32-op-bytes*
  (let ((f (sb-ext:posix-getenv "MODUS_ARM32_OP_BYTES")))
    (and f (plusp (length f)) (cons f (make-hash-table)))))

(defun arm32-op-bytes-count (opcode n)
  (let ((e (or (gethash opcode (cdr *arm32-op-bytes*))
               (setf (gethash opcode (cdr *arm32-op-bytes*)) (list 0 0)))))
    (incf (first e) n)
    (incf (second e))))

(defun arm32-op-bytes-write ()
  (when *arm32-op-bytes*
    (let ((rows nil) (total 0))
      (maphash (lambda (op e)
                 (let ((oi (gethash op *opcode-table*)))
                   (incf total (first e))
                   (push (list (if oi (string (opcode-info-name oi)) (format nil "#x~X" op))
                               (first e) (second e))
                         rows)))
               (cdr *arm32-op-bytes*))
      (with-open-file (o (car *arm32-op-bytes*) :direction :output :if-exists :supersede)
        (format o "# opcode bytes count bytes/insn share   (total ~D)~%" total)
        (dolist (r (sort rows #'> :key #'second))
          (format o "~A ~D ~D ~,1F ~,1F%~%" (first r) (second r) (third r)
                  (/ (second r) (max 1 (third r))) (/ (* 100.0 (second r)) (max 1 total))))))))

(defvar *arm32-bytecode* nil "The bytecode being translated (for one-op lookahead).")
(defvar *arm32-label-map* nil "Its bytecode offset -> label map.")

(defun arm32-next-is-unlabelled-cons-p (next-pc)
  "True when the shared CONS is on and the instruction at NEXT-PC is a CONS
   that no branch lands on (the 68k's M68K-NEXT-IS-UNLABELLED-CONS-P)."
  (and *arm32-cons-label* *arm32-bytecode*
       (< next-pc (length *arm32-bytecode*))
       (null (gethash next-pc *arm32-label-map*))
       (eql (car (decode-instruction *arm32-bytecode* next-pc)) +op-cons+)))

(defvar *arm32-boot-tail* nil
  "After a translation with *BOOT-TAIL-PC*: (START . END), the byte range of
   the boot-only functions' native code in the translated buffer.")

(defun arm32-emit-resident-routines (buf)
  "What follows the image's resident functions, once: the software divide
   (ARMv5), the collector, the shared routines and stubs made so far, the
   exhausted message, the handler-frame helpers."
  (unless (arm32-hw-div-p)
    (arm32-emit-divmod buf))
  (when *arm32-gc-label*
    (if *arm32-inplace-gc*
        (arm32-emit-inplace-collector buf)
        (arm32-emit-gc-collector buf)))
  (when *arm32-cons-label*
    (arm32-emit-shared-routines buf))
  (arm32-emit-genarith-stubs buf)
  (arm32-emit-const-store-stubs buf)
  (when *arm32-exhausted-label*
    (arm32-emit-label buf *arm32-exhausted-label*)
    (arm32-emit-fatal buf (if *arm32-linux-mode*
                              (format nil "~%Modus: heap exhausted -- an allocation does not fit (raise --dynamic-space-size)~%")
                              (format nil "~%Modus: heap exhausted -- an allocation does not fit; this machine needs more RAM~%"))
                      137))
  (arm32-emit-hstack-helpers buf))

(defun arm32-emit-shared-routines (buf)
  "The shared CONS / OBJ-SUBTAG / ARRAY-LEN routines (*ARM32-SHARED*): the
   inline arms' instructions, with r12 for the operand and the result.  Only
   r12 and LR are touched; all three need LR as a second scratch, so they
   keep the return address on the stack."
  ;; CONS: car in r12, cdr pushed by the site.  The heap check first (the
  ;; site's GC-CHECK fused away), then mark, store, tag, bump.
  (arm32-emit-label buf *arm32-cons-label*)
  (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)               ; [sp] ret, [sp+4] cdr
  (arm32-cmp buf +arm-r9+ +arm-r10+)
  (arm32-emit buf (logior (ash +arm-cc-cs+ 28) #x0B000000))   ; BLCS collector
  (arm32-emit-fixup buf *arm32-gc-label* :bl)
  (arm32-str buf +arm-r12+ +arm-r9+ 0)
  (arm32-ldr buf +arm-r12+ +arm-sp+ 4)
  (arm32-str buf +arm-r12+ +arm-r9+ 4)
  (arm32-emit-kind-addr buf +arm-lr+ +arm-r9+)
  (arm32-mov-imm buf +arm-r12+ 0 2)
  (arm32-strb buf +arm-r12+ +arm-lr+ 0)
  (arm32-orr-imm buf +arm-r12+ +arm-r9+ 0 1)
  (arm32-add-imm buf +arm-r9+ +arm-r9+ 0 16)
  (arm32-ldr-post buf +arm-pc+ +arm-sp+ 8)                ; return, drop the cdr
  ;; OBJ-SUBTAG: the header's low byte TAGGED for a real heap object, else 0
  (let ((zero (mvm-make-label)))
    (arm32-emit-label buf *arm32-subtag-label*)
    (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
    (arm32-load-imm32 buf +arm-lr+ +t-value+)
    (arm32-cmp buf +arm-r12+ +arm-lr+)                     ; T?
    (arm32-b-cond buf +arm-cc-eq+ zero)
    (arm32-and-imm buf +arm-lr+ +arm-r12+ 0 #xF)
    (arm32-cmp-imm buf +arm-lr+ 0 +arm32-object-tag+)       ; an object?
    (arm32-b-cond buf +arm-cc-ne+ zero)
    (arm32-ldr buf +arm-r12+ +arm-r12+ (- +arm32-object-tag+))
    (arm32-and-imm buf +arm-r12+ +arm-r12+ 0 #xFF)
    (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)
    (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4)
    (arm32-emit-label buf zero)
    (arm32-mov-imm buf +arm-r12+ 0 0)
    (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4))
  ;; ARRAY-LEN: the header's count TAGGED for a real heap object, else 0
  (let ((zero (mvm-make-label)))
    (arm32-emit-label buf *arm32-array-len-label*)
    (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
    (arm32-load-imm32 buf +arm-lr+ +t-value+)
    (arm32-cmp buf +arm-r12+ +arm-lr+)                     ; T?
    (arm32-b-cond buf +arm-cc-eq+ zero)
    (arm32-and-imm buf +arm-lr+ +arm-r12+ 0 #xF)
    (arm32-cmp-imm buf +arm-lr+ 0 +arm32-object-tag+)       ; an object?
    (arm32-b-cond buf +arm-cc-ne+ zero)
    (arm32-ldr buf +arm-r12+ +arm-r12+ (- +arm32-object-tag+))
    (arm32-lsr-imm buf +arm-r12+ +arm-r12+ 8)
    (arm32-bic-imm buf +arm-r12+ +arm-r12+ 4 #xFF)
    (arm32-lsl-imm buf +arm-r12+ +arm-r12+ 1)
    (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4)
    (arm32-emit-label buf zero)
    (arm32-mov-imm buf +arm-r12+ 0 0)
    (arm32-ldr-post buf +arm-pc+ +arm-sp+ 4)))

(defun translate-mvm-to-arm32 (bytecode function-table &key (v7 nil))
  "Translate MVM bytecode to ARM32 native code.
   When V7 is T, emit ARMv7-A instructions (SDIV, MOVW/MOVT, DMB, LDREX/STREX).
   Returns an arm32-buffer."
  (setf *arm32-li-const-patches* nil
        ;; not where argument counts are left out (bare metal), as on i386
        *call-pad-bytes* (if (and *arm32-native-tier* (not *elide-fixed-nargs*)) 8 0)
        *arm32-pool-pending* nil
        *arm32-unimpl-opcodes* nil
        *arm32-boot-tail* nil)
  (let* ((*arm32-v7* v7)
         (*arm32-gc-label* (and (arm32-hosted-layout-p) (mvm-make-label)))
         (*arm32-exhausted-label* (and (arm32-hosted-layout-p) (mvm-make-label)))
         (*arm32-cons-label* (and *arm32-cl-bare* *arm32-shared* (mvm-make-label)))
         (*arm32-subtag-label* (and *arm32-cl-bare* *arm32-shared* (mvm-make-label)))
         (*arm32-array-len-label* (and *arm32-cl-bare* *arm32-shared* (mvm-make-label)))
         (*arm32-genarith-stubs* nil)
         (*arm32-const-store-stubs* nil)
         (*arm32-cons-stubs* nil)
         (*arm32-reg-routines* nil)
         (*arm32-stubs-emitted* nil)
         (*arm32-bytecode* bytecode)
         (*arm32-hstack-push-slow-label* (mvm-make-label))
         (*arm32-hstack-pop-ext-label* (and *arm32-linux-mode* (mvm-make-label)))
         (*arm32-island* nil) (*arm32-island-cap* 0) (*arm32-island-used* 0)
         (*arm32-island-veneers* nil)
         (buf (make-arm32-buffer))
         (label-map (make-hash-table :test 'eql))
         (*arm32-label-map* label-map)
         (bc bytecode)
         (len (length bc))
         (pc 0))

    ;; Pre-allocate divmod label (code emitted at end, after all functions)
    (unless (arm32-hw-div-p)
      (setf (arm32-buffer-div-label buf) (mvm-make-label)))

    ;; Emit prologue for the main entry
    (arm32-emit-prologue buf)

    ;; First pass: scan for branch targets
    (loop while (< pc len)
          do (let* ((decoded (decode-instruction bc pc))
                    (opcode (car decoded))
                    (operands (cadr decoded))
                    (new-pc (cddr decoded)))
               (let ((info (gethash opcode *opcode-table*)))
                 (when info
                   (let ((op-types (opcode-info-operands info)))
                     (cond
                       ((and (member :off32 op-types)
                             (not (member :reg op-types)))
                        (let* ((off (first operands))
                               (target (+ new-pc off)))
                          (unless (gethash target label-map)
                            (setf (gethash target label-map)
                                  (mvm-make-label)))))
                       ((and (member :off32 op-types)
                             (member :reg op-types))
                        (let* ((off (second operands))
                               (target (+ new-pc off)))
                          (unless (gethash target label-map)
                            (setf (gethash target label-map)
                                  (mvm-make-label)))))))))
               (setf pc new-pc)))

    ;; Register function entry points
    ;; function-table is a list of (name offset length) — same format as i386
    (when function-table
      (dolist (entry function-table)
        (let ((mvm-offset (second entry)))
          (unless (gethash mvm-offset label-map)
            (setf (gethash mvm-offset label-map) (mvm-make-label))))))

    ;; Second pass: translate instructions
    ;; FUNCTION ENTRIES ARE 16-ALIGNED (NOP-padded).  :fn-addr ORs
    ;; +tag-function+ (3) into the entry, and with 4-byte alignment alone an
    ;; entry at 4/8/12 mod 16 tags as 7/B/F -- not a function to anything that
    ;; reads the low nibble, and F is the collector's forwarding tag (the RV32
    ;; lost-cons bug).  x64/i386/riscv align for the same reason; cross.lisp
    ;; starts the native code itself on a 16-byte boundary.
    (let ((fn-starts (make-hash-table :test 'eql)))
      (dolist (entry function-table) (setf (gethash (second entry) fn-starts) t))
      (setf pc 0)
      (loop while (< pc len)
            do (progn
                 ;; THE BOOT-ONLY TAIL (compiler.lisp *BOOT-TAIL-LAST*: the
                 ;; functions only boot runs, laid out last): the resident
                 ;; routines go in front of it, so a restored core can give the
                 ;; tail's pages to the heap (boot-arm32-cl.lisp, i386's
                 ;; *I386-BOOT-TAIL*).  Its byte range is *ARM32-BOOT-TAIL*.
                 (when (gethash pc fn-starts) (arm32-pool-flush buf))
                 (arm32-pool-check buf)
                 (when (and *boot-tail-pc* (not *arm32-boot-tail*) (>= pc *boot-tail-pc*))
                   (arm32-emit-resident-routines buf)
                   (loop until (zerop (mod (arm32-current-index buf) 4))
                         do (arm32-emit buf #xE1A00000))
                   (setf *arm32-boot-tail* (cons (* 4 (arm32-current-index buf)) nil)))
                 (when (and *arm32-native-tier* (eql pc *arm32-export-marker-offset*))
                   (arm32-emit-native-exports buf))
                 (when (gethash pc fn-starts)
                   (arm32-maybe-emit-island buf (length function-table))
                   (loop until (zerop (mod (+ (* 4 (arm32-current-index buf)) (call-pad-bytes)) 16))
                         do (arm32-emit buf #xE1A00000)))        ; MOV r0, r0
                 ;; Emit label at current PC before translating
                 (let ((label (gethash pc label-map)))
                   (when label
                     (arm32-emit-label buf label)))
                 ;; The call pad (compiler.lisp, CALL PADS): B over a word of data
                 (when (and (plusp (call-pad-bytes)) (gethash pc fn-starts))
                   (multiple-value-bind (prepack fixed) (call-pad-notes pc)
                     (arm32-emit buf #xEA000000)                  ; b .+8
                     (arm32-emit buf (logior #x504B (ash prepack 16) (ash fixed 24)))))
                 (let* ((decoded (decode-instruction bc pc))
                        (opcode (car decoded))
                        (operands (cadr decoded))
                        (new-pc (cddr decoded)))
                   (if *arm32-op-bytes*
                       (let ((at (arm32-current-index buf)))
                         (arm32-translate-insn buf opcode operands new-pc label-map function-table)
                         (arm32-op-bytes-count opcode (* 4 (- (arm32-current-index buf) at))))
                       (arm32-translate-insn buf opcode operands new-pc label-map function-table))
                   (setf pc new-pc)))))
    (arm32-pool-flush buf)
    (arm32-op-bytes-write)

    ;; the resident routines, unless the boot-only tail came first (then they
    ;; are in front of it already); the stubs only the tail made, after it
    (if *arm32-boot-tail*
        (progn
          (arm32-emit-genarith-stubs buf)
          (arm32-emit-const-store-stubs buf)
          (setf (cdr *arm32-boot-tail*) (* 4 (arm32-current-index buf))))
        (arm32-emit-resident-routines buf))

    ;; Resolve branch fixups
    (arm32-resolve-fixups buf)
    (when *arm32-island*
      (format t "~&;; arm32: branch island at +~D MB, ~D of ~D veneers used~%"
              (floor (* 4 *arm32-island*) (ash 1 20)) *arm32-island-used* *arm32-island-cap*))
    (arm32-unimplemented-report)

    ;; Build fn-map: name → resolved native position
    (let ((fn-map (make-hash-table :test 'equal)))
      (when function-table
        (dolist (entry function-table)
          (let* ((name (first entry))
                 (mvm-offset (second entry))
                 (label (gethash mvm-offset label-map)))
            (when label
              ;; Label positions are instruction indices (word count),
              ;; convert to byte offsets for cross.lisp
              (setf (gethash name fn-map)
                    (* (gethash label (arm32-buffer-labels buf)) 4))))))
      (values buf fn-map))))

;;; ============================================================
;;; Installer
;;; ============================================================

(defparameter *arm32-linux-mode* nil
  "When true the target is a HOSTED Linux/ARM EABI ELF rather than bare metal:
   the serial traps become write(2)/read(2) and the exit trap becomes exit(2).
   Counterpart of *X64-LINUX-MODE*, *I386-LINUX-MODE* and *RISCV-LINUX-MODE*.

   ARM EABI PUTS THE SYSCALL NUMBER IN R7, not in the SVC immediate — `svc #0'
   with r7 = number and arguments in r0..r6.  (The obsolete OABI encoded the
   number in the instruction; kernels still accept it but nothing should emit
   it.)  The numbers (+ARM-LINUX-SYS-...+, above) are ARM's own table, close to i386's but not RV64's:
   write is 4 here and 64 there.")

(defun arm32-svc (buf)
  "SVC #0 — the EABI syscall instruction (0xEF000000)."
  (arm32-emit buf #xEF000000))

(defvar *arm32-cl-clock* :generic
  "The bare CL image's clock (boot-arm32-cl.lisp ARM32-CL-CLOCK): :GENERIC,
   the ARMv7 generic timer, or (:SP804 VA HZ), a board's free-running timer.")

(defparameter *arm32-cl-bare* nil
  "The bare-metal CL image (mvm/build-arm32-cl-repl.lisp, QEMU virt): BARE traps
   (PL011 serial, no syscalls) over the HOSTED address conventions -- globals at
   #x10000A00, the handler-case block at #x10000000, the native collector with
   boot-linux-arm32's heap geometry -- because its boot stub
   (boot/boot-arm32-cl.lisp) maps VA #x10000000.. to DRAM and lays the heap out
   exactly where the hosted stub's mmap puts it.  Set with
   ARM32-SET-CL-BARE-MODE.")

(defun arm32-hosted-layout-p ()
  "Hosted address conventions: a Linux image, or the bare CL image."
  (or *arm32-linux-mode* *arm32-cl-bare*))

(defun arm32-set-cl-bare-mode ()
  "Bare traps, hosted layout (see *ARM32-CL-BARE*)."
  (setf *arm32-linux-mode* nil
        *arm32-cl-bare* t
        *arm32-globals-base* #x10000A00))

(defun arm32-set-linux-mode (on)
  "Turn hosted mode on or off, moving the convention slots with it.

   One function so the mode and the addresses cannot drift apart: the RISC-V
   port learned that the hard way — its slot block lived at a bare-metal DRAM
   address and the first hosted image SIGSEGV'd on the first :set-nargs.  ARM32
   bare uses #x00600000 (RAM from 0 on raspi2b); hosted puts the block inside
   the mmap'd heap."
  (setf *arm32-linux-mode* (and on t))
  (setf *arm32-globals-base* (if on #x10000A00 #x00600000)))

;;; THE NATIVE TIER (mvm/jit-arm32-native.lisp): a runtime DEFUN translated by this
;;; file, baked into the image (MODUS_ARM32_JIT=1) -- the PowerPC tier's design.  The
;;; AOT side gives it:
;;;   - an EXPORT TABLE of the routines that are not functions -- the collector, the
;;;     handler-frame helpers, the software divide, the heap-exhausted stop and the
;;;     shared CONS / OBJ-SUBTAG / ARRAY-LEN routines -- emitted just before the code of
;;;     the marker function %NARM-EXPORT-TABLE (cross.lisp binds
;;;     *ARM32-EXPORT-MARKER-OFFSET*): "modusAXL", a count, then per routine its byte
;;;     offset from the magic, or #x7FFFFFFF;
;;;   - a ROOT WORD at +ARM32-NATIVE-CONST-ROOT+ for the vector of constants runtime
;;;     code loads, inside the low block the collector scans whole;
;;;   - on a bare board, the CODE AREA [+ARM32-NATIVE-AREA-ADDR+, + its size): RAM the
;;;     boot stub keeps out of its page pool (boot-arm32-cl.lisp), every address a fixnum.
(defparameter *arm32-native-tier* nil)
(defvar *arm32-export-marker-offset* nil
  "Bytecode offset of %NARM-EXPORT-TABLE in the module being translated, or NIL.")
(defconstant +arm32-native-const-root+ #x10000FBC
  "The 32-bit ports' free upper half of the 64-bit JIT bump word (i386's, ppc32's).")
(defconstant +arm32-native-area-addr+ #x02400000
  "Above an image and a saved core of up to ~36 MB (glass.wm's is ~33 MB); calls from here to
   the image's routines beyond a BL's reach go through veneers (jit-arm32-native.lisp).")
(defconstant +arm32-native-area-size+ #x01000000)
(defconstant +arm32-native-slack+ #x80000
  "From a saved core that carries native code, the area is that code and this much more for
   the code translated after (boot-arm32-cl's stub, scripts/arm32-core.py NATIVE_SLACK).")
(defvar *arm32-native-area* (list +arm32-native-area-addr+ +arm32-native-area-size+)
  "The native tier's code area, (VA BYTES): the constants above, or a bare board's :JIT-AREA (a
   small machine's, just past its image: the Palm's 64 MB).  The coinit carries it into the image.")

(defun arm32-native-export-labels (buf)
  "The routines jit-arm32-native.lisp reaches by address, in its order."
  (list *arm32-gc-label* *arm32-hstack-push-slow-label* *arm32-hstack-pop-ext-label*
        (arm32-buffer-div-label buf) *arm32-exhausted-label*
        *arm32-cons-label* *arm32-subtag-label* *arm32-array-len-label*))

(defun arm32-emit-native-exports (buf)
  (let ((magic (arm32-current-index buf)) (labels (arm32-native-export-labels buf)))
    (arm32-emit buf #x75646F6D)                       ; "modu"
    (arm32-emit buf #x4C584173)                       ; "sAXL"
    (arm32-emit buf (length labels))
    (dolist (l labels)
      (if l
          ;; :PCREL-ADD adds the target's byte position to the word: preset -magic
          (progn (arm32-emit buf (logand (- (* 4 magic)) #xFFFFFFFF))
                 (push (list (1- (arm32-current-index buf)) l :pcrel-add) (arm32-buffer-fixups buf)))
          (arm32-emit buf #x7FFFFFFF)))))

(defun install-arm32-translator ()
  "Install the ARM32 (ARMv5) translator into the target descriptor."
  (setf *arm32-globals-base* #x00600000)
  (let ((target *target-arm32*))
    (setf (target-translate-fn target) #'translate-mvm-to-arm32)
    (setf (target-emit-prologue target)
          (lambda (target buf)
            (declare (ignore target))
            (arm32-emit-prologue buf)))
    (setf (target-emit-epilogue target)
          (lambda (target buf)
            (declare (ignore target))
            (arm32-emit-epilogue buf)))
    target))

(defun install-armv7-translator ()
  "Install the ARMv7-A translator into the target descriptor."
  (setf *arm32-globals-base* #x40600000)
  (let ((target *target-armv7*))
    (setf (target-translate-fn target)
          (lambda (bytecode function-table)
            (translate-mvm-to-arm32 bytecode function-table :v7 t)))
    (setf (target-emit-prologue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*arm32-v7* t)) (arm32-emit-prologue buf))))
    (setf (target-emit-epilogue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*arm32-v7* t)) (arm32-emit-epilogue buf))))
    target))

(defun install-armv7-rpi-translator ()
  "Install the ARMv7-A RPi translator (PL011 UART at 0x3F201000)."
  (setf *arm32-globals-base* #x00600000)
  (let ((target *target-armv7-rpi*))
    (setf (target-translate-fn target)
          (lambda (bytecode function-table)
            (let ((*arm32-uart-override* #x3F201000))
              (translate-mvm-to-arm32 bytecode function-table :v7 t))))
    (setf (target-emit-prologue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*arm32-v7* t)) (arm32-emit-prologue buf))))
    (setf (target-emit-epilogue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*arm32-v7* t)) (arm32-emit-epilogue buf))))
    target))

;;; THE NATIVE TIER's emitter settings (jit-arm32-native.lisp %NARM-COINIT): host side.
(defun arm32-native-state-name-p (n)
  "A *ARM32-...* special that is a translation's own state (bound per translation,
   or the build's), not the emitter's configuration."
  (member n '("*ARM32-LABELS-HT*" "*ARM32-FN-LABELS*" "*ARM32-CODE-BYTES*" "*ARM32-FRAME-BYTES*"
              "*ARM32-LI-CONST-PATCHES*" "*ARM32-POOL-PENDING*" "*ARM32-ISLAND*" "*ARM32-ISLAND-CAP*"
              "*ARM32-ISLAND-USED*" "*ARM32-ISLAND-VENEERS*" "*ARM32-UNIMPL-OPCODES*" "*ARM32-BOOT-TAIL*"
              "*ARM32-STUBS-EMITTED*" "*ARM32-CONST-STORE-STUBS*" "*ARM32-CONS-STUBS*"
              "*ARM32-REG-ROUTINES*" "*ARM32-GENARITH-STUBS*" "*ARM32-GC-LABEL*" "*ARM32-CONS-LABEL*"
              "*ARM32-SUBTAG-LABEL*" "*ARM32-ARRAY-LEN-LABEL*" "*ARM32-EXHAUSTED-LABEL*"
              "*ARM32-HSTACK-PUSH-SLOW-LABEL*" "*ARM32-HSTACK-POP-EXT-LABEL*" "*ARM32-BYTECODE*"
              "*ARM32-LABEL-MAP*" "*ARM32-OP-BYTES*" "*ARM32-EXPORT-MARKER-OFFSET*" "*ARM32-V7*"
              "*ARM32-NATIVE-GEOMETRY*")
          :test #'string=))

(defun arm32-native-dumpable-p (v)
  (typecase v
    ((or number character string symbol) t)
    (cons (and (arm32-native-dumpable-p (car v)) (arm32-native-dumpable-p (cdr v))))
    (simple-vector (every #'arm32-native-dumpable-p v))
    (t nil)))

(defun arm32-native-coinit-text ()
  "Source text for jit-arm32-native.lisp's %NARM-COINIT body: SETQs giving the image's
   emitter the configuration this image was translated with (a DEFVAR's initial value
   never runs in the image): every bound *ARM32-...* special of MODUS.MVM that is
   configuration and readable data, and *ARM32-V7* as the board has it (the translation
   binds it, so its global value says nothing).  Called by cross.lisp's LATE-SOURCE-FILL."
  (let ((forms nil) (skipped nil) (pkg (find-package :modus.mvm)))
    (do-symbols (s pkg)
      (let ((n (symbol-name s)))
        (when (and (eq (symbol-package s) pkg) (boundp s)
                   (> (length n) 8) (string= "*ARM32-" n :end2 7)
                   (char= (char n (1- (length n))) #\*)
                   (not (constantp s))
                   (not (arm32-native-state-name-p n)))
          (if (arm32-native-dumpable-p (symbol-value s))
              (push (cons n (let ((*package* (find-package :keyword)))
                              (format nil "'~S" (symbol-value s))))
                    forms)
              (push n skipped)))))
    ;; hosted (Linux) images are ARMv7 (build-arm32-cli INSTALL-ARMV7-TRANSLATOR); a bare one is
    ;; as its board says
    (push (cons "*ARM32-V7*" (if (or *arm32-linux-mode*
                                     (and (fboundp 'arm32-cl-v7-p) (funcall 'arm32-cl-v7-p)))
                                 "t" "nil"))
          forms)
    (push (cons "*ARM32-NATIVE-GEOMETRY*"
                (format nil "'~S" (multiple-value-list (arm32-hosted-geometry))))
          forms)
    (setq forms (sort forms #'string< :key #'car))
    (format t "~&;; arm32 native tier: ~D emitter settings carried into the image~@[; not data: ~{~A~^ ~}~]~%"
            (length forms) (sort skipped #'string<))
    (with-output-to-string (o)
      (let ((*package* pkg) (*print-readably* nil) (*print-pretty* nil) (*print-base* 10)
            (*print-radix* nil) (*print-circle* nil))
        (format o "(progn")
        (dolist (f forms)
          (format o "~%    (setq ~A ~A)" (string-downcase (car f)) (cdr f)))
        (format o "~%    t)")))))
