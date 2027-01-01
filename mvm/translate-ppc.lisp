;;;; translate-ppc.lisp - MVM to PowerPC Translator (32-bit and 64-bit)
;;;;
;;;; Translates MVM virtual ISA bytecode to native PPC machine code.
;;;; Supports both PPC32 and PPC64 via the *ppc-64-bit* dynamic variable.
;;;;
;;;; PPC64 is big-endian with fixed 32-bit instruction words.
;;;; All instructions are naturally aligned on 4-byte boundaries.
;;;;
;;;; Register mapping (from target.lisp):
;;;;   V0  -> r3   (arg0, return value)
;;;;   V1  -> r4   (arg1)
;;;;   V2  -> r5   (arg2)
;;;;   V3  -> r6   (arg3)
;;;;   V4  -> r14  (callee-saved)
;;;;   V5  -> r15  (callee-saved)
;;;;   V6  -> r16  (callee-saved)
;;;;   V7  -> r17  (callee-saved)
;;;;   V8  -> r18  (callee-saved)
;;;;   V9-V15 -> stack spill
;;;;   VR  -> r3   (return value, aliases V0)
;;;;   VA  -> r19  (alloc pointer)
;;;;   VL  -> r20  (alloc limit)
;;;;   VN  -> r21  (NIL constant)
;;;;   VSP -> r1   (stack pointer)
;;;;   VFP -> r31  (frame pointer)
;;;;
;;;; Scratch registers: r0, r11, r12
;;;; Reserved: r2 (TOC pointer), r13 (thread pointer)
;;;;
;;;; Key PPC gotcha: r0 reads as literal 0 in some addressing modes
;;;; (instructions that use rA|0 operand format). Never use r0 as a
;;;; base register for loads/stores. Safe as scratch for arithmetic.
;;;;
;;;; Link Register (LR): branch-and-link target, used for call/return.
;;;; Count Register (CTR): used for indirect branches (mtctr/bctr).

(in-package :modus.mvm)

;;; ============================================================
;;; PPC64 Physical Register Encoding
;;; ============================================================

(defconstant +ppc-r0+   0)   ; Scratch (reads as 0 in some modes!)
(defconstant +ppc-r1+   1)   ; Stack pointer (VSP)
(defconstant +ppc-r2+   2)   ; TOC pointer (reserved)
(defconstant +ppc-r3+   3)   ; V0 / VR (arg0 / return)
(defconstant +ppc-r4+   4)   ; V1 (arg1)
(defconstant +ppc-r5+   5)   ; V2 (arg2)
(defconstant +ppc-r6+   6)   ; V3 (arg3)
(defconstant +ppc-r7+   7)   ; Available
(defconstant +ppc-r8+   8)   ; Available
(defconstant +ppc-r9+   9)   ; Available
(defconstant +ppc-r10+  10)  ; Available
(defconstant +ppc-r11+  11)  ; Scratch
(defconstant +ppc-r12+  12)  ; Scratch
(defconstant +ppc-r13+  13)  ; Thread pointer (reserved)
(defconstant +ppc-r14+  14)  ; V4 (callee-saved)
(defconstant +ppc-r15+  15)  ; V5 (callee-saved)
(defconstant +ppc-r16+  16)  ; V6 (callee-saved)
(defconstant +ppc-r17+  17)  ; V7 (callee-saved)
(defconstant +ppc-r18+  18)  ; V8 (callee-saved)
(defconstant +ppc-r19+  19)  ; VA (alloc pointer)
(defconstant +ppc-r20+  20)  ; VL (alloc limit)
(defconstant +ppc-r21+  21)  ; VN (NIL constant)
(defconstant +ppc-r31+  31)  ; VFP (frame pointer)

;;; ============================================================
;;; Virtual -> Physical Register Mapping
;;; ============================================================

(defparameter *ppc-vreg-map*
  (vector +ppc-r3+    ; V0
          +ppc-r4+    ; V1
          +ppc-r5+    ; V2
          +ppc-r6+    ; V3
          +ppc-r14+   ; V4
          +ppc-r15+   ; V5
          +ppc-r16+   ; V6
          +ppc-r17+   ; V7
          +ppc-r18+   ; V8
          nil nil nil  ; V9-V11 (spill)
          nil nil nil nil  ; V12-V15 (spill)
          +ppc-r3+    ; VR (aliases V0)
          +ppc-r19+   ; VA
          +ppc-r20+   ; VL
          +ppc-r21+   ; VN
          +ppc-r1+    ; VSP
          +ppc-r31+   ; VFP
          nil))        ; VPC

(defconstant +ppc-scratch0+ +ppc-r0+)   ; WARNING: reads as 0 in rA|0 modes
(defconstant +ppc-scratch1+ +ppc-r11+)
(defconstant +ppc-scratch2+ +ppc-r12+)

;;; ============================================================
;;; PPC32/64 Mode Selection
;;; ============================================================

(defvar *ppc-64-bit* t
  "When T, emit PPC64 instructions. When NIL, emit PPC32.")

(defconstant +ppc-frame-size+ 1248
  "PPC64 stack frame size: save area + spill + 128 frame slots.
   208 bytes used + 128*8 = 1232, rounded to 1248 for 16-byte alignment.

   ONE HUNDRED TWENTY-EIGHT SLOTS, NOT EIGHT.  The MVM compiler picks the
   `obj-ref VFP <idx>' index per function and tells the back end no bound,
   which is why translate-x64 reserves 128 and translate-aarch64 1024 bytes.
   Eight means a ninth local is addressed BELOW the frame, in the memory the
   next call's frame occupies.  Measured on RISC-V: MAKE-HASH-TABLE's &rest
   prologue alone reads frame slot 31.  -1248 still fits the 16-bit D-form
   displacement that stwu/stdu and the restoring addi use.")

(defconstant +ppc32-frame-size+ 688
  "PPC32 stack frame size: save area + spill + 128 frame slots.
   168 bytes used + 128*4 = 680, rounded to 688 for 8-byte alignment.
   Same 128-slot reasoning as +ppc-frame-size+.")

(defconstant +ppc-frame-slot-base+ 208
  "VFP-relative offset for frame slot 0 on PPC64 (locals via obj-ref VFP).
   Frame slots are at VFP + frame-slot-base + idx*word_size.
   PPC64: spill ends at 128+10*8=208, and 208+128*8=1232 fits the 1248-byte frame.")

(defconstant +ppc32-frame-slot-base+ 168
  "Same, for PPC32 — and it is NOT 208.

   Sharing the PPC64 constant put frame slot 0 at VFP+208 on a frame that is
   208 bytes TOTAL: every local written through a frame slot landed outside
   its own frame, on top of the caller's save area.  One `let` binding stayed
   in a register and survived; a parameter plus two bindings did not, and
   `(defun f (n) (let ((a 5) (b 2)) (+ a b)))` crashed ppc32 while the same
   source passed on all seven other targets — including ppc64, which shares
   this translator.

   +ppc32-frame-size+'s own docstring already assumed this value; only the constant
   disagreed.  Spill ends at 128+10*4=168, and 168+128*4=680 fits 688.")

(defun ppc-frame-slot-base ()
  "VFP-relative offset of frame slot 0 for the target being emitted."
  (if *ppc-64-bit* +ppc-frame-slot-base+ +ppc32-frame-slot-base+))

(defun ppc-word-size ()
  "Return the current word size (4 or 8)."
  (if *ppc-64-bit* 8 4))

(defun ppc-lr-slot ()
  "r1-relative offset of the saved LR, in THIS function's own frame: the top
   word, above the last of the 128 frame slots (1240 of 1248 on ppc64, 684 of
   688 on ppc32).

   LR used to go in the CALLER's linkage slot at old-r1 + 2*ws, the ABI place --
   but this back end passes arguments 5.. by PUSHING them, and old-r1 + 2*ws is
   exactly where the third pushed argument (parameter 7) lives.  A fixed-count
   copy could dodge that by running before the LR store; the &rest copy (trap
   #x0530) runs in the body, long after, so the only sound fix is to stop
   writing into the caller's area.  The epilogue and TAILCALL reload LR from
   here BEFORE popping the frame."
  (- (ppc-frame-size) (ppc-word-size)))

(defvar *ppc-frame-bytes* nil
  "Frame of the function being translated, set by a SIZED frame-enter; NIL
   means the fixed 128-slot frame.")

(defun ppc-sized-frame-bytes (slots)
  "Frame for SLOTS slots: save area + spills (frame-slot-base), the slots, and
   the LR word on top, 16-aligned.  NIL (fixed frame) for the unsized form."
  (if (= slots +frame-legacy-slots+)
      nil
      (logand (+ (ppc-frame-slot-base) (* slots (ppc-word-size)) (ppc-word-size) 15)
              (lognot 15))))

(defun ppc-frame-size ()
  "Return the current frame size."
  (or *ppc-frame-bytes*
      (if *ppc-64-bit* +ppc-frame-size+ +ppc32-frame-size+)))

;;; ============================================================
;;; PPC Code Buffer
;;; ============================================================

(defstruct ppc-buffer
  (words (make-array 32768))            ; grows (PPC-EMIT-WORD); position tracks fill
  (labels (make-hash-table :test 'eql))
  (fixups nil)      ; list of (word-index label-id type)
  (position 0)      ; byte position (always word-aligned)
  (word-count 0)    ; word index (position / 4)
  (pools nil)       ; veneer pools: (first-word-idx nslots slot-hash next-free)
  (split nil))      ; T: WORDS holds two 16-bit halves a word, high first

;;; VENEER POOLS.  A PowerPC `b'/`bl' reaches +-32 MB, and a CL image is more
;;; native code than that (34 MB, 2026-11-23), so a call from its end to a
;;; runtime function at its start does not fit.  Every +PPC-POOL-SPACING+ bytes,
;;; at a function boundary, the translator reserves a pool of veneer slots
;;; (jumped over); PPC-FIXUP-LABELS sends an out-of-range branch to a slot in a
;;; pool it can reach, and the slot jumps anywhere in 2^32, PC-relative:
;;;   stwu r1,-16(r1) ; stw r12,8(r1) ; mflr r0 ; bl .+4 ; mflr r12 ; mtlr r0
;;;   addis r12,r12,@ha ; addi r12,r12,@l ; mtctr r12 ; lwz r12,8(r1)
;;;   addi r1,r1,16 ; bctr
;;; LR comes back as it was (a `bl' to the slot keeps the caller's return
;;; address), and so does R12: the handler-frame stubs take their arguments in
;;; it (POP-EXT's destination is r12), and a veneer that used r12 as scratch made
;;; POP-EXT copy a frame over its own code the first time a far caller popped
;;; past the 46 in-memory frames.  Only r0 and CTR are clobbered.  One slot per
;;; (pool, target): a far target called from many sites costs one slot per pool.
(defconstant +ppc-pool-spacing+ (* 12 1024 1024))
(defconstant +ppc-pool-slots+ 4096)
(defconstant +ppc-veneer-words+ 12)

(defun ppc-maybe-emit-pool (buf)
  "At a function boundary: reserve a veneer pool if the last one (or the start)
   is +PPC-POOL-SPACING+ bytes back."
  (let ((last (if (ppc-buffer-pools buf) (* 4 (first (first (ppc-buffer-pools buf)))) 0)))
    (when (>= (- (ppc-buffer-position buf) last) +ppc-pool-spacing+)
      (let ((n (* +ppc-pool-slots+ +ppc-veneer-words+)))
        ;; b over the pool
        (ppc-emit-word buf (logior (ash 18 26) (* 4 (1+ n))))
        (let ((first (ppc-buffer-word-count buf)))
          (dotimes (i n) (ppc-emit-word buf #x7FE00008))      ; tw 31,0,0
          (push (list first +ppc-pool-slots+ (make-hash-table :test 'eql) 0)
                (ppc-buffer-pools buf)))))))

(defun ppc-veneer-for (buf insn-pos label-id target)
  "The byte position of a veneer slot, reachable by a branch at INSN-POS, that
   jumps to TARGET (label LABEL-ID)."
  (let ((reach (- (ash 1 25) (* 4 +ppc-pool-slots+ +ppc-veneer-words+))))
    (dolist (pool (ppc-buffer-pools buf)
                  (error "PPC: no veneer pool within reach of a branch at ~D" insn-pos))
      (destructuring-bind (first nslots slots next) pool
        (when (< (abs (- (* 4 first) insn-pos)) reach)
          (let ((slot (gethash label-id slots)))
            (unless slot
              (when (>= next nslots)
                (error "PPC: veneer pool at ~D is full (~D slots)" (* 4 first) nslots))
              (setq slot next)
              (setf (gethash label-id slots) slot
                    (car (cdddr pool)) (1+ next))
              (let* ((w (+ first (* slot +ppc-veneer-words+)))
                     (base (* 4 (+ w 4)))                   ; the mflr r12: LR after bl .+4
                     (r (- target base))
                     (ha (logand (ash (+ r #x8000) -16) #xFFFF))
                     (lo (logand r #xFFFF)))
                (loop for (hi . half) in (list '(#x9421 . #xFFF0)      ; stwu r1,-16(r1)
                                               '(#x9181 . #x0008)      ; stw r12,8(r1)
                                               '(#x7C08 . #x02A6)      ; mflr r0
                                               '(#x4800 . #x0005)      ; bl .+4
                                               '(#x7D88 . #x02A6)      ; mflr r12
                                               '(#x7C08 . #x03A6)      ; mtlr r0
                                               (cons #x3D8C ha)        ; addis r12,r12,ha
                                               (cons #x398C lo)        ; addi r12,r12,lo
                                               '(#x7D89 . #x03A6)      ; mtctr r12
                                               '(#x8181 . #x0008)      ; lwz r12,8(r1)
                                               '(#x3821 . #x0010)      ; addi r1,r1,16
                                               '(#x4E80 . #x0420))     ; bctr
                      for k from w
                      do (ppc-set-halves buf k hi half))))
            (return (* 4 (+ first (* slot +ppc-veneer-words+))))))))))

;;; PREEMPTION (the bare Mac, net/ppcmac-threads.lisp).  A thread's time slice
;;; ends at a TIMEBASE deadline: TBL's low 29 bits, in the word at
;;; +PPC-PREEMPT-DEADLINE+ (0: this thread is not preempted), which the
;;; scheduler writes at every switch.  A :SAFEPOINT -- a loop back-edge of a
;;; function that holds no raw word, so every live value is a tagged object the
;;; collector can see and move -- compares the clock with it, and past it saves
;;; every register translated code may have live (r0, r3-r12, CR, CTR, XER, LR,
;;; f14-f25: the FP vreg class) and the convention slots (nargs, cenv, mv-count),
;;; calls the scheduler (*PPC-PREEMPT-TARGET*, %CO-PREEMPT: a CO-YIELD), and puts
;;; it all back.  No interrupts: Open Firmware's vectors stay as they are.
(defconstant +ppc-preempt-deadline+ #x07240FF4)
(defconstant +ppc-preempt-count+ #x07240FFC)   ; safepoints until the clock is read again

(defvar *ppc-preempt-target* nil
  "The absolute address :SAFEPOINT calls when the time slice is over, or NIL:
   :SAFEPOINT is then a YIELD.  Bound by the runtime tier per translation.")

(defun ppc-emit-preempt-check (buf target)
  (let ((skip (mvm-make-label)) (s1 +ppc-scratch1+) (s2 +ppc-scratch2+)
        (fs 192) (gprs (list +ppc-r0+ +ppc-r3+ +ppc-r4+ +ppc-r5+ +ppc-r6+ +ppc-r7+
                             +ppc-r8+ +ppc-r9+ +ppc-r10+ +ppc-r11+ +ppc-r12+)))
    ;; ONE SAFEPOINT IN 16 READS THE CLOCK: MFTB waits for everything before it, some
    ;; 40 cycles on a 7447 -- two thirds of an empty loop's time.  The count, at
    ;; +PPC-PREEMPT-COUNT+, starts at 1 with each slice (net/ppcmac-threads.lisp %CO-ARM).
    (ppc-emit-li buf s1 +ppc-preempt-count+)
    (ppc-emit-lwz buf s2 s1 0)
    (ppc-emit-addi buf s2 s2 -1)
    (ppc-emit-cmpwi buf s2 0)
    (ppc-emit-stw buf s2 s1 0)
    (ppc-emit-bgt buf skip)
    (ppc-emit-li buf s2 16)
    (ppc-emit-stw buf s2 s1 0)
    ;; the check: deadline 0 = never; else due when (now - deadline) mod 2^29 >= 0
    (ppc-emit-li buf s1 +ppc-preempt-deadline+)
    (ppc-emit-lwz buf s1 s1 0)
    (ppc-emit-cmpwi buf s1 0)
    (ppc-emit-beq buf skip)
    (ppc-emit-word buf (logior #x7C0C42E6 (ash s2 21)))        ; mftb s2
    (ppc-emit-rlwinm buf s2 s2 0 3 31)                         ; low 29 bits
    (ppc-emit-subf buf s2 s1 s2)                               ; now - deadline
    (ppc-emit-rlwinm buf s2 s2 3 0 28)                         ; sign of the 29-bit difference to bit 0
    (ppc-emit-cmpwi buf s2 0)
    (ppc-emit-blt buf skip)
    ;; the slow path: the frame (back chain at 0), GPRs at 8.., SPRs, slots, FPRs at 96..
    (ppc-emit-stwu buf +ppc-r1+ +ppc-r1+ (- fs))
    (let ((o 8))
      (dolist (r gprs) (ppc-emit-stw buf r +ppc-r1+ o) (incf o 4)))
    (ppc-emit-word buf #x7C000026)                             ; mfcr r0
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 52)
    (ppc-emit-word buf #x7C0902A6)                             ; mfctr r0
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 56)
    (ppc-emit-word buf #x7C0102A6)                             ; mfxer r0
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 60)
    (ppc-emit-mflr buf +ppc-r0+)
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 64)
    (ppc-emit-load-abs buf +ppc-r0+ (ppc-nargs-addr))
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 68)
    (ppc-emit-load-abs buf +ppc-r0+ (ppc-cenv-addr))
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 72)
    (ppc-emit-load-abs buf +ppc-r0+ (ppc-mvcount-addr))
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 76)
    (dotimes (i 12) (ppc-emit-stfd buf (+ 14 i) +ppc-r1+ (+ 96 (* 8 i))))
    ;; the call: no arguments
    (ppc-emit-li buf +ppc-r0+ 0)
    (ppc-emit-store-abs buf +ppc-r0+ (ppc-nargs-addr))
    (ppc-emit-li buf +ppc-r12+ target)
    (ppc-emit-mtctr buf +ppc-r12+)
    (ppc-emit-bctrl buf)
    ;; and back
    (dotimes (i 12) (ppc-emit-lfd buf (+ 14 i) +ppc-r1+ (+ 96 (* 8 i))))
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 68)
    (ppc-emit-store-abs buf +ppc-r0+ (ppc-nargs-addr))
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 72)
    (ppc-emit-store-abs buf +ppc-r0+ (ppc-cenv-addr))
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 76)
    (ppc-emit-store-abs buf +ppc-r0+ (ppc-mvcount-addr))
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 64)
    (ppc-emit-mtlr buf +ppc-r0+)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 60)
    (ppc-emit-word buf #x7C0103A6)                             ; mtxer r0
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 56)
    (ppc-emit-word buf #x7C0903A6)                             ; mtctr r0
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 52)
    (ppc-emit-word buf #x7C0FF120)                             ; mtcrf #xFF, r0
    (let ((o 8))
      (dolist (r gprs) (ppc-emit-lwz buf r +ppc-r1+ o) (incf o 4)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ fs)
    (ppc-emit-label buf skip)))

(defvar *ppc-li-const-patches* nil
  "List of (NATIVE-BYTE-OFFSET . POOL-INDEX) recorded by +OP-LI-CONST+: at that
   offset is a LIS/ORI pair whose two 16-bit immediates cross.lisp's
   apply-li-const-patches fills with the constant-pool slot's tagged address.
   Reset at the start of every translation.")

(defun ppc-emit-word (buf word)
  "Emit a 32-bit PPC instruction word."
  (let ((idx (ppc-buffer-word-count buf)))
    ;; DOUBLE ON OVERFLOW, as arm32's buffer does.  It was a fixed 32768 words
    ;; (128 KB of code): every ladder image fits, a CL image does not.
    (when (ppc-buffer-split buf)
      (return-from ppc-emit-word
        (ppc-emit-halves buf (logand (ash word -16) #xFFFF) (logand word #xFFFF))))
    (when (>= idx (length (ppc-buffer-words buf)))
      (let ((new (make-array (* 2 (length (ppc-buffer-words buf))))))
        (replace new (ppc-buffer-words buf))
        (setf (ppc-buffer-words buf) new)))
    (setf (aref (ppc-buffer-words buf) idx) (logand word #xFFFFFFFF))
    (setf (ppc-buffer-word-count buf) (+ idx 1))
    (incf (ppc-buffer-position buf) 4)))

;;; AN INSTRUCTION AS TWO HALVES.  A 32-bit word is a bignum where a fixnum is
;;; 31 bits, so on the Mac itself every LOGIOR of a field and every store of a
;;; word consed: about a third of the time a function took to translate there
;;; (2.3 s for a stream cipher's, 2026-12-23).  The run-time tier's buffer is
;;; SPLIT: the emitters below hand it (high, low), each 16 bits, and no whole
;;; word is ever formed.  The image build's buffer keeps whole words.
(defun ppc-emit-halves (buf hi lo)
  "Emit the instruction word whose halves are HI and LO (16 bits each)."
  (if (ppc-buffer-split buf)
      (let* ((idx (ppc-buffer-word-count buf)) (words (ppc-buffer-words buf)) (i (* 2 idx)))
        (when (>= (+ i 1) (length words))
          (let ((new (make-array (* 2 (length words)))))
            (replace new words)
            (setf (ppc-buffer-words buf) new words new)))
        (setf (aref words i) hi
              (aref words (+ i 1)) lo
              (ppc-buffer-word-count buf) (+ idx 1)
              (ppc-buffer-position buf) (+ (ppc-buffer-position buf) 4)))
      (ppc-emit-word buf (logior (ash hi 16) lo))))

(defun ppc-word-hi (buf i)
  (if (ppc-buffer-split buf)
      (aref (ppc-buffer-words buf) (* 2 i))
      (logand (ash (aref (ppc-buffer-words buf) i) -16) #xFFFF)))

(defun ppc-word-lo (buf i)
  (if (ppc-buffer-split buf)
      (aref (ppc-buffer-words buf) (+ (* 2 i) 1))
      (logand (aref (ppc-buffer-words buf) i) #xFFFF)))

(defun ppc-set-halves (buf i hi lo)
  "Word I of BUF := the halves HI, LO."
  (let ((words (ppc-buffer-words buf)))
    (if (ppc-buffer-split buf)
        (setf (aref words (* 2 i)) hi (aref words (+ (* 2 i) 1)) lo)
        (setf (aref words i) (logior (ash hi 16) lo)))
    nil))

(defun ppc-half-hi (opcode rt ra)
  "The high half every form shares: opcode:6, two 5-bit fields."
  (logior (ash (logand opcode #x3F) 10) (ash (logand rt #x1F) 5) (logand ra #x1F)))

;; PPC-<X>-FORM's encodings (below), emitted.
(defun ppc-emit-d-form (buf opcode rt ra d)
  (ppc-emit-halves buf (ppc-half-hi opcode rt ra) (logand d #xFFFF)))

(defun ppc-emit-x-form (buf opcode rt ra rb xo &optional (rc 0))
  (ppc-emit-halves buf (ppc-half-hi opcode rt ra)
                   (logior (ash (logand rb #x1F) 11) (ash (logand xo #x3FF) 1) (logand rc 1))))

(defun ppc-emit-xo-form (buf opcode rt ra rb xo &optional (oe 0) (rc 0))
  (ppc-emit-halves buf (ppc-half-hi opcode rt ra)
                   (logior (ash (logand rb #x1F) 11) (ash (logand oe 1) 10)
                           (ash (logand xo #x1FF) 1) (logand rc 1))))

(defun ppc-emit-xl-form (buf opcode bo bi xo &optional (lk 0))
  (ppc-emit-halves buf (ppc-half-hi opcode bo bi)
                   (logior (ash (logand xo #x3FF) 1) (logand lk 1))))

(defun ppc-emit-i-form (buf opcode li &optional (aa 0) (lk 0))
  (let ((v (logand li #xFFFFFF)))
    (ppc-emit-halves buf (logior (ash (logand opcode #x3F) 10) (ash v -14))
                     (logior (ash (logand v #x3FFF) 2) (ash (logand aa 1) 1) (logand lk 1)))))

(defun ppc-emit-b-form (buf opcode bo bi bd &optional (aa 0) (lk 0))
  (ppc-emit-halves buf (ppc-half-hi opcode bo bi)
                   (logior (ash (logand bd #x3FFF) 2) (ash (logand aa 1) 1) (logand lk 1))))

(defun ppc-current-offset (buf)
  "Current byte offset in the code buffer."
  (ppc-buffer-position buf))

(defun ppc-emit-label (buf label-id)
  "Record current position as a branch target."
  (setf (gethash label-id (ppc-buffer-labels buf))
        (ppc-buffer-position buf)))

(defun ppc-emit-fixup (buf label-id fixup-type)
  "Record a fixup for later resolution.
   FIXUP-TYPE is :branch14 (conditional) or :branch24 (unconditional) or :branch-hi/lo."
  (push (list (1- (ppc-buffer-word-count buf)) label-id fixup-type)
        (ppc-buffer-fixups buf)))

(defun ppc-fixup-labels (buf)
  "Resolve all branch label references.  Asserts each branch's signed
   immediate fits before encoding; over-range silently truncates.
   :branch24 = ±2^25 bytes (signed 26-bit byte offset, LI shifted)
   :branch14 = ±2^15 bytes (signed 16-bit byte offset, BD shifted)"
  (progn
    (dolist (fixup (ppc-buffer-fixups buf))
      (destructuring-bind (word-idx label-id fixup-type) fixup
        (let* ((target (gethash label-id (ppc-buffer-labels buf)))
               (insn-pos (* word-idx 4))
               (rel (- target insn-pos)))
          (unless target
            (error "PPC: undefined label ~D" label-id))
          (when (consp fixup-type)
            ;; (:DIFF32 . ANCHOR): the word is TARGET - ANCHOR (the export table)
            (let ((d (- target (cdr fixup-type))))
              (ppc-set-halves buf word-idx (logand (ash d -16) #xFFFF) (logand d #xFFFF)))
            (setq fixup-type :done))
          (ecase fixup-type
            (:done nil)
            ;; PC-RELATIVE ADDRESS HALVES for +op-fn-addr+.  The sequence is
            ;;   bl .+4 ; mflr rT ; addis rT,rT,@ha ; addi rT,rT,@l ; ori rT,rT,3
            ;; and LR holds the address of the MFLR, so both halves are measured
            ;; from it: one word before the ADDIS, two before the ADDI.  @ha is
            ;; the high half pre-incremented when the low half's sign bit is set,
            ;; because ADDI sign-extends its immediate.
            (:pcrel-ha
             (let* ((r (- target (* (1- word-idx) 4)))
                    (ha (logand (ash (+ r #x8000) -16) #xFFFF)))
               (ppc-set-halves buf word-idx (ppc-word-hi buf word-idx) ha)))
            (:pcrel-lo
             (let ((r (- target (* (- word-idx 2) 4))))
               (ppc-set-halves buf word-idx (ppc-word-hi buf word-idx) (logand r #xFFFF))))
            (:branch24
             ;; I-form: bits 6-29 hold offset/4, bit 30=AA, bit 31=LK
             ;; The offset is sign-extended 26-bit, shifted right 2
             ;; Out of reach: through a veneer (PPC-VENEER-FOR).
             (unless (<= (- (ash 1 25)) rel (1- (ash 1 25)))
               (setq rel (- (ppc-veneer-for buf insn-pos label-id target) insn-pos)))
             (unless (<= (- (ash 1 25)) rel (1- (ash 1 25)))
               (error "PPC :branch24 rel ~D out of range ±2^25 at ~
                       word-idx ~D — would silently truncate"
                      rel word-idx))
             (let ((field (logand (ash rel -2) #xFFFFFF)))
               (ppc-set-halves buf word-idx
                               (logior (logand (ppc-word-hi buf word-idx) #xFC00) (ash field -14))
                               (logior (logand (ppc-word-lo buf word-idx) 3)
                                       (ash (logand field #x3FFF) 2)))))
            (:branch14
             ;; B-form: bits 16-29 hold offset/4, bit 30=AA, bit 31=LK
             ;; Out of reach from an MVM instruction: noted, to be emitted long
             ;; by the next translation (see PPC-EMIT-BC).
             (let ((site (and *ppc-branch14-sites* (gethash word-idx *ppc-branch14-sites*))))
               (when (and site (not (<= (- (ash 1 15)) rel (1- (ash 1 15)))))
                 (pushnew site *ppc-branch14-overflow*)
                 (setq rel 0)))
             (unless (<= (- (ash 1 15)) rel (1- (ash 1 15)))
               (error "PPC :branch14 rel ~D out of range ±2^15 at ~
                       word-idx ~D — would silently truncate"
                      rel word-idx))
             (let ((field (logand (ash rel -2) #x3FFF)))
               (ppc-set-halves buf word-idx (ppc-word-hi buf word-idx)
                               (logior (logand (ppc-word-lo buf word-idx) 3) (ash field 2)))))))))))

(defun ppc-buffer-to-bytes (buf)
  "Convert the PPC word buffer to a big-endian byte vector."
  (let* ((nwords (ppc-buffer-word-count buf))
         (bytes (make-array (* nwords 4))))
    (dotimes (i nwords bytes)
      (let ((hi (ppc-word-hi buf i)) (lo (ppc-word-lo buf i)))
        ;; Big-endian: MSB first
        (setf (aref bytes (+ (* i 4) 0)) (ash hi -8)
              (aref bytes (+ (* i 4) 1)) (logand hi #xFF)
              (aref bytes (+ (* i 4) 2)) (ash lo -8)
              (aref bytes (+ (* i 4) 3)) (logand lo #xFF))))))

;;; ============================================================
;;; PPC64 Instruction Encoding
;;; ============================================================
;;;
;;; PPC uses a fixed 32-bit instruction format. Major formats:
;;; - I-form:  [opcode:6 | LI:24 | AA:1 | LK:1]
;;; - B-form:  [opcode:6 | BO:5 | BI:5 | BD:14 | AA:1 | LK:1]
;;; - D-form:  [opcode:6 | RT:5 | RA:5 | D:16]
;;; - DS-form: [opcode:6 | RT:5 | RA:5 | DS:14 | XO:2]
;;; - X-form:  [opcode:6 | RT:5 | RA:5 | RB:5 | XO:10 | Rc:1]
;;; - XO-form: [opcode:6 | RT:5 | RA:5 | RB:5 | OE:1 | XO:9 | Rc:1]
;;; - XL-form: [opcode:6 | BO:5 | BI:5 | 0:5 | XO:10 | LK:1]
;;; - M-form:  [opcode:6 | RS:5 | RA:5 | SH:5 | MB:5 | ME:5 | Rc:1]

(defun ppc-d-form (opcode rt ra d)
  "Encode D-form: opcode RT, D(RA)"
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand rt #x1F) 21)
          (ash (logand ra #x1F) 16)
          (logand d #xFFFF)))

(defun ppc-ds-form (opcode rt ra ds xo)
  "Encode DS-form: opcode RT, DS(RA) - for ld/std.

   The DS field holds displacement/4 — the low two bits are the XO field —
   so a displacement that is not a multiple of 4 CANNOT be encoded.  This
   used to (ash ds -2) it away silently, which turned an offset of -1 (what
   `ws - +tag-object+` comes to on ppc64: 8 - 9) into -4 and read the wrong
   word.  Refuse instead: the caller must fold the tag into the base
   register, which is what :obj-ref already does."
  (assert (zerop (logand ds 3)) (ds)
          "PPC DS-form displacement ~D is not a multiple of 4 — ld/std cannot ~
           encode it.  Fold the object tag into the base register first." ds)
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand rt #x1F) 21)
          (ash (logand ra #x1F) 16)
          (ash (logand (ash ds -2) #x3FFF) 2)
          (logand xo #x3)))

(defun ppc-x-form (opcode rt ra rb xo &optional (rc 0))
  "Encode X-form: opcode RT, RA, RB, XO"
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand rt #x1F) 21)
          (ash (logand ra #x1F) 16)
          (ash (logand rb #x1F) 11)
          (ash (logand xo #x3FF) 1)
          (logand rc 1)))

(defun ppc-xo-form (opcode rt ra rb xo &optional (oe 0) (rc 0))
  "Encode XO-form: opcode RT, RA, RB, OE, XO"
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand rt #x1F) 21)
          (ash (logand ra #x1F) 16)
          (ash (logand rb #x1F) 11)
          (ash (logand oe 1) 10)
          (ash (logand xo #x1FF) 1)
          (logand rc 1)))

(defun ppc-xl-form (opcode bo bi xo &optional (lk 0))
  "Encode XL-form: opcode BO, BI, XO (for bclr, bcctr)"
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand bo #x1F) 21)
          (ash (logand bi #x1F) 16)
          (ash 0 11)              ; reserved bits
          (ash (logand xo #x3FF) 1)
          (logand lk 1)))

(defun ppc-i-form (opcode li &optional (aa 0) (lk 0))
  "Encode I-form: opcode LI (for b, bl)"
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand li #xFFFFFF) 2)
          (ash (logand aa 1) 1)
          (logand lk 1)))

(defun ppc-b-form (opcode bo bi bd &optional (aa 0) (lk 0))
  "Encode B-form: opcode BO, BI, BD (conditional branches)"
  (logior (ash (logand opcode #x3F) 26)
          (ash (logand bo #x1F) 21)
          (ash (logand bi #x1F) 16)
          (ash (logand bd #x3FFF) 2)
          (ash (logand aa 1) 1)
          (logand lk 1)))

(defun ppc-md-form (opcode rs ra sh mb xo &optional (rc 0))
  "Encode MD-form: opcode RS, RA, SH, MB, XO (for rotate/shift 64-bit)"
  (let ((sh-lo (logand sh #x1F))
        (sh-hi (logand (ash sh -5) #x1)))
    (logior (ash (logand opcode #x3F) 26)
            (ash (logand rs #x1F) 21)
            (ash (logand ra #x1F) 16)
            (ash sh-lo 11)
            ;; The 6-bit mask field is stored ROTATED: mb[0:4] then mb[5]
            ;; (IBM numbering), i.e. ((mb & 31) << 1) | (mb >> 5).  It was
            ;; stored straight, so rldicl r3,r4,60,4 assembled as ...,60,2 and
            ;; ppc-emit-li's 64-bit rldicr ...,32,31 as ...,32,47 (objdump).
            (ash (logior (ash (logand mb #x1F) 1) (logand (ash mb -5) 1)) 5)
            (ash (logand xo #x7) 2)
            (ash sh-hi 1)
            (logand rc 1))))

;;; ============================================================
;;; PPC64 Instruction Emitters
;;; ============================================================

;;; --- Load / Store (64-bit) ---

(defun ppc-emit-ld (buf rt ra offset)
  "LD rt, offset(ra) - 64-bit load (DS-form, opcode 58, XO=0)"
  (ppc-emit-word buf (ppc-ds-form 58 rt ra offset 0)))

(defun ppc-emit-std (buf rs ra offset)
  "STD rs, offset(ra) - 64-bit store (DS-form, opcode 62, XO=0)"
  (ppc-emit-word buf (ppc-ds-form 62 rs ra offset 0)))

(defun ppc-emit-lwz (buf rt ra offset)
  "LWZ rt, offset(ra) - 32-bit unsigned load"
  (ppc-emit-d-form buf 32 rt ra offset))

(defun ppc-emit-stw (buf rs ra offset)
  "STW rs, offset(ra) - 32-bit store"
  (ppc-emit-d-form buf 36 rs ra offset))

(defun ppc-emit-lhz (buf rt ra offset)
  "LHZ rt, offset(ra) - 16-bit unsigned load"
  (ppc-emit-d-form buf 40 rt ra offset))

(defun ppc-emit-sth (buf rs ra offset)
  "STH rs, offset(ra) - 16-bit store"
  (ppc-emit-d-form buf 44 rs ra offset))

(defun ppc-emit-lbz (buf rt ra offset)
  "LBZ rt, offset(ra) - 8-bit unsigned load"
  (ppc-emit-d-form buf 34 rt ra offset))

(defun ppc-emit-stb (buf rs ra offset)
  "STB rs, offset(ra) - 8-bit store"
  (ppc-emit-d-form buf 38 rs ra offset))

;;; --- Arithmetic ---

(defun ppc-emit-add (buf rt ra rb)
  "ADD rt, ra, rb (XO-form, opcode 31, XO=266)"
  (ppc-emit-xo-form buf 31 rt ra rb 266))

(defun ppc-emit-addi (buf rt ra si)
  "ADDI rt, ra, si - add immediate (D-form, opcode 14)
   When RA=0, this loads the sign-extended immediate into RT."
  (ppc-emit-d-form buf 14 rt ra (logand si #xFFFF)))

(defun ppc-emit-addis (buf rt ra si)
  "ADDIS rt, ra, si - add immediate shifted (D-form, opcode 15)"
  (ppc-emit-d-form buf 15 rt ra (logand si #xFFFF)))

(defun ppc-emit-subf (buf rt ra rb)
  "SUBF rt, ra, rb - subtract from: rt = rb - ra (XO-form, opcode 31, XO=40)"
  (ppc-emit-xo-form buf 31 rt ra rb 40))

(defun ppc-emit-neg (buf rt ra)
  "NEG rt, ra (XO-form, opcode 31, XO=104)"
  (ppc-emit-xo-form buf 31 rt ra 0 104))

(defun ppc-emit-mullw (buf rt ra rb)
  "MULLW rt, ra, rb - multiply low word (XO-form, opcode 31, XO=235)"
  (ppc-emit-xo-form buf 31 rt ra rb 235))

(defun ppc-emit-mulld (buf rt ra rb)
  "MULLD rt, ra, rb - multiply low doubleword (XO-form, opcode 31, XO=233)"
  (ppc-emit-xo-form buf 31 rt ra rb 233))

(defun ppc-emit-divd (buf rt ra rb)
  "DIVD rt, ra, rb - divide doubleword (XO-form, opcode 31, XO=489)"
  (ppc-emit-xo-form buf 31 rt ra rb 489))

;;; --- Logical ---

(defun ppc-emit-and (buf ra rs rb)
  "AND ra, rs, rb (X-form, opcode 31, XO=28)"
  (ppc-emit-x-form buf 31 rs ra rb 28))

(defun ppc-emit-or (buf ra rs rb)
  "OR ra, rs, rb (X-form, opcode 31, XO=444)"
  (ppc-emit-x-form buf 31 rs ra rb 444))

(defun ppc-emit-xor (buf ra rs rb)
  "XOR ra, rs, rb (X-form, opcode 31, XO=316)"
  (ppc-emit-x-form buf 31 rs ra rb 316))

(defun ppc-emit-andi-dot (buf ra rs ui)
  "ANDI. ra, rs, ui - AND immediate with record (D-form, opcode 28)"
  (ppc-emit-d-form buf 28 rs ra (logand ui #xFFFF)))

(defun ppc-emit-ori (buf ra rs ui)
  "ORI ra, rs, ui - OR immediate (D-form, opcode 24)"
  (ppc-emit-d-form buf 24 rs ra (logand ui #xFFFF)))

(defun ppc-emit-oris (buf ra rs ui)
  "ORIS ra, rs, ui - OR immediate shifted (D-form, opcode 25)"
  (ppc-emit-d-form buf 25 rs ra (logand ui #xFFFF)))

(defun ppc-emit-xori (buf ra rs ui)
  "XORI ra, rs, ui (D-form, opcode 26)"
  (ppc-emit-d-form buf 26 rs ra (logand ui #xFFFF)))

;;; --- Shift ---

(defun ppc-emit-sld (buf ra rs rb)
  "SLD ra, rs, rb - shift left doubleword (X-form, opcode 31, XO=27)"
  (ppc-emit-x-form buf 31 rs ra rb 27))

(defun ppc-emit-srd (buf ra rs rb)
  "SRD ra, rs, rb - shift right doubleword (X-form, opcode 31, XO=539)"
  (ppc-emit-x-form buf 31 rs ra rb 539))

(defun ppc-emit-srad (buf ra rs rb)
  "SRAD ra, rs, rb - shift right algebraic doubleword (X-form, opcode 31, XO=794)"
  (ppc-emit-x-form buf 31 rs ra rb 794))

(defun ppc-emit-sradi (buf ra rs sh)
  "SRADI ra, rs, sh - shift right algebraic doubleword immediate
   (XS-form: opcode 31, XO=413, sh split across bits)"
  (let ((sh-lo (logand sh #x1F))
        (sh-hi (logand (ash sh -5) 1)))
    (ppc-emit-word buf (logior (ash 31 26)
                               (ash (logand rs #x1F) 21)
                               (ash (logand ra #x1F) 16)
                               (ash sh-lo 11)
                               (ash 413 2)
                               (ash sh-hi 1)))))

(defun ppc-emit-rldicl (buf ra rs sh mb)
  "RLDICL ra, rs, sh, mb - rotate left dword then clear left (MD-form, XO=0)"
  (ppc-emit-word buf (ppc-md-form 30 rs ra sh mb 0)))

;;; --- Compare ---

(defun ppc-emit-cmpd (buf ra rb)
  "CMPD cr0, ra, rb - compare doubleword signed (X-form, opcode 31, XO=0)
   BF=0 (cr0), L=1 (64-bit)"
  (ppc-emit-x-form buf 31 1 ra rb 0))  ; BF=0,L=1 -> RT field = 1

(defun ppc-emit-cmpdi (buf ra si)
  "CMPDI cr0, ra, si - compare doubleword immediate (D-form, opcode 11)
   BF=0, L=1"
  (ppc-emit-d-form buf 11 1 ra (logand si #xFFFF)))  ; BF=0,L=1 -> RT=1

(defun ppc-emit-cmpld (buf ra rb)
  "CMPLD cr0, ra, rb - compare logical doubleword unsigned (X-form, opcode 31, XO=32)"
  (ppc-emit-x-form buf 31 1 ra rb 32))  ; BF=0,L=1

;;; --- Branch ---

;; Branch condition (BO) encodings:
;; BO=12 (0b01100) = branch if condition true
;; BO=4  (0b00100) = branch if condition false
;; BO=20 (0b10100) = branch always (unconditional)
;; BI field for cr0: 0=LT, 1=GT, 2=EQ, 3=SO

(defconstant +ppc-bo-true+  12)   ; Branch if condition true
(defconstant +ppc-bo-false+  4)   ; Branch if condition false
(defconstant +ppc-bo-always+ 20)  ; Branch always

(defconstant +ppc-bi-lt+ 0)  ; CR0 LT bit
(defconstant +ppc-bi-gt+ 1)  ; CR0 GT bit
(defconstant +ppc-bi-eq+ 2)  ; CR0 EQ bit
(defconstant +ppc-bi-so+ 3)  ; CR0 SO bit

(defun ppc-emit-b (buf &optional label-id)
  "B target - unconditional branch (I-form, opcode 18)"
  (ppc-emit-i-form buf 18 0)
  (when label-id
    (ppc-emit-fixup buf label-id :branch24)))

(defun ppc-emit-bl (buf &optional label-id)
  "BL target - branch and link (I-form, opcode 18, LK=1)"
  (ppc-emit-i-form buf 18 0 0 1)
  (when label-id
    (ppc-emit-fixup buf label-id :branch24)))

;;; BRANCH RELAXATION.  A conditional branch reaches +-32 KB, and some functions
;;; in a CL image are bigger than that.  TRANSLATE-MVM-TO-PPC translates, notes
;;; the MVM instruction of every conditional branch that did not reach, and
;;; translates again with those emitted long: the inverted condition over a `b'.
(defvar *ppc-cur-mvm-pc* nil "The MVM pc being translated, or NIL (stubs).")
(defvar *ppc-long-branch-pcs* nil
  "MVM pcs whose conditional branches are emitted long (a hash table), or NIL.")
(defvar *ppc-branch14-sites* nil
  "Word index of a conditional branch -> the MVM pc that emitted it.")
(defvar *ppc-branch14-overflow* nil
  "MVM pcs whose conditional branches did not reach, this translation.")

(defun ppc-emit-bc (buf bo bi &optional label-id)
  "BC bo, bi, target - conditional branch (B-form, opcode 16)"
  (if (and label-id *ppc-cur-mvm-pc* *ppc-long-branch-pcs*
           (gethash *ppc-cur-mvm-pc* *ppc-long-branch-pcs*)
           (member bo (list +ppc-bo-true+ +ppc-bo-false+)))
      ;; long: bc !cond, .+8 ; b target
      (progn
        (ppc-emit-b-form buf 16 (if (= bo +ppc-bo-true+) +ppc-bo-false+ +ppc-bo-true+) bi 2)
        (ppc-emit-b buf label-id))
      (progn
        (ppc-emit-b-form buf 16 bo bi 0)
        (when label-id
          (when (and *ppc-cur-mvm-pc* *ppc-branch14-sites*)
            (setf (gethash (1- (ppc-buffer-word-count buf)) *ppc-branch14-sites*) *ppc-cur-mvm-pc*))
          (ppc-emit-fixup buf label-id :branch14)))))

(defun ppc-emit-beq (buf &optional label-id)
  "BEQ target"
  (ppc-emit-bc buf +ppc-bo-true+ +ppc-bi-eq+ label-id))

(defun ppc-emit-bne (buf &optional label-id)
  "BNE target"
  (ppc-emit-bc buf +ppc-bo-false+ +ppc-bi-eq+ label-id))

(defun ppc-emit-blt (buf &optional label-id)
  "BLT target"
  (ppc-emit-bc buf +ppc-bo-true+ +ppc-bi-lt+ label-id))

(defun ppc-emit-bge (buf &optional label-id)
  "BGE target"
  (ppc-emit-bc buf +ppc-bo-false+ +ppc-bi-lt+ label-id))

(defun ppc-emit-bgt (buf &optional label-id)
  "BGT target"
  (ppc-emit-bc buf +ppc-bo-true+ +ppc-bi-gt+ label-id))

(defun ppc-emit-ble (buf &optional label-id)
  "BLE target"
  (ppc-emit-bc buf +ppc-bo-false+ +ppc-bi-gt+ label-id))

(defun ppc-emit-sc (buf)
  "SC -- system call.  SC-form, opcode 17, with bit 30 set: 0x44000002.
   Linux/PowerPC passes the syscall number in r0 and arguments in r3..r8, and
   returns in r3.  An error is signalled by CR0.SO rather than by a negative
   return, so a caller that only checks the sign cannot see errno on this
   architecture -- nothing here checks either, but it is the difference that
   matters if something starts to."
  (ppc-emit-word buf #x44000002))

(defun ppc-emit-blr (buf)
  "BLR - branch to link register (return) (XL-form, opcode 19, XO=16)"
  (ppc-emit-xl-form buf 19 +ppc-bo-always+ 0 16))

(defun ppc-emit-bctr (buf)
  "BCTR - branch to count register (XL-form, opcode 19, XO=528)"
  (ppc-emit-xl-form buf 19 +ppc-bo-always+ 0 528))

(defun ppc-emit-bctrl (buf)
  "BCTRL - branch to CTR and link (XL-form, opcode 19, XO=528, LK=1)"
  (ppc-emit-xl-form buf 19 +ppc-bo-always+ 0 528 1))

;;; --- Move to/from Special Registers ---

(defun ppc-emit-mflr (buf rt)
  "MFLR rt - move from link register (X-form: mfspr rt, 8)"
  ;; mfspr encoding: opcode=31, XO=339, SPR=8 (LR) encoded split
  ;; SPR field: bits 11-15 = spr[0:4], bits 16-20 = spr[5:9]
  ;; LR = SPR 8 = 0b0000001000 -> lo=01000=8, hi=00000=0
  (ppc-emit-x-form buf 31 rt 8 0 339))        ; the SPR, low five bits first

(defun ppc-emit-mtlr (buf rs)
  "MTLR rs - move to link register (X-form: mtspr 8, rs)"
  (ppc-emit-x-form buf 31 rs 8 0 467))        ; the SPR, low five bits first

(defun ppc-emit-mtctr (buf rs)
  "MTCTR rs - move to count register (mtspr 9, rs)"
  (ppc-emit-x-form buf 31 rs 9 0 467))        ; the SPR, low five bits first

;;; --- Move Register (simplified mnemonics) ---

(defun ppc-emit-mr (buf ra rs)
  "MR ra, rs - move register (actually OR rs, rs, rs)"
  (ppc-emit-or buf ra rs rs))

;;; --- Nop ---

(defun ppc-emit-nop (buf)
  "NOP (ori 0,0,0)"
  (ppc-emit-ori buf 0 0 0))

;;; --- Trap / System ---

(defun ppc-emit-tw (buf to ra rb)
  "TW to, ra, rb - trap word (X-form, opcode 31, XO=4)"
  (ppc-emit-x-form buf 31 to ra rb 4))

(defun ppc-emit-twi (buf to ra si)
  "TWI to, ra, si - trap word immediate (D-form, opcode 3)"
  (ppc-emit-d-form buf 3 to ra (logand si #xFFFF)))

(defun ppc-emit-eieio (buf)
  "EIEIO - enforce in-order execution of I/O (memory barrier)"
  (ppc-emit-x-form buf 31 0 0 0 854))

(defun ppc-emit-sync (buf)
  "SYNC - memory barrier (X-form, opcode 31, XO=598)"
  (ppc-emit-x-form buf 31 0 0 0 598))

(defun ppc-emit-lwarx (buf rt ra rb)
  "LWARX rt, ra, rb - load word and reserve (X-form, opcode 31, XO=20)"
  (ppc-emit-x-form buf 31 rt ra rb 20))

(defun ppc-emit-ldarx (buf rt ra rb)
  "LDARX rt, ra, rb - load doubleword and reserve (X-form, opcode 31, XO=84)"
  (ppc-emit-x-form buf 31 rt ra rb 84))

(defun ppc-emit-stdcx-dot (buf rs ra rb)
  "STDCX. rs, ra, rb - store doubleword conditional (X-form, opcode 31, XO=214, Rc=1)"
  (ppc-emit-x-form buf 31 rs ra rb 214 1))

(defun ppc-emit-stwcx-dot (buf rs ra rb)
  "STWCX. rs, ra, rb - store word conditional (X-form, opcode 31, XO=150, Rc=1)"
  (ppc-emit-x-form buf 31 rs ra rb 150 1))

;;; --- PPC32-specific instructions ---

(defun ppc-emit-stwu (buf rs ra offset)
  "STWU rs, offset(ra) - store word with update (D-form, opcode 37)"
  (ppc-emit-d-form buf 37 rs ra (logand offset #xFFFF)))

(defun ppc-emit-divw (buf rt ra rb)
  "DIVW rt, ra, rb - divide word (XO-form, opcode 31, XO=491)"
  (ppc-emit-xo-form buf 31 rt ra rb 491))

(defun ppc-emit-slw (buf ra rs rb)
  "SLW ra, rs, rb - shift left word (X-form, opcode 31, XO=24)"
  (ppc-emit-x-form buf 31 rs ra rb 24))

(defun ppc-emit-srw (buf ra rs rb)
  "SRW ra, rs, rb - shift right word (X-form, opcode 31, XO=536)"
  (ppc-emit-x-form buf 31 rs ra rb 536))

(defun ppc-emit-sraw (buf ra rs rb)
  "SRAW ra, rs, rb - shift right algebraic word (X-form, opcode 31, XO=792)"
  (ppc-emit-x-form buf 31 rs ra rb 792))

(defun ppc-emit-srawi (buf ra rs sh)
  "SRAWI ra, rs, sh - shift right algebraic word immediate (X-form, opcode 31, XO=824)"
  (ppc-emit-x-form buf 31 rs ra sh 824))

(defun ppc-emit-rlwinm (buf ra rs sh mb me)
  "RLWINM ra, rs, sh, mb, me - rotate left word then AND mask (M-form, opcode 21)"
  (ppc-emit-halves buf (ppc-half-hi 21 rs ra)
                   (logior (ash (logand sh #x1F) 11) (ash (logand mb #x1F) 6)
                           (ash (logand me #x1F) 1))))

(defun ppc-emit-cmpw (buf ra rb)
  "CMPW cr0, ra, rb - compare word signed (X-form, opcode 31, XO=0, L=0)"
  (ppc-emit-x-form buf 31 0 ra rb 0))

(defun ppc-emit-cmpwi (buf ra si)
  "CMPWI cr0, ra, si - compare word immediate (D-form, opcode 11, L=0)"
  (ppc-emit-d-form buf 11 0 ra (logand si #xFFFF)))

(defun ppc-emit-cmplw (buf ra rb)
  "CMPLW cr0, ra, rb - compare logical word unsigned (X-form, opcode 31, XO=32, L=0)"
  (ppc-emit-x-form buf 31 0 ra rb 32))

;;; --- Width-dispatching helpers (select 32 or 64 based on *ppc-64-bit*) ---

(defun ppc-emit-load-word (buf rt ra offset)
  "Load a word (4 or 8 bytes depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-ld buf rt ra offset)
      (ppc-emit-lwz buf rt ra offset)))

(defun ppc-emit-store-word (buf rs ra offset)
  "Store a word (4 or 8 bytes depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-std buf rs ra offset)
      (ppc-emit-stw buf rs ra offset)))

;;; ============================================================
;;; Convention slots (nargs / cenv / mv-count)
;;; ============================================================
;;;
;;; Same shape as i386's absolute-slot block: the caller writes, the callee
;;; reads, single-threaded cooperative execution makes that exactly as correct
;;; as x64's spare physical registers.  The base differs per mode because the
;;; two PPC targets load at different addresses -- ppc32 at 0 (cons space at
;;; 16MB), ppc64 at 0x20000000 (stack top 0x20400000, cons at 0x24000000) --
;;; so each base sits in mapped RAM clear of stack and heap.
(defparameter *ppc-globals-base* #x00900000
  "Base of the PPC absolute-address convention slot block; set per target by
   install-ppc-translator / install-ppc32-translator.")

(defparameter *ppc-mac-mode* nil
  "T when building a BARE POWERPC MACINTOSH image (boot/boot-ppcmac.lisp):
   loaded by Open Firmware from an HFS disk, no OS.  It keeps the HOSTED memory
   map -- *PPC-LINUX-MODE* stays T, so the convention slots, the low block at
   #x10000000, the kind map and the native collector are exactly the hosted
   image's -- and swaps the Linux services for the Mac's: the console is the
   ESCC's channel A (the modem port), the clock is the timebase, exit is a
   spin, and the handler-frame extension is a fixed region rather than an
   mmap.  ARM32's *ARM32-CL-BARE* and 68k's *68K-MAC-MODE* shape.
   PPC-SET-MAC-MODE.")

(defparameter *ppc-mac-escc-a* #x08013020
  "Channel A's control register: mac-io (#x80000000 on QEMU's mac99 and on the
   Uni-North Macs, at VA #x08000000 under boot-ppcmac's DBAT3) + #x13020; its
   data register is 16 bytes up.  RR0 bit 0 is
   a received character, bit 2 the transmit buffer empty.")
(defparameter *ppc-mac-tb-shift* 16
  "The clock is the timebase >> this: a 30-bit fixnum of it lasts 4 days at
   QEMU mac99's 100 MHz.")
;;; A PHYSICAL WORD (TRAP #x0571, %PPCMAC-PHYS, called only by
;;; build-cl-repl-common's PPCMAC-PHYS-IN32 / -OUT32): a big-endian 32-bit load
;;; or store at a physical address no BAT maps -- on a PowerBook every BAT is
;;; spoken for (boot-ppcmac), and a graphics card's registers sit outside them
;;; all.  DBAT7 is borrowed for the one access: saved, pointed at the 128 KB
;;; around the address at VA #x0A000000 (cache-inhibited, guarded), then put
;;; back -- the Ethernet's window, when it has one.  The image's threads are
;;; cooperative and nothing else runs in a trap, so no one sees DBAT7 moved.  A
;;; G4e only (DBAT7 needs HID0[HIGH_BAT_EN], which boot-ppcmac sets there).
;;; Mailbox at +PPC-MAC-PHYS-MAILBOX+: +0 the PA, +4 0 load / 1 store, +8 the
;;; value (stored from, or loaded to), +16..+28 r3..r6 saved.
;;; A PROCESSOR REGISTER the same way (build-cl-repl-common's PPCMAC-SPR): +4 is
;;; 2 + 2i to read the i-th of +PPC-MAC-SPRS+ into +8, 3 + 2i to write it.
;;; A REST (net/ppcmac-threads.lisp %CO-REST): +4 is 16, +8 timebase ticks to let go
;;; by with the instruction fetch throttled to one group in 255 cycles (ICTC), the
;;; units it feeds clocked off meanwhile.
(defparameter +ppc-mac-sprs+ '(1008 1009 1017 1014))  ; HID0, HID1, L2CR, MSSCR0
(defconstant +ppc-mac-phys-mailbox+ #x07F80180)

(defun ppc-emit-mac-phys (buf)
  (labels ((w (x) (ppc-emit-word buf x))
           (spr-field (spr) (logior (ash (logand spr 31) 5) (ash spr -5)))
           (mtspr (spr rs) (w (logior #x7C0003A6 (ash rs 21) (ash (spr-field spr) 11))))
           (mfspr (rd spr) (w (logior #x7C0002A6 (ash rd 21) (ash (spr-field spr) 11))))
           (isync () (w #x4C00012C)))
    (let ((store (mvm-make-label)) (done (mvm-make-label)) (word (mvm-make-label)) (out (mvm-make-label)))
      (ppc-emit-sync buf)
      (ppc-emit-li buf +ppc-r12+ +ppc-mac-phys-mailbox+)
      (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 4)
      (ppc-emit-cmpwi buf +ppc-r11+ 2)
      (ppc-emit-blt buf word)
      (let ((op 2))
        (dolist (spr +ppc-mac-sprs+)
          (let ((write (mvm-make-label)) (next (mvm-make-label)))
            (ppc-emit-cmpwi buf +ppc-r11+ op)
            (ppc-emit-bne buf write)
            (mfspr +ppc-r0+ spr)
            (ppc-emit-stw buf +ppc-r0+ +ppc-r12+ 8)
            (ppc-emit-b buf out)
            (ppc-emit-label buf write)
            (ppc-emit-cmpwi buf +ppc-r11+ (1+ op))
            (ppc-emit-bne buf next)
            (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ 8)
            (ppc-emit-sync buf) (mtspr spr +ppc-r0+) (ppc-emit-sync buf) (isync)
            (ppc-emit-b buf out)
            (ppc-emit-label buf next)
            (incf op 2))))
      (ppc-emit-cmpwi buf +ppc-r11+ 16)
      (ppc-emit-bne buf out)
      (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 8)
      (w #x7C0C42E6)                                      ; mftb r0
      (ppc-emit-add buf +ppc-r12+ +ppc-r0+ +ppc-r11+)     ; until then
      (ppc-emit-li buf +ppc-r11+ #x1FF) (mtspr 1019 +ppc-r11+) (isync)
      (let ((again (mvm-make-label)))
        (ppc-emit-label buf again)
        (w #x7C0C42E6)
        (ppc-emit-subf buf +ppc-r0+ +ppc-r12+ +ppc-r0+)
        (ppc-emit-cmpwi buf +ppc-r0+ 0)
        (ppc-emit-blt buf again))
      (ppc-emit-li buf +ppc-r11+ 0) (mtspr 1019 +ppc-r11+) (isync)
      (ppc-emit-b buf out)
      (ppc-emit-label buf word)
      (ppc-emit-stw buf +ppc-r3+ +ppc-r12+ 16)
      (ppc-emit-stw buf +ppc-r4+ +ppc-r12+ 20)
      (ppc-emit-stw buf +ppc-r5+ +ppc-r12+ 24)
      (ppc-emit-stw buf +ppc-r6+ +ppc-r12+ 28)
      (mfspr +ppc-r3+ 574) (mfspr +ppc-r4+ 575)          ; DBAT7U, DBAT7L
      (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 0)
      (ppc-emit-li buf +ppc-r5+ 0) (mtspr 574 +ppc-r5+) (isync)
      (ppc-emit-rlwinm buf +ppc-r5+ +ppc-r11+ 0 0 14)     ; 128 KB-aligned
      (ppc-emit-ori buf +ppc-r5+ +ppc-r5+ #x2A)           ; I+G, read/write
      (mtspr 575 +ppc-r5+)
      (ppc-emit-li buf +ppc-r5+ #x0A000003)               ; VA #x0A000000, 128 KB, Vs Vp
      (mtspr 574 +ppc-r5+) (isync)
      (ppc-emit-rlwinm buf +ppc-r11+ +ppc-r11+ 0 15 31)
      (ppc-emit-oris buf +ppc-r11+ +ppc-r11+ #x0A00)
      (ppc-emit-lwz buf +ppc-r5+ +ppc-r12+ 4)
      (ppc-emit-cmpwi buf +ppc-r5+ 0)
      (ppc-emit-bne buf store)
      (ppc-emit-lwz buf +ppc-r6+ +ppc-r11+ 0)
      (ppc-emit-stw buf +ppc-r6+ +ppc-r12+ 8)
      (ppc-emit-b buf done)
      (ppc-emit-label buf store)
      (ppc-emit-lwz buf +ppc-r6+ +ppc-r12+ 8)
      (ppc-emit-stw buf +ppc-r6+ +ppc-r11+ 0)
      (ppc-emit-label buf done)
      (ppc-emit-sync buf)
      (ppc-emit-li buf +ppc-r5+ 0) (mtspr 574 +ppc-r5+) (isync)
      (mtspr 575 +ppc-r4+) (mtspr 574 +ppc-r3+) (isync)
      (ppc-emit-lwz buf +ppc-r3+ +ppc-r12+ 16)
      (ppc-emit-lwz buf +ppc-r4+ +ppc-r12+ 20)
      (ppc-emit-lwz buf +ppc-r5+ +ppc-r12+ 24)
      (ppc-emit-lwz buf +ppc-r6+ +ppc-r12+ 28)
      (ppc-emit-label buf out))))

;;; THE BARE MAC'S SCREEN BLIT (TRAP #x0570, %PPCMAC-BLIT pixels table, called
;;; only by build-cl-repl-common's PPCMAC-BLIT).  A rectangle of a glass
;;; framebuffer -- a SIMPLE-VECTOR of tagged XRGB fixnums -- to the screen at its
;;; depth, in one trap: the desk's per-pixel Lisp loop spent ~0.5 us a pixel
;;; (an 8-bit full screen ~0.4 s on a PowerBook6,4), nearly all of it converting.
;;; V0 = the pixel vector, V1 = the 8-bit table (a 32768-byte vector: the CLUT
;;; index of each 5-5-5 colour; unused at 16 and 32 bits).  The rest as raw
;;; words in the mailbox at +PPC-MAC-BLIT-MAILBOX+:
;;;   +0 the screen address of the top-left pixel   +4 the screen's bytes a row
;;;   +8 the byte offset of the first pixel in the vector's elements (4 (y w + x))
;;;   +12 the vector's bytes a row (4 w)   +16 width   +20 height (both > 0)
;;;   +24 depth: 8, 16 or 32               +32..+60 r3..r10, saved here
;;; Only r0, r11, r12, CTR and CR0 change, as in the other traps.  Stores are a
;;; word each where the row allows (4 pixels at 8 bits, 2 at 16): a screen
;;; behind a bus takes a word for the price of a byte.
(defconstant +ppc-mac-blit-mailbox+ #x07F80140)

(defun ppc-emit-mac-blit (buf)
  (labels ((w (x) (ppc-emit-word buf x))
           (rlwimi (ra rs sh mb me)
             (w (logior (ash 20 26) (ash rs 21) (ash ra 16) (ash sh 11) (ash mb 6) (ash me 1))))
           (lbzx (rd ra rb)
             (w (logior (ash 31 26) (ash rd 21) (ash ra 16) (ash rb 11) (ash 87 1))))
           (l () (mvm-make-label))
           (at (lab) (ppc-emit-label buf lab))
           (rgb15 (off)
             ;; the pixel at OFF(r11) -> its 5-5-5 colour in r0.  Tagged XRGB:
             ;; red's top five bits at 24..20, green's 16..12, blue's 8..4
             (ppc-emit-lwz buf +ppc-r8+ +ppc-r11+ off)
             (ppc-emit-rlwinm buf +ppc-r0+ +ppc-r8+ 22 17 21)
             (rlwimi +ppc-r0+ +ppc-r8+ 25 22 26)
             (rlwimi +ppc-r0+ +ppc-r8+ 28 27 31))
           (px8 (off) (rgb15 off) (lbzx +ppc-r0+ +ppc-r4+ +ppc-r0+))
           (advance (n bytes)
             (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ (* 4 n))
             (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ (* bytes n))
             (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ (- n)))
           (row-start ()
             (ppc-emit-li buf +ppc-r8+ +ppc-mac-blit-mailbox+)
             (ppc-emit-lwz buf +ppc-r10+ +ppc-r8+ 16)
             (ppc-emit-mr buf +ppc-r11+ +ppc-r3+)
             (ppc-emit-mr buf +ppc-r12+ +ppc-r5+))
           (row-end (top)
             (ppc-emit-li buf +ppc-r8+ +ppc-mac-blit-mailbox+)
             (ppc-emit-lwz buf +ppc-r7+ +ppc-r8+ 12)
             (ppc-emit-add buf +ppc-r3+ +ppc-r3+ +ppc-r7+)
             (ppc-emit-lwz buf +ppc-r7+ +ppc-r8+ 4)
             (ppc-emit-add buf +ppc-r5+ +ppc-r5+ +ppc-r7+)
             (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ -1)
             (ppc-emit-cmpwi buf +ppc-r9+ 0)
             (ppc-emit-bgt buf top))
           (narrow (bytes per-word one store-one pack done)
             ;; a row at 8 or 16 bits: single pixels to a word boundary, then a
             ;; word per PER-WORD pixels, then single pixels again
             (let ((top (l)) (head (l)) (groups (l)) (g (l)) (tail (l)) (row-done (l)))
               (at top) (row-start)
               (at head)
               (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf row-done)
               (ppc-emit-andi-dot buf +ppc-r7+ +ppc-r12+ 3) (ppc-emit-beq buf groups)
               (funcall one 0) (funcall store-one) (advance 1 bytes) (ppc-emit-b buf head)
               (at groups)
               (ppc-emit-srawi buf +ppc-r7+ +ppc-r10+ (if (= per-word 4) 2 1))
               (ppc-emit-cmpwi buf +ppc-r7+ 0) (ppc-emit-beq buf tail)
               (ppc-emit-mtctr buf +ppc-r7+)
               (at g)
               (dotimes (k per-word) (funcall one (* 4 k)) (funcall pack k))
               (ppc-emit-stw buf +ppc-r6+ +ppc-r12+ 0)
               (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ (* 4 per-word))
               (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 4)
               (ppc-emit-bc buf 16 0 g)                                  ; bdnz
               (ppc-emit-andi-dot buf +ppc-r10+ +ppc-r10+ (1- per-word))
               (at tail)
               (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf row-done)
               (funcall one 0) (funcall store-one) (advance 1 bytes) (ppc-emit-b buf tail)
               (at row-done) (row-end top)
               (ppc-emit-b buf done))))
    (let ((d16 (l)) (d32 (l)) (done (l)))
      (ppc-emit-li buf +ppc-r12+ +ppc-mac-blit-mailbox+)
      (loop for r from 3 to 10 do (ppc-emit-stw buf r +ppc-r12+ (+ 32 (* 4 (- r 3)))))
      (ppc-emit-lwz buf +ppc-r5+ +ppc-r12+ 0)                    ; the screen row
      (ppc-emit-lwz buf +ppc-r9+ +ppc-r12+ 20)                   ; rows to go
      (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 8)
      (ppc-emit-add buf +ppc-r3+ +ppc-r3+ +ppc-r11+)
      (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (- 4 +tag-object+))   ; the first pixel's word
      (ppc-emit-addi buf +ppc-r4+ +ppc-r4+ (- 4 +tag-object+))   ; the table's byte 0
      (ppc-emit-lwz buf +ppc-r7+ +ppc-r12+ 24)
      (ppc-emit-cmpwi buf +ppc-r7+ 16) (ppc-emit-beq buf d16)
      (ppc-emit-cmpwi buf +ppc-r7+ 32) (ppc-emit-beq buf d32)
      ;; 8 bits: the table's CLUT index; four to a word, big-endian
      (narrow 1 4 #'px8
              (lambda () (ppc-emit-stb buf +ppc-r0+ +ppc-r12+ 0))
              (lambda (k) (if (= k 0)
                              (ppc-emit-rlwinm buf +ppc-r6+ +ppc-r0+ 24 0 7)
                              (rlwimi +ppc-r6+ +ppc-r0+ (- 24 (* 8 k)) (* 8 k) (+ 7 (* 8 k)))))
              done)
      ;; 16 bits: 1-5-5-5, two to a word
      (at d16)
      (narrow 2 2 #'rgb15
              (lambda () (ppc-emit-sth buf +ppc-r0+ +ppc-r12+ 0))
              (lambda (k) (if (= k 0)
                              (ppc-emit-rlwinm buf +ppc-r6+ +ppc-r0+ 16 0 15)
                              (rlwimi +ppc-r6+ +ppc-r0+ 0 16 31)))
              done)
      ;; 32 bits: the pixel untagged
      (at d32)
      (let ((top (l)) (g (l)))
        (at top) (row-start)
        (ppc-emit-mtctr buf +ppc-r10+)
        (at g)
        (ppc-emit-lwz buf +ppc-r8+ +ppc-r11+ 0)
        (ppc-emit-rlwinm buf +ppc-r0+ +ppc-r8+ 31 8 31)
        (ppc-emit-stw buf +ppc-r0+ +ppc-r12+ 0)
        (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 4)
        (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 4)
        (ppc-emit-bc buf 16 0 g)                                         ; bdnz
        (row-end top))
      (at done)
      (ppc-emit-li buf +ppc-r12+ +ppc-mac-blit-mailbox+)
      (loop for r from 3 to 10 do (ppc-emit-lwz buf r +ppc-r12+ (+ 32 (* 4 (- r 3))))))))

;;; BULK MEMORY (mvm.lisp +op-bulk-move+ / +op-bulk-fill+): REPLACE and FILL's
;;; inner loops as one instruction each (native-bulk.lisp).  Elements are
;;; addressed as AREF and U8-REF address them: word slot K of OBJ at
;;; OBJ - 9 + ws + K*ws, byte K at OBJ - 9 + ws + K.  The loops run on the
;;; translator's temporaries only -- r7..r10, r11, r12, r0 (as data, never a
;;; base), CTR and CR0 -- and every load and store is ALIGNED: a byte move whose
;;; source and destination differ in alignment mod 4 goes a byte at a time, so
;;; nothing depends on how a CPU (or the bare Mac, with no alignment handler)
;;; treats a misaligned word.  No write barrier: the ppc collector has none.

(defun ppc-emit-rlwinm-dot (buf ra rs sh mb me)
  "RLWINM. -- RLWINM recording into CR0."
  (ppc-emit-halves buf (ppc-half-hi 21 rs ra)
                   (logior (ash (logand sh 31) 11) (ash (logand mb 31) 6)
                           (ash (logand me 31) 1) 1)))

(defun ppc-emit-bdnz (buf label)
  (ppc-emit-bc buf 16 0 label))

(defun ppc-emit-bulk-elt-addr (buf rd pobj pidx bytes)
  "RD := the address of element PIDX (a TAGGED index) of the object in POBJ.
   RD may be POBJ or PIDX (not r0).  The scaled index goes through r0 (and r9
   holds a shift count on ppc64)."
  (if bytes
      (ppc-emit-shift-right-arith-imm buf +ppc-r0+ pidx 1)
      (ppc-emit-shl-const buf +ppc-r0+ pidx (if *ppc-64-bit* 2 1) +ppc-r9+))
  (ppc-emit-add buf rd +ppc-r0+ pobj)               ; ADD reads r0 as r0
  (ppc-emit-addi buf rd rd (- (ppc-word-size) +tag-object+)))

(defun ppc-emit-memmove (buf)
  "memmove r10 bytes from r12 to r11: upward (from the top) when r11 lies inside
   (r12, r12+r10), else downward.  Same alignment mod 4: bytes to a word
   boundary, 16-byte blocks of four lwz/stw, words, bytes.  Otherwise a byte at
   a time.  Clobbers r0, r7-r12, CTR, CR0."
  (let ((fwd (mvm-make-label)) (fhead (mvm-make-label)) (falign (mvm-make-label))
        (f16 (mvm-make-label)) (fw (mvm-make-label)) (f4 (mvm-make-label))
        (fb (mvm-make-label)) (fball (mvm-make-label)) (f1 (mvm-make-label))
        (bhead (mvm-make-label)) (balign (mvm-make-label)) (b16 (mvm-make-label))
        (bw (mvm-make-label)) (b4 (mvm-make-label)) (bb (mvm-make-label))
        (bball (mvm-make-label)) (b1 (mvm-make-label)) (done (mvm-make-label)))
    (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf done)
    (ppc-emit-cmplw buf +ppc-r11+ +ppc-r12+) (ppc-emit-ble buf fwd)   ; dst <= src
    (ppc-emit-add buf +ppc-r9+ +ppc-r12+ +ppc-r10+)
    (ppc-emit-cmplw buf +ppc-r11+ +ppc-r9+) (ppc-emit-bge buf fwd)    ; dst >= src+n
    ;; ---- backward, from the end pointers ----
    (ppc-emit-add buf +ppc-r11+ +ppc-r11+ +ppc-r10+)
    (ppc-emit-mr buf +ppc-r12+ +ppc-r9+)
    (ppc-emit-xor buf +ppc-r0+ +ppc-r11+ +ppc-r12+)
    (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r0+ 3) (ppc-emit-bne buf bball)
    (ppc-emit-label buf bhead)
    (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r11+ 3) (ppc-emit-beq buf balign)
    (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf done)
    (ppc-emit-lbz buf +ppc-r0+ +ppc-r12+ -1) (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ -1)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ -1) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ -1)
    (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ -1) (ppc-emit-b buf bhead)
    (ppc-emit-label buf balign)
    (ppc-emit-rlwinm-dot buf +ppc-r0+ +ppc-r10+ 28 4 31) (ppc-emit-beq buf bw)   ; n >> 4
    (ppc-emit-mtctr buf +ppc-r0+)
    (ppc-emit-label buf b16)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ -4) (ppc-emit-lwz buf +ppc-r7+ +ppc-r12+ -8)
    (ppc-emit-lwz buf +ppc-r8+ +ppc-r12+ -12) (ppc-emit-lwz buf +ppc-r9+ +ppc-r12+ -16)
    (ppc-emit-stw buf +ppc-r0+ +ppc-r11+ -4) (ppc-emit-stw buf +ppc-r7+ +ppc-r11+ -8)
    (ppc-emit-stw buf +ppc-r8+ +ppc-r11+ -12) (ppc-emit-stw buf +ppc-r9+ +ppc-r11+ -16)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ -16) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ -16)
    (ppc-emit-bdnz buf b16)
    (ppc-emit-label buf bw)
    (ppc-emit-rlwinm-dot buf +ppc-r0+ +ppc-r10+ 30 30 31) (ppc-emit-beq buf bb)  ; (n >> 2) & 3
    (ppc-emit-mtctr buf +ppc-r0+)
    (ppc-emit-label buf b4)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ -4) (ppc-emit-stw buf +ppc-r0+ +ppc-r11+ -4)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ -4) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ -4)
    (ppc-emit-bdnz buf b4)
    (ppc-emit-label buf bb)
    (ppc-emit-andi-dot buf +ppc-r10+ +ppc-r10+ 3)
    (ppc-emit-label buf bball)
    (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf done)
    (ppc-emit-mtctr buf +ppc-r10+)
    (ppc-emit-label buf b1)
    (ppc-emit-lbz buf +ppc-r0+ +ppc-r12+ -1) (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ -1)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ -1) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ -1)
    (ppc-emit-bdnz buf b1)
    (ppc-emit-b buf done)
    ;; ---- forward ----
    (ppc-emit-label buf fwd)
    (ppc-emit-xor buf +ppc-r0+ +ppc-r11+ +ppc-r12+)
    (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r0+ 3) (ppc-emit-bne buf fball)
    (ppc-emit-label buf fhead)
    (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r11+ 3) (ppc-emit-beq buf falign)
    (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf done)
    (ppc-emit-lbz buf +ppc-r0+ +ppc-r12+ 0) (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ 0)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 1) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 1)
    (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ -1) (ppc-emit-b buf fhead)
    (ppc-emit-label buf falign)
    (ppc-emit-rlwinm-dot buf +ppc-r0+ +ppc-r10+ 28 4 31) (ppc-emit-beq buf fw)
    (ppc-emit-mtctr buf +ppc-r0+)
    (ppc-emit-label buf f16)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ 0) (ppc-emit-lwz buf +ppc-r7+ +ppc-r12+ 4)
    (ppc-emit-lwz buf +ppc-r8+ +ppc-r12+ 8) (ppc-emit-lwz buf +ppc-r9+ +ppc-r12+ 12)
    (ppc-emit-stw buf +ppc-r0+ +ppc-r11+ 0) (ppc-emit-stw buf +ppc-r7+ +ppc-r11+ 4)
    (ppc-emit-stw buf +ppc-r8+ +ppc-r11+ 8) (ppc-emit-stw buf +ppc-r9+ +ppc-r11+ 12)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 16) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 16)
    (ppc-emit-bdnz buf f16)
    (ppc-emit-label buf fw)
    (ppc-emit-rlwinm-dot buf +ppc-r0+ +ppc-r10+ 30 30 31) (ppc-emit-beq buf fb)
    (ppc-emit-mtctr buf +ppc-r0+)
    (ppc-emit-label buf f4)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ 0) (ppc-emit-stw buf +ppc-r0+ +ppc-r11+ 0)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 4) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 4)
    (ppc-emit-bdnz buf f4)
    (ppc-emit-label buf fb)
    (ppc-emit-andi-dot buf +ppc-r10+ +ppc-r10+ 3)
    (ppc-emit-label buf fball)
    (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf done)
    (ppc-emit-mtctr buf +ppc-r10+)
    (ppc-emit-label buf f1)
    (ppc-emit-lbz buf +ppc-r0+ +ppc-r12+ 0) (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ 0)
    (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 1) (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 1)
    (ppc-emit-bdnz buf f1)
    (ppc-emit-label buf done)))

(defun ppc-emit-bulk-fill-loop (buf bytes)
  "r10 elements from r11 := r9: word slots (r9 the tagged word), or bytes (r9's
   low byte, replicated across the word here): bytes to a word boundary, words
   four at a time, then bytes.  Clobbers r0, r9-r11, CTR, CR0."
  (let ((ws (ppc-word-size)) (w4 (mvm-make-label)) (w1 (mvm-make-label))
        (tail (mvm-make-label)) (head (mvm-make-label)) (done (mvm-make-label)))
    (if bytes
        (progn
          (ppc-emit-rlwinm buf +ppc-r9+ +ppc-r9+ 0 24 31)                  ; low byte
          (ppc-emit-word buf (logior (ash 20 26) (ash 9 21) (ash 9 16) (ash 8 11)
                                     (ash 16 6) (ash 23 1)))               ; rlwimi r9,r9,8,16,23
          (ppc-emit-word buf (logior (ash 20 26) (ash 9 21) (ash 9 16) (ash 16 11)
                                     (ash 0 6) (ash 15 1)))                ; rlwimi r9,r9,16,0,15
          (ppc-emit-label buf head)
          (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r11+ 3) (ppc-emit-beq buf w4)
          (ppc-emit-cmpwi buf +ppc-r10+ 0) (ppc-emit-beq buf done)
          (ppc-emit-stb buf +ppc-r9+ +ppc-r11+ 0)
          (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 1) (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ -1)
          (ppc-emit-b buf head)
          ;; a word is 4 bytes from here on: count in words, keep the odd bytes
          (ppc-emit-label buf w4)
          (ppc-emit-rlwinm-dot buf +ppc-r0+ +ppc-r10+ 28 4 31) (ppc-emit-beq buf w1)  ; n >> 4
          (ppc-emit-mtctr buf +ppc-r0+)
          (let ((l (mvm-make-label)))
            (ppc-emit-label buf l)
            (dotimes (k 4) (ppc-emit-stw buf +ppc-r9+ +ppc-r11+ (* 4 k)))
            (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 16)
            (ppc-emit-bdnz buf l))
          (ppc-emit-label buf w1)
          (ppc-emit-rlwinm-dot buf +ppc-r0+ +ppc-r10+ 30 30 31) (ppc-emit-beq buf tail)
          (ppc-emit-mtctr buf +ppc-r0+)
          (let ((l (mvm-make-label)))
            (ppc-emit-label buf l)
            (ppc-emit-stw buf +ppc-r9+ +ppc-r11+ 0)
            (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 4)
            (ppc-emit-bdnz buf l))
          (ppc-emit-label buf tail)
          (ppc-emit-andi-dot buf +ppc-r10+ +ppc-r10+ 3) (ppc-emit-beq buf done)
          (ppc-emit-mtctr buf +ppc-r10+)
          (let ((l (mvm-make-label)))
            (ppc-emit-label buf l)
            (ppc-emit-stb buf +ppc-r9+ +ppc-r11+ 0)
            (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 1)
            (ppc-emit-bdnz buf l)))
        (progn
          ;; word slots: four a step, then the rest
          (ppc-emit-shift-right-arith-imm buf +ppc-r0+ +ppc-r10+ 2)
          (ppc-emit-cmpwi buf +ppc-r0+ 0) (ppc-emit-beq buf w1)
          (ppc-emit-mtctr buf +ppc-r0+)
          (let ((l (mvm-make-label)))
            (ppc-emit-label buf l)
            (dotimes (k 4) (ppc-emit-store-word buf +ppc-r9+ +ppc-r11+ (* ws k)))
            (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ (* 4 ws))
            (ppc-emit-bdnz buf l))
          (ppc-emit-label buf w1)
          (ppc-emit-andi-dot buf +ppc-r10+ +ppc-r10+ 3) (ppc-emit-beq buf done)
          (ppc-emit-mtctr buf +ppc-r10+)
          (let ((l (mvm-make-label)))
            (ppc-emit-label buf l)
            (ppc-emit-store-word buf +ppc-r9+ +ppc-r11+ 0)
            (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ ws)
            (ppc-emit-bdnz buf l))))
    (ppc-emit-label buf done)))

(defconstant +ppc-mac-tb-rate+ #x07F80118
  "The word #x0311 reads: the timebase's rate >> *PPC-MAC-TB-SHIFT*, TAGGED,
   from the boot stub (Open Firmware's /cpus timebase-frequency).")
(defparameter *ppc-mac-tb-hz* 100000000
  "The timebase frequency: Open Firmware's /cpus/@0 timebase-frequency.")
(defconstant +ppc-mac-hstack-ext-base+ #x07000000
  "The handler-frame extension on the Mac: a fixed 2 MB region, not an mmap
   (boot/boot-ppcmac.lisp's map; the stub writes the frame limit).")

(defconstant +ppc-mac-serial-dead+ #x07F80114
  "A word the boot stub zeroes: non-zero once a byte has waited out the
   transmitter (PPC-EMIT-MAC-PUTC), after which bytes are dropped at once.")

(defun ppc-emit-mac-putc (buf rb)
  "Write the byte in RB (not r0, r10 or r12) to the ESCC's channel A, waiting
   for the transmit buffer -- a BOUNDED wait: a PowerBook's SCC drives only its
   internal modem and may be unclocked, and an unbounded wait there hung the
   machine at its first byte.  After #x40000 polls the byte is dropped, and the
   port is taken for dead (+PPC-MAC-SERIAL-DEAD+): every later byte is dropped
   without waiting -- else the boot's few thousand bytes would each cost the
   whole wait.  Clobbers r0, r10, r12 and CR0."
  (let ((wait (mvm-make-label)) (gone (mvm-make-label)) (ready (mvm-make-label))
        (dead (mvm-make-label)))
    (ppc-emit-li buf +ppc-r12+ +ppc-mac-serial-dead+)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ 0)
    (ppc-emit-cmpwi buf +ppc-r0+ 0)
    (ppc-emit-bne buf gone)
    (ppc-emit-li buf +ppc-r12+ *ppc-mac-escc-a*)
    (ppc-emit-li buf +ppc-r10+ #x40000)
    (ppc-emit-label buf wait)
    (ppc-emit-lbz buf +ppc-r0+ +ppc-r12+ 0)
    (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r0+ 4)
    (ppc-emit-bne buf ready)
    (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ -1)
    (ppc-emit-cmpwi buf +ppc-r10+ 0)
    (ppc-emit-bne buf wait)
    (ppc-emit-b buf dead)
    (ppc-emit-label buf ready)
    (ppc-emit-stb buf rb +ppc-r12+ 16)
    (ppc-emit-eieio buf)
    (ppc-emit-b buf gone)
    (ppc-emit-label buf dead)
    (ppc-emit-li buf +ppc-r12+ +ppc-mac-serial-dead+)
    (ppc-emit-li buf +ppc-r0+ 1)
    (ppc-emit-stw buf +ppc-r0+ +ppc-r12+ 0)
    (ppc-emit-label buf gone)))

;;; THE NATIVE TIER (mvm/jit-ppc-native.lisp): a runtime DEFUN translated by this
;;; file, baked into the image (MODUS_PPC_JIT=1).  The AOT side gives it:
;;;   - an EXPORT TABLE of the routines that are not functions -- the collector
;;;     and the handler-frame stubs -- emitted just before the code of the marker
;;;     function %NPPC-EXPORT-TABLE (cross.lisp binds *PPC-EXPORT-MARKER-OFFSET*
;;;     to its bytecode offset): "modusPXL", a count, then per routine its offset
;;;     from the magic, or #x7FFFFFFF;
;;;   - a ROOT WORD at +PPC-NATIVE-CONST-ROOT+ for the vector of constants
;;;     runtime code loads, inside the low block the collector scans whole.
(defparameter *ppc-native-tier* nil)
(defvar *ppc-export-marker-offset* nil
  "Bytecode offset of %NPPC-EXPORT-TABLE in the module being translated, or NIL.")
(defconstant +ppc-native-const-root+ #x10000FBC
  "The 32-bit ports' free upper half of the 64-bit JIT bump word (i386's too).")

(defun ppc-native-export-labels ()
  "The routines jit-ppc-native.lisp calls by address, in its order."
  (list *ppc-gc-label* *ppc-hstack-push-slow-label* *ppc-hstack-pop-ext-label*
        *ppc-exhausted-label*))

(defun ppc-emit-native-exports (buf)
  (let ((magic (ppc-buffer-position buf)) (labels (ppc-native-export-labels)))
    (ppc-emit-word buf #x6D6F6475)                ; "modu"
    (ppc-emit-word buf #x7350584C)                ; "sPXL"
    (ppc-emit-word buf (length labels))
    (dolist (l labels)
      (ppc-emit-word buf (if l 0 #x7FFFFFFF))
      (when l (ppc-emit-fixup buf l (cons :diff32 magic))))))

(defvar *ppc-unimpl-opcodes* nil
  "Opcodes, and service traps as #x10000+code, that the PPC translator met and
   has no arm for in the current mode.  A build prints this census.")

;; Defined here, ahead of PPC-TRANSLATE-INSN: see +PPC-IGC-BLOCK+.
(defconstant +ppc-card-base+ #x10030000
  "The in-place collector's card table: a byte per 512 bytes of address, 0 where a
   pointer has been stored since the last collection.  64 KB aligned (one LIS makes
   it, and the zero byte that marks a card).")
(defconstant +ppc-card-bytes+ #x80000 "2^19 cards: 256 MB; an address beyond aliases.")
(defconstant +ppc-old-base+ #x100B0000
  "A second byte per card: 0 where no kept object lies, as the sweep left it.  It is
   +PPC-CARD-BYTES+ past the card's own.  A new object's stores mark its card, and
   without this each such card cost the scan a cache line of the kind map.")
(defconstant +ppc-inplace-alloc-start+ #x130000
  "Where the in-place heap's first object goes, from the heap's base: past both tables.")

(defvar *ppc-gen-gc* nil
  "T: the in-place collector is GENERATIONAL.  What a collection keeps is old where it
   lies, most collections mark only what is new, and every store of a pointer marks its
   card (PPC-EMIT-CARD).  NIL: every collection marks everything (MODUS_PPC_GEN=0).")

(defvar *ppc-inplace-gc* nil
  "T: the hosted collector is the IN-PLACE one (PPC-EMIT-INPLACE-COLLECTOR):
   mark, then sweep a gap at a time as allocation asks, over one undivided heap.
   NIL: the copying one, two semispaces.  The entry stub and the native tier
   must agree, so each image is built one way: in place, unless the build is told
   MODUS_PPC_INPLACE=0.")

(defparameter *ppc-linux-mode* nil
  "T when building a HOSTED Linux/PPC image rather than a bare-metal one.

   PPC64 AND PPC32 ARE NOT ONE TARGET EACH -- bare and hosted are different
   memory maps.  Bare ppc32 keeps its convention slots at #x00900000 (inside the
   64 MB boot-ppc32.lisp's TLBs map) and writes the console byte to an e500 UART
   at #xE0004500; bare ppc64 uses #x20900000 and a powernv LPC UART.  Under Linux
   neither UART exists in our address space and neither slot base is mapped, so
   PPC-SET-LINUX-MODE moves the slots into the mmap'd heap and the console byte
   becomes write(2).")

(defparameter *ppc-hosted-globals-base* #x10000A00
  "Convention slots for the HOSTED ports, inside the mmap'd heap and above the
   Cheney metadata at #x10000040 -- the same address the RISC-V and i386 hosted
   ports pick, for the same reason.")

;;; Linux/PowerPC syscall numbers.  The table is the SAME at both widths (unlike
;;; x86, where 32- and 64-bit numbering diverge completely), and it is not the
;;; asm-generic table RISC-V uses either: write is 4 here and 64 there.
;;; 90 is sys_mmap taking SIX REGISTER arguments -- PowerPC does not have i386's
;;; old_mmap-through-a-pointer calling convention, so no argument block is needed.
(defconstant +ppc-linux-sys-exit+   1)
(defconstant +ppc-linux-sys-read+   3)
(defconstant +ppc-linux-sys-write+  4)
(defconstant +ppc-linux-sys-mmap+  90)

;;; The MV-count slot is +MV-COUNT-ADDR+, set per target in mvm/target.lisp
;;; (ppc32's value is #x00900020, inside the 64 MB boot-ppc32.lisp maps; ppc64
;;; keeps the historical #x10000090) and injected into every compilation, so the
;;; compiler's expansions, shared CL source and this :set-mv-count all name the
;;; same word.  This used to be a per-installer private slot, which made the
;;; writer and readers disagree on ppc32.
(defun ppc-nargs-addr ()   (+ *ppc-globals-base* #x00))
(defun ppc-cenv-addr ()    (+ *ppc-globals-base* #x10))
(defun ppc-mvcount-addr () +mv-count-addr+)

(defun ppc-emit-store-abs (buf src-reg addr)
  "Store SRC-REG to absolute ADDR, using scratch2 to hold the address."
  (ppc-emit-li buf +ppc-scratch2+ addr)
  (ppc-emit-store-word buf src-reg +ppc-scratch2+ 0))

(defun ppc-emit-load-abs (buf rt addr)
  "Load from absolute ADDR into RT, using scratch2 to hold the address."
  (ppc-emit-li buf +ppc-scratch2+ addr)
  (ppc-emit-load-word buf rt +ppc-scratch2+ 0))

(defun ppc-emit-cmp-word (buf ra rb)
  "Compare words (cmpd or cmpw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-cmpd buf ra rb)
      (ppc-emit-cmpw buf ra rb)))

(defun ppc-emit-cmpi-word (buf ra si)
  "Compare word immediate (cmpdi or cmpwi depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-cmpdi buf ra si)
      (ppc-emit-cmpwi buf ra si)))

(defun ppc-emit-cmpl-word (buf ra rb)
  "Compare logical word (cmpld or cmplw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-cmpld buf ra rb)
      (ppc-emit-cmplw buf ra rb)))

(defun ppc-emit-mul-word (buf rt ra rb)
  "Multiply word (mulld or mullw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-mulld buf rt ra rb)
      (ppc-emit-mullw buf rt ra rb)))

(defun ppc-emit-div-word (buf rt ra rb)
  "Divide word (divd or divw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-divd buf rt ra rb)
      (ppc-emit-divw buf rt ra rb)))

(defun ppc-emit-shift-left (buf ra rs rb)
  "Shift left (sld or slw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-sld buf ra rs rb)
      (ppc-emit-slw buf ra rs rb)))

(defun ppc-emit-shift-right (buf ra rs rb)
  "Shift right logical (srd or srw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-srd buf ra rs rb)
      (ppc-emit-srw buf ra rs rb)))

(defun ppc-emit-shift-right-arith (buf ra rs rb)
  "Shift right algebraic (srad or sraw depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-srad buf ra rs rb)
      (ppc-emit-sraw buf ra rs rb)))

;;; Shifts by a CONSTANT: one RLWINM on ppc32, not `li rX,n' and a shift by
;;; register (every array access, length and allocation emitted that pair).
;;; PPC64 and out-of-range counts keep the register form.
(defun ppc-emit-shl-const (buf ra rs n count-reg)
  (if (and (not *ppc-64-bit*) (< -1 n 32))
      (ppc-emit-rlwinm buf ra rs n 0 (- 31 n))
      (progn (ppc-emit-addi buf count-reg 0 n) (ppc-emit-shift-left buf ra rs count-reg))))

(defun ppc-emit-shr-const (buf ra rs n count-reg)
  (if (and (not *ppc-64-bit*) (< 0 n 32))
      (ppc-emit-rlwinm buf ra rs (- 32 n) n 31)
      (progn (ppc-emit-addi buf count-reg 0 n) (ppc-emit-shift-right buf ra rs count-reg))))

(defun ppc-emit-shift-right-arith-imm (buf ra rs sh)
  "Shift right algebraic immediate (sradi or srawi depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-sradi buf ra rs sh)
      (ppc-emit-srawi buf ra rs sh)))

(defun ppc-emit-load-reserve (buf rt ra rb)
  "Load and reserve (ldarx or lwarx depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-ldarx buf rt ra rb)
      (ppc-emit-lwarx buf rt ra rb)))

(defun ppc-emit-store-cond (buf rs ra rb)
  "Store conditional (stdcx. or stwcx. depending on *ppc-64-bit*)."
  (if *ppc-64-bit*
      (ppc-emit-stdcx-dot buf rs ra rb)
      (ppc-emit-stwcx-dot buf rs ra rb)))

;;; ============================================================
;;; Spill Slot Management
;;; ============================================================

(defconstant +ppc-spill-base-offset+ 128
  "Offset from VFP (r31) where spill slots begin.
   Slots 0-15 of the frame are reserved for save area.")

(defun ppc-spill-offset (vreg)
  "Calculate the stack frame offset for a spilled virtual register."
  (let ((slot (cond
                ((and (>= vreg 9) (<= vreg 15))  ; V9-V15
                 (- vreg 9))
                ((= vreg +vreg-va+) 7)   ; VA spill (shouldn't normally happen)
                ((= vreg +vreg-vl+) 8)   ; VL spill
                ((= vreg +vreg-vn+) 9)   ; VN spill
                (t (error "PPC: unexpected spill for vreg ~D" vreg)))))
    (+ +ppc-spill-base-offset+ (* slot (ppc-word-size)))))

(defun ppc-load-vreg (buf phys-dst vreg)
  "Load a virtual register into a physical register. If the vreg has a
   physical mapping, emit MR. If it spills, load from the frame."
  (let ((phys (ppc-vreg-phys vreg)))
    (if phys
        (unless (= phys phys-dst)
          (ppc-emit-mr buf phys-dst phys))
        ;; Spill: load from stack frame
        (ppc-emit-load-word buf phys-dst +ppc-r31+ (ppc-spill-offset vreg)))))

(defun ppc-store-vreg (buf vreg phys-src)
  "Store a physical register value into a virtual register. If the vreg
   has a physical mapping, emit MR. If it spills, store to frame."
  (let ((phys (ppc-vreg-phys vreg)))
    (if phys
        (unless (= phys phys-src)
          (ppc-emit-mr buf phys phys-src))
        ;; Spill: store to stack frame
        (ppc-emit-store-word buf phys-src +ppc-r31+ (ppc-spill-offset vreg)))))

;;; THE LOCAL REGISTERS (ppc32).  V9-V15 were spill slots; PPC32 has r22-r28
;;; doing nothing outside the collector (which saves every register).  They
;;; hold V9-V15 now: the compiler's register promotion puts a loop's hottest
;;; locals in V9-V13 (compiler.lisp %PROMOTE-LOCALS-P, aarch64's x6/x7/x4/x5/x8)
;;; and temps past V8 land in V14/V15.  CALLEE-SAVED, and only by a function
;;; that writes them (*PPC-SAVED-LOCALS*, from a scan of its bytecode), in the
;;; ppc32 frame's free words at +PPC32-LOCALS-SAVE-BASE+; a SETJMP parks them in
;;; the (now unused) V9-V15 spill slots and reloads them where both of its
;;; returns land, as translate-aarch64 does -- a thrower's epilogues never run.
;;; PPC64's frame has no free words there: it keeps the spill slots.
(defconstant +ppc32-locals-save-base+ 60
  "r1-relative: r22..r28's save words in a ppc32 frame (r31's is at 56, the
   spill slots start at 128).")

(defvar *ppc-saved-locals* nil
  "The local registers (r22..r28) the function being emitted writes: what its
   prologue saves and its epilogue and tail calls restore.")

(defun ppc-vreg-phys (vreg)
  "Return the physical register for a vreg, or NIL if it spills."
  (if (and (not *ppc-64-bit*) (<= 9 vreg 15))
      (+ vreg 13)                                         ; V9..V15 = r22..r28
      (and (< vreg (length *ppc-vreg-map*))
           (aref *ppc-vreg-map* vreg))))

(defun ppc-fn-local-regs (bc start end)
  "The local registers (r22..r28) a function's bytecode [START, END) names --
   every :REG operand in V9..V15 -- for *PPC-SAVED-LOCALS*.  PPC32 only."
  (if *ppc-64-bit*
      nil
      (let ((regs nil) (pc start))
        (loop while (< pc end)
              do (multiple-value-bind (op operands npc) (decode-instruction-mv bc pc)
                   (let ((info (gethash op *opcode-table*)))
                     (loop for type in (and info (opcode-info-operands info))
                           for v in operands
                           do (when (and (eq type :reg) (<= 9 v 15))
                                (pushnew (+ v 13) regs))))
                   (setq pc npc)))
        (sort regs #'<))))

(defun ppc-emit-save-locals (buf)
  (dolist (r *ppc-saved-locals*)
    (ppc-emit-store-word buf r +ppc-r1+ (+ +ppc32-locals-save-base+ (* 4 (- r 22))))))

(defun ppc-emit-restore-locals (buf)
  (dolist (r *ppc-saved-locals*)
    (ppc-emit-load-word buf r +ppc-r1+ (+ +ppc32-locals-save-base+ (* 4 (- r 22))))))

;;; ============================================================
;;; Immediate Loading (32-bit or 64-bit)
;;; ============================================================

;;; ---- Floating point (FPRs f0/f1 only; nothing else in this back end uses FPRs)

(defun ppc-emit-lfd (buf frt ra d)
  "LFD frt, d(ra) -- load a double into an FPR (D-form, opcode 50)."
  (ppc-emit-word buf (logior (ash 50 26) (ash frt 21) (ash ra 16) (logand d #xFFFF))))

(defun ppc-emit-stfd (buf frs ra d)
  "STFD frs, d(ra) -- store a double from an FPR (D-form, opcode 54)."
  (ppc-emit-word buf (logior (ash 54 26) (ash frs 21) (ash ra 16) (logand d #xFFFF))))

(defun ppc-emit-fp-a (buf xo frt fra frb frc)
  "A-form, primary opcode 63 (double precision)."
  (ppc-emit-word buf (logior (ash 63 26) (ash frt 21) (ash fra 16) (ash frb 11)
                             (ash frc 6) (ash xo 1))))

(defun ppc-emit-fadd (buf frt fra frb) (ppc-emit-fp-a buf 21 frt fra frb 0))
(defun ppc-emit-fsub (buf frt fra frb) (ppc-emit-fp-a buf 20 frt fra frb 0))
(defun ppc-emit-fdiv (buf frt fra frb) (ppc-emit-fp-a buf 18 frt fra frb 0))
(defun ppc-emit-fmul (buf frt fra frc)
  "FMUL takes its second operand in the FRC field, not FRB."
  (ppc-emit-fp-a buf 25 frt fra 0 frc))

(defun ppc-emit-fp-x (buf xo frt frb)
  "X-form, primary opcode 63, FRA unused."
  (ppc-emit-word buf (logior (ash 63 26) (ash frt 21) (ash frb 11) (ash xo 1))))

(defun ppc-emit-fcfid (buf frt frb)  (ppc-emit-fp-x buf 846 frt frb)) ; ppc64 only
(defun ppc-emit-fctidz (buf frt frb) (ppc-emit-fp-x buf 815 frt frb)) ; ppc64 only
(defun ppc-emit-fctiwz (buf frt frb) (ppc-emit-fp-x buf 15 frt frb))

;;; ---- SPE embedded double precision (e500v2: NO classic FPU)
;;;
;;; ppce500's default core, e500v2, has no FPRs at all -- LFD/FADD are illegal
;;; there -- but its SPE unit does double precision in the full 64-bit GPRs:
;;; EFDADD/EFDSUB/EFDMUL/EFDDIV, EFDCFSI (int -> double), EFDCTSIZ (double ->
;;; int, round toward zero), EVLDD/EVSTDD for the 64-bit load/store.  EVX form:
;;; 4<<26 | rD<<21 | rA<<16 | rB<<11 | xo.  Doubles live in r9/r10 (free, not in
;;; the vreg map); the chunk route through the stack scratch is the classic
;;; path's, only the final load/store differ.

(defparameter *ppc-float-isa* :fpu
  "Which double-float unit the target CPU has: :FPU (classic FPRs) or :SPE
   (e500v2's embedded doubles).  Set by the installers from the target, NOT from
   hosted-vs-bare: install-ppc32-translator's ppce500 is :SPE; the hosted ppc32
   harness runs qemu-ppc's default CPU, which has an FPU, so ppc-set-linux-mode
   selects :FPU (a hosted Linux on real e500 silicon would want :SPE).")

(defun ppc-spe-p () (and (not *ppc-64-bit*) (eq *ppc-float-isa* :spe)))

(defun ppc-emit-evx (buf xo rd ra rb)
  (ppc-emit-word buf (logior (ash 4 26) (ash rd 21) (ash ra 16) (ash rb 11) xo)))

(defun ppc-spe-unbox (buf ptr rd)
  "Load the double whose TAGGED pointer is in PTR into GPR RD (64-bit, SPE)."
  (let ((ws (ppc-word-size)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
    (loop for k from 0 to 3
          do (ppc-emit-lwz buf +ppc-r0+ ptr (- (* (1+ k) ws) +tag-object+))
             (ppc-emit-srawi buf +ppc-r0+ +ppc-r0+ 1)
             (ppc-emit-sth buf +ppc-r0+ +ppc-r1+ (* 2 k)))
    (ppc-emit-evx buf #x301 rd +ppc-r1+ 0)                  ; evldd rd,0(r1)
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)))

(defun ppc-spe-box (buf rs out)
  "Box the SPE double in GPR RS; TAGGED pointer to OUT.  As ppc-float-box."
  (let* ((ws (ppc-word-size))
         (bytes (logand (+ (* 5 ws) 15) (lognot 15))))
    (ppc-emit-alloc-mark buf 1 bytes)    ; FIRST: clobbers r11/r12
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
    (ppc-emit-evx buf #x321 rs +ppc-r1+ 0)                  ; evstdd rs,0(r1)
    (ppc-emit-li buf +ppc-r0+ (logior #x60 (ash 4 8)))
    (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)
    (loop for k from 0 to 3
          do (ppc-emit-lhz buf +ppc-r0+ +ppc-r1+ (* 2 k))
             (ppc-emit-add buf +ppc-r0+ +ppc-r0+ +ppc-r0+)
             (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ (* (1+ k) ws)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
    (ppc-emit-addi buf out +ppc-r19+ +tag-object+)
    (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ bytes)))

(defun ppc-float-unbox (buf ptr fd)
  "Load the double whose TAGGED pointer is in PTR into FPR FD.

   A boxed double is four TAGGED 16-bit chunks, slot k holding bits
   (63-16k)..(48-16k).  PowerPC is big-endian, so chunk k is exactly the
   halfword at byte 2k of the IEEE double in memory: untag each chunk, STH it
   into a 16-byte stack scratch, then one LFD.  The same route RV32 takes
   (rv32-float-unbox) -- and the only one on ppc32, which has no 64-bit GPR.
   The scratch is taken by moving r1 (ppc32 SysV has no red zone).  r0 carries
   each chunk: a fine data register, never used here as a base.  PTR must not
   be r0."
  (let ((ws (ppc-word-size)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
    (loop for k from 0 to 3
          ;; LWZ, not the width's load: on ppc64 LD is DS-form and cannot encode
          ;; the odd displacement a tag-9 pointer gives (8(1+k)-9).  A chunk is
          ;; under 2^17, so it sits wholly in the slot's LOW word -- bytes 4..7
          ;; of the big-endian doubleword -- which D-form LWZ reaches at +4.
          do (ppc-emit-lwz buf +ppc-r0+ ptr (+ (- (* (1+ k) ws) +tag-object+)
                                               (if *ppc-64-bit* 4 0)))
             (ppc-emit-srawi buf +ppc-r0+ +ppc-r0+ 1)          ; untag
             (ppc-emit-sth buf +ppc-r0+ +ppc-r1+ (* 2 k)))
    (ppc-emit-lfd buf fd +ppc-r1+ 0)
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)))

(defun ppc-float-box (buf fs out &optional (subtag #x60))
  "Box the double in FPR FS as a fresh four-chunk object; its TAGGED pointer
   lands in OUT (not r0).  STFD to a stack scratch, then LHZ each chunk back,
   tag it, store it.  Header (4<<8)|#x60, five words rounded to 16 bytes, so
   the heap pointer stays 16-aligned for the tag scheme."
  (let* ((ws (ppc-word-size))
         (bytes (logand (+ (* 5 ws) 15) (lognot 15))))
    (ppc-emit-alloc-mark buf 1 bytes)    ; FIRST: clobbers r11/r12
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
    (ppc-emit-stfd buf fs +ppc-r1+ 0)
    (ppc-emit-li buf +ppc-r0+ (logior subtag (ash 4 8)))
    (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)          ; header at VA
    (loop for k from 0 to 3
          do (ppc-emit-lhz buf +ppc-r0+ +ppc-r1+ (* 2 k))
             (ppc-emit-add buf +ppc-r0+ +ppc-r0+ +ppc-r0+)      ; tag (x2)
             (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ (* (1+ k) ws)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
    (ppc-emit-addi buf out +ppc-r19+ +tag-object+)
    (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ bytes)))

;;; ============================================================
;;; handler-case: SETJMP (#x0510) / LONGJMP (#x0511) / CLEAR-HANDLER (#x0512)
;;; ============================================================
;;;
;;; A port of translate-riscv's protocol (see the long comment there): one
;;; live jmpbuf, a stack of saved outer jmpbufs so handler-cases NEST, and
;;; LONGJMP copying the jmpbuf aside before the pop overwrites it.
;;;
;;; JMPBUF = 8 words: r1, r31 (VFP), resume address, then r14..r18 -- V4..V8,
;;; the callee-saved V-registers, which the epilogues a LONGJMP skips would
;;; otherwise have restored.  VA/VL/VN are deliberately absent (restoring VA
;;; would un-allocate the condition object the handler is about to read); V0..V3
;;; are caller-saved.  Temporaries: r7..r10, r11, r12 and r0 (r0 only as data).
;;;
;;; WHERE IT LIVES.  Hosted: the shared contract block at the heap base --
;;; jmpbuf #x10000180, scratch #x10000300, depth #x10000400, frames from
;;; #x10000408 -- the same addresses as RISC-V.  With 8-word frames, 23
;;; (ppc64) or 46 (ppc32) of them fit below ppc's globals at #x10000A00.
;;; Bare: the same offsets inside *ppc-globals-base*'s DRAM block, which uses
;;; only #x00-#x17 (and ppc32's MV slots at #x20..).  Computed at translate
;;; time, after the installers and ppc-set-linux-mode have fixed the mode.
;;;
;;; ------------------------------------------------------------------
;;; THE HANDLER-FRAME STACK HAS NO SILENT CEILING (PowerPC)
;;; ------------------------------------------------------------------
;;;
;;; The PowerPC twin of translate-x64's and translate-aarch64's sections of the
;;; same name.  This port had riscv's BALANCED-CAP: a push past the 23 / 46
;;; in-memory frames stored nothing and bumped a "capped" count, the SETJMP
;;; site then skipped arming, and the matching pop absorbed the count.  So a
;;; LONGJMP from below the cap went straight to the deepest STORED frame and
;;; every cleanup past the cap was silently skipped (arch-ladder r36: 22 of
;;; 301 cleanups ran on ppc64, 45 on ppc32).
;;;
;;; HOSTED (Linux, both widths): frames 0..cap-1 stay in the low block -- the
;;; fast path, the old inline code plus one compare.  Frame cap and up go to
;;; an EXTENSION that the out-of-line push stub reserves on first use (mmap 90,
;;; MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE = #x62 on PowerPC, 1M frames = 64
;;; MB / 32 MB of address space, pages touched on demand), its address in
;;; #x100009D0.  #x100009D8 is a TEST-ONLY lower limit on extension frames (0
;;; = none).  Both words sit in the gap between the frame area's end
;;; (#x100009C8 at both widths) and ppc's globals (#x10000A00); the mmap'd heap
;;; is zero at startup, and the port has no threads, so one process-global
;;; extension is right.  The frames hold r14..r18 -- heap pointers -- so the
;;; collector scans the LIVE extension frames as roots (PPC-EMIT-GC-COLLECTOR);
;;; the in-memory ones are inside the low block it already scans.
;;;
;;; A push that cannot be stored -- past the extension, past the test limit,
;;; the reservation refused, or (BARE METAL, which has no mmap) past the fixed
;;; area -- is LOUD: it records #x0F0F in the pending-fault word (read as
;;; (mem-ref #x10000CB0 :u32), so a 32-bit STW at both widths, big-endian) and
;;; LONGJMPs to the frame armed NOW, exactly as TRAP #x0511 does.  The failed
;;; frame was never stored, so the stack stays balanced and every enclosing
;;; cleanup runs; the nearest HANDLER-CASE receives HANDLER-STACK-EXHAUSTED
;;; from %TAKE-PENDING-FAULT.  Nothing armed: a message and exit 5 hosted, a
;;; TW trap bare -- never a branch through a zero frame.
;;;
;;; The push and pop are inline at every site; their slow paths are ONE
;;; out-of-line stub each per module (PPC-EMIT-HSTACK-STUBS), reached by BL
;;; (LR is free in a body: every prologue has saved it, as :gc-check relies on).
;;; The hosted signal stub (TRAP #x0520) longjmps through the same body
;;; (PPC-EMIT-LONGJMP-BODY) and walks nothing else.

(defconstant +ppc-jmpbuf-words+ 8)
(defun ppc-hstack-max-depth ()
  "As many 8-word frames as fit below ppc's globals at #x10000A00: 23 of 64
   bytes on ppc64 (ending #x100009C8), 46 of 32 on ppc32.  It was 21 at both
   widths, which overflowed under a real library load on ARM32, the same
   protocol -- see *ARM32-HSTACK-MAX-DEPTH*.  Hosted, frames past it go to the
   extension; bare, a push past it is the loud overflow."
  (if *ppc-64-bit* 23 46))
(defun ppc-hbase ()           (if *ppc-linux-mode* #x10000000 *ppc-globals-base*))
(defun ppc-jmpbuf-addr ()     (+ (ppc-hbase) #x180))
(defun ppc-lj-scratch-addr () (+ (ppc-hbase) #x300))
(defun ppc-hdepth-addr ()     (+ (ppc-hbase) #x400))
(defun ppc-hframes-addr ()    (+ (ppc-hbase) #x408))

;; Cooperative threads (#x0560 / #x0561 above; net/ppcmac-threads.lisp): the
;; handler state a switch carries, [base, base + 4 * words): jmpbuf #x10000180
;; through the extension limit word #x100009D8.  A save area is 64 bytes of
;; registers and then that copy.  The bare Mac's parked table (the collector's
;; extra roots) is at +PPC-CO-TABLE+: a count, then (save area, stack top) pairs.
(defconstant +ppc-co-handler-base+ #x10000180)
(defun ppc-co-handler-words () (/ (- #x100009E0 #x10000180) 4))
(defconstant +ppc-co-save-bytes+ (+ 64 (- #x100009E0 #x10000180)))
(defconstant +ppc-co-table+ #x07240000)
(defconstant +ppc-hstack-ext-addr+ #x100009D0
  "Hosted: ABSOLUTE address of the handler-frame extension, 0 until the first
   push past the in-memory frames reserves it.")
(defconstant +ppc-hstack-ext-limit-addr+ #x100009D8
  "Hosted: 0, or a TEST-ONLY lower limit on extension frames.")
(defconstant +ppc-hstack-ext-frames+ #x100000
  "Frames in the extension: 1M x 64 bytes (ppc64) / 32 bytes (ppc32).")
(defconstant +ppc-hstack-overflow-code+ #x0F0F
  "Recorded in the pending-fault word by an overflowing push;
   %TAKE-PENDING-FAULT turns it into HANDLER-STACK-EXHAUSTED.")

(defun ppc-pending-fault-addr ()
  "Where (mem-ref #x10000CB0 :u32) lands: #x10000CB0 hosted and on bare ppc64
   (RAM from 0, as its MV slots at #x10000090 are); bare ppc32 maps only 64 MB,
   so the same offset inside its globals block, which nothing else uses."
  (if (or *ppc-linux-mode* *ppc-64-bit*)
      #x10000CB0
      (+ *ppc-globals-base* #xCB0)))

(defun ppc-hframe-log2 () (if *ppc-64-bit* 6 5))

(defvar *ppc-hstack-push-slow-label* nil
  "Label of this module's out-of-line push slow path (PPC-EMIT-HSTACK-STUBS).")
(defvar *ppc-hstack-pop-ext-label* nil
  "Hosted: label of this module's out-of-line extension pop.")

(defun ppc-emit-slwi (buf ra rs n)
  "SLWI ra, rs, n  (RLWINM ra, rs, n, 0, 31-n)."
  (ppc-emit-rlwinm buf ra rs n 0 (- 31 n)))

(defun ppc-emit-frame-addr (buf dst depth-reg)
  "DST = frames-base + DEPTH-REG * frame-bytes.  Frame bytes are 8 words: 64 on
   ppc64, 32 on ppc32 -- a power of two, so a shift.  Uses r11."
  (ppc-emit-li buf dst (ppc-hframes-addr))
  (ppc-emit-slwi buf +ppc-r11+ depth-reg (ppc-hframe-log2))
  (ppc-emit-add buf dst dst +ppc-r11+))

(defun ppc-emit-copy-words (buf from to)
  "Copy +ppc-jmpbuf-words+ words from 0(FROM) to 0(TO) through r0."
  (let ((ws (ppc-word-size)))
    (dotimes (i +ppc-jmpbuf-words+)
      (ppc-emit-load-word buf +ppc-r0+ from (* i ws))
      (ppc-emit-store-word buf +ppc-r0+ to (* i ws)))))

(defun ppc-emit-handler-push (buf)
  "Stack the CURRENT jmpbuf so a nested handler-case does not overwrite it.
   Always stores the frame or does not return (the loud overflow longjmps)."
  (let ((fast (mvm-make-label))
        (done (mvm-make-label)))
    (ppc-emit-li buf +ppc-r7+ (ppc-hdepth-addr))
    (ppc-emit-load-word buf +ppc-r8+ +ppc-r7+ 0)          ; r8 = depth
    (ppc-emit-cmpi-word buf +ppc-r8+ (ppc-hstack-max-depth))
    (ppc-emit-blt buf fast)
    (ppc-emit-bl buf *ppc-hstack-push-slow-label*)        ; extension or overflow
    (ppc-emit-b buf done)
    (ppc-emit-label buf fast)
    (ppc-emit-frame-addr buf +ppc-r9+ +ppc-r8+)
    (ppc-emit-li buf +ppc-r12+ (ppc-jmpbuf-addr))
    (ppc-emit-copy-words buf +ppc-r12+ +ppc-r9+)
    (ppc-emit-addi buf +ppc-r8+ +ppc-r8+ 1)
    (ppc-emit-store-word buf +ppc-r8+ +ppc-r7+ 0)
    (ppc-emit-label buf done)))

(defun ppc-emit-handler-pop (buf)
  "Restore the top stacked frame into the jmpbuf, or ZERO the jmpbuf when the
   stack is empty.  Never touches r3 (V0), which holds the handler-case's
   result at a CLEAR-HANDLER.  Hosted, a frame past the in-memory ones is
   restored by the out-of-line extension pop."
  (let ((win (mvm-make-label))
        (empty (mvm-make-label))
        (done (mvm-make-label))
        (ws (ppc-word-size)))
    (ppc-emit-li buf +ppc-r7+ (ppc-hdepth-addr))
    (ppc-emit-load-word buf +ppc-r8+ +ppc-r7+ 0)
    (ppc-emit-li buf +ppc-r12+ (ppc-jmpbuf-addr))
    (ppc-emit-cmpi-word buf +ppc-r8+ 0)
    (ppc-emit-beq buf empty)
    (ppc-emit-addi buf +ppc-r8+ +ppc-r8+ -1)
    (ppc-emit-store-word buf +ppc-r8+ +ppc-r7+ 0)
    (when *ppc-linux-mode*
      (ppc-emit-cmpi-word buf +ppc-r8+ (ppc-hstack-max-depth))
      (ppc-emit-blt buf win)
      (ppc-emit-bl buf *ppc-hstack-pop-ext-label*)
      (ppc-emit-b buf done))
    (ppc-emit-label buf win)
    (ppc-emit-frame-addr buf +ppc-r9+ +ppc-r8+)
    (ppc-emit-copy-words buf +ppc-r9+ +ppc-r12+)
    (ppc-emit-b buf done)
    ;; empty -- zero the WHOLE jmpbuf (word 0 = 0 is LONGJMP's sentinel).
    (ppc-emit-label buf empty)
    (ppc-emit-li buf +ppc-r0+ 0)
    (dotimes (i +ppc-jmpbuf-words+)
      (ppc-emit-store-word buf +ppc-r0+ +ppc-r12+ (* i ws)))
    (ppc-emit-label buf done)))

(defun ppc-emit-longjmp-body (buf nohandler-fn)
  "LONGJMP to the armed jmpbuf: copy it aside FIRST (the pop restores the OUTER
   frame over it, and we are jumping to the INNER one), pop, then restore and
   jump with r3 = T.  Word 0 = 0 means nothing is armed: NOHANDLER-FN emits
   what happens then (it must not fall through)."
  (let ((nohandler (mvm-make-label))
        (ws (ppc-word-size)))
    (ppc-emit-li buf +ppc-r12+ (ppc-jmpbuf-addr))
    (ppc-emit-load-word buf +ppc-r7+ +ppc-r12+ 0)
    (ppc-emit-cmpi-word buf +ppc-r7+ 0)
    (ppc-emit-beq buf nohandler)
    (ppc-emit-li buf +ppc-r9+ (ppc-lj-scratch-addr))
    (ppc-emit-copy-words buf +ppc-r12+ +ppc-r9+)
    (ppc-emit-handler-pop buf)
    (ppc-emit-li buf +ppc-r12+ (ppc-lj-scratch-addr))
    (loop for r in (list +ppc-r14+ +ppc-r15+ +ppc-r16+ +ppc-r17+ +ppc-r18+)
          for i from 3
          do (ppc-emit-load-word buf r +ppc-r12+ (* i ws)))
    (ppc-emit-load-word buf +ppc-r0+ +ppc-r12+ (* 2 ws))
    (ppc-emit-mtctr buf +ppc-r0+)
    (ppc-emit-load-word buf +ppc-r31+ +ppc-r12+ ws)
    (ppc-emit-load-word buf +ppc-r1+ +ppc-r12+ 0)
    (ppc-emit-li buf +ppc-r3+ #xDEAD1009)             ; second return: T
    (ppc-emit-bctr buf)
    (ppc-emit-label buf nohandler)
    (funcall nohandler-fn)))

(defun ppc-emit-hstack-stubs (buf)
  "The out-of-line slow paths, once per module.

   PUSH-SLOW (entered by BL from an inline push with r7 = &depth, r8 = depth >=
   cap): hosted, store the frame at [ext] + (depth - cap) * frame-bytes,
   reserving the extension on first use, depth += 1, BLR; otherwise -- and
   always on bare metal -- the loud overflow, which does not return.  The
   reservation's SC clobbers r0 and r3..r12 and CR0: r3..r6 (V0..V3, live at a
   SETJMP site) are saved on the stack around it; r7..r12 and r0 are this
   protocol's temporaries; LR survives SC.

   POP-EXT (hosted; entered by BL from an inline pop with r8 = the new depth
   >= cap, r12 = the jmpbuf): copy extension frame r8 into the jmpbuf, BLR."
  (let ((ws (ppc-word-size))
        (cap (ppc-hstack-max-depth))
        (overflow (mvm-make-label)))
    (ppc-emit-label buf *ppc-hstack-push-slow-label*)
    (when *ppc-linux-mode*
      (let ((have (mvm-make-label))
            (nolim (mvm-make-label)))
        (ppc-emit-li buf +ppc-r12+ +ppc-hstack-ext-addr+)
        (ppc-emit-load-word buf +ppc-r9+ +ppc-r12+ 0)
        (ppc-emit-cmpi-word buf +ppc-r9+ 0)
        (ppc-emit-bne buf have)
        ;; ---- first push past the in-memory frames: reserve the extension.
        ;; mmap(0, frames*fb, PROT_READ|PROT_WRITE,
        ;;      MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE (#x62 on PPC), -1, 0)
        (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -64)
        (loop for r in (list +ppc-r3+ +ppc-r4+ +ppc-r5+ +ppc-r6+)
              for i from 0
              do (ppc-emit-store-word buf r +ppc-r1+ (+ 16 (* i ws))))
        (ppc-emit-li buf +ppc-r3+ 0)
        (ppc-emit-li buf +ppc-r4+ (ash +ppc-hstack-ext-frames+ (ppc-hframe-log2)))
        (ppc-emit-li buf +ppc-r5+ 3)
        (ppc-emit-li buf +ppc-r6+ #x62)
        (ppc-emit-li buf +ppc-r7+ -1)
        (ppc-emit-li buf +ppc-r8+ 0)
        (if *ppc-mac-mode*
            ;; the Mac: the fixed region, and CR0.SO clear (crxor 3,3,3)
            (progn (ppc-emit-li buf +ppc-r3+ +ppc-mac-hstack-ext-base+)
                   (ppc-emit-word buf #x4C631982))
            (progn (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-mmap+)
                   (ppc-emit-sc buf)))
        ;; Nothing below touches CR0 until the BSO: MR is OR without Rc,
        ;; loads and ADDI leave CR alone.
        (ppc-emit-mr buf +ppc-r9+ +ppc-r3+)
        (loop for r in (list +ppc-r3+ +ppc-r4+ +ppc-r5+ +ppc-r6+)
              for i from 0
              do (ppc-emit-load-word buf r +ppc-r1+ (+ 16 (* i ws))))
        (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 64)
        (ppc-emit-bc buf +ppc-bo-true+ +ppc-bi-so+ overflow)   ; refused: errno
        (ppc-emit-li buf +ppc-r12+ +ppc-hstack-ext-addr+)
        (ppc-emit-store-word buf +ppc-r9+ +ppc-r12+ 0)
        (ppc-emit-li buf +ppc-r7+ (ppc-hdepth-addr))
        (ppc-emit-load-word buf +ppc-r8+ +ppc-r7+ 0)
        ;; ---- r9 = extension, r8 = depth, r7 = &depth
        (ppc-emit-label buf have)
        (ppc-emit-addi buf +ppc-r10+ +ppc-r8+ (- cap))          ; extension index
        (ppc-emit-li buf +ppc-r11+ +ppc-hstack-ext-frames+)
        (ppc-emit-cmpl-word buf +ppc-r10+ +ppc-r11+)
        (ppc-emit-bge buf overflow)
        (ppc-emit-li buf +ppc-r12+ +ppc-hstack-ext-limit-addr+)
        (ppc-emit-load-word buf +ppc-r11+ +ppc-r12+ 0)
        (ppc-emit-cmpi-word buf +ppc-r11+ 0)
        (ppc-emit-beq buf nolim)
        (ppc-emit-cmpl-word buf +ppc-r10+ +ppc-r11+)
        (ppc-emit-bge buf overflow)
        (ppc-emit-label buf nolim)
        (ppc-emit-slli buf +ppc-r10+ +ppc-r10+ (ppc-hframe-log2))
        (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r10+)
        (ppc-emit-li buf +ppc-r12+ (ppc-jmpbuf-addr))
        (ppc-emit-copy-words buf +ppc-r12+ +ppc-r9+)
        (ppc-emit-addi buf +ppc-r8+ +ppc-r8+ 1)
        (ppc-emit-store-word buf +ppc-r8+ +ppc-r7+ 0)
        (ppc-emit-blr buf)))
    ;; ---- the LOUD overflow: record #x0F0F, longjmp to the armed frame.
    (ppc-emit-label buf overflow)
    (ppc-emit-li buf +ppc-r12+ (ppc-pending-fault-addr))
    (ppc-emit-li buf +ppc-r0+ +ppc-hstack-overflow-code+)
    (ppc-emit-stw buf +ppc-r0+ +ppc-r12+ 0)                   ; :u32, big-endian
    (ppc-emit-longjmp-body
     buf (lambda ()
           (if *ppc-linux-mode*
               (ppc-emit-die buf (format nil "modus: handler-frame stack exhausted with no handler armed~%") 5)
               (ppc-emit-tw buf 31 0 0))))
    (when *ppc-linux-mode*
      ;; ---- POP-EXT: jmpbuf (r12) := extension frame r8
      (ppc-emit-label buf *ppc-hstack-pop-ext-label*)
      (ppc-emit-li buf +ppc-r9+ +ppc-hstack-ext-addr+)
      (ppc-emit-load-word buf +ppc-r9+ +ppc-r9+ 0)
      (ppc-emit-addi buf +ppc-r11+ +ppc-r8+ (- cap))
      (ppc-emit-slli buf +ppc-r11+ +ppc-r11+ (ppc-hframe-log2))
      (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r11+)
      (ppc-emit-copy-words buf +ppc-r9+ +ppc-r12+)
      (ppc-emit-blr buf))))

(defun ppc-emit-li (buf rt imm)
  "Load an immediate into register RT.
   In 64-bit mode, handles full 64-bit values.
   In 32-bit mode, max 32-bit values via lis+ori."
  (cond
    ;; Small signed 16-bit immediate
    ((<= -32768 imm 32767)
     ;; LI rt, imm  (= ADDI rt, 0, imm)
     (ppc-emit-addi buf rt 0 (logand imm #xFFFF)))
    ;; Unsigned 16-bit
    ((<= 0 imm #xFFFF)
     ;; ORI rt, 0, imm  (but r0 reads as 0 in addi)
     (ppc-emit-addi buf rt 0 0)
     (ppc-emit-ori buf rt rt (logand imm #xFFFF)))
    ;; 32-bit value
    ((or (<= #x-40000000 imm #x3FFFFFFF)         ; no bignum compare on a 31-bit fixnum
         (<= -2147483648 imm #xFFFFFFFF))
     (let ((hi (logand (ash imm -16) #xFFFF))
           (lo (logand imm #xFFFF)))
       ;; LIS rt, hi (= ADDIS rt, 0, hi)
       (ppc-emit-addis buf rt 0 hi)
       (when (not (zerop lo))
         (ppc-emit-ori buf rt rt lo))))
    ;; Full 64-bit value: need 5 instructions (PPC64 only)
    (*ppc-64-bit*
     (let ((hh (logand (ash imm -48) #xFFFF))
           (hl (logand (ash imm -32) #xFFFF))
           (lh (logand (ash imm -16) #xFFFF))
           (ll (logand imm #xFFFF)))
       ;; LIS rt, hh
       (ppc-emit-addis buf rt 0 hh)
       ;; ORI rt, rt, hl
       (when (not (zerop hl))
         (ppc-emit-ori buf rt rt hl))
       ;; RLDICR rt, rt, 32, 31 -- shift left 32, clear right 32
       (ppc-emit-word buf (ppc-md-form 30 rt rt 32 31 1))
       ;; ORIS rt, rt, lh
       (when (not (zerop lh))
         (ppc-emit-oris buf rt rt lh))
       ;; ORI rt, rt, ll
       (when (not (zerop ll))
         (ppc-emit-ori buf rt rt ll))))
    ;; PPC32: truncate to 32-bit
    (t
     (let ((hi (logand (ash imm -16) #xFFFF))
           (lo (logand imm #xFFFF)))
       (ppc-emit-addis buf rt 0 hi)
       (when (not (zerop lo))
         (ppc-emit-ori buf rt rt lo))))))

;;; ============================================================
;;; Prologue / Epilogue
;;; ============================================================

(defun ppc-emit-prologue (buf &optional (nparams 0))
  "Emit function prologue. Creates the frame, copies parameters 5.. into
   frame slots 4.., saves LR and the callee-saved regs.

   NPARAMS is the frame-enter TRAP's code.  Only V0-V3 travel in registers;
   the caller PUSHes the rest (arg 4 last, one word each) and the body reads
   parameter i as `obj-ref VFP i', so they must be copied into the frame --
   translate-x64/i386/aarch64/arm32 all do it, and this back end did not, so
   every fifth-and-later parameter was an uninitialised slot.  Found on RISC-V
   in the real CL image (COPY-SEQ's fifth argument to %BULK-COPY).

   Arguments are read from old-r1 = r1 + fs.  LR is saved in this frame
   (ppc-lr-slot), not the caller's linkage area, which held pushed argument 7.
   r0 carries each word: a fine data register, only never a BASE (rA=0 reads
   as literal zero)."
  (let ((ws (ppc-word-size))
        (fs (ppc-frame-size)))
    (when (> nparams 128)
      (error "MVM PPC: ~D parameters exceed the 128-slot frame" nparams))
    ;; Create stack frame: stdu/stwu r1, -framesize(r1)
    (if *ppc-64-bit*
        (ppc-emit-word buf (ppc-ds-form 62 +ppc-r1+ +ppc-r1+
                                        (logand (- fs) #xFFFC) 1))
        (ppc-emit-stwu buf +ppc-r1+ +ppc-r1+ (logand (- fs) #xFFFF)))
    ;; Parameters 5.. from the caller's pushes (old r1 = r1 + fs) into slots 4..
    (loop for i from 4 below nparams
          do (ppc-emit-load-word buf +ppc-r0+ +ppc-r1+ (+ fs (* (- i 4) ws)))
             (ppc-emit-store-word buf +ppc-r0+ +ppc-r1+
                                  (+ (ppc-frame-slot-base) (* i ws))))
    ;; Save LR in this frame (ppc-lr-slot), never the caller's linkage area.
    (ppc-emit-mflr buf +ppc-r0+)
    (ppc-emit-store-word buf +ppc-r0+ +ppc-r1+ (ppc-lr-slot))
    ;; Save callee-saved registers
    (let ((base (* 6 ws)))  ; save area starts at 6 words into frame
      (ppc-emit-store-word buf +ppc-r14+ +ppc-r1+ base)
      (ppc-emit-store-word buf +ppc-r15+ +ppc-r1+ (+ base (* 1 ws)))
      (ppc-emit-store-word buf +ppc-r16+ +ppc-r1+ (+ base (* 2 ws)))
      (ppc-emit-store-word buf +ppc-r17+ +ppc-r1+ (+ base (* 3 ws)))
      (ppc-emit-store-word buf +ppc-r18+ +ppc-r1+ (+ base (* 4 ws)))
      (ppc-emit-save-locals buf)
      ;; r19 (VA), r20 (VL) and r21 (VN) ARE NOT SAVED -- see ppc-emit-epilogue.
      ;; Their three slots stay unused.
      (ppc-emit-store-word buf +ppc-r31+ +ppc-r1+ (+ base (* 8 ws)))) ; VFP
    ;; Set up frame pointer
    (ppc-emit-mr buf +ppc-r31+ +ppc-r1+)))

(defun ppc-emit-epilogue (buf)
  "Emit function epilogue. Restores callee-saved regs, frame, LR, returns."
  (let ((ws (ppc-word-size))
        (fs (ppc-frame-size)))
    ;; r1 := the frame, from VFP: bytecode compiled before 2026-12-25 (an older pea) leaves
    ;; a call's evaluated arguments pushed at a RETURN-FROM of the function,
    ;; (list b (return-from f 17)), and this restored LR from the wrong word.
    (ppc-emit-mr buf +ppc-r1+ +ppc-r31+)
    ;; Restore callee-saved registers
    (let ((base (* 6 ws)))
      (ppc-emit-load-word buf +ppc-r14+ +ppc-r1+ base)
      (ppc-emit-load-word buf +ppc-r15+ +ppc-r1+ (+ base (* 1 ws)))
      (ppc-emit-load-word buf +ppc-r16+ +ppc-r1+ (+ base (* 2 ws)))
      (ppc-emit-load-word buf +ppc-r17+ +ppc-r1+ (+ base (* 3 ws)))
      (ppc-emit-load-word buf +ppc-r18+ +ppc-r1+ (+ base (* 4 ws)))
      (ppc-emit-restore-locals buf)
      ;; VA, VL AND VN ARE GLOBAL STATE AND MUST NOT BE RESTORED.  r19 is the
      ;; ALLOCATION POINTER; restoring it on return rolls the heap pointer back
      ;; over everything the callee allocated, so the caller's next CONS is
      ;; handed memory that is already live.  translate-aarch64 names the
      ;; consequence ("allocations made by callees would be lost on return")
      ;; and translate-x64 the rule; both save only their one real callee-saved
      ;; vreg.  Found on RISC-V, which restored all eleven of s1-s11: it
      ;; destroyed the first nine conses of the image and left the globals
      ;; table malformed from the first global on.  r20 is the alloc LIMIT,
      ;; which a collection legitimately moves, and r21 is a constant.
      (ppc-emit-load-word buf +ppc-r31+ +ppc-r1+ (+ base (* 8 ws))))
    ;; Restore LR from this frame -- BEFORE the frame is popped.
    (ppc-emit-load-word buf +ppc-r0+ +ppc-r1+ (ppc-lr-slot))
    (ppc-emit-mtlr buf +ppc-r0+)
    ;; Restore stack pointer
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ fs)
    ;; Return
    (ppc-emit-blr buf)))

;;; ============================================================
;;; MVM Opcode Translation
;;; ============================================================

;;; ============================================================
;;; THE FP-REGISTER CLASS (mvm.lisp: fp-* single, fpd-* double)
;;; ============================================================
;;;
;;; The compiler keeps a call-free float expression tree, and a float LET's
;;; variables, UNBOXED in FP vregs F0..F11 (compiler.lisp *FP-REG-COUNTER*,
;;; %FPD-TREE-NEED): no box, no allocation, per operation -- on a 32-bit
;;; target every boxed double is a five-word heap object.  F0..F11 are f14..f25
;;; here, clear of f0..f5, the boxed float ops' scratch (FSQRT uses them all).
;;; A single-float lives in an FPR as the double it equals; every single op
;;; rounds (the "s" forms, FRSP).  Classic-FPU ppc32 only: SPE (e500) has no
;;; FPRs and ppc64 does not take this path yet -- there, and for the f32x4
;;; vector and lane ops, the op is recorded unimplemented, so a runtime module
;;; that needs one stays interpreted (jit-ppc-native).  Semantics are
;;; interp.lisp's reference arms.

(defun ppc-fpr (f)
  "The FPR holding FP vreg F (0..11)."
  (+ 14 f))

(defparameter *ppc-fp-class-ops*
  (list +op-fp-unbox+ +op-fp-box+ +op-fp-add+ +op-fp-sub+ +op-fp-mul+ +op-fp-div+
        +op-fp-mov+ +op-fpd-unbox+ +op-fpd-box+ +op-fpd-add+ +op-fpd-sub+ +op-fpd-mul+
        +op-fpd-div+ +op-fpd-itof+ +op-fpd-lt+ +op-fpd-le+ +op-fp-op1+ +op-fp-op2+
        +op-fp-cmp+ +op-fpd-li+ +op-fp-li+ +op-fpd-scale+ +op-fp-toi+))

(defparameter *ppc-fp-unimplemented-ops*
  (list +op-fp-lane-load+ +op-fp-lane-store+ +op-v4-lane-load+ +op-v4-lane-store+
        +op-v4-dup+ +op-v4-dup-lane-load+ +op-v4-add+ +op-v4-sub+ +op-v4-mul+ +op-v4-div+))

(defun ppc-translate-fp (buf opcode operands)
  "Emit OPCODE when it is an FP-register-class op: T, else NIL (not one)."
  (cond
    ((< opcode +op-fp-unbox+) nil)       ; the lowest of either list
    ((member opcode *ppc-fp-unimplemented-ops*)
     (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0) t)
    ((not (member opcode *ppc-fp-class-ops*)) nil)
    ((or *ppc-64-bit* (ppc-spe-p))
     (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0) t)
    (t (%ppc-translate-fp buf opcode operands) t)))

(defun %ppc-translate-fp (buf opcode operands)
  (labels ((word (w) (ppc-emit-word buf w))
           (a63 (xo frt fra frb frc)
             (word (logior (ash 63 26) (ash frt 21) (ash fra 16) (ash frb 11) (ash frc 6) (ash xo 1))))
           (a59 (xo frt fra frb frc)
             (word (logior (ash 59 26) (ash frt 21) (ash fra 16) (ash frb 11) (ash frc 6) (ash xo 1))))
           (x63 (xo frt frb) (ppc-emit-fp-x buf xo frt frb))
           (fmr (d s) (unless (= d s) (x63 72 d s)))
           (fcmpu (fa fb) (word (logior (ash 63 26) (ash fa 16) (ash fb 11))))   ; cr0
           (mtfsfi (imm) (word (logior (ash 63 26) (ash 7 23) (ash imm 12) (ash 134 1))))
           (f (i) (ppc-fpr (nth i operands)))
           (src (i scratch)
             (let* ((v (nth i operands)) (p (ppc-vreg-phys v)))
               (or p (progn (ppc-load-vreg buf scratch v) scratch))))
           (dst (i) (or (ppc-vreg-phys (nth i operands)) +ppc-scratch1+))
           (fin (i pd) (unless (ppc-vreg-phys (nth i operands)) (ppc-store-vreg buf (nth i operands) pd)))
           (arith (single xo)
             ;; FMUL's second operand is FRC
             (let ((fd (f 0)) (fa (f 1)) (fb (f 2)))
               (if (= xo 25)
                   (if single (a59 25 fd fa 0 fb) (a63 25 fd fa 0 fb))
                   (if single (a59 xo fd fa fb 0) (a63 xo fd fa fb 0)))))
           (compare (le)
             ;; fixnum 1 when Fa < Fb (or <=), ordered; an unordered pair is 0
             (let ((pd (dst 0)) (yes (mvm-make-label)))
               (fcmpu (f 1) (f 2))
               (ppc-emit-li buf pd 2)
               (ppc-emit-blt buf yes)
               (when le (ppc-emit-beq buf yes))
               (ppc-emit-li buf pd 0)
               (ppc-emit-label buf yes)
               (fin 0 pd))))
    (case opcode
      (#.+op-fp-unbox+ (ppc-float-unbox buf (src 1 +ppc-scratch1+) (f 0)) (x63 12 (f 0) (f 0)))   ; frsp
      (#.+op-fpd-unbox+ (ppc-float-unbox buf (src 1 +ppc-scratch1+) (f 0)))
      (#.+op-fp-box+ (let ((pd (dst 0))) (ppc-float-box buf (f 1) pd #x64) (fin 0 pd)))
      (#.+op-fpd-box+ (let ((pd (dst 0))) (ppc-float-box buf (f 1) pd #x60) (fin 0 pd)))
      (#.+op-fp-add+ (arith t 21)) (#.+op-fp-sub+ (arith t 20))
      (#.+op-fp-mul+ (arith t 25)) (#.+op-fp-div+ (arith t 18))
      (#.+op-fpd-add+ (arith nil 21)) (#.+op-fpd-sub+ (arith nil 20))
      (#.+op-fpd-mul+ (arith nil 25)) (#.+op-fpd-div+ (arith nil 18))
      (#.+op-fp-mov+ (fmr (f 0) (f 1)))
      (#.+op-fpd-itof+
       ;; 2^52 + 2^31 + x exactly, less 2^52 + 2^31 (as op-itof)
       (let ((ps (src 1 +ppc-scratch1+)) (fd (f 0)))
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
         (ppc-emit-srawi buf +ppc-r0+ ps 1)
         (ppc-emit-addis buf +ppc-scratch2+ 0 #x8000)
         (ppc-emit-xor buf +ppc-r0+ +ppc-r0+ +ppc-scratch2+)
         (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 4)
         (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 12)
         (ppc-emit-addis buf +ppc-scratch2+ 0 #x4330)
         (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 0)
         (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 8)
         (ppc-emit-lfd buf fd +ppc-r1+ 0)
         (ppc-emit-lfd buf 1 +ppc-r1+ 8)
         (ppc-emit-fsub buf fd fd 1)
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)))
      (#.+op-fpd-lt+ (compare nil))
      (#.+op-fpd-le+ (compare t))
      (#.+op-fp-cmp+ (compare (= (nth 3 operands) 1)))
      (#.+op-fp-op1+
       (let ((fd (f 0)) (fs (f 1)))
         (case (nth 2 operands)
           ((0 1) (x63 264 fd fs))          ; fabs
           (2 (fmr fd fs))                  ; single -> double: already exact
           (t (x63 12 fd fs)))))            ; double -> single: frsp
      (#.+op-fp-op2+
       ;; max: Fb when Fb > Fa, else Fa; min: Fb when Fb < Fa, else Fa (a NaN: Fa)
       (let ((skip (mvm-make-label)))
         (fmr 0 (f 1))
         (fcmpu (f 2) (f 1))
         (if (evenp (nth 3 operands)) (ppc-emit-ble buf skip) (ppc-emit-bge buf skip))
         (fmr 0 (f 2))
         (ppc-emit-label buf skip)
         (fmr (f 0) 0)))
      ((#.+op-fpd-li+ #.+op-fp-li+)
       (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
       (ppc-emit-li buf +ppc-scratch2+ (logand (nth 1 operands) #xFFFFFFFF))
       (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 0)
       (ppc-emit-li buf +ppc-scratch2+ (logand (nth 2 operands) #xFFFFFFFF))
       (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 4)
       (ppc-emit-lfd buf (f 0) +ppc-r1+ 0)
       (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
       (when (= opcode +op-fp-li+) (x63 12 (f 0) (f 0))))
      (#.+op-fpd-scale+
       ;; Fd *= 2^k: the double with exponent field k + 1023 (k in [-1022, 1023])
       (let ((pk (src 1 +ppc-scratch1+)))
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
         (ppc-emit-srawi buf +ppc-r0+ pk 1)
         (ppc-emit-addi buf +ppc-r0+ +ppc-r0+ 1023)
         (ppc-emit-rlwinm buf +ppc-r0+ +ppc-r0+ 20 0 11)            ; << 20
         (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 0)
         (ppc-emit-li buf +ppc-scratch2+ 0)
         (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 4)
         (ppc-emit-lfd buf 0 +ppc-r1+ 0)
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
         (a63 25 (f 0) (f 0) 0 0)))                                 ; fmul Fd,Fd,f0
      (#.+op-fp-toi+
       ;; -> fixnum: 0 round-even (FPSCR RN 0), 1 truncate (FCTIWZ), 2 floor
       ;; (RN 3), 3 ceiling (RN 2); the compiler only asks (%FP-TOI-PLAN) when the
       ;; declared width is a fixnum's, so the 32-bit FCTIW result fits.
       (let ((pd (dst 0)) (k (logand (nth 2 operands) 3)) (fs (f 1)))
         (if (= k 1)
             (x63 15 0 fs)                                          ; fctiwz f0
             (progn (mtfsfi (aref #(0 0 3 2) k))
                    (x63 14 0 fs)                                   ; fctiw f0
                    (mtfsfi 0)))
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
         (ppc-emit-stfd buf 0 +ppc-r1+ 0)
         (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 4)
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
         (ppc-emit-add buf pd +ppc-r0+ +ppc-r0+)                    ; tag
         (fin 0 pd))))))

;; Defined ahead of PPC-TRANSLATE-INSN, its user: the in-image compiler (the
;; Mac's native tier is baked from this file) reads a DEFCONSTANT it has not
;; seen yet as NIL, so `(< n +ppc-gc-check-sized-min+)' signalled and the tier
;; refused every module with a :GC-CHECK-N in it.
(defconstant +ppc-igc-block+ #x10000E50
  "The in-place collector's words, stride 4 or 8: the x64 collector's
   MCGC block, unused on PowerPC (fixed-addresses.lisp :PPC-IGC-BLOCK).")
(defconstant +ppc-igc-gap-end+   0)     ; VL as the collector left it
(defconstant +ppc-igc-reach+ 2048
  "What starts in a marked card is scanned this far, so a store at a constant slot
   nearer than that marks the header's card.")
(defconstant +ppc-gc-check-sized-min+ #x10000
  "A :GC-CHECK-N of fewer bytes than this keeps the plain VA < VL test: the
   margin the collector leaves below the copied conses (min(1 MB, a quarter of
   a semispace)) absorbs it.")

(defun ppc-card-barrier-p () (and *ppc-gc-label* *ppc-inplace-gc* *ppc-gen-gc*))

(defun ppc-emit-card (buf addr)
  "A pointer was stored at the address in ADDR (tag and all: its card is the same):
   mark the card.  Three instructions and no question asked -- a store anywhere else
   marks some card for nothing.  Clobbers r11/r12."
  (when (ppc-card-barrier-p)
    (ppc-emit-rlwinm buf +ppc-r11+ addr 23 13 31)
    (ppc-emit-addis buf +ppc-r12+ 0 (ash +ppc-card-base+ -16))
    (ppc-emit-x-form buf 31 +ppc-r12+ +ppc-r11+ +ppc-r12+ 215)))    ; stbx

(defun ppc-emit-card-range (buf)
  "The cards of the r10 bytes at r11, before they are written.  Clobbers r0, r9, CTR."
  (when (ppc-card-barrier-p)
    (let ((top (mvm-make-label)) (none (mvm-make-label)))
      (ppc-emit-cmpi-word buf +ppc-r10+ 0)
      (ppc-emit-ble buf none)
      (ppc-emit-add buf +ppc-r9+ +ppc-r11+ +ppc-r10+)
      (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ -1)
      (ppc-emit-srli buf +ppc-r9+ +ppc-r9+ 9)
      (ppc-emit-srli buf +ppc-r0+ +ppc-r11+ 9)
      (ppc-emit-subf buf +ppc-r9+ +ppc-r0+ +ppc-r9+)
      (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ 1)
      (ppc-emit-mtctr buf +ppc-r9+)
      (ppc-emit-rlwinm buf +ppc-r9+ +ppc-r11+ 23 13 31)
      (ppc-emit-addis buf +ppc-r9+ +ppc-r9+ (ash +ppc-card-base+ -16))
      (ppc-emit-li buf +ppc-r0+ 0)
      (ppc-emit-label buf top)
      (ppc-emit-stb buf +ppc-r0+ +ppc-r9+ 0)
      (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ 1)
      (ppc-emit-bdnz buf top)
      (ppc-emit-label buf none))))

(defun ppc-translate-insn (buf opcode operands mvm-pc label-map function-table)
  "Translate a single MVM instruction to PPC64 native code.
   LABEL-MAP maps MVM bytecode offsets to PPC label IDs.
   Returns T if a label was already emitted for this PC."
  (declare (ignorable mvm-pc function-table))
  ;; Labels are emitted in the main loop at the correct PC position.
  ;; mvm-pc here is new-pc (position after this instruction), used for
  ;; branch offset computation.
  (when (ppc-translate-fp buf opcode operands)
    (return-from ppc-translate-insn nil))
  (flet ((vreg-or-scratch (vreg scratch)
           "Return the physical register for VREG, or load it into SCRATCH and return SCRATCH."
           (let ((phys (ppc-vreg-phys vreg)))
             (if phys
                 phys
                 (progn
                   (ppc-load-vreg buf scratch vreg)
                   scratch))))
         (ensure-label (target-pc)
           "Get or create a label for the given MVM bytecode PC."
           (or (gethash target-pc label-map)
               (let ((l (mvm-make-label)))
                 (setf (gethash target-pc label-map) l)
                 l))))

    (case opcode
      ;;; --- NOP / BREAK / TRAP ---
      (#.+op-nop+
       (ppc-emit-nop buf))

      (#.+op-break+
       ;; TRAP unconditional: TW 31, 0, 0
       (ppc-emit-tw buf 31 0 0))

      (#.+op-trap+
       (let ((code (first operands)))
         (cond
           ((frame-enter-code-p code)
            ;; Frame-enter: CODE carries the parameter count -- see ppc-emit-prologue.
            (setq *ppc-frame-bytes* (ppc-sized-frame-bytes (frame-enter-slots code)))
            (ppc-emit-prologue buf (frame-enter-nparams code)))
           ((< code #x0300)
            ;; Frame-alloc/frame-free: NOP for now
            nil)
           ((= code #x0510)
            ;; SETJMP.  Stack the outer jmpbuf, then save r1 / r31 / resume
            ;; address / r14..r18.  First return is NIL; a LONGJMP re-enters at
            ;; RESUME with r3 = T.  The push always stores its frame or does not
            ;; return (THE HANDLER-FRAME STACK HAS NO SILENT CEILING), so this
            ;; always arms.  The resume address comes from `bl .+4; mflr' plus
            ;; @ha/@l fixups, as +op-fn-addr+.
            (let ((resume (mvm-make-label))
                  (ws (ppc-word-size)))
              (ppc-emit-handler-push buf)
              (ppc-emit-li buf +ppc-r12+ (ppc-jmpbuf-addr))
              (ppc-emit-store-word buf +ppc-r1+ +ppc-r12+ 0)
              (ppc-emit-store-word buf +ppc-r31+ +ppc-r12+ ws)
              (ppc-emit-word buf #x48000005)                    ; bl .+4
              (ppc-emit-mflr buf +ppc-r9+)
              (ppc-emit-addis buf +ppc-r9+ +ppc-r9+ 0)
              (ppc-emit-fixup buf resume :pcrel-ha)
              (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ 0)
              (ppc-emit-fixup buf resume :pcrel-lo)
              (ppc-emit-store-word buf +ppc-r9+ +ppc-r12+ (* 2 ws))
              (loop for r in (list +ppc-r14+ +ppc-r15+ +ppc-r16+ +ppc-r17+ +ppc-r18+)
                    for i from 3
                    do (ppc-emit-store-word buf r +ppc-r12+ (* i ws)))
              ;; ppc32's local registers are not in the jmpbuf: parked in this
              ;; frame's V9-V15 spill slots, back on either return (see
              ;; PPC-VREG-PHYS)
              (unless *ppc-64-bit*
                (loop for v from 9 to 15
                      do (ppc-emit-store-word buf (+ v 13) +ppc-r31+ (ppc-spill-offset v))))
              (ppc-emit-mr buf +ppc-r3+ +ppc-r21+)              ; first return: NIL
              (ppc-emit-label buf resume)
              (unless *ppc-64-bit*
                (loop for v from 9 to 15
                      do (ppc-emit-load-word buf (+ v 13) +ppc-r31+ (ppc-spill-offset v))))))
           ((= code #x0511)
            ;; LONGJMP: PPC-EMIT-LONGJMP-BODY.  Nothing armed: trap, rather
            ;; than jump to address zero.
            (ppc-emit-longjmp-body buf (lambda () (ppc-emit-tw buf 31 0 0))))
           ((= code #x0512)
            ;; CLEAR-HANDLER: pop one frame; r3 (the result) is untouched.
            (ppc-emit-handler-pop buf))
           ((= code #x0530)
            ;; COPY-OVERFLOW-ARGS: the &rest/&key prologue's RUNTIME copy of
            ;; arguments 4.. into frame slots 4.., as translate-x64/i386/riscv
            ;; do.  Argument i is at old-r1 + (i-4)*ws = VFP + fs + (i-4)*ws,
            ;; which stays intact because LR no longer lives there
            ;; (ppc-lr-slot), and slot i at VFP + slot-base + i*ws -- both
            ;; linear in i, so ONE pointer X = VFP + i*ws addresses both by
            ;; displacement.  A LOOP, capped at 121 arguments as on x64:
            ;; +APPLY-SPREAD-MAX+ positional and the tail-list word of a
            ;; +REST-TAIL-NARGS+ (254) call.  (It was unrolled to 32, so a
            ;; 33..120-argument &rest call read slots nothing had copied.)
            ;; r11 counts, r12 is X (never r0: r0 as a base is literal zero),
            ;; r0 carries the word.
            (let ((done (mvm-make-label))
                  (nocap (mvm-make-label))
                  (top (mvm-make-label))
                  (ws (ppc-word-size))
                  (fs (ppc-frame-size)))
              (ppc-emit-load-abs buf +ppc-scratch1+ (ppc-nargs-addr))
              (ppc-emit-cmpi-word buf +ppc-scratch1+ 4)
              (ppc-emit-ble buf done)
              (ppc-emit-cmpi-word buf +ppc-scratch1+ 121)
              (ppc-emit-ble buf nocap)
              (ppc-emit-li buf +ppc-scratch1+ 121)
              (ppc-emit-label buf nocap)
              (ppc-emit-addi buf +ppc-scratch1+ +ppc-scratch1+ -4)     ; count = n - 4
              (ppc-emit-addi buf +ppc-scratch2+ +ppc-r31+ (* 4 ws))    ; X at i = 4
              (ppc-emit-label buf top)
              (ppc-emit-load-word buf +ppc-r0+ +ppc-scratch2+ (- fs (* 4 ws)))
              (ppc-emit-store-word buf +ppc-r0+ +ppc-scratch2+ (ppc-frame-slot-base))
              (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ ws)
              (ppc-emit-addi buf +ppc-scratch1+ +ppc-scratch1+ -1)
              (ppc-emit-cmpi-word buf +ppc-scratch1+ 0)
              (ppc-emit-bgt buf top)
              (ppc-emit-label buf done)))
           ((and (member code '(#x0560 #x0561)) (not *ppc-64-bit*))
            ;; COOPERATIVE THREADS (net/ppcmac-threads.lisp), ppc32.
            ;; #x0560 %CO-SWITCH from to: save this computation in save area FROM,
            ;;   resume the one in save area TO.  Result (when this one is resumed) 0.
            ;; #x0561 %CO-FORK area top: save this computation in AREA (resumed: 1),
            ;;   then go on in the CALLER'S code on a fresh stack below TOP with the
            ;;   handler stack empty: result 0.  The caller must call (not tail-call)
            ;;   into the new computation at once and never return: its frame
            ;;   pointer is still the parent's.
            ;; A SAVE AREA (+PPC-CO-SAVE-BYTES+): +0 the resume address, +4 r1, +8
            ;; r31, +12 r14..r18, +32 r22..r28 -- every register translated code
            ;; keeps across a call but the heap's r19/r20/r21 -- then at +64 the
            ;; handler state [#x10000180, #x100009E0): jmpbuf, longjmp scratch,
            ;; depth, the in-memory frames, the extension pointer and limit.  The
            ;; collector roots a parked one's stack, area and extension frames
            ;; (PPC-EMIT-GC-COLLECTOR, the parked table).  Operands TAGGED.
            (let ((resume (mvm-make-label)) (save (mvm-make-label)) (done (mvm-make-label))
                  (fork (= code #x0561)))
              (labels ((copy (from to)
                         ;; (ppc-co-handler-words) words from FROM to TO (registers)
                         (let ((top (mvm-make-label)))
                           (ppc-emit-li buf +ppc-r6+ (ppc-co-handler-words))
                           (ppc-emit-mtctr buf +ppc-r6+)
                           (ppc-emit-label buf top)
                           (ppc-emit-lwz buf +ppc-r8+ from 0)
                           (ppc-emit-stw buf +ppc-r8+ to 0)
                           (ppc-emit-addi buf from from 4)
                           (ppc-emit-addi buf to to 4)
                           (ppc-emit-bc buf 16 0 top))))                  ; bdnz
                (ppc-emit-srawi buf +ppc-r11+ +ppc-r3+ 1)
                (ppc-emit-srawi buf +ppc-r12+ +ppc-r4+ 1)
                (ppc-emit-bl buf save)                                    ; LR = the resume point
                (ppc-emit-label buf resume)
                (ppc-emit-li buf +ppc-r3+ (if fork 2 0))                  ; tagged 1 / 0
                (ppc-emit-b buf done)
                (ppc-emit-label buf save)
                (ppc-emit-mflr buf +ppc-r0+)
                (ppc-emit-stw buf +ppc-r0+ +ppc-r11+ 0)
                (ppc-emit-stw buf +ppc-r1+ +ppc-r11+ 4)
                (ppc-emit-stw buf +ppc-r31+ +ppc-r11+ 8)
                (loop for r from 14 to 18 for o from 12 by 4 do (ppc-emit-stw buf r +ppc-r11+ o))
                (loop for r from 22 to 28 for o from 32 by 4 do (ppc-emit-stw buf r +ppc-r11+ o))
                (ppc-emit-li buf +ppc-r5+ +ppc-co-handler-base+)
                (ppc-emit-addi buf +ppc-r7+ +ppc-r11+ 64)
                (copy +ppc-r5+ +ppc-r7+)
                (if fork
                    (progn
                      ;; the child: an empty handler stack, a fresh stack, result 0
                      ;; EMPTY includes the live jmpbuf: left armed it is the
                      ;; parent's innermost HANDLER-CASE, which the child's first
                      ;; push stacks as its bottom frame -- so an unwind past the
                      ;; child's own handlers (or %HC-ARMED-P, which reads word 0)
                      ;; landed on the parent's stack, running as the child.
                      (ppc-emit-li buf +ppc-r5+ 0)
                      (ppc-emit-li buf +ppc-r6+ (ppc-hdepth-addr))
                      (ppc-emit-stw buf +ppc-r5+ +ppc-r6+ 0)
                      (ppc-emit-li buf +ppc-r6+ (ppc-jmpbuf-addr))
                      (dotimes (w +ppc-jmpbuf-words+)
                        (ppc-emit-stw buf +ppc-r5+ +ppc-r6+ (* 4 w)))
                      (ppc-emit-addi buf +ppc-r1+ +ppc-r12+ -64)
                      (ppc-emit-stw buf +ppc-r5+ +ppc-r1+ 0)                ; back chain 0
                      (ppc-emit-li buf +ppc-r3+ 0))
                    (progn
                      ;; the target: its handler state, its registers, its resume point
                      (ppc-emit-li buf +ppc-r5+ +ppc-co-handler-base+)
                      (ppc-emit-addi buf +ppc-r7+ +ppc-r12+ 64)
                      (copy +ppc-r7+ +ppc-r5+)
                      (loop for r from 14 to 18 for o from 12 by 4 do (ppc-emit-lwz buf r +ppc-r12+ o))
                      (loop for r from 22 to 28 for o from 32 by 4 do (ppc-emit-lwz buf r +ppc-r12+ o))
                      (ppc-emit-lwz buf +ppc-r31+ +ppc-r12+ 8)
                      (ppc-emit-lwz buf +ppc-r1+ +ppc-r12+ 4)
                      (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ 0)
                      (ppc-emit-mtctr buf +ppc-r0+)
                      (ppc-emit-bctr buf)))
                (ppc-emit-label buf done))))
           ((= code #x0533)
            ;; %JIT-ICACHE-FLUSH base len, both TAGGED: code was written as data.
            ;; Per 32-byte line: DCBST (data out to memory), then SYNC, ICBI
            ;; (the stale instruction line), SYNC, ISYNC -- the sequence the
            ;; architecture gives for modified code.  Result 0.  r11/r12 only.
            (let ((d (mvm-make-label)) (i (mvm-make-label)))
              (ppc-emit-srawi buf +ppc-r11+ +ppc-r3+ 1)              ; base
              (ppc-emit-srawi buf +ppc-r12+ +ppc-r4+ 1)
              (ppc-emit-add buf +ppc-r12+ +ppc-r11+ +ppc-r12+)       ; end
              (ppc-emit-rlwinm buf +ppc-r11+ +ppc-r11+ 0 0 26)       ; line-align
              (ppc-emit-mr buf +ppc-r3+ +ppc-r11+)
              (ppc-emit-label buf d)
              (ppc-emit-word buf (logior #x7C00006C (ash +ppc-r11+ 11)))   ; dcbst 0,r11
              (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 32)
              (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r12+)
              (ppc-emit-blt buf d)
              (ppc-emit-sync buf)
              (ppc-emit-mr buf +ppc-r11+ +ppc-r3+)
              (ppc-emit-label buf i)
              (ppc-emit-word buf (logior #x7C0007AC (ash +ppc-r11+ 11)))   ; icbi 0,r11
              (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 32)
              (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r12+)
              (ppc-emit-blt buf i)
              (ppc-emit-sync buf)
              (ppc-emit-word buf #x4C00012C)                            ; isync
              (ppc-emit-li buf +ppc-r3+ 0)))
           ((= code #x0302)
            ;; MEMORY BARRIER: SYNC (i386's is a no-op, x86 being strongly ordered)
            (ppc-emit-sync buf))
           ;; --- THE BARE MAC (*PPC-MAC-MODE*): the hardware is the platform ---
           ((and (= code #x0300) *ppc-mac-mode*)
            ;; serial write: the untagged byte to the ESCC
            (ppc-emit-srawi buf +ppc-r11+ +ppc-r3+ 1)
            (ppc-emit-mac-putc buf +ppc-r11+))
           ((and (= code #x0301) *ppc-mac-mode*)
            ;; serial read: wait for a byte; TAGGED in V0, as hosted
            (let ((wait (mvm-make-label)))
              (ppc-emit-li buf +ppc-r12+ *ppc-mac-escc-a*)
              (ppc-emit-label buf wait)
              (ppc-emit-lbz buf +ppc-r0+ +ppc-r12+ 0)
              (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r0+ 1)
              (ppc-emit-beq buf wait)
              (ppc-emit-lbz buf +ppc-r3+ +ppc-r12+ 16)
              (ppc-emit-add buf +ppc-r3+ +ppc-r3+ +ppc-r3+)))
           ((and (= code #x0310) *ppc-mac-mode*)
            ;; the clock: the timebase >> *PPC-MAC-TB-SHIFT*, as a 30-bit
            ;; fixnum, TAGGED.  TBU / TBL / TBU again, for a carry between them.
            (let ((again (mvm-make-label)) (sh *ppc-mac-tb-shift*))
              (ppc-emit-label buf again)
              (ppc-emit-word buf #x7D8D42E6)                 ; mftbu r12
              (ppc-emit-word buf #x7C6C42E6)                 ; mftb  r3
              (ppc-emit-word buf #x7D6D42E6)                 ; mftbu r11
              (ppc-emit-cmpw buf +ppc-r11+ +ppc-r12+)
              (ppc-emit-bne buf again)
              (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ (- 32 sh) sh 31)      ; TBL >> sh
              (ppc-emit-rlwinm buf +ppc-r12+ +ppc-r12+ (- 32 sh) 0 (1- sh)) ; TBU << 32-sh
              (ppc-emit-or buf +ppc-r3+ +ppc-r3+ +ppc-r12+)
              (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ 1 2 30)))   ; 30 bits, tagged
           ((and (= code #x0312) *ppc-mac-mode*)
            ;; the RAW timebase: TBL's low 29 bits, tagged -- a noise source's
            ;; clock (one tick: 54 ns on a PowerBook6,4)
            (ppc-emit-word buf #x7C6C42E6)                   ; mftb r3
            (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ 1 2 30))
           ((and (= code #x0313) *ppc-mac-mode*)
            ;; PMC1, which the boot stub sets counting processor cycles: its low
            ;; 29 bits, tagged (0 where the CPU or the emulator has no counters)
            (ppc-emit-word buf (logior (ash 31 26) (ash 3 21) (ash (logand 953 31) 16)
                                       (ash (ash 953 -5) 11) (ash 339 1)))   ; mfspr r3, PMC1
            (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ 1 2 30))
           ((and (= code #x0311) *ppc-mac-mode*)
            ;; its rate, TAGGED: the machine's own -- the boot stub reads Open
            ;; Firmware's timebase-frequency (a PowerBook's runs at a quarter of
            ;; its bus, not QEMU's 100 MHz) and leaves rate >> shift, tagged, at
            ;; +PPC-MAC-TB-RATE+
            (ppc-emit-li buf +ppc-r3+ +ppc-mac-tb-rate+)
            (ppc-emit-lwz buf +ppc-r3+ +ppc-r3+ 0))
           ((and (member code '(#x0500 #x0304)) *ppc-mac-mode*)
            ;; exit / halt: nothing to return to
            (ppc-emit-word buf #x48000000))                  ; b .
           ((and (= code #x0520) *ppc-mac-mode*)
            ;; signal handlers: none on a bare Mac
            nil)
           ((and (member code '(#x0502 #x0503 #x050B)) *ppc-mac-mode*)
            ;; a Linux system call on a bare Mac: -1 (TAGGED for #x0502/#x050B)
            (ppc-emit-li buf +ppc-r3+ (if (= code #x0503) -1 -2)))
           ((and (= code #x0330) *ppc-mac-mode*)
            ;; MMIO-DO-READ32 on a Mac: a PCI register, little-endian.  The
            ;; address is the raw word at #x07F80100; the value goes to
            ;; #x07F80108 (build-cl-repl-common's PPCMAC-IN32LE)
            (ppc-emit-sync buf)
            (ppc-emit-li buf +ppc-r12+ #x07F80100)
            (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 0)
            (ppc-emit-word buf (logior (ash 31 26) (ash +ppc-r11+ 21) (ash +ppc-r11+ 11) (ash 534 1))) ; lwbrx r11,0,r11
            (ppc-emit-stw buf +ppc-r11+ +ppc-r12+ 8))
           ((and (= code #x0331) *ppc-mac-mode*)
            ;; MMIO-DO-WRITE32 on a Mac: the word at #x07F80108 to the register
            ;; whose address is at #x07F80100, little-endian; then SYNC, so it
            ;; is done before anything after it (PPCMAC-OUT32LE)
            (ppc-emit-sync buf)
            (ppc-emit-li buf +ppc-r12+ #x07F80100)
            (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 0)
            (ppc-emit-lwz buf +ppc-r12+ +ppc-r12+ 8)
            (ppc-emit-word buf (logior (ash 31 26) (ash +ppc-r12+ 21) (ash +ppc-r11+ 11) (ash 662 1))) ; stwbrx r12,0,r11
            (ppc-emit-sync buf))
           ((and (= code #x0571) *ppc-mac-mode*)
            ;; %PPCMAC-PHYS: one word at a physical address (PPC-EMIT-MAC-PHYS)
            (ppc-emit-mac-phys buf))
           ((and (= code #x0570) *ppc-mac-mode*)
            ;; %PPCMAC-BLIT pixels table: the screen blit (PPC-EMIT-MAC-BLIT)
            (ppc-emit-mac-blit buf))
           ((and *ppc-mac-mode* (>= code #x0300) (<= code #x0534))
            ;; a Linux service trap with no Mac arm: a gap, recorded, TW if run
            (pushnew (+ #x10000 code) *ppc-unimpl-opcodes*)
            (ppc-emit-tw buf 31 0 0))
           ((and (= code #x0520) *ppc-linux-mode*)
            ;; INSTALL-SIGNAL-HANDLERS, hosted: PPC-EMIT-INSTALL-SIGNAL-HANDLERS.
            (ppc-emit-install-signal-handlers buf))
           ((and (= code #x0300) *ppc-linux-mode*)
            ;; HOSTED: the serial write becomes write(1, &byte, 1).  The byte
            ;; goes on the stack because write(2) wants an ADDRESS, and it is
            ;; untagged into r11 FIRST because r3 has to be freed for the fd.
            ;;
            ;; -16 of stack below r1 is scratch by the PowerPC ABI, but the byte
            ;; is stored at 0(r1) AFTER the bump, i.e. inside the frame this
            ;; sequence owns -- writing below r1 without moving it is what the
            ;; ABI permits a leaf to do and a syscall is not a leaf.
            (ppc-emit-shift-right-arith-imm buf +ppc-r11+ +ppc-r3+ 1)
            (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (logand -16 #xFFFF))
            (ppc-emit-stb buf +ppc-r11+ +ppc-r1+ 0)
            (ppc-emit-li buf +ppc-r3+ 1)               ; fd = stdout
            (ppc-emit-mr buf +ppc-r4+ +ppc-r1+)        ; buf
            (ppc-emit-li buf +ppc-r5+ 1)               ; count
            (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-write+)
            (ppc-emit-sc buf)
            (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16))
           ((and (= code #x0301) *ppc-linux-mode*)
            ;; HOSTED: serial read becomes read(0, &byte, 1), and the byte comes
            ;; back TAGGED in V0 (r3) so the contract matches the bare arm.
            (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (logand -16 #xFFFF))
            (ppc-emit-li buf +ppc-r3+ 0)               ; fd = stdin
            (ppc-emit-mr buf +ppc-r4+ +ppc-r1+)
            (ppc-emit-li buf +ppc-r5+ 1)
            (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-read+)
            (ppc-emit-sc buf)
            (ppc-emit-lbz buf +ppc-r11+ +ppc-r1+ 0)
            (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
            (ppc-emit-add buf +ppc-r3+ +ppc-r11+ +ppc-r11+))   ; tag: x*2
           ((and (= code #x0500) *ppc-linux-mode*)
            ;; HOSTED: exit(status), status arriving TAGGED in V0.
            (ppc-emit-shift-right-arith-imm buf +ppc-r3+ +ppc-r3+ 1)
            (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-exit+)
            (ppc-emit-sc buf))
           ((and (member code '(#x0502 #x0503 #x050B)) *ppc-linux-mode*)
            ;; GENERIC SYSCALLS.  #x0502: V0 = number, V1..V3 = arguments, all
            ;; TAGGED, result TAGGED in V0.  #x0503: number TAGGED, arguments and
            ;; result RAW.  #x050B: as #x0502 with V4..V6 as arguments 4..6.
            ;; Number in r0, arguments r3..r8; `sc' clobbers r0 and r3..r12
            ;; only, so V4..V8 (r14..r18) and VA/VL/VN survive.  An ERROR sets
            ;; CR0.SO and returns the POSITIVE errno: it is negated here, so the
            ;; shared Lisp side's "negative means errno" test holds on PowerPC.
            (let ((ok (mvm-make-label))
                  (raw (= code #x0503)))
              (ppc-emit-shift-right-arith-imm buf +ppc-r0+ +ppc-r3+ 1)
              (flet ((arg (dst src)
                       (if raw
                           (ppc-emit-mr buf dst src)
                           (ppc-emit-shift-right-arith-imm buf dst src 1))))
                (arg +ppc-r3+ +ppc-r4+)
                (arg +ppc-r4+ +ppc-r5+)
                (arg +ppc-r5+ +ppc-r6+)
                (when (= code #x050B)
                  (arg +ppc-r6+ +ppc-r14+)
                  (arg +ppc-r7+ +ppc-r15+)
                  (arg +ppc-r8+ +ppc-r16+)))
              (ppc-emit-sc buf)
              (ppc-emit-bc buf +ppc-bo-false+ +ppc-bi-so+ ok)
              (ppc-emit-neg buf +ppc-r3+ +ppc-r3+)
              (ppc-emit-label buf ok)
              (unless raw
                (ppc-emit-add buf +ppc-r3+ +ppc-r3+ +ppc-r3+))))
           ((and (= code #x0310) *ppc-linux-mode*)
            ;; THE CLOCK, hosted: milliseconds since the first read, TAGGED;
            ;; rate 1000 Hz (#x0311).  clock_gettime(CLOCK_MONOTONIC) (246), a
            ;; 32-bit timespec.  ARM32's and RV32's answer: a 30-bit fixnum
            ;; holds 12.4 days of this.  The first read's seconds are kept
            ;; TAGGED, +1 so 0 means unset, at #x10000FB8.  V1..V3 are saved.
            (let ((have (mvm-make-label)))
              (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -32)
              (ppc-emit-stw buf +ppc-r4+ +ppc-r1+ 16)
              (ppc-emit-stw buf +ppc-r5+ +ppc-r1+ 20)
              (ppc-emit-stw buf +ppc-r6+ +ppc-r1+ 24)
              (ppc-emit-li buf +ppc-r3+ 1)
              (ppc-emit-addi buf +ppc-r4+ +ppc-r1+ 8)
              (ppc-emit-li buf +ppc-r0+ 246)
              (ppc-emit-sc buf)
              (ppc-emit-lwz buf +ppc-r4+ +ppc-r1+ 8)           ; tv_sec
              (ppc-emit-lwz buf +ppc-r5+ +ppc-r1+ 12)          ; tv_nsec
              (ppc-emit-li buf +ppc-r12+ #x10000FB8)
              (ppc-emit-lwz buf +ppc-r6+ +ppc-r12+ 0)
              (ppc-emit-cmpi-word buf +ppc-r6+ 0)
              (ppc-emit-bne buf have)
              (ppc-emit-addi buf +ppc-r6+ +ppc-r4+ 1)
              (ppc-emit-add buf +ppc-r6+ +ppc-r6+ +ppc-r6+)
              (ppc-emit-stw buf +ppc-r6+ +ppc-r12+ 0)
              (ppc-emit-label buf have)
              (ppc-emit-srawi buf +ppc-r6+ +ppc-r6+ 1)
              (ppc-emit-addi buf +ppc-r6+ +ppc-r6+ -1)          ; epoch seconds
              (ppc-emit-subf buf +ppc-r4+ +ppc-r6+ +ppc-r4+)    ; elapsed seconds
              (ppc-emit-li buf +ppc-r12+ 1000)
              (ppc-emit-mullw buf +ppc-r4+ +ppc-r4+ +ppc-r12+)
              (ppc-emit-li buf +ppc-r12+ 1000000)
              (ppc-emit-divw buf +ppc-r5+ +ppc-r5+ +ppc-r12+)   ; ns -> ms
              (ppc-emit-add buf +ppc-r3+ +ppc-r4+ +ppc-r5+)
              (ppc-emit-add buf +ppc-r3+ +ppc-r3+ +ppc-r3+)
              (ppc-emit-lwz buf +ppc-r4+ +ppc-r1+ 16)
              (ppc-emit-lwz buf +ppc-r5+ +ppc-r1+ 20)
              (ppc-emit-lwz buf +ppc-r6+ +ppc-r1+ 24)
              (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 32)))
           ((and (= code #x0311) *ppc-linux-mode*)
            ;; CNTFRQ: #x0310's rate, TAGGED (1000 Hz).
            (ppc-emit-li buf +ppc-r3+ 2000))
           ((and (= code #x0304) *ppc-linux-mode*)
            ;; HALT, hosted: exit(0).
            (ppc-emit-li buf +ppc-r3+ 0)
            (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-exit+)
            (ppc-emit-sc buf))
           ((= code #x0300)
            ;; Serial write: V0 (r3) contains tagged fixnum char code
            (if *ppc-64-bit*
                ;; PPC64 powernv: direct MMIO to LPC UART at 0x60300D00103F8
                (progn
                  ;; Untag: sradi r0, r3, 1
                  (ppc-emit-shift-right-arith-imm buf +ppc-r0+ +ppc-r3+ 1)
                  ;; Load LPC UART address into r11
                  (ppc-emit-li buf +ppc-r11+ #x60300D00103F8)
                  ;; Store byte to UART data register: stb r0, 0(r11)
                  (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ 0))
                ;; PPC32 ppce500: MMIO UART at 0xE0004500
                (progn
                  ;; Untag: srawi r0, r3, 1
                  (ppc-emit-srawi buf +ppc-r0+ +ppc-r3+ 1)
                  ;; Load UART base into r11: lis r11, 0xE000; ori r11, r11, 0x4500
                  (ppc-emit-addis buf +ppc-r11+ 0 #xE000)
                  (ppc-emit-ori buf +ppc-r11+ +ppc-r11+ #x4500)
                  ;; Store byte to UART data register: stb r0, 0(r11)
                  (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ 0))))
           (t
            ;; Real CPU trap.  A service trap with no arm for this mode is a
            ;; gap: recorded for the build's census (as #x10000+code).
            (when (>= code #x0300) (pushnew (+ #x10000 code) *ppc-unimpl-opcodes*))
            (ppc-emit-addi buf +ppc-r0+ 0 code)
            (ppc-emit-tw buf 31 +ppc-r0+ +ppc-r0+)))))

      ;;; --- Data Movement ---
      (#.+op-mov+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((pd (ppc-vreg-phys vd))
               (ps (ppc-vreg-phys vs)))
           (cond
             ;; Both in registers
             ((and pd ps)
              (unless (= pd ps)
                (ppc-emit-mr buf pd ps)))
             ;; Source spills, dest in register
             ((and pd (not ps))
              (ppc-emit-load-word buf pd +ppc-r31+ (ppc-spill-offset vs)))
             ;; Source in register, dest spills
             ((and (not pd) ps)
              (ppc-emit-store-word buf ps +ppc-r31+ (ppc-spill-offset vd)))
             ;; Both spill: load into scratch, then store
             (t
              (ppc-emit-load-word buf +ppc-scratch1+ +ppc-r31+ (ppc-spill-offset vs))
              (ppc-emit-store-word buf +ppc-scratch1+ +ppc-r31+ (ppc-spill-offset vd))))
           ;; A limit set by hand is a collection asked for.  The in-place
           ;; collector tells by the limit differing from the one it left, and a
           ;; full gap's does not: say so in the word it compares with.
           (when (and *ppc-gc-label* *ppc-inplace-gc* (= vd +vreg-vl+))
             (ppc-emit-li buf +ppc-r11+ (+ +ppc-igc-block+ (* 4 +ppc-igc-gap-end+)))
             (ppc-emit-li buf +ppc-r0+ 0)
             (ppc-emit-store-word buf +ppc-r0+ +ppc-r11+ 0)))))

      (#.+op-li+
       (let ((vd (first operands))
             (imm (second operands)))
         (let ((pd (ppc-vreg-phys vd)))
           (if pd
               (ppc-emit-li buf pd imm)
               (progn
                 (ppc-emit-li buf +ppc-scratch1+ imm)
                 (ppc-store-vreg buf vd +ppc-scratch1+))))))

      (#.+op-push+
       (let ((vs (first operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+))
               (ws (ppc-word-size)))
           ;; Pre-decrement stack, then store
           (if *ppc-64-bit*
               (ppc-emit-word buf (ppc-ds-form 62 ps +ppc-r1+ (logand (- ws) #xFFFC) 1)) ; stdu
               (ppc-emit-stwu buf ps +ppc-r1+ (logand (- ws) #xFFFF))))))

      (#.+op-pop+
       (let ((vd (first operands)))
         (let ((pd (ppc-vreg-phys vd))
               (ws (ppc-word-size)))
           (if pd
               (progn
                 (ppc-emit-load-word buf pd +ppc-r1+ 0)
                 (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ ws))
               (progn
                 (ppc-emit-load-word buf +ppc-scratch1+ +ppc-r1+ 0)
                 (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ ws)
                 (ppc-store-vreg buf vd +ppc-scratch1+))))))

      ;;; --- Arithmetic ---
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

       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-add buf pd pa pb)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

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

       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           ;; SUBF rd, rb, ra  means rd = ra - rb
           ;; We want vd = va - vb, so: SUBF rd, pb, pa
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-subf buf pd pb pa)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      ((#.+op-mul+ #.+op-mul-checked+)
       ;; :MUL-CHECKED shares this clause.  The checked opcodes mean "tagged
       ;; arithmetic that promotes to a bignum on overflow"; implementing the
       ;; promotion needs the generic-arith slow path, which these back ends do
       ;; not have yet.  Falling back to plain WRAPPING arithmetic is exactly
       ;; what translate-x64 and translate-i386 do when a module has no
       ;; generic-arith entry (see *i386-checked-arith-slowpath*), so this is
       ;; the documented degrade rather than a new invention -- and it is a
       ;; large step up from the previous behaviour, which was to trap.

       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         ;; Tagged fixnum multiply: (va >> 1) * vb keeps the tag
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; Untag va: shift right arith 1
             (ppc-emit-shift-right-arith-imm buf +ppc-r0+ pa 1)
             ;; Multiply
             (ppc-emit-mul-word buf pd +ppc-r0+ pb)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-mul26lo+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         ;; Low 26 bits of untag(Va)*untag(Vb), tagged
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-shift-right-arith-imm buf +ppc-r0+ pa 1)  ; untag va
             (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ pb 1) ; untag vb
             (ppc-emit-mul-word buf pd +ppc-r0+ +ppc-scratch2+)
             ;; Mask to 26 bits: RLDICL rd, rs, 0, 38 (64-bit) or RLWINM rd, rs, 0, 6, 31 (32-bit)
             (if *ppc-64-bit*
                 (ppc-emit-rldicl buf pd pd 0 38)
                 (ppc-emit-rlwinm buf pd pd 0 6 31))
             ;; Retag: ADD pd, pd, pd (shift left 1)
             (ppc-emit-add buf pd pd pd)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-mul26hi+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         ;; Bits 26+ of untag(Va)*untag(Vb), tagged
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-shift-right-arith-imm buf +ppc-r0+ pa 1)  ; untag va
             (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ pb 1) ; untag vb
             (if *ppc-64-bit*
                 (progn
                   (ppc-emit-mul-word buf pd +ppc-r0+ +ppc-scratch2+)
                   (ppc-emit-shift-right-arith-imm buf pd pd 26)) ; >>26
                 ;; ppc32: two 26-bit operands make up to 52 bits, and MULLW keeps
                 ;; the low 32 -- bits 26..31 alone, every secp256k1 field product on
                 ;; the Mac wrong (fe-modus26's MUL26HI).  The high word from MULHWU:
                 ;; (low >> 26) | (high << 6), logical shifts.
                 (progn
                   (ppc-emit-mullw buf pd +ppc-r0+ +ppc-scratch2+)
                   (ppc-emit-mulhwu buf +ppc-scratch2+ +ppc-r0+ +ppc-scratch2+)
                   (ppc-emit-rlwinm buf pd pd 6 26 31)                       ; low >> 26
                   (ppc-emit-rlwinm buf +ppc-scratch2+ +ppc-scratch2+ 6 0 25) ; high << 6
                   (ppc-emit-or buf pd pd +ppc-scratch2+)))
             ;; Retag: ADD pd, pd, pd (shift left 1)
             (ppc-emit-add buf pd pd pd)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-div+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         ;; Tagged fixnum divide: divide, then re-tag
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; divide (tagged/tagged = untagged)
             (ppc-emit-div-word buf pd pa pb)
             ;; Re-tag: shl 1
             ;; (a*2) / (b*2) = a/b (untagged), so re-tag by shifting left 1
             (if *ppc-64-bit*
                 (ppc-emit-word buf (ppc-md-form 30 pd pd 1 63 1)) ; rldicr pd,pd,1,62
                 (ppc-emit-rlwinm buf pd pd 1 0 30)) ; rlwinm pd,pd,1,0,30 = shl 1
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-mod+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         ;; mod = a - (a/b)*b
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-div-word buf +ppc-r0+ pa pb)
             (ppc-emit-mul-word buf +ppc-r0+ +ppc-r0+ pb)
             ;; subf pd, r0, pa  (pd = pa - r0)
             (ppc-emit-subf buf pd +ppc-r0+ pa)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-neg+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-neg buf pd ps)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-inc+
       (let ((vd (first operands)))
         (let ((pd (ppc-vreg-phys vd)))
           (if pd
               ;; Tagged increment: add 2 (fixnum 1 = 1 << 1 = 2)
               (ppc-emit-addi buf pd pd 2)
               (progn
                 (ppc-load-vreg buf +ppc-scratch1+ vd)
                 (ppc-emit-addi buf +ppc-scratch1+ +ppc-scratch1+ 2)
                 (ppc-store-vreg buf vd +ppc-scratch1+))))))

      (#.+op-dec+
       (let ((vd (first operands)))
         (let ((pd (ppc-vreg-phys vd)))
           (if pd
               ;; Tagged decrement: subtract 2 (fixnum 1 = 1 << 1 = 2)
               (ppc-emit-addi buf pd pd (logand -2 #xFFFF))
               (progn
                 (ppc-load-vreg buf +ppc-scratch1+ vd)
                 (ppc-emit-addi buf +ppc-scratch1+ +ppc-scratch1+ (logand -2 #xFFFF))
                 (ppc-store-vreg buf vd +ppc-scratch1+))))))

      ;;; --- Bitwise ---
      (#.+op-and+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-and buf pd pa pb)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-or+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-or buf pd pa pb)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-xor+
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-xor buf pd pa pb)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-shl+
       (let ((vd (first operands))
             (vs (second operands))
             (amt (third operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (cond ((or *ppc-64-bit* (not (< -1 amt 32)))
                    (ppc-emit-shl-const buf pd ps amt +ppc-scratch2+))
                   (t (ppc-emit-rlwinm buf pd ps amt 0 (- 31 amt))))   ; slwi
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-shr+
       (let ((vd (first operands))
             (vs (second operands))
             (amt (third operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (cond ((or *ppc-64-bit* (not (< 0 amt 32)))
                    (ppc-emit-shr-const buf pd ps amt +ppc-scratch2+))
                   (t (ppc-emit-rlwinm buf pd ps (- 32 amt) amt 31)))  ; srwi
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-sar+
       (let ((vd (first operands))
             (vs (second operands))
             (amt (third operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; Clamp to width-1: srawi's SH field is 5 bits, so `(ash x -32)'
             ;; would otherwise wrap to a shift by 0.  A wider shift IS the sign
             ;; fill.  (SHL/SHR above go through a register count, and slw/srw
             ;; already give 0 for counts 32..63.)
             (ppc-emit-shift-right-arith-imm buf pd ps
                                             (min amt (if *ppc-64-bit* 63 31)))
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-shlv+
       ;; (shlv Vd Vs Vc) — shift left by register
       (let ((vd (first operands))
             (vs (second operands))
             (vc (third operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+))
               (pc (vreg-or-scratch vc +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-shift-left buf pd ps pc)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-sarv+
       ;; (sarv Vd Vs Vc) — arithmetic shift right by register
       (let ((vd (first operands))
             (vs (second operands))
             (vc (third operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+))
               (pc (vreg-or-scratch vc +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-shift-right-arith buf pd ps pc)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-ldb+
       (let ((vd (first operands))
             (vs (second operands))
             (pos (third operands))
             (size (fourth operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; Extract bit field: rotate right by pos, mask size bits
             (if *ppc-64-bit*
                 (ppc-emit-rldicl buf pd ps (logand (- 64 pos) #x3F) (- 64 size))
                 (ppc-emit-rlwinm buf pd ps (logand (- 32 pos) #x1F)
                                  (- 32 size) 31))
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      ;;; --- Comparison ---
      (#.+op-cmp+
       (let ((va (first operands))
             (vb (second operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           (ppc-emit-cmp-word buf pa pb))))

      (#.+op-test+
       (let ((va (first operands))
             (vb (second operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+)))
           ;; AND and set CR0: AND. r0, pa, pb
           (ppc-emit-x-form buf 31 pa +ppc-r0+ pb 28 1))))

      ;; (cmp-imm / test-imm Va imm32): the sign-extended immediate into
      ;; scratch2, then as CMP / TEST
      ;; A 16-bit immediate is CMPWI / ANDI. itself: one instruction.
      (#.+op-cmp-imm+
       (let ((pa (vreg-or-scratch (first operands) +ppc-scratch1+))
             (imm (%imm32-signed (second operands))))
         (if (<= -32768 imm 32767)
             (ppc-emit-cmpi-word buf pa imm)
             (progn (ppc-emit-li buf +ppc-scratch2+ imm)
                    (ppc-emit-cmp-word buf pa +ppc-scratch2+)))))

      (#.+op-test-imm+
       (let ((pa (vreg-or-scratch (first operands) +ppc-scratch1+))
             (imm (%imm32-signed (second operands))))
         (if (<= 0 imm 65535)
             (ppc-emit-andi-dot buf +ppc-r0+ pa imm)                 ; andi. r0,pa,imm
             (progn (ppc-emit-li buf +ppc-scratch2+ imm)
                    (ppc-emit-x-form buf 31 pa +ppc-r0+ +ppc-scratch2+ 28 1)))))

      ;;; --- Branches ---
      (#.+op-br+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))  ; adjusted by decoder
              (label (ensure-label target-pc)))
         (ppc-emit-b buf label)))

      (#.+op-beq+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))
              (label (ensure-label target-pc)))
         (ppc-emit-beq buf label)))

      (#.+op-bne+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))
              (label (ensure-label target-pc)))
         (ppc-emit-bne buf label)))

      (#.+op-blt+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))
              (label (ensure-label target-pc)))
         (ppc-emit-blt buf label)))

      (#.+op-bge+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))
              (label (ensure-label target-pc)))
         (ppc-emit-bge buf label)))

      (#.+op-ble+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))
              (label (ensure-label target-pc)))
         (ppc-emit-ble buf label)))

      (#.+op-bgt+
       (let* ((off16 (first operands))
              (target-pc (+ mvm-pc off16))
              (label (ensure-label target-pc)))
         (ppc-emit-bgt buf label)))

      (#.+op-bnull+
       (let ((vs (first operands))
             (off16 (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+))
               (target-pc (+ mvm-pc off16)))
           (let ((label (ensure-label target-pc)))
             (ppc-emit-cmp-word buf ps +ppc-r21+)
             (ppc-emit-beq buf label)))))

      (#.+op-bnnull+
       (let ((vs (first operands))
             (off16 (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+))
               (target-pc (+ mvm-pc off16)))
           (let ((label (ensure-label target-pc)))
             (ppc-emit-cmp-word buf ps +ppc-r21+)
             (ppc-emit-bne buf label)))))

      ;;; --- List Operations ---
      (#.+op-car+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-andi-dot buf +ppc-r0+ ps #xF)
             (ppc-emit-cmpi-word buf +ppc-r0+ +tag-cons+)
             (let ((ok-label (mvm-make-label)))
               (ppc-emit-beq buf ok-label)
               (ppc-emit-tw buf 31 0 0)
               (ppc-emit-label buf ok-label))
             ;; Strip tag and load car
             (ppc-emit-addi buf +ppc-scratch2+ ps (logand (- +tag-cons+) #xFFFF))
             (ppc-emit-load-word buf pd +ppc-scratch2+ 0)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-cdr+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+))
                 (ws (ppc-word-size)))
             (ppc-emit-andi-dot buf +ppc-r0+ ps #xF)
             (ppc-emit-cmpi-word buf +ppc-r0+ +tag-cons+)
             (let ((ok-label (mvm-make-label)))
               (ppc-emit-beq buf ok-label)
               (ppc-emit-tw buf 31 0 0)
               (ppc-emit-label buf ok-label))
             ;; Strip tag, load cdr (second word of cons cell)
             (ppc-emit-addi buf +ppc-scratch2+ ps (logand (- +tag-cons+) #xFFFF))
             (ppc-emit-load-word buf pd +ppc-scratch2+ ws)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-cons+
       (ppc-emit-alloc-mark buf 2 16)   ; FIRST: clobbers r11/r12, before any operand loads
       (let ((vd (first operands))
             (va (second operands))
             (vb (third operands)))
         (let ((pa (vreg-or-scratch va +ppc-scratch1+))
               (pb (vreg-or-scratch vb +ppc-scratch2+))
               (ws (ppc-word-size)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; Store car at VA (alloc pointer)
             (ppc-emit-store-word buf pa +ppc-r19+ 0)
             ;; Store cdr at VA+ws
             (ppc-emit-store-word buf pb +ppc-r19+ ws)
             ;; Tag the pointer
             (ppc-emit-ori buf pd +ppc-r19+ +tag-cons+)
             ;; Bump alloc pointer: VA += 2*ws
             (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ 16)
             ;; A CONS TAKES SIXTEEN BYTES AT BOTH WIDTHS, not 2*ws.  Objects are
             ;; rounded to 16 and pointer types are read from the low FOUR bits,
             ;; so the heap pointer must never sit at 8 mod 16: on ppc32 an odd
             ;; number of 8-byte conses left it there, and the next object's tag
             ;; 9 read as nibble 1 (a cons) while the next cons's 1 read as 9.
             ;; r26-callee-alloc answered 1042 on ppc32 (and riscv32, 68k).
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      ;; R0 IS NOT A BASE REGISTER.  In a D-form load or store, rA=0 means the
      ;; LITERAL VALUE ZERO, not the contents of r0 -- so `addi r0,obj,-tag;
      ;; stw val,0(r0)' does not store into the cons, it stores to ABSOLUTE
      ;; ADDRESS 0.  These two wrote there on every PowerPC image ever built.
      ;;
      ;; It went unseen because bare ppc32 loads at address 0 with RAM from 0:
      ;; the store landed on the image's own first words and nothing read them
      ;; again.  The HOSTED port has nothing mapped at 0, so it is a SIGSEGV --
      ;; which is how this was found, and is the argument for hosted ports as a
      ;; correctness instrument rather than just a convenience.
      ;;
      ;; The address goes in SCRATCH1: PS comes from vreg-or-scratch with
      ;; scratch2 as its fallback, so PS can never BE scratch1, and PD is dead
      ;; the moment the address is formed.
      (#.+op-setcar+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((pd (vreg-or-scratch vd +ppc-scratch1+))
               (ps (vreg-or-scratch vs +ppc-scratch2+)))
           (ppc-emit-addi buf +ppc-scratch1+ pd (logand (- +tag-cons+) #xFFFF))
           (ppc-emit-store-word buf ps +ppc-scratch1+ 0)
           (ppc-emit-card buf +ppc-scratch1+))))

      (#.+op-setcdr+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((pd (vreg-or-scratch vd +ppc-scratch1+))
               (ps (vreg-or-scratch vs +ppc-scratch2+)))
           (ppc-emit-addi buf +ppc-scratch1+ pd (logand (- +tag-cons+) #xFFFF))
           (ppc-emit-store-word buf ps +ppc-scratch1+ (ppc-word-size))
           (ppc-emit-card buf +ppc-scratch1+))))

      (#.+op-consp+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; NIL MUST BE EXCLUDED BEFORE THE TAG IS TESTED.  NIL's low nibble
             ;; IS +tag-cons+ by design -- that is what lets car/cdr of NIL be a
             ;; plain load into a NIL-filled page -- so the tag test alone
             ;; answers T for NIL.  x64 compares against R15 and i386 against
             ;; *vn-addr* first; PPC did not, and r24-nil-atom measured the
             ;; result as 12 on both widths.  translate-i386's comment records
             ;; what it costs: `(loop while (consp cur) ... (setq cur (cdr cur)))'
             ;; never terminates, because (car NIL) hands back NIL and the walk
             ;; recurses on NIL forever.  The four-bit mask below is already
             ;; right, which is why (consp T) was the half that worked.
             (let ((true-label (mvm-make-label))
                   (false-label (mvm-make-label))
                   (done-label (mvm-make-label)))
               (ppc-emit-cmp-word buf ps +ppc-r21+)
               (ppc-emit-beq buf false-label)
               (ppc-emit-andi-dot buf +ppc-r0+ ps #xF)
               (ppc-emit-cmpi-word buf +ppc-r0+ +tag-cons+)
               (ppc-emit-beq buf true-label)
               (ppc-emit-label buf false-label)
               (ppc-emit-mr buf pd +ppc-r21+)
               (ppc-emit-b buf done-label)
               (ppc-emit-label buf true-label)
               (ppc-emit-addi buf pd 0 +mvm-t+)
               (ppc-emit-label buf done-label))
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-atom+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; The exact inverse of +op-consp+'s NIL exclusion: (atom NIL) is T.
             (let ((true-label (mvm-make-label))
                   (done-label (mvm-make-label)))
               (ppc-emit-cmp-word buf ps +ppc-r21+)
               (ppc-emit-beq buf true-label)          ; NIL is an atom
               (ppc-emit-andi-dot buf +ppc-r0+ ps #xF)
               (ppc-emit-cmpi-word buf +ppc-r0+ +tag-cons+)
               (ppc-emit-bne buf true-label)
               ;; Is a cons: return NIL
               (ppc-emit-mr buf pd +ppc-r21+)
               (ppc-emit-b buf done-label)
               ;; Not a cons (or NIL): return T
               (ppc-emit-label buf true-label)
               (ppc-emit-addi buf pd 0 +mvm-t+)
               (ppc-emit-label buf done-label))
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      ;;; --- Object Operations ---
      (#.+op-alloc-obj+
       (ppc-emit-alloc-mark buf 1 (logand (+ (* (1+ (second operands)) (ppc-word-size)) 15) (lognot 15)))
       ; FIRST: clobbers r11/r12, before any operand loads
       (let ((vd (first operands))
             (size (second operands))
             (subtag (third operands)))
         (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+))
               (ws (ppc-word-size)))
           ;; Align to 16 bytes to keep cons alloc pointer aligned
          (let ((total-bytes (logand (+ (* (1+ size) ws) 15) (lognot 15))))
             ;; Header: (size << 8) | subtag, the layout every other 32-bit
             ;; allocation site and port writes and the collector sizes
             ;; objects by.  This wrote (subtag << 8) | 9.
             (ppc-emit-li buf +ppc-r0+ (logior (ash size 8) subtag))
             (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)
             (ppc-emit-ori buf pd +ppc-r19+ +tag-object+)
             ;; ZERO every word past the header before the bump, as x64,
             ;; aarch64, i386, arm32 and 68k do: unzeroed, a fresh object holds
             ;; whatever an earlier collection left in reused memory until its
             ;; slots are filled (ARM32: 22-36 of 150 DEFCLASS/MAKE-INSTANCE
             ;; rounds failed in a 16 MB heap).  CTR counts, r12 is the cursor
             ;; (PD may be r11, never r12), r0 supplies the zero as DATA only.
             (let ((zl (mvm-make-label)))
               (ppc-emit-li buf +ppc-r0+ (1- (floor total-bytes ws)))
               (ppc-emit-mtctr buf +ppc-r0+)
               (ppc-emit-addi buf +ppc-scratch2+ +ppc-r19+ ws)
               (ppc-emit-li buf +ppc-r0+ 0)
               (ppc-emit-label buf zl)
               (ppc-emit-store-word buf +ppc-r0+ +ppc-scratch2+ 0)
               (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ ws)
               (ppc-emit-bc buf 16 0 zl))                 ; bdnz
             ;; ADDI's immediate is 16 bits SIGNED; the compiler inlines constant
             ;; sizes up to 65535 slots, so a large object's bump wrapped and the
             ;; next allocations landed inside it (the RV32 stream-buffer bug).
             (if (<= total-bytes 32767)
                 (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ total-bytes)
                 (progn (ppc-emit-li buf +ppc-scratch2+ total-bytes)
                        (ppc-emit-add buf +ppc-r19+ +ppc-r19+ +ppc-scratch2+)))
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-obj-ref+
       (let ((vd (first operands))
             (vobj (second operands))
             (idx (third operands)))
         (let ((ws (ppc-word-size))
               (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
           (if (= vobj +vreg-vfp+)
               ;; Frame slot access: use safe VFP-relative offset above spill area
               (ppc-emit-load-word buf pd +ppc-r31+
                                   (+ (ppc-frame-slot-base) (* idx ws)))
               ;; Normal object slot access
               (let ((pobj (vreg-or-scratch vobj +ppc-scratch1+)))
                 ;; R0 CANNOT BE A BASE REGISTER ON POWERPC.  In a D-form load or
               ;; store, rA=0 means the literal value zero, not the contents of
               ;; r0 -- so `addi r0,pobj,-9; lwz pd,off(r0)` did not read the
               ;; object at all, it read absolute address `off`.  The address
               ;; goes in r12 instead.
                 (ppc-emit-addi buf +ppc-scratch2+ pobj
                                (logand (- +tag-object+) #xFFFF))
                 (ppc-emit-load-word buf pd +ppc-scratch2+ (* (1+ idx) ws))))
           (unless (ppc-vreg-phys vd)
             (ppc-store-vreg buf vd pd)))))

      (#.+op-obj-set+
       (let ((vobj (first operands))
             (idx (second operands))
             (vs (third operands)))
         (let ((ws (ppc-word-size)))
           (if (= vobj +vreg-vfp+)
               ;; Frame slot store: use safe VFP-relative offset above spill area
               (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
                 (ppc-emit-store-word buf ps +ppc-r31+
                                      (+ (ppc-frame-slot-base) (* idx ws))))
               ;; Normal object slot store
               ;; See the r0-is-not-a-base note in :obj-ref above.  The
               ;; address is finished into r12 FIRST, which frees r11 for the
               ;; value even when the object itself arrived there.
               (let ((pobj (vreg-or-scratch vobj +ppc-scratch1+)))
                 (ppc-emit-addi buf +ppc-scratch2+ pobj
                                (logand (- +tag-object+) #xFFFF))
                 (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
                   (ppc-emit-store-word buf ps +ppc-scratch2+
                                        (* (1+ idx) ws))
                   ;; the header's card: the collector scans what starts in a
                   ;; marked card for +PPC-IGC-REACH+ bytes; the slot's own past that
                   (when (> (* (+ 2 idx) ws) +ppc-igc-reach+)
                     (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ (* (1+ idx) ws)))
                   (ppc-emit-card buf +ppc-scratch2+)))))))

      (#.+op-obj-tag+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ppc-emit-andi-dot buf pd ps #xF)
             ;; Tag as fixnum: shl 1
             (ppc-emit-shl-const buf pd pd 1 +ppc-r0+)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-obj-subtag+
       (let ((vd (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             ;; R0 IS NOT A BASE REGISTER -- see :setcar.  `lwz pd,0(r0)' read
             ;; ABSOLUTE ADDRESS 0 instead of the object header, so every subtag
             ;; dispatch (%prim-aref's u8 check among them) branched on whatever
             ;; happened to be at address 0.  SCRATCH2 holds the address: PS is
             ;; scratch1-or-a-vreg and PD is scratch1-or-a-vreg, so neither can
             ;; be scratch2, and the address is dead after the load -- which is
             ;; why the tag-shift below may reuse scratch2.
             ;; 0 FOR ANYTHING BUT A HEAP OBJECT -- translate-x64's contract,
             ;; which the runtime relies on (GENERIC-ADD reads both arguments'
             ;; subtags first; see the 68k arm).  T is excluded explicitly: its
             ;; immediate carries the object nibble.
             (let ((zero (mvm-make-label)) (done (mvm-make-label)))
               (ppc-emit-li buf +ppc-scratch2+ +t-value+)
               (ppc-emit-cmp-word buf ps +ppc-scratch2+)
               (ppc-emit-beq buf zero)
               (ppc-emit-andi-dot buf +ppc-scratch2+ ps 15)
               (ppc-emit-cmpi-word buf +ppc-scratch2+ +tag-object+)
               (ppc-emit-bne buf zero)
               (ppc-emit-addi buf +ppc-scratch2+ ps (logand (- +tag-object+) #xFFFF))
               (ppc-emit-load-word buf pd +ppc-scratch2+ 0)   ; load header
               ;; The subtag is the header's LOW byte: (count << 8) | subtag.
               (ppc-emit-andi-dot buf pd pd #xFF)             ; mask 8 bits
               ;; Tag as fixnum
               (ppc-emit-shl-const buf pd pd 1 +ppc-scratch2+)
               (ppc-emit-b buf done)
               (ppc-emit-label buf zero)
               (ppc-emit-li buf pd 0)
               (ppc-emit-label buf done))
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      ;;; --- Memory (raw) ---
      (#.+op-load+
       ;; widths 4..15 are 0..3 with the thread-window / convention-region marks
       ;; (mvm/mvm.lisp), which a back-end without them MUST mask
       (let ((vd (first operands))
             (vaddr (second operands))
             (width (logand (third operands) 3)))
         (let ((paddr (vreg-or-scratch vaddr +ppc-scratch1+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
             (ecase width
               (0 (ppc-emit-lbz buf pd paddr 0))   ; u8
               (1 (ppc-emit-lhz buf pd paddr 0))   ; u16
               (2 (ppc-emit-lwz buf pd paddr 0))   ; u32
               (3 (ppc-emit-load-word buf pd paddr 0)))  ; native word
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      (#.+op-store+
       (let ((vaddr (first operands))
             (vs (second operands))
             (width (logand (third operands) 3)))   ; the marks: see op-load
         (let ((paddr (vreg-or-scratch vaddr +ppc-scratch1+))
               (ps (vreg-or-scratch vs +ppc-scratch2+)))
           (ecase width
             (0 (ppc-emit-stb buf ps paddr 0))   ; u8
             (1 (ppc-emit-sth buf ps paddr 0))   ; u16
             (2 (ppc-emit-stw buf ps paddr 0))   ; u32
             (3 (ppc-emit-store-word buf ps paddr 0))))))

      (#.+op-fence+
       (ppc-emit-sync buf))

      ;;; --- Function Calling ---
      (#.+op-call+
       ;; Target operand is the bytecode offset of the called function.
       (let* ((target-offset (first operands))
              (label (gethash target-offset label-map)))
         (if label
             (ppc-emit-bl buf label)
             ;; Unknown target: emit BL with no fixup (will jump to next insn)
             (ppc-emit-bl buf nil))))

      ((#.+op-fadd+ #.+op-fsub+ #.+op-fmul+ #.+op-fdiv+)
       ;; Double arithmetic: unbox both operands into f0/f1 through memory
       ;; (ppc-float-unbox), operate, box the result.  The operands are held
       ;; in r11/r12 (never r0, which the unbox uses to carry chunks).
       (let* ((vd (first operands))
              (pa (vreg-or-scratch (second operands) +ppc-scratch1+))
              (pb (vreg-or-scratch (third operands) +ppc-scratch2+)))
        (if (ppc-spe-p)
         (progn                                               ; e500v2: SPE
           (ppc-spe-unbox buf pa +ppc-r9+)
           (ppc-spe-unbox buf pb +ppc-r10+)
           (ppc-emit-evx buf (cond ((= opcode +op-fadd+) #x2E0)
                                   ((= opcode +op-fsub+) #x2E1)
                                   ((= opcode +op-fmul+) #x2E8)
                                   (t                    #x2E9))
                         +ppc-r9+ +ppc-r9+ +ppc-r10+)
           (ppc-spe-box buf +ppc-r9+ +ppc-scratch1+)
           (ppc-store-vreg buf vd +ppc-scratch1+))
         (progn
         (ppc-float-unbox buf pa 0)
         (ppc-float-unbox buf pb 1)
         (cond ((= opcode +op-fadd+) (ppc-emit-fadd buf 0 0 1))
               ((= opcode +op-fsub+) (ppc-emit-fsub buf 0 0 1))
               ((= opcode +op-fmul+) (ppc-emit-fmul buf 0 0 1))
               (t                    (ppc-emit-fdiv buf 0 0 1)))
         (ppc-float-box buf 0 +ppc-scratch1+)
         (ppc-store-vreg buf vd +ppc-scratch1+)))))

      ;; ---- the classic FPU's square root and single floats ----
      ;; SPE (bare e500) has none of these yet: the census records them there.
      (#.+op-fsqrt+
       ;; (fsqrt Vd Vs): IEEE square root, boxed as a DOUBLE.  NOT the `fsqrt'
       ;; instruction: it is optional in the architecture and the G3 (750) and
       ;; G4 (74xx) do not have it -- only the 970 does.  FRSQRTE (an estimate
       ;; to 1 part in 32, which they do have) and four Newton steps for 1/sqrt
       ;; (5 -> 10 -> 20 -> 40 -> 80 bits), then s = x*y and one correction
       ;; s + y*(x - s*s)/2.  x*y is formed before the second *y so a denormal x
       ;; does not overflow y*y.  Zero, +inf and NaN are their own roots; a
       ;; negative x (or -inf) gives NaN, as 0/0.  f0..f5 are scratch.
       (if (ppc-spe-p)
           (progn (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0))
           (let* ((vd (first operands))
                  (ps (vreg-or-scratch (second operands) +ppc-scratch1+))
                  (special (mvm-make-label)) (done (mvm-make-label)) (neg (mvm-make-label)))
             (flet ((a-form (xo frt fra frb frc)
                      (ppc-emit-word buf (logior (ash 63 26) (ash frt 21) (ash fra 16)
                                                 (ash frb 11) (ash frc 6) (ash xo 1))))
                    (fcmpu (fra frb)
                      (ppc-emit-word buf (logior (ash 63 26) (ash fra 16) (ash frb 11)))))
               (ppc-float-unbox buf ps 0)
               ;; f2 = 0.5, f3 = 1.5, f5 = +inf, through the stack
               (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -32)
               (ppc-emit-li buf +ppc-r0+ 0)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 4)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 12)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 20)
               (ppc-emit-addis buf +ppc-r0+ 0 #x3FE0)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 0)
               (ppc-emit-addis buf +ppc-r0+ 0 #x3FF8)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 8)
               (ppc-emit-addis buf +ppc-r0+ 0 #x7FF0)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 16)
               (ppc-emit-lfd buf 2 +ppc-r1+ 0)
               (ppc-emit-lfd buf 3 +ppc-r1+ 8)
               (ppc-emit-lfd buf 5 +ppc-r1+ 16)
               (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 32)
               ;; 0 < x < +inf, else special
               (a-form 20 4 2 2 0)                     ; f4 = 0.5 - 0.5 = 0
               (fcmpu 0 4)                             ; x ? 0
               (ppc-emit-ble buf special)              ; x <= 0
               (ppc-emit-bc buf +ppc-bo-true+ +ppc-bi-so+ special)   ; unordered: NaN
               (fcmpu 0 5)
               (ppc-emit-beq buf special)              ; +inf
               (a-form 26 1 0 0 0)                     ; f1 = frsqrte(x)
               (dotimes (i 4)
                 (a-form 25 4 0 0 1)                   ; f4 = x*y
                 (a-form 25 4 4 0 1)                   ; f4 = x*y*y
                 (a-form 25 4 4 0 2)                   ; f4 = x*y*y/2
                 (a-form 20 4 3 4 0)                   ; f4 = 1.5 - f4
                 (a-form 25 1 1 0 4))                  ; y = y*f4
               (a-form 25 4 0 0 1)                     ; s = x*y
               (a-form 25 5 4 0 4)                     ; f5 = s*s
               (a-form 20 5 0 5 0)                     ; f5 = x - s*s
               (a-form 25 5 5 0 1)                     ; f5 *= y
               (a-form 25 5 5 0 2)                     ; f5 /= 2
               (a-form 21 0 4 5 0)                     ; x = s + f5
               (ppc-emit-b buf done)
               (ppc-emit-label buf special)
               (ppc-emit-blt buf neg)                  ; x < 0 (ordered)
               (ppc-emit-b buf done)                   ; 0, +inf, NaN: x itself
               (ppc-emit-label buf neg)
               (a-form 20 4 0 0 0)                     ; f4 = x - x
               (a-form 18 0 4 4 0)                     ; x = f4/f4: NaN
               (ppc-emit-label buf done)
               (ppc-float-box buf 0 +ppc-scratch1+)
               (ppc-store-vreg buf vd +ppc-scratch1+)))))

      (#.+op-fround32+
       ;; (fround32 Vd Vs): FRSP, boxed as a SINGLE-FLOAT (#x64).
       (if (ppc-spe-p)
           (progn (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0))
           (let ((vd (first operands))
                 (ps (vreg-or-scratch (second operands) +ppc-scratch1+)))
             (ppc-float-unbox buf ps 0)
             (ppc-emit-word buf (logior (ash 63 26) (ash 0 21) (ash 0 11) (ash 12 1)))  ; frsp f0,f0
             (ppc-float-box buf 0 +ppc-scratch1+ #x64)
             (ppc-store-vreg buf vd +ppc-scratch1+))))

      ;; ---- Packed single-float vectors (subtag #x12), ppc32 ----
      ;; Header (N << 8) | #x12, N big-endian 4-byte lanes after it: lane i at
      ;; tagged - 9 + 4 + 4i.  The collector's words rule sizes it, 4N + 4.
      (#.+op-alloc-f32+
       (if (or (ppc-spe-p) *ppc-64-bit*)
           (progn (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0))
           (progn
             (ppc-emit-alloc-mark buf 1 (cons :f32 (second operands)))   ; FIRST: clobbers r11/r12
             (let* ((vd (first operands))
                    (pc (vreg-or-scratch (second operands) +ppc-scratch1+))
                    (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
               (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ pc 1)   ; N
               (ppc-emit-slwi buf +ppc-r0+ +ppc-scratch2+ 8)
               (ppc-emit-ori buf +ppc-r0+ +ppc-r0+ #x12)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r19+ 0)
               ;; bytes = align16(4N + 4), in r12
               (ppc-emit-slwi buf +ppc-scratch2+ +ppc-scratch2+ 2)
               (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ 19)
               (ppc-emit-clear-low4 buf +ppc-scratch2+ +ppc-scratch2+)
               (ppc-emit-ori buf pd +ppc-r19+ +tag-object+)
               (ppc-emit-add buf +ppc-r19+ +ppc-r19+ +ppc-scratch2+)
               (ppc-emit-zero-tail buf pd 4)
               (unless (ppc-vreg-phys vd)
                 (ppc-store-vreg buf vd pd))))))

      (#.+op-f32-load+
       ;; (f32-load Vd Varr Vidx): LFS (which widens to double), boxed single.
       (if (or (ppc-spe-p) *ppc-64-bit*)
           (progn (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0))
           (let ((vd (first operands))
                 (parr (vreg-or-scratch (second operands) +ppc-scratch1+))
                 (pidx (vreg-or-scratch (third operands) +ppc-scratch2+)))
             (ppc-emit-add buf +ppc-scratch2+ pidx pidx)            ; 4i
             (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ parr)
             (ppc-emit-word buf (logior (ash 48 26) (ash 0 21) (ash +ppc-scratch2+ 16)
                                        (logand (- 4 +tag-object+) #xFFFF)))   ; lfs f0
             (ppc-float-box buf 0 +ppc-scratch1+ #x64)
             (ppc-store-vreg buf vd +ppc-scratch1+))))

      (#.+op-f32-store+
       ;; (f32-store Varr Vidx Vval): FRSP, then STFS into the lane.
       (if (or (ppc-spe-p) *ppc-64-bit*)
           (progn (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0))
           (progn
             (ppc-float-unbox buf (vreg-or-scratch (third operands) +ppc-scratch1+) 0)
             (ppc-emit-word buf (logior (ash 63 26) (ash 0 11) (ash 12 1)))   ; frsp f0,f0
             (let ((parr (vreg-or-scratch (first operands) +ppc-scratch1+))
                   (pidx (vreg-or-scratch (second operands) +ppc-scratch2+)))
               (ppc-emit-add buf +ppc-scratch2+ pidx pidx)
               (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ parr)
               (ppc-emit-word buf (logior (ash 52 26) (ash 0 21) (ash +ppc-scratch2+ 16)
                                          (logand (- 4 +tag-object+) #xFFFF)))))))   ; stfs f0

      (#.+op-itof+
       ;; Tagged fixnum -> fresh double.
       ;;   ppc64: untag, STD to scratch, LFD, FCFID (int64 -> double).
       ;;   ppc32: there is NO FCFID on 32-bit PowerPC, so the classic trick:
       ;;     the double with high word #x43300000 and low word (x XOR #x80000000)
       ;;     is 2^52 + 2^31 + x exactly; subtract 2^52 + 2^31 (the same high
       ;;     word over #x80000000) and x is left, exactly.
       (let* ((vd (first operands))
              (ps (vreg-or-scratch (second operands) +ppc-scratch1+)))
        (if (ppc-spe-p)
         (progn                                               ; e500v2: SPE
           (ppc-emit-srawi buf +ppc-r0+ ps 1)
           (ppc-emit-evx buf #x2F1 +ppc-r9+ 0 +ppc-r0+)        ; efdcfsi r9,r0
           (ppc-spe-box buf +ppc-r9+ +ppc-scratch1+)
           (ppc-store-vreg buf vd +ppc-scratch1+))
         (progn
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
         (if *ppc-64-bit*
             (progn
               (ppc-emit-sradi buf +ppc-r0+ ps 1)
               (ppc-emit-std buf +ppc-r0+ +ppc-r1+ 0)
               (ppc-emit-lfd buf 0 +ppc-r1+ 0)
               (ppc-emit-fcfid buf 0 0))
             (progn
               (ppc-emit-srawi buf +ppc-r0+ ps 1)
               (ppc-emit-addis buf +ppc-scratch2+ 0 #x8000)        ; lis r12,0x8000
               (ppc-emit-xor buf +ppc-r0+ +ppc-r0+ +ppc-scratch2+)  ; x ^ 0x80000000
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 4)
               (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 12)       ; 0x80000000
               (ppc-emit-addis buf +ppc-scratch2+ 0 #x4330)        ; lis r12,0x4330
               (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 0)
               (ppc-emit-stw buf +ppc-scratch2+ +ppc-r1+ 8)
               (ppc-emit-lfd buf 0 +ppc-r1+ 0)
               (ppc-emit-lfd buf 1 +ppc-r1+ 8)
               (ppc-emit-fsub buf 0 0 1)))
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
         (ppc-float-box buf 0 +ppc-scratch1+)
         (ppc-store-vreg buf vd +ppc-scratch1+)))))

      (#.+op-ftoi+
       ;; Double -> tagged fixnum, TRUNCATING (FCTIDZ / FCTIWZ, the Z being
       ;; round-toward-zero).  The integer comes out in an FPR, so it goes
       ;; through the scratch once more: STFD, then the low word (ppc32: byte 4,
       ;; big-endian) or the whole doubleword (ppc64).
       (let* ((vd (first operands))
              (ps (vreg-or-scratch (second operands) +ppc-scratch1+)))
        (if (ppc-spe-p)
         (progn                                               ; e500v2: SPE
           (ppc-spe-unbox buf ps +ppc-r9+)
           (ppc-emit-evx buf #x2FA +ppc-r0+ 0 +ppc-r9+)        ; efdctsiz r0,r9
           (ppc-emit-add buf +ppc-scratch1+ +ppc-r0+ +ppc-r0+)
           (ppc-store-vreg buf vd +ppc-scratch1+))
         (progn
         (ppc-float-unbox buf ps 0)
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -16)
         (if *ppc-64-bit*
             (progn (ppc-emit-fctidz buf 0 0)
                    (ppc-emit-stfd buf 0 +ppc-r1+ 0)
                    (ppc-emit-ld buf +ppc-r0+ +ppc-r1+ 0))
             (progn (ppc-emit-fctiwz buf 0 0)
                    (ppc-emit-stfd buf 0 +ppc-r1+ 0)
                    (ppc-emit-lwz buf +ppc-r0+ +ppc-r1+ 4)))
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 16)
         (ppc-emit-add buf +ppc-scratch1+ +ppc-r0+ +ppc-r0+)   ; tag (x2)
         (ppc-store-vreg buf vd +ppc-scratch1+)))))

      (#.+op-fn-addr+
       ;; (fn-addr Vd target) -- the native address of a function, TAGGED with
       ;; +tag-function+ (3), which is how funcall dispatch and FUNCTIONP tell it
       ;; from a cons (1) or an object (9).
       ;;
       ;; PowerPC has no AUIPC, so the PC comes from `bl .+4; mflr': the branch
       ;; lands on the very next instruction and leaves its address in LR.
       ;; Clobbering LR mid-function is safe -- the prologue saved it to memory
       ;; and the epilogue reloads it from there, and every call clobbers it
       ;; anyway.  Then @ha/@l of the displacement (fixups :pcrel-ha/:pcrel-lo)
       ;; and OR 3: every instruction is 4 bytes, so a function's address has
       ;; its low two bits free, and BCCTR ignores them, which is why
       ;; +op-call-ind+ below needs no untagging.  Fixed five words.
       ;; THE OPERAND IS THE TARGET'S BYTECODE OFFSET, not a function index
       ;; (compiler.lisp's :fn-addr lowering passes function-info-bytecode-
       ;; offset), and #xFFFFFFF0 is the compiler's sentinel for an undefined
       ;; name, which must load NIL so FUNCALL signals UNDEFINED-FUNCTION --
       ;; translate-x64's contract.  An index lookup passed r16 and r29 only
       ;; because each rung's target was the image's FIRST function, offset 0 =
       ;; index 0; the whole prelude, pushed through arm32 as a census, found it
       ;; ("no label for function index 37512").
       (let* ((vd (first operands))
              (target (second operands))
              (label (gethash target label-map))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         (cond ((= target #xFFFFFFF0)
                (ppc-emit-mr buf pd +ppc-r21+))         ; undefined name: NIL
               ((null label)
                (error "PPC fn-addr: no function at bytecode offset ~D" target))
               (t
                (ppc-emit-word buf #x48000005)          ; bl .+4
                (ppc-emit-mflr buf pd)
                (ppc-emit-addis buf pd pd 0)
                (ppc-emit-fixup buf label :pcrel-ha)
                (ppc-emit-addi buf pd pd 0)
                (ppc-emit-fixup buf label :pcrel-lo)
                ;; past the call pad; an entry is 16-aligned, so this is OR too
                (ppc-emit-addi buf pd pd (+ (call-pad-bytes) +tag-function+))))
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-li-const+
       ;; (li-const Vd idx) -- the TAGGED address of constant-pool slot IDX, not
       ;; known until the image is laid out: a fixed LIS/ORI placeholder recorded
       ;; in *ppc-li-const-patches* and filled by cross.lisp.
       (let* ((vd (first operands))
              (idx (second operands))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         (push (cons (ppc-current-offset buf) idx) *ppc-li-const-patches*)
         (ppc-emit-addis buf pd 0 0)                    ; lis pd, hi16
         (ppc-emit-ori buf pd pd 0)                     ; ori pd, pd, lo16
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-call-ind+
       (let ((vs (first operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           ;; Move target to CTR, then BCTRL
           (ppc-emit-mtctr buf ps)
           (ppc-emit-bctrl buf))))

      (#.+op-ret+
       (ppc-emit-epilogue buf))

      (#.+op-tailcall+
       (let* ((target-offset (first operands))
              (label (gethash target-offset label-map))
              (ws (ppc-word-size))
              (base (* 6 ws)))
         (ppc-emit-mr buf +ppc-r1+ +ppc-r31+)          ; as PPC-EMIT-EPILOGUE does
         ;; Restore callee-saved regs
         (ppc-emit-load-word buf +ppc-r14+ +ppc-r1+ base)
         (ppc-emit-load-word buf +ppc-r15+ +ppc-r1+ (+ base (* 1 ws)))
         (ppc-emit-load-word buf +ppc-r16+ +ppc-r1+ (+ base (* 2 ws)))
         (ppc-emit-load-word buf +ppc-r17+ +ppc-r1+ (+ base (* 3 ws)))
         (ppc-emit-load-word buf +ppc-r18+ +ppc-r1+ (+ base (* 4 ws)))
         (ppc-emit-restore-locals buf)
         (ppc-emit-load-word buf +ppc-r31+ +ppc-r1+ (+ base (* 8 ws)))
         ;; Restore LR from this frame -- BEFORE the frame is popped.
         (ppc-emit-load-word buf +ppc-r0+ +ppc-r1+ (ppc-lr-slot))
         (ppc-emit-mtlr buf +ppc-r0+)
         ;; Restore stack
         (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (ppc-frame-size))
         ;; Branch to target
         (ppc-emit-b buf label)))

      ;;; --- GC / Allocation ---
      (#.+op-alloc-cons+
       (ppc-emit-alloc-mark buf 2 16)   ; FIRST: clobbers r11/r12, before any operand loads
       (let ((vd (first operands)))
         (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+))
               (ws (ppc-word-size)))
           (ppc-emit-ori buf pd +ppc-r19+ +tag-cons+)
           ;; Bump alloc pointer by 2*ws (cons cell = 2 words)
           (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ 16) ; 16 at both widths
           (unless (ppc-vreg-phys vd)
             (ppc-store-vreg buf vd pd)))))

      (#.+op-gc-check+
       (ppc-emit-gc-check buf))

      ;; :GC-CHECK-N / :GC-CHECK-R carry the allocation's SIZE (a constant, or
      ;; a count register) and test `VA + n < VL' (PPC-EMIT-GC-CHECK-BYTES).
      ;; x64/i386/aarch64 test VA < VL and rely on 16 MB guard bands; ppc's
      ;; only slack is the collector's 1 MB margin, which a bigger allocation
      ;; ran through into live conses.  (RISC-V/PPC/68k once TRAPPED on these
      ;; opcodes, and make-array emits them, so no array could be allocated.)
      (#.+op-gc-check-n+
       (let ((n (first operands)))
         (if (or (and *ppc-gc-label* *ppc-inplace-gc*) (< n +ppc-gc-check-sized-min+))
             (ppc-emit-gc-check buf)
             (progn (ppc-emit-li buf +ppc-r12+ n)
                    (ppc-emit-gc-check-bytes buf)))))

      (#.+op-gc-check-r+
       ;; KIND 0: an UNTAGGED slot count (or :alloc-f32's tagged lane count),
       ;; bytes <= count * 8 + 32; KIND 1: a TAGGED byte count, bytes <=
       ;; count / 2 + 32 (mvm.lisp's +OP-GC-CHECK-R+).  Both overestimate.
       (unless (and *ppc-gc-label* *ppc-inplace-gc*)
        (let ((pc (vreg-or-scratch (first operands) +ppc-scratch1+))
             (kind (second operands)))
         (if (= kind 1)
             (ppc-emit-srli buf +ppc-r12+ pc 1)
             (ppc-emit-slli buf +ppc-r12+ pc 3))
         (ppc-emit-addi buf +ppc-r12+ +ppc-r12+ 32)
         (ppc-emit-gc-check-bytes buf))))

      (#.+op-write-barrier+
       (let ((vobj (first operands)))
         (let ((pobj (vreg-or-scratch vobj +ppc-scratch1+)))
           (ppc-emit-shift-right-arith-imm buf +ppc-r0+ pobj 12)
           (ppc-emit-nop buf))))

      ;;; --- Actor/Concurrency ---
      (#.+op-save-ctx+
       (let ((ws (ppc-word-size)))
         (ppc-emit-store-word buf +ppc-r3+ +ppc-r31+ +ppc-spill-base-offset+)
         (ppc-emit-store-word buf +ppc-r4+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 1 ws)))
         (ppc-emit-store-word buf +ppc-r5+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 2 ws)))
         (ppc-emit-store-word buf +ppc-r6+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 3 ws)))
         (ppc-emit-mflr buf +ppc-r0+)
         (ppc-emit-store-word buf +ppc-r0+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 4 ws)))))

      (#.+op-restore-ctx+
       (let ((ws (ppc-word-size)))
         (ppc-emit-load-word buf +ppc-r3+ +ppc-r31+ +ppc-spill-base-offset+)
         (ppc-emit-load-word buf +ppc-r4+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 1 ws)))
         (ppc-emit-load-word buf +ppc-r5+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 2 ws)))
         (ppc-emit-load-word buf +ppc-r6+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 3 ws)))
         (ppc-emit-load-word buf +ppc-r0+ +ppc-r31+ (+ +ppc-spill-base-offset+ (* 4 ws)))
         (ppc-emit-mtlr buf +ppc-r0+)))

      (#.+op-yield+
       (ppc-emit-nop buf)
       (ppc-emit-nop buf))

      (#.+op-safepoint+
       ;; a YIELD in a function that holds no raw word (compiler.lisp
       ;; *BARE-SAFEPOINTS*): with a preemption target (the bare Mac's runtime
       ;; tier, jit-ppc-native), the time-slice check; else exactly YIELD
       (if *ppc-preempt-target*
           (ppc-emit-preempt-check buf *ppc-preempt-target*)
           (progn (ppc-emit-nop buf) (ppc-emit-nop buf))))

      (#.+op-atomic-xchg+
       (let ((vd (first operands))
             (vaddr (second operands))
             (vs (third operands)))
         (let ((paddr (vreg-or-scratch vaddr +ppc-scratch1+))
               (ps (vreg-or-scratch vs +ppc-scratch2+)))
           (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+))
                 (loop-label (mvm-make-label)))
             (ppc-emit-label buf loop-label)
             (ppc-emit-load-reserve buf pd 0 paddr)
             (ppc-emit-store-cond buf ps 0 paddr)
             (ppc-emit-bne buf loop-label)
             (unless (ppc-vreg-phys vd)
               (ppc-store-vreg buf vd pd))))))

      ;;; --- System / Platform ---
      (#.+op-io-read+
       (let ((vd (first operands))
             (port (second operands))
             (width (third operands)))
         (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
           (ppc-emit-li buf +ppc-scratch2+ port)
           (ecase width
             (0 (ppc-emit-lbz buf pd +ppc-scratch2+ 0))
             (1 (ppc-emit-lhz buf pd +ppc-scratch2+ 0))
             (2 (ppc-emit-lwz buf pd +ppc-scratch2+ 0))
             (3 (ppc-emit-load-word buf pd +ppc-scratch2+ 0)))
           (unless (ppc-vreg-phys vd)
             (ppc-store-vreg buf vd pd)))))

      (#.+op-io-write+
       (let ((port (first operands))
             (vs (second operands))
             (width (third operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch2+)))
           (ppc-emit-li buf +ppc-scratch1+ port)
           (ecase width
             (0 (ppc-emit-stb buf ps +ppc-scratch1+ 0))
             (1 (ppc-emit-sth buf ps +ppc-scratch1+ 0))
             (2 (ppc-emit-stw buf ps +ppc-scratch1+ 0))
             (3 (ppc-emit-store-word buf ps +ppc-scratch1+ 0))))))

      (#.+op-halt+
       (let ((halt-label (mvm-make-label)))
         (ppc-emit-label buf halt-label)
         (ppc-emit-b buf halt-label)))

      (#.+op-cli+
       (ppc-emit-word buf (logior (ash 31 26) (ash 163 1))))

      (#.+op-sti+
       (ppc-emit-word buf (logior (ash 31 26) (ash 1 15) (ash 163 1))))

      (#.+op-percpu-ref+
       (let ((vd (first operands))
             (offset (second operands)))
         (let ((pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
           (ppc-emit-load-word buf pd +ppc-r13+ offset)
           (unless (ppc-vreg-phys vd)
             (ppc-store-vreg buf vd pd)))))

      (#.+op-percpu-set+
       (let ((offset (first operands))
             (vs (second operands)))
         (let ((ps (vreg-or-scratch vs +ppc-scratch1+)))
           (ppc-emit-store-word buf ps +ppc-r13+ offset))))

      ;;; --- Arrays ---
      ;; Object layout as alloc-obj/obj-ref already use it here: tag 9
      ;; (+tag-object+), header word at obj-9, element k at obj-9 + (1+k)*ws.
      ;; The index arrives TAGGED (2k), so k*ws == tagged*(ws/2) and the
      ;; element sits at obj + tagged*(ws/2) + ws - 9.
      (#.+op-alloc-array+
       (ppc-emit-alloc-mark buf 1 (cons :words (second operands)))
       ; FIRST: clobbers r11/r12, before any operand loads
       ;; (alloc-array Vd Vcount) — Vcount is UNTAGGED (the compiler SAR'd it).
       (let* ((vd (first operands))
              (pc (vreg-or-scratch (second operands) +ppc-scratch1+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         ;; header = (count << 8) | #x32   (array subtag, as on i386)
         (ppc-emit-shl-const buf +ppc-r0+ pc 8 +ppc-scratch2+)
         (ppc-emit-ori buf +ppc-r0+ +ppc-r0+ #x32)
         (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)
         ;; bytes = align16((count + 1) * ws), computed in r12.  NOT IN r0:
         ;; `addi r0,r0,15' is `li r0,15' -- ADDI reads rA=0 as the literal
         ;; zero -- so the size came out 0 and VA was never bumped past the
         ;; array: every later allocation overlapped it.
         (ppc-emit-addi buf +ppc-scratch2+ pc 1)
         (ppc-emit-shl-const buf +ppc-scratch2+ +ppc-scratch2+ (if (= ws 8) 3 2) +ppc-r0+)
         (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ 15)
         (ppc-emit-clear-low4 buf +ppc-scratch2+ +ppc-scratch2+)
         ;; result = VA | 9, then bump VA (order matters: VA is still the base)
         (ppc-emit-ori buf pd +ppc-r19+ +tag-object+)
         (ppc-emit-add buf +ppc-r19+ +ppc-r19+ +ppc-scratch2+)
         (ppc-emit-zero-tail buf pd ws)
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-aref+
       (let* ((vd (first operands))
              (pobj (vreg-or-scratch (second operands) +ppc-scratch1+))
              (pidx (vreg-or-scratch (third operands) +ppc-scratch2+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         ;; Address in r12 — r0 is not a base register (see :obj-ref).
         (ppc-emit-shl-const buf +ppc-scratch2+ pidx (if (= ws 8) 2 1) +ppc-r0+)
         (if (= (second operands) +vreg-vfp+)
             ;; VARIABLE-INDEX FRAME SLOT load: the &rest prologue's loop
             ;; (emit-rest-prologue) walks frame slots with `aref VFP idx'.  The
             ;; constant-index VFP case in OBJ-REF addresses frame slots, not an
             ;; object; without the same arm here the loop read object-formula
             ;; addresses off the frame pointer, and every &rest call with more
             ;; than three rest arguments in an image built since adebd4f got a
             ;; garbage list (x64 and aarch64 had this arm already).
             ;; Slot N is at r31 + base + N*word (slots grow up here).
             (progn
               (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ +ppc-r31+)
               (ppc-emit-load-word buf pd +ppc-scratch2+ (ppc-frame-slot-base)))
             (progn
               (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ pobj)
               ;; Tag folded into the BASE, so the displacement stays a clean
               ;; multiple of the word size — ld's DS field cannot hold -1.
               (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+
                              (logand (- +tag-object+) #xFFFF))
               (ppc-emit-load-word buf pd +ppc-scratch2+ ws)))
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-aset+
       ;; (aset Vobj Vidx Vs)
       (let* ((pobj (vreg-or-scratch (first operands) +ppc-scratch1+))
              (pidx (vreg-or-scratch (second operands) +ppc-scratch2+))
              (ws (ppc-word-size))
              (pval (ppc-vreg-phys (third operands))))
         ;; Address in r12 — r0 is not a base register (see :obj-ref).
         (ppc-emit-shl-const buf +ppc-scratch2+ pidx (if (= ws 8) 2 1) +ppc-r0+)
         (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ pobj)
         ;; The value is loaded LAST, into r11, which the address no longer
         ;; needs, so computing the address cannot clobber it.
         (let ((pv (or pval
                       (progn (ppc-load-vreg buf +ppc-scratch1+ (third operands))
                              +ppc-scratch1+))))
           ;; Tag folded into the BASE — see :aref.
           (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+
                          (logand (- ws +tag-object+) #xFFFF))
           (ppc-emit-store-word buf pv +ppc-scratch2+ 0)
           (ppc-emit-card buf +ppc-scratch2+))))

      (#.+op-array-len+
       ;; count = (header >> 8) & 0xFFFFFF, returned TAGGED.
       (let* ((vd (first operands))
              (pobj (vreg-or-scratch (second operands) +ppc-scratch1+))
              (ws (ppc-word-size))
              (bits (* 8 ws))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
        ;; Tag-safe, as OBJ-SUBTAG above and translate-x64: 0 for a word that is not an
        ;; object, or is T, so the bounds check of a non-array signals.
        (let ((zero (mvm-make-label)) (done (mvm-make-label)))
         (ppc-emit-li buf +ppc-scratch2+ +t-value+)
         (ppc-emit-cmp-word buf pobj +ppc-scratch2+)
         (ppc-emit-beq buf zero)
         (ppc-emit-andi-dot buf +ppc-scratch2+ pobj 15)
         (ppc-emit-cmpi-word buf +ppc-scratch2+ +tag-object+)
         (ppc-emit-bne buf zero)
         (ppc-emit-addi buf +ppc-scratch2+ pobj
                        (logand (- +tag-object+) #xFFFF))
         (ppc-emit-load-word buf pd +ppc-scratch2+ 0)
         (if *ppc-64-bit*
             (progn
               (ppc-emit-shr-const buf pd pd 8 +ppc-r0+)
               ;; mask to 24 bits by shifting out and back
               (ppc-emit-shl-const buf pd pd (- bits 24) +ppc-r0+)
               (ppc-emit-shr-const buf pd pd (- bits 24) +ppc-r0+)
               (ppc-emit-shl-const buf pd pd 1 +ppc-r0+))   ; tag as fixnum
             ;; ((h >> 8) & #xFFFFFF) << 1 = (h >> 7) & #x01FFFFFE: one RLWINM
             (ppc-emit-rlwinm buf pd pd 25 7 30))
         (ppc-emit-b buf done)
         (ppc-emit-label buf zero)
         (ppc-emit-li buf pd 0)
         (ppc-emit-label buf done))
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      ;;; --- Byte vectors and strings ---
      ;; Payload starts right after the header word, at obj - 9 + ws.
      ;; Shapes mirror translate-i386, including which operands arrive
      ;; TAGGED: :alloc-u8 untags its count here, :alloc-string's has already
      ;; been SAR'd by the compiler.
      (#.+op-alloc-u8+
       (ppc-emit-alloc-mark buf 1 (cons :u8 (second operands)))
       ; FIRST: clobbers r11/r12, before any operand loads
       (let* ((vd (first operands))
              (pc (vreg-or-scratch (second operands) +ppc-scratch1+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ pc 1)   ; N
         (ppc-emit-shl-const buf +ppc-r0+ +ppc-scratch2+ 8 +ppc-r0+)
         (ppc-emit-ori buf +ppc-r0+ +ppc-r0+ #x11)                  ; u8 subtag
         (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)
         ;; bytes = align16(N + ws), in r12 (N is already there).  Not r0: see
         ;; :alloc-array -- `addi r0,r0,15' is `li r0,15'.
         (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ (+ ws 15))
         (ppc-emit-clear-low4 buf +ppc-scratch2+ +ppc-scratch2+)
         (ppc-emit-ori buf pd +ppc-r19+ +tag-object+)
         (ppc-emit-add buf +ppc-r19+ +ppc-r19+ +ppc-scratch2+)
         (ppc-emit-zero-tail buf pd ws)
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-alloc-string+
       (ppc-emit-alloc-mark buf 1 (cons :words (second operands)))
       ; FIRST: clobbers r11/r12, before any operand loads
       ;; One character CODE per WORD.
       (let* ((vd (first operands))
              (pc (vreg-or-scratch (second operands) +ppc-scratch1+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         (ppc-emit-shl-const buf +ppc-r0+ pc 8 +ppc-scratch2+)
         (ppc-emit-ori buf +ppc-r0+ +ppc-r0+ #x31)                  ; string subtag
         (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)
         ;; bytes = align16((count + 1) * ws), in r12 -- not r0 (see :alloc-array)
         (ppc-emit-addi buf +ppc-scratch2+ pc 1)
         (ppc-emit-shl-const buf +ppc-scratch2+ +ppc-scratch2+ (if (= ws 8) 3 2) +ppc-r0+)
         (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ 15)
         (ppc-emit-clear-low4 buf +ppc-scratch2+ +ppc-scratch2+)
         (ppc-emit-ori buf pd +ppc-r19+ +tag-object+)
         (ppc-emit-add buf +ppc-r19+ +ppc-r19+ +ppc-scratch2+)
         (ppc-emit-zero-tail buf pd ws)
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-u8-ref+
       (let* ((vd (first operands))
              (parr (vreg-or-scratch (second operands) +ppc-scratch1+))
              (pidx (vreg-or-scratch (third operands) +ppc-scratch2+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         ;; Address in r12 — r0 is not a base register (see :obj-ref).
         (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ pidx 1)
         (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ parr)
         (ppc-emit-lbz buf pd +ppc-scratch2+ (- ws +tag-object+))
         (ppc-emit-shl-const buf pd pd 1 +ppc-r0+)                   ; tag
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-u8-set+
       ;; (u8-set Varr Vidx Vval) — Vidx and Vval both TAGGED.
       (let* ((parr (vreg-or-scratch (first operands) +ppc-scratch1+))
              (pidx (vreg-or-scratch (second operands) +ppc-scratch2+))
              (ws (ppc-word-size)))
         ;; Address in r12 — r0 is not a base register (see :obj-ref).
         (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ pidx 1)
         (ppc-emit-add buf +ppc-scratch2+ +ppc-scratch2+ parr)
         ;; Value loaded LAST, into r11, and untagged in r0 (a fine VALUE
         ;; register — only the BASE position treats r0 as zero).
         (let ((pv (or (ppc-vreg-phys (third operands))
                       (progn (ppc-load-vreg buf +ppc-scratch1+ (third operands))
                              +ppc-scratch1+))))
           (ppc-emit-shift-right-arith-imm buf +ppc-r0+ pv 1)
           (ppc-emit-stb buf +ppc-r0+ +ppc-scratch2+ (- ws +tag-object+)))))

      ;;; --- System area pointers ---
      ;; One-slot object, subtag #x16: header (1<<8)|#x16 then the raw address.
      (#.+op-sap-new+
       (ppc-emit-alloc-mark buf 1 16)
       ; FIRST: clobbers r11/r12, before any operand loads
       (let* ((vd (first operands))
              (pa (vreg-or-scratch (second operands) +ppc-scratch1+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         (ppc-emit-li buf +ppc-r0+ #x116)
         (ppc-emit-store-word buf +ppc-r0+ +ppc-r19+ 0)
         (ppc-emit-store-word buf pa +ppc-r19+ ws)
         (ppc-emit-ori buf pd +ppc-r19+ +tag-object+)
         (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ 16)
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      (#.+op-sap-addr+
       ;; Raw address out, TAGGED as a fixnum (as on x64/i386).
       (let* ((vd (first operands))
              (ps (vreg-or-scratch (second operands) +ppc-scratch1+))
              (ws (ppc-word-size))
              (pd (or (ppc-vreg-phys vd) +ppc-scratch1+)))
         (ppc-emit-addi buf +ppc-scratch2+ ps
                        (logand (- +tag-object+) #xFFFF))
         (ppc-emit-load-word buf pd +ppc-scratch2+ ws)
         (ppc-emit-shl-const buf pd pd 1 +ppc-r0+)
         (unless (ppc-vreg-phys vd)
           (ppc-store-vreg buf vd pd))))

      ;;; --- Calling-convention slots ---
      ;; These fell into the OTHERWISE trap below.  :set-nargs precedes every
      ;; call, so the first function call in any image executed `tw 31,0,0`.
      ;; nargs is stored RAW; :get-nargs tags it (<<1) on the way out.
      (#.+op-set-nargs+
       (let ((n (logand (first operands) #xFF)))
         (ppc-emit-li buf +ppc-scratch1+ n)
         (ppc-emit-store-abs buf +ppc-scratch1+ (ppc-nargs-addr))))

      (#.+op-get-nargs+
       (let ((vd (first operands)))
         (ppc-emit-load-abs buf +ppc-scratch1+ (ppc-nargs-addr))
         (ppc-emit-shl-const buf +ppc-scratch1+ +ppc-scratch1+ 1 +ppc-scratch2+)
         (ppc-store-vreg buf vd +ppc-scratch1+)))

      (#.+op-set-cenv+
       (let ((ps (vreg-or-scratch (first operands) +ppc-scratch1+)))
         (ppc-emit-store-abs buf ps (ppc-cenv-addr))))

      (#.+op-get-cenv+
       (let ((vd (first operands)))
         (ppc-emit-load-abs buf +ppc-scratch1+ (ppc-cenv-addr))
         (ppc-store-vreg buf vd +ppc-scratch1+)))

      (#.+op-set-mv-count+
       ;; TAGGED, and at the SHARED contract address (#x10000090) that
       ;; compiler-emitted mem-refs and shared CL source also read -- see the
       ;; long note in translate-i386.lisp about what happens when a target
       ;; relocates this slot and leaves the one writer with zero readers.
       (let ((tagged (ash (first operands) 1)))
         (ppc-emit-li buf +ppc-scratch1+ tagged)
         (ppc-emit-store-abs buf +ppc-scratch1+ (ppc-mvcount-addr))))

      ;;; --- Bulk memory (see PPC-EMIT-MEMMOVE) ---
      (#.+op-bulk-move+
       ;; (bulk-move Vdst Vdi Vsrc Vsi Vn kind): kinds 0 (word slots) and 1
       ;; (bytes); 2-4 (raw memory, CPIXELs) are x86-64's and trap here.
       (if (>= (sixth operands) 2)
           (progn (pushnew (+ #x20000 (sixth operands)) *ppc-unimpl-opcodes*)
                  (ppc-emit-tw buf 31 0 0))
           (let ((bytes (= (sixth operands) 1)))
             ;; dst address -> r11, src -> r12, byte count -> r10, in that order
             ;; (each step's scratch is free of the earlier results)
             (ppc-emit-bulk-elt-addr buf +ppc-r11+
                                     (vreg-or-scratch (first operands) +ppc-r11+)
                                     (vreg-or-scratch (second operands) +ppc-r12+) bytes)
             (ppc-emit-bulk-elt-addr buf +ppc-r12+
                                     (vreg-or-scratch (third operands) +ppc-r12+)
                                     (vreg-or-scratch (fourth operands) +ppc-r10+) bytes)
             (let ((pn (vreg-or-scratch (fifth operands) +ppc-r10+)))
               (if bytes
                   (ppc-emit-shift-right-arith-imm buf +ppc-r10+ pn 1)
                   (progn (ppc-emit-shl-const buf +ppc-r10+ pn (if *ppc-64-bit* 2 1) +ppc-r0+)
                          (ppc-emit-card-range buf))))
             (ppc-emit-memmove buf))))

      (#.+op-bulk-fill+
       ;; (bulk-fill Varr Vi Vn Vval kind): kind 0 word slots, 1 bytes
       (let ((bytes (= (fifth operands) 1)))
         (ppc-emit-bulk-elt-addr buf +ppc-r11+
                                 (vreg-or-scratch (first operands) +ppc-r11+)
                                 (vreg-or-scratch (second operands) +ppc-r12+) bytes)
         (ppc-emit-shift-right-arith-imm buf +ppc-r10+
                                         (vreg-or-scratch (third operands) +ppc-r10+) 1)
         (unless (or bytes (not (ppc-card-barrier-p)))
           (ppc-emit-slli buf +ppc-r10+ +ppc-r10+ (ppc-log2-ws))
           (ppc-emit-card-range buf)
           (ppc-emit-srli buf +ppc-r10+ +ppc-r10+ (ppc-log2-ws)))
         (let ((pv (vreg-or-scratch (fourth operands) +ppc-r9+)))
           (if bytes
               (ppc-emit-shift-right-arith-imm buf +ppc-r9+ pv 1)
               (ppc-emit-mr buf +ppc-r9+ pv)))
         (ppc-emit-bulk-fill-loop buf bytes)))

      ;; ---- W32 (docs/w32.md): ppc32 only, see PPC32-TRANSLATE-W32.  The
      ;; compiler never emits them for ppc64 (C1); one that arrives anyway is
      ;; a recorded gap, as before.
      ((#.+op-w32-li+ #.+op-w32-add+ #.+op-w32-sub+ #.+op-w32-mul+ #.+op-w32-mulhu+
        #.+op-w32-and+ #.+op-w32-or+ #.+op-w32-xor+ #.+op-w32-not+
        #.+op-w32-shl+ #.+op-w32-shr+ #.+op-w32-sar+ #.+op-w32-rotl+
        #.+op-w32-ltu+ #.+op-w32-lts+ #.+op-w32-eq+ #.+op-w32-from-fix+
        #.+op-w32-hi16+ #.+op-w32-lo16+ #.+op-w32-join+ #.+op-w32-load+ #.+op-w32-store+)
       (if *ppc-64-bit*
           (progn (pushnew opcode *ppc-unimpl-opcodes*) (ppc-emit-tw buf 31 0 0))
           (ppc32-translate-w32 buf opcode (first operands) (second operands) (third operands))))

      (otherwise
       ;; Unknown opcode: emit a trap, and record it for the build's census
       (pushnew opcode *ppc-unimpl-opcodes*)
       (ppc-emit-tw buf 31 0 0)))))

;;; ============================================================
;;; W32: native 32-bit words on ppc32 (docs/w32.md, spec 4.4 / 5.3)
;;; ============================================================
;;; A W32 operand is the raw word in a 32-bit GPR, so each op is one to three
;;; instructions.  Sources resolve into r11 / r12 (a spilled vreg is loaded
;;; there); the result is built in r0 and then stored to the destination vreg,
;;; so a destination that is also a source is never overwritten early.  r0 is
;;; only ever a VALUE here, never a D-form base (rA = 0 reads as zero).  Shift
;;; counts are 0..31 (the compiler guarantees it) and every shift is RLWINM /
;;; SRAWI by an immediate.  Big-endian: W32-LOAD / W32-STORE are CPU order, as
;;; on 68k.  The compares read CR0 back with MFCR.
(defun ppc-emit-mulhwu (buf rt ra rb)
  "MULHWU rt, ra, rb - multiply high word unsigned (XO-form, opcode 31, XO=11)"
  (ppc-emit-xo-form buf 31 rt ra rb 11))

(defun ppc-emit-nor (buf ra rs rb)
  "NOR ra, rs, rb (X-form, opcode 31, XO=124)"
  (ppc-emit-x-form buf 31 rs ra rb 124))

(defun ppc-emit-mfcr (buf rt)
  "MFCR rt (opcode 31, XO=19)"
  (ppc-emit-x-form buf 31 rt 0 0 19))

(defun ppc32-translate-w32 (buf op o0 o1 o2)
  (let ((r0 +ppc-r0+) (s1 +ppc-scratch1+) (s2 +ppc-scratch2+))
    (flet ((src (v scratch)
             (let ((phys (ppc-vreg-phys v)))
               (or phys (progn (ppc-load-vreg buf scratch v) scratch))))
           (done () (ppc-store-vreg buf o0 r0)))
      (cond
        ((= op +op-w32-li+)
         (ppc-emit-li buf s1 (logand o1 #xFFFFFFFF))
         (ppc-store-vreg buf o0 s1))
        ((= op +op-w32-load+)
         (ppc-emit-lwz buf r0 (src o1 s1) o2) (done))
        ((= op +op-w32-store+)
         ;; (w32-store Vaddr Vs off), Vaddr a RAW address
         (let ((pa (src o0 s1)) (pb (src o1 s2)))
           (ppc-emit-stw buf pb pa o2)))
        ((or (= op +op-w32-shl+) (= op +op-w32-shr+) (= op +op-w32-sar+)
             (= op +op-w32-rotl+))
         (let ((pa (src o1 s1)) (n (logand o2 31)))
           (cond ((= op +op-w32-shl+)  (ppc-emit-rlwinm buf r0 pa n 0 (- 31 n)))
                 ((= op +op-w32-shr+)  (ppc-emit-rlwinm buf r0 pa (logand (- 32 n) 31) n 31))
                 ((= op +op-w32-sar+)  (ppc-emit-srawi buf r0 pa n))
                 (t                    (ppc-emit-rlwinm buf r0 pa n 0 31)))
           (done)))
        ((or (= op +op-w32-not+) (= op +op-w32-from-fix+)
             (= op +op-w32-hi16+) (= op +op-w32-lo16+))
         (let ((pa (src o1 s1)))
           (cond ((= op +op-w32-not+)      (ppc-emit-nor buf r0 pa pa))
                 ((= op +op-w32-from-fix+) (ppc-emit-srawi buf r0 pa 1))          ; untag
                 ((= op +op-w32-hi16+)     (ppc-emit-rlwinm buf r0 pa 17 15 30))  ; (a>>16)<<1
                 (t                        (ppc-emit-rlwinm buf r0 pa 1 15 30)))  ; (a&#xFFFF)<<1
           (done)))
        ((= op +op-w32-join+)
         ;; o1, o2 tagged fixnums 0..65535: (hi<<1)<<15 | (lo<<1)>>1
         (let ((pa (src o1 s1)) (pb (src o2 s2)))
           (ppc-emit-rlwinm buf r0 pa 15 0 16)
           (ppc-emit-rlwinm buf s2 pb 31 1 31)
           (ppc-emit-or buf r0 r0 s2)
           (done)))
        ((or (= op +op-w32-ltu+) (= op +op-w32-lts+) (= op +op-w32-eq+))
         ;; CR0 = LT GT EQ SO in CR bits 0..3; rotate the wanted bit to bit 30
         ;; (value 2, a tagged 1)
         (let ((pa (src o1 s1)) (pb (src o2 s2)))
           (if (= op +op-w32-lts+) (ppc-emit-cmpw buf pa pb) (ppc-emit-cmplw buf pa pb))
           (ppc-emit-mfcr buf r0)
           (ppc-emit-rlwinm buf r0 r0 (if (= op +op-w32-eq+) 4 2) 30 30)
           (done)))
        (t
         (let ((pa (src o1 s1)) (pb (src o2 s2)))
           (cond ((= op +op-w32-add+)   (ppc-emit-add buf r0 pa pb))
                 ((= op +op-w32-sub+)   (ppc-emit-subf buf r0 pb pa))       ; pa - pb
                 ((= op +op-w32-mul+)   (ppc-emit-mullw buf r0 pa pb))
                 ((= op +op-w32-mulhu+) (ppc-emit-mulhwu buf r0 pa pb))
                 ((= op +op-w32-and+)   (ppc-emit-and buf r0 pa pb))
                 ((= op +op-w32-or+)    (ppc-emit-or buf r0 pa pb))
                 (t                     (ppc-emit-xor buf r0 pa pb)))
           (done)))))))

;;; ============================================================
;;; Hosted collector (both widths)
;;; ============================================================
;;;
;;; The port of translate-68k's M68K-EMIT-GC-COLLECTOR (itself arm32's, itself
;;; RISC-V's), one routine for ppc32 and ppc64 -- every width-dependent value
;;; comes from PPC-WORD-SIZE.  NOTHING ABOUT THE HEAP'S SIZE IS A
;;; TRANSLATE-TIME CONSTANT: boot-linux-ppc.lisp's stub chooses it when the
;;; process starts and leaves the geometry in memory:
;;;
;;;   #x10000040 + 0x00  from_start      + 0x08  to_start    + 0x10  space_size
;;;              + 0x18  stack_base      + 0x20  gc_count
;;;
;;; The overshoot margin is computed from space_size and the kind map sits at a
;;; fixed address (+PPC-GC-KIND-MAP+), so the stub stores nothing else.
;;; mvm/compiler.lisp's +GC-OFF-*+ offsets at BOTH widths (ppc32 stores a
;;; 32-bit word at each), so the block reads the way every other port's does.
;;;
;;; Allocation marks are a KIND BYTE per 16-byte granule (1 = object start,
;;; 2 = cons).  A conservative root must name an address in from-space whose
;;; kind byte matches its tag, or it is left alone.  ROOTS: every register (the
;;; entry saves r0 and r2..r31 into its own frame and the stack scan starts at
;;; that frame), the stack up to stack_base, and the whole low block
;;; [#x10000000, first semispace).  TO-SPACE IS SPLIT BY SHAPE: objects up from
;;; to_start, conses down from to_end, so the scan knows what it is looking at
;;; and skips leaf payloads.  A full heap prints a message and exits 3.
;;;
;;; Registers inside the collector:  r14 from_start  r15 from_end  r16 K
;;; r19 object free (up)  r20 cons low (down) -- the mutator's VA/VL, so the
;;; new frontier is simply left in them -- r22/r23 cursors, r24/r25 bounds.
;;; SCAN (r3 = slot address) uses r4..r12 only, advances r19/r20 as it copies,
;;; and returns with BLR (it calls nothing).  :gc-check reaches the collector
;;; with BL; LR is free there because every prologue has already saved it.

(defconstant +ppc-r22+ 22)
(defconstant +ppc-r23+ 23)
(defconstant +ppc-r24+ 24)
(defconstant +ppc-r25+ 25)
(defconstant +ppc-gc-meta+ #x10000040)
(defconstant +ppc-gc-kind-map+ #x1FC00000
  "The kind map's FIXED address, past the largest heap the stub will choose
   (#x10000000 + 248 MB + 4 MB guard) -- 68k's and ARM32's.  The stub maps only
   the S/16 bytes a heap of size S needs; the bias stays a constant.")
(defconstant +ppc-gc-kind-bias+ (- +ppc-gc-kind-map+ (ash #x10000000 -4))
  "K: the kind byte of address A is at K + (A >> 4).")
(defconstant +ppc-gc-margin-max+ #x100000
  "min(1 MB, a quarter of a semispace) is left free below VL -- computed from
   space_size at each collection, so it needs no stored word.")

(defvar *ppc-gc-label* nil
  "Label of the hosted collector while translating a hosted module, else NIL
   (then :gc-check is the old TW trap and no allocation marks are emitted).")

;;; Defined before their users: see +PPC-GC-CHECK-SIZED-MIN+.
(defvar *ppc-exhausted-label* nil
  "The collector's \"heap exhausted\" exit, where an allocation that still does not fit
   after a collection goes (PPC-EMIT-GC-CHECK-BYTES), or NIL.  Bound with *PPC-GC-LABEL*.")

(defun ppc-log2-ws () (if *ppc-64-bit* 3 2))

(defun ppc-emit-srli (buf ra rs n)
  "RA = RS >> N, logical.  rldicl ra,rs,64-n,n / rlwinm ra,rs,32-n,n,31."
  (if *ppc-64-bit*
      (ppc-emit-rldicl buf ra rs (- 64 n) n)
      (ppc-emit-rlwinm buf ra rs (- 32 n) n 31)))

(defun ppc-emit-slli (buf ra rs n)
  "RA = RS << N.  rldicr ra,rs,n,63-n / rlwinm ra,rs,n,0,31-n."
  (if *ppc-64-bit*
      (ppc-emit-word buf (ppc-md-form 30 rs ra n (- 63 n) 1))
      (ppc-emit-rlwinm buf ra rs n 0 (- 31 n))))

(defun ppc-emit-clear-low4 (buf ra rs)
  "RA = RS & ~15 at the full register width.  NOT `andi. ra,rs,#xFFF0': ANDI.
   zero-extends its immediate, so it also clears every bit above 15."
  (if *ppc-64-bit*
      (ppc-emit-word buf (ppc-md-form 30 rs ra 0 59 1))   ; rldicr ra,rs,0,59
      (ppc-emit-rlwinm buf ra rs 0 0 27)))

(defun ppc-emit-zero-tail (buf pd ws)
  "ZERO the object PD (tagged) just allocated, past its header; R12 holds its
   byte size (16-aligned, >= 16) and VA has already been bumped past it.  The
   alloc zeroing contract: alloc-array / alloc-u8 / alloc-string did not zero,
   so a fresh vector read whatever a collection left in reused memory -- on
   68k's identical sites that gave the bignum kernel junk digits after the
   SECOND collection.  CTR counts, r12 becomes the cursor (PD is never r0 or
   r12), r0 is the zero DATA only (never a base or an ADDI source)."
  (let ((zl (mvm-make-label)))
    (ppc-emit-shift-right-arith-imm buf +ppc-scratch2+ +ppc-scratch2+ (if (= ws 8) 3 2))
    (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ -1)   ; words past the header
    (ppc-emit-mtctr buf +ppc-scratch2+)
    (ppc-emit-addi buf +ppc-scratch2+ pd (- ws +tag-object+))
    (ppc-emit-li buf +ppc-r0+ 0)
    (ppc-emit-label buf zl)
    (ppc-emit-store-word buf +ppc-r0+ +ppc-scratch2+ 0)
    (ppc-emit-addi buf +ppc-scratch2+ +ppc-scratch2+ ws)
    (ppc-emit-bc buf 16 0 zl)))                            ; bdnz

(defun ppc-emit-alloc-room (buf size)
  "IN PLACE: leave room for SIZE bytes at VA, or call the collector's slow path
   with the size in r12.  SIZE is a byte count, or (KIND . VREG) for a count in
   VREG: :WORDS untagged slots, :U8 a tagged byte count, :F32 a tagged lane
   count -- the sizes the arms compute.  Nothing moves, so this is safe in the
   middle of any instruction, and every allocation is exactly sized: a gap may
   be 16 bytes.  Clobbers r11/r12."
  (let ((ok (mvm-make-label)))
    (if (integerp size)
        (progn
          (if (<= size 32767)
              (ppc-emit-addi buf +ppc-r11+ +ppc-r19+ size)
              (progn (ppc-emit-li buf +ppc-r12+ size)
                     (ppc-emit-add buf +ppc-r11+ +ppc-r19+ +ppc-r12+)))
          (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r20+)
          (ppc-emit-ble buf ok)
          (ppc-emit-li buf +ppc-r12+ size))
        (let ((r +ppc-r12+))
          (ppc-load-vreg buf r (cdr size))
          (ecase (car size)
            (:words (ppc-emit-slli buf r r (ppc-log2-ws))
                    (ppc-emit-addi buf r r (+ (ppc-word-size) 15)))
            (:u8 (ppc-emit-shift-right-arith-imm buf r r 1)
                 (ppc-emit-addi buf r r (+ (ppc-word-size) 15)))
            (:f32 (ppc-emit-shift-right-arith-imm buf r r 1)
                  (ppc-emit-slli buf r r 2)
                  (ppc-emit-addi buf r r 19)))
          (ppc-emit-clear-low4 buf r r)
          ;; against the room left, so a size near 2^32 cannot wrap past VL
          (ppc-emit-subf buf +ppc-r11+ +ppc-r19+ +ppc-r20+)
          (ppc-emit-cmpl-word buf r +ppc-r11+)
          (ppc-emit-ble buf ok)))
    (ppc-emit-bl buf *ppc-gc-label*)
    (ppc-emit-label buf ok)))

(defun ppc-emit-alloc-mark (buf kind size)
  "Mark the allocation about to start at VA (r19): KIND 1 = object, 2 = cons.
   Hosted with a collector only.  Clobbers r11/r12, so it is emitted FIRST in
   every allocation arm, before either can hold an operand.  SIZE is what
   PPC-EMIT-ALLOC-ROOM takes; only the in-place collector asks for it (the
   copying one's room was made by the :GC-CHECK before)."
  (when *ppc-gc-label*
    (when *ppc-inplace-gc* (ppc-emit-alloc-room buf size))
    (ppc-emit-li buf +ppc-r12+ +ppc-gc-kind-bias+)
    (ppc-emit-srli buf +ppc-r11+ +ppc-r19+ 4)
    (ppc-emit-add buf +ppc-r12+ +ppc-r12+ +ppc-r11+)
    (ppc-emit-li buf +ppc-r11+ kind)
    (ppc-emit-stb buf +ppc-r11+ +ppc-r12+ 0)))

(defun ppc-emit-gc-check (buf)
  "Room while VA (r19) < VL (r20); else BL the collector (hosted) or trap.
   Nothing in place: each allocation asks for its own room."
  (when (and *ppc-gc-label* *ppc-inplace-gc*) (return-from ppc-emit-gc-check nil))
  (let ((ok-label (mvm-make-label)))
    (ppc-emit-cmpl-word buf +ppc-r19+ +ppc-r20+)
    (ppc-emit-blt buf ok-label)
    (if *ppc-gc-label*
        (ppc-emit-bl buf *ppc-gc-label*)
        (ppc-emit-tw buf 31 0 0))
    (ppc-emit-label buf ok-label)))

(defun ppc-emit-gc-check-bytes (buf)
  "The SIZE-AWARE check, for an allocation of r12 bytes (r11 is clobbered):
   room while VA + r12 < VL, else BL the collector and test again; still no
   room is a trap, never an overrun.  The plain check lets the allocation after
   it overshoot VL by its whole size, and VL is only the collector's margin
   (1 MB) below the conses it copied to the top of to-space: the bare Mac's
   3 MB desk framebuffer, allocated with VA within 3 MB of VL, was laid over
   live conses (lists ending in a raw 0, a hash table's pairs inside a plist,
   the collector's to-space overflow) -- whenever allocation volume put VA
   there, so any change of code size moved it."
  (if (null *ppc-gc-label*)
      (ppc-emit-gc-check buf)
      (let ((ok (mvm-make-label)) (slow (mvm-make-label)) (die (mvm-make-label)))
        (ppc-emit-add buf +ppc-r11+ +ppc-r19+ +ppc-r12+)
        (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r19+)          ; wrapped: no room
        (ppc-emit-blt buf slow)
        (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r20+)
        (ppc-emit-blt buf ok)
        (ppc-emit-label buf slow)
        (ppc-emit-bl buf *ppc-gc-label*)                     ; keeps r11/r12
        (ppc-emit-add buf +ppc-r11+ +ppc-r19+ +ppc-r12+)
        (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r19+)
        (ppc-emit-blt buf die)
        (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r20+)
        (ppc-emit-blt buf ok)
        ;; the collector's message and exit: a bare TW here was qemu's "Tried to
        ;; call a TRAP" or a SIGTRAP when fifteen peas outgrew a 128 MB heap
        (ppc-emit-label buf die)
        (if *ppc-exhausted-label*
            (ppc-emit-b buf *ppc-exhausted-label*)
            (ppc-emit-tw buf 31 0 0))
        (ppc-emit-label buf ok))))

(defun ppc-emit-die (buf message status)
  "write(2, MESSAGE) then exit(STATUS).  The text is stored on the stack a word
   at a time, so it needs no data section.  Does not return.  On the Mac: the
   message to the console, then a spin."
  (when *ppc-mac-mode*
    (dolist (c (map 'list #'char-code message))
      (when (= c 10) (ppc-emit-li buf +ppc-r11+ 13) (ppc-emit-mac-putc buf +ppc-r11+))
      (ppc-emit-li buf +ppc-r11+ c)
      (ppc-emit-mac-putc buf +ppc-r11+))
    (ppc-emit-li buf +ppc-r3+ status)
    (ppc-emit-word buf #x48000000)                     ; b .
    (return-from ppc-emit-die nil))
  (let* ((bytes (map 'list #'char-code message))
         (padded (append bytes (make-list (mod (- (length bytes)) 4) :initial-element 0)))
         (room (logand (+ (length padded) 31) (lognot 15))))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (- room))
    (loop for i from 0 below (length padded) by 4
          do (ppc-emit-li buf +ppc-r4+ (logior (ash (nth i padded) 24)
                                               (ash (nth (+ i 1) padded) 16)
                                               (ash (nth (+ i 2) padded) 8)
                                               (nth (+ i 3) padded)))
             (ppc-emit-stw buf +ppc-r4+ +ppc-r1+ (+ 16 i)))
    (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-write+)
    (ppc-emit-li buf +ppc-r3+ 2)
    (ppc-emit-addi buf +ppc-r4+ +ppc-r1+ 16)
    (ppc-emit-li buf +ppc-r5+ (length bytes))
    (ppc-emit-sc buf)
    (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-exit+)
    (ppc-emit-li buf +ppc-r3+ status)
    (ppc-emit-sc buf)))

;;; HARDWARE FAULTS, HOSTED (TRAP #x0520).  SIGSEGV / SIGBUS / SIGFPE / SIGILL
;;; longjmp into the innermost HANDLER-CASE, as on every other hosted port; with
;;; nothing armed, one line naming the fault and exit 70.  This port had no
;;; signal stub at all: TRAP #x0520 fell through to a real TW, and any fault
;;; was the kernel's SIGSEGV, caught or not.
;;;
;;; rt_sigaction (173) with the kernel's PowerPC struct { handler; flags;
;;; restorer; mask (8 bytes) } and SA_SIGINFO|SA_NODEFER.  The handler never
;;; returns, so it needs no restorer, and it unblocks the four signals itself
;;; (rt_sigprocmask, 174) -- qemu-user was measured keeping the signal blocked
;;; despite SA_NODEFER on riscv64, and the second fault then killed.
;;;
;;; SA_HANDLER IS THE STUB'S ADDRESS ON BOTH WIDTHS: the ppc64 image is ELFv2
;;; (e_flags 2), where a handler is code, not an ELFv1 { entry, TOC } descriptor.
(defconstant +ppc-linux-sys-rt-sigaction+ 173)
(defconstant +ppc-linux-sys-rt-sigprocmask+ 174)

(defun ppc-emit-uncaught-fault-report (buf)
  "Nothing armed at a hardware fault: name it from the recorded signal, exit 70."
  (ppc-emit-li buf +ppc-r12+ (ppc-pending-fault-addr))
  (ppc-emit-lwz buf +ppc-r11+ +ppc-r12+ 0)
  (dolist (k '((11 . "memory fault (SIGSEGV)") (7 . "bus error (SIGBUS)")
               (8 . "arithmetic fault (SIGFPE)") (4 . "illegal instruction (SIGILL)")))
    (let ((next (mvm-make-label)))
      (ppc-emit-cmpwi buf +ppc-r11+ (car k))
      (ppc-emit-bne buf next)
      (ppc-emit-die buf (format nil "~%modus: ~A with no handler armed; stopping.~%" (cdr k)) 70)
      (ppc-emit-label buf next)))
  (ppc-emit-die buf (format nil "~%modus: hardware fault with no handler armed; stopping.~%") 70))

(defun ppc-emit-install-signal-handlers (buf)
  (let ((stub (mvm-make-label)) (past (mvm-make-label))
        (ws (ppc-word-size))
        (saved (list +ppc-r3+ +ppc-r4+ +ppc-r5+ +ppc-r6+ +ppc-r7+ +ppc-r8+
                     +ppc-r9+ +ppc-r10+ +ppc-r11+ +ppc-r12+)))
    (ppc-emit-b buf past)
    ;; ---- the handler: r3 = signum (never returns) ----
    (ppc-emit-label buf stub)
    (ppc-emit-li buf +ppc-r12+ (ppc-pending-fault-addr))
    (ppc-emit-stw buf +ppc-r3+ +ppc-r12+ 0)
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -32)
    (ppc-emit-li buf +ppc-r0+ #x4C8)                    ; ILL|BUS|FPE|SEGV bits
    (if *ppc-64-bit*
        (ppc-emit-std buf +ppc-r0+ +ppc-r1+ 16)
        (progn (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 16)
               (ppc-emit-li buf +ppc-r0+ 0)
               (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 20)))
    (ppc-emit-li buf +ppc-r3+ 1)                        ; SIG_UNBLOCK
    (ppc-emit-addi buf +ppc-r4+ +ppc-r1+ 16)
    (ppc-emit-li buf +ppc-r5+ 0)
    (ppc-emit-li buf +ppc-r6+ 8)
    (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-rt-sigprocmask+)
    (ppc-emit-sc buf)
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 32)
    (ppc-emit-longjmp-body buf (lambda () (ppc-emit-uncaught-fault-report buf)))
    ;; ---- install ----
    (ppc-emit-label buf past)
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (- (* 16 ws)))
    (loop for r in saved for i from 0 do (ppc-emit-store-word buf r +ppc-r1+ (* i ws)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ -64)
    ;; r9 = the stub's address: bl .+4 ; mflr ; @ha/@l, as SETJMP's resume.
    (ppc-emit-word buf #x48000005)                      ; bl .+4
    (ppc-emit-mflr buf +ppc-r9+)
    (ppc-emit-addis buf +ppc-r9+ +ppc-r9+ 0)
    (ppc-emit-fixup buf stub :pcrel-ha)
    (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ 0)
    (ppc-emit-fixup buf stub :pcrel-lo)
    ;; struct sigaction at 16(r1): handler, flags, restorer, mask (8 bytes, 0)
    (ppc-emit-store-word buf +ppc-r9+ +ppc-r1+ 16)
    (ppc-emit-li buf +ppc-r0+ #x40000004)               ; SA_NODEFER|SA_SIGINFO
    (ppc-emit-store-word buf +ppc-r0+ +ppc-r1+ (+ 16 ws))
    (ppc-emit-li buf +ppc-r0+ 0)
    (ppc-emit-store-word buf +ppc-r0+ +ppc-r1+ (+ 16 (* 2 ws)))
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ (+ 16 (* 3 ws)))
    (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ (+ 20 (* 3 ws)))
    (dolist (sig '(11 7 8 4))
      (ppc-emit-li buf +ppc-r3+ sig)
      (ppc-emit-addi buf +ppc-r4+ +ppc-r1+ 16)
      (ppc-emit-li buf +ppc-r5+ 0)
      (ppc-emit-li buf +ppc-r6+ 8)
      (ppc-emit-li buf +ppc-r0+ +ppc-linux-sys-rt-sigaction+)
      (ppc-emit-sc buf))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 64)
    (loop for r in saved for i from 0 do (ppc-emit-load-word buf r +ppc-r1+ (* i ws)))
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (* 16 ws))))

(defun ppc-emit-kind-addr (buf dst addr)
  "DST = the kind-byte address of the granule at ADDR; K is in r16."
  (ppc-emit-srli buf dst addr 4)
  (ppc-emit-add buf dst dst +ppc-r16+))

(defun ppc-emit-object-size (buf dst hdr tmp)
  "DST = the byte size of the object whose header word is HDR, aligned to 16.
   A u8 vector (#x11) and a narrow string (#x13, a u8 vector with its subtag
   rewritten) are their byte count after a one-word header; everything
   else is (count + 1) words.  Mirrors every PPC allocation site.  Clobbers TMP."
  (let ((words (mvm-make-label)) (al (mvm-make-label)))
    ;; #x11 and #x13 differ in bit 1 alone: masked off, one compare is both
    (ppc-emit-andi-dot buf tmp hdr #xFD)
    (ppc-emit-cmpi-word buf tmp +subtag-u8-vector+)
    (ppc-emit-bne buf words)
    (ppc-emit-srli buf dst hdr 8)
    (ppc-emit-addi buf dst dst (ppc-word-size))
    (ppc-emit-b buf al)
    (ppc-emit-label buf words)
    (ppc-emit-srli buf dst hdr 8)
    (ppc-emit-addi buf dst dst 1)
    (ppc-emit-slli buf dst dst (ppc-log2-ws))
    (ppc-emit-label buf al)
    (ppc-emit-addi buf dst dst 15)
    (ppc-emit-clear-low4 buf dst dst)))

(defparameter *ppc-gc-leaf-subtags* '(#x10 #x11 #x12 #x13 #x14 #x16 #x31 #x60 #x64 #x65 #x66)
  "Objects whose payload holds no pointers: copied, never scanned.  #x31, the
   wide string, holds character codes only (gc.lisp %GC-LEAF-SUBTAG-P has it):
   scanning it read 11.7 MB of the Mac desk's 57 for nothing.")

(defun ppc-gc-frame-size ()
  "Back chain + LR + 32 register slots, rounded to 16."
  (logand (+ (* 34 (ppc-word-size)) 15) (lognot 15)))

(defun ppc-gc-reg-slot (r) (* (+ 2 r) (ppc-word-size)))

(defun ppc-emit-gc-roots (buf scan)
  "Call SCAN (r3 = slot address) on every root: the stack from r1 -- the
   collector's frame, with every register in it -- the low block, and the slots
   and parked threads below.  SCAN must keep r22..r27.  Clobbers r12, r22..r27."
  (let ((ws (ppc-word-size)))
    (flet ((lbl () (mvm-make-label))
           (here (l) (ppc-emit-label buf l))
           (root-range ()
             ;; for (r22 = r22; r22 < r23; r22 += ws) scan(r22)
             (let ((top (mvm-make-label)) (out (mvm-make-label)))
               (ppc-emit-label buf top)
               (ppc-emit-cmpl-word buf +ppc-r22+ +ppc-r23+)
               (ppc-emit-bge buf out)
               (ppc-emit-mr buf +ppc-r3+ +ppc-r22+)
               (ppc-emit-bl buf scan)
               (ppc-emit-addi buf +ppc-r22+ +ppc-r22+ ws)
               (ppc-emit-b buf top)
               (ppc-emit-label buf out)))
           (meta (reg) (ppc-emit-li buf reg +ppc-gc-meta+)))
      (meta +ppc-r24+)
      (ppc-emit-load-word buf +ppc-r14+ +ppc-r24+ #x00)          ; from_start
      ;; ---- roots: the stack from this frame, then the low block ----
      (ppc-emit-mr buf +ppc-r22+ +ppc-r1+)
      (ppc-emit-load-word buf +ppc-r23+ +ppc-r24+ #x18)          ; stack_base
      (root-range)
      (ppc-emit-li buf +ppc-r22+ #x10000000)
      ;; hosted, not the file code's pages (cstr, I/O, directory): bytes, and four of them can
      ;; name an object, which was kept, and moved -- the bytes rewritten.  A compiled file's
      ;; kept 74 of the 200 vectors test/room-census.lisp had dropped.
      (when (and *ppc-linux-mode* (not *ppc-mac-mode*) (= ws 4))
        (ppc-emit-li buf +ppc-r23+ #x10001000)
        (root-range)
        (ppc-emit-li buf +ppc-r22+ #x10004000))
      ;; the low block ends where the FIRST semispace starts: min(from, to).
      ;; TO_START FROM THE BLOCK, NOT r19: the stack roots have already copied
      ;; objects, so r19 is the to-space FREE pointer, and at every collection
      ;; whose to-space is the low semispace the range ran into the objects
      ;; just copied and scanned their payloads as roots (68k's identical bug
      ;; rewrote a bytecode word that spelled a live cons).
      ;; IN PLACE it ends where the card table's room starts.
      (if *ppc-inplace-gc*
       (ppc-emit-li buf +ppc-r23+ #x10028000)
       (let ((have (lbl)))
        (meta +ppc-r24+)
        (ppc-emit-load-word buf +ppc-r12+ +ppc-r24+ #x08)        ; to_start
        (ppc-emit-mr buf +ppc-r23+ +ppc-r14+)
        (ppc-emit-cmpl-word buf +ppc-r12+ +ppc-r23+)
        (ppc-emit-bge buf have)
        (ppc-emit-mr buf +ppc-r23+ +ppc-r12+)
        (here have)))
      (root-range)
      ;; ---- the CENV slot: a closure's caller stores its environment there and
      ;; the closure reads it in a LET* around its body, AFTER its lambda list is
      ;; processed -- so a GC in an &REST list's consing (or an &OPTIONAL
      ;; default's) came between the two.  The slot is outside the low block
      ;; (#x00900010), so it kept the moved environment's old address and the
      ;; closure read its variables out of whatever was copied there next:
      ;; "#<FUNCTION> is not of type NUMBER" once in ~20 secp256k1 keypairs on
      ;; the Mac.
      ;; Only where the low block does not hold it: compaction must see each
      ;; root ONCE (a second visit would move the new address).
      (unless (<= #x10000000 (ppc-cenv-addr) #x10000FFF)
        (ppc-emit-li buf +ppc-r22+ (ppc-cenv-addr))
        (ppc-emit-addi buf +ppc-r23+ +ppc-r22+ ws)
        (root-range))
      ;; ---- the LIVE handler frames in the extension (THE HANDLER-FRAME
      ;; STACK HAS NO SILENT CEILING): [ext, ext + (depth - cap) * frame-bytes).
      ;; Their r14..r18 are heap pointers a LONGJMP restores; the in-memory
      ;; frames are inside the low block just scanned.
      (let ((noext (lbl)))
        (ppc-emit-li buf +ppc-r12+ +ppc-hstack-ext-addr+)
        (ppc-emit-load-word buf +ppc-r22+ +ppc-r12+ 0)
        (ppc-emit-cmpi-word buf +ppc-r22+ 0)
        (ppc-emit-beq buf noext)
        (ppc-emit-li buf +ppc-r12+ (ppc-hdepth-addr))
        (ppc-emit-load-word buf +ppc-r23+ +ppc-r12+ 0)
        (ppc-emit-addi buf +ppc-r23+ +ppc-r23+ (- (ppc-hstack-max-depth)))
        (ppc-emit-cmpi-word buf +ppc-r23+ 0)
        (ppc-emit-ble buf noext)
        (ppc-emit-slli buf +ppc-r23+ +ppc-r23+ (ppc-hframe-log2))
        (ppc-emit-add buf +ppc-r23+ +ppc-r22+ +ppc-r23+)
        (root-range)
        (here noext))
      ;; ---- the PARKED THREADS (the bare Mac's cooperative threads, #x0560):
      ;; +PPC-CO-TABLE+ holds a count, then (save area, stack top) per parked
      ;; computation.  Each one's stack [saved r1, top), its save area (the
      ;; registers it will resume with, and its copy of the handler state) and
      ;; its live extension frames.  The running one is the stack above.
      ;; r25..r27 survive SCAN (it uses r3..r11).  Mac mode only: the hosted
      ;; ppc32 image has nothing mapped there.
      (when *ppc-mac-mode*
        (let ((top (lbl)) (out (lbl)) (noext (lbl))
              (hb +ppc-co-handler-base+))
          ;; only once the threads are on (their flag, +#xFF0): before CO-INIT the
          ;; table is whatever the page held (on real hardware, not zeros)
          (ppc-emit-li buf +ppc-r25+ +ppc-co-table+)
          (ppc-emit-lwz buf +ppc-r26+ +ppc-r25+ #xFF0)
          (ppc-emit-cmpi-word buf +ppc-r26+ 1)
          (ppc-emit-bne buf out)
          (ppc-emit-lwz buf +ppc-r26+ +ppc-r25+ 0)
          (ppc-emit-addi buf +ppc-r25+ +ppc-r25+ 4)
          (here top)
          (ppc-emit-cmpi-word buf +ppc-r26+ 0)
          (ppc-emit-ble buf out)
          (ppc-emit-lwz buf +ppc-r27+ +ppc-r25+ 0)                  ; the save area
          (ppc-emit-lwz buf +ppc-r22+ +ppc-r27+ 4)                  ; its r1
          (ppc-emit-lwz buf +ppc-r23+ +ppc-r25+ 4)                  ; its stack top
          (root-range)
          (ppc-emit-mr buf +ppc-r22+ +ppc-r27+)
          (ppc-emit-addi buf +ppc-r23+ +ppc-r27+ +ppc-co-save-bytes+)
          (root-range)
          (ppc-emit-lwz buf +ppc-r22+ +ppc-r27+ (+ 64 (- +ppc-hstack-ext-addr+ hb)))
          (ppc-emit-cmpi-word buf +ppc-r22+ 0)
          (ppc-emit-beq buf noext)
          (ppc-emit-lwz buf +ppc-r23+ +ppc-r27+ (+ 64 (- (ppc-hdepth-addr) hb)))
          (ppc-emit-addi buf +ppc-r23+ +ppc-r23+ (- (ppc-hstack-max-depth)))
          (ppc-emit-cmpi-word buf +ppc-r23+ 0)
          (ppc-emit-ble buf noext)
          (ppc-emit-slli buf +ppc-r23+ +ppc-r23+ (ppc-hframe-log2))
          (ppc-emit-add buf +ppc-r23+ +ppc-r22+ +ppc-r23+)
          (root-range)
          (here noext)
          (ppc-emit-addi buf +ppc-r25+ +ppc-r25+ 8)
          (ppc-emit-addi buf +ppc-r26+ +ppc-r26+ -1)
          (ppc-emit-b buf top)
          (here out))))))

(defun ppc-emit-gc-collector (buf)
  "Emit the hosted collector at *PPC-GC-LABEL*.  Entered by BL from :gc-check;
   every register is preserved except the new VA/VL it installs."
  (let* ((ws (ppc-word-size))
         (fs (ppc-gc-frame-size))
         (scan (mvm-make-label))
         (saved (remove +ppc-r1+ (loop for r from 0 to 31 collect r)))
         (restored (set-difference saved (list +ppc-r19+ +ppc-r20+))))
    (flet ((lbl () (mvm-make-label))
           (here (l) (ppc-emit-label buf l))
           (meta (reg) (ppc-emit-li buf reg +ppc-gc-meta+)))
      (here *ppc-gc-label*)
      ;; ---- frame: back chain, LR, every register but r1 ----
      (if *ppc-64-bit*
          (ppc-emit-word buf (ppc-ds-form 62 +ppc-r1+ +ppc-r1+ (logand (- fs) #xFFFC) 1))
          (ppc-emit-stwu buf +ppc-r1+ +ppc-r1+ (- fs)))
      (ppc-emit-store-word buf +ppc-r0+ +ppc-r1+ (ppc-gc-reg-slot 0))
      (ppc-emit-mflr buf +ppc-r0+)
      (ppc-emit-store-word buf +ppc-r0+ +ppc-r1+ ws)
      (dolist (r (remove +ppc-r0+ saved))
        (ppc-emit-store-word buf r +ppc-r1+ (ppc-gc-reg-slot r)))
      ;; ---- geometry, all of it read from memory ----
      (meta +ppc-r24+)
      (ppc-emit-load-word buf +ppc-r14+ +ppc-r24+ #x00)          ; from_start
      (ppc-emit-load-word buf +ppc-r12+ +ppc-r24+ #x10)          ; space_size
      (ppc-emit-add buf +ppc-r15+ +ppc-r14+ +ppc-r12+)           ; from_end
      (ppc-emit-load-word buf +ppc-r19+ +ppc-r24+ #x08)          ; object free = to_start
      (ppc-emit-add buf +ppc-r20+ +ppc-r19+ +ppc-r12+)           ; cons low = to_end
      (ppc-emit-li buf +ppc-r16+ +ppc-gc-kind-bias+)             ; K
      (ppc-emit-gc-roots buf scan)
      ;; ---- Cheney: r22 = object scan (up), r23 = cons scan (down) from to_end
      (meta +ppc-r24+)
      (ppc-emit-load-word buf +ppc-r22+ +ppc-r24+ #x08)
      (ppc-emit-load-word buf +ppc-r12+ +ppc-r24+ #x10)
      (ppc-emit-add buf +ppc-r23+ +ppc-r22+ +ppc-r12+)
      (let ((ch (lbl)) (obj (lbl)) (cons (lbl)) (cdone (lbl))
            (leaf (lbl)) (sl (lbl)) (tst-cons (lbl)))
        (here ch)
        (ppc-emit-cmpl-word buf +ppc-r22+ +ppc-r19+)
        (ppc-emit-bge buf tst-cons)
        (ppc-emit-b buf obj)
        (here tst-cons)
        (ppc-emit-cmpl-word buf +ppc-r20+ +ppc-r23+)
        (ppc-emit-blt buf cons)
        (ppc-emit-b buf cdone)
        ;; -- one object at r22 --
        (here obj)
        (ppc-emit-load-word buf +ppc-r4+ +ppc-r22+ 0)            ; header
        (ppc-emit-object-size buf +ppc-r5+ +ppc-r4+ +ppc-r6+)
        (ppc-emit-add buf +ppc-r25+ +ppc-r22+ +ppc-r5+)          ; next
        (ppc-emit-andi-dot buf +ppc-r6+ +ppc-r4+ #xFF)
        (dolist (st *ppc-gc-leaf-subtags*)
          (ppc-emit-cmpi-word buf +ppc-r6+ st)
          (ppc-emit-beq buf leaf))
        (ppc-emit-srli buf +ppc-r7+ +ppc-r4+ 8)                  ; count
        (ppc-emit-slli buf +ppc-r7+ +ppc-r7+ (ppc-log2-ws))
        (ppc-emit-add buf +ppc-r7+ +ppc-r7+ +ppc-r22+)
        (ppc-emit-addi buf +ppc-r24+ +ppc-r7+ ws)                ; slot end
        (ppc-emit-addi buf +ppc-r22+ +ppc-r22+ ws)
        (here sl)
        (ppc-emit-cmpl-word buf +ppc-r22+ +ppc-r24+)
        (ppc-emit-bge buf leaf)
        (ppc-emit-mr buf +ppc-r3+ +ppc-r22+)
        (ppc-emit-bl buf scan)
        (ppc-emit-addi buf +ppc-r22+ +ppc-r22+ ws)
        (ppc-emit-b buf sl)
        (here leaf)
        (ppc-emit-mr buf +ppc-r22+ +ppc-r25+)
        (ppc-emit-b buf ch)
        ;; -- one cons below r23 --
        (here cons)
        (ppc-emit-addi buf +ppc-r23+ +ppc-r23+ -16)
        (ppc-emit-mr buf +ppc-r3+ +ppc-r23+)
        (ppc-emit-bl buf scan)
        (ppc-emit-addi buf +ppc-r3+ +ppc-r23+ ws)
        (ppc-emit-bl buf scan)
        (ppc-emit-b buf ch)
        (here cdone))
      ;; ---- clear the kind bytes of the evacuated semispace [r14, r15) ----
      (let ((zl (lbl)) (zd (lbl)))
        (ppc-emit-kind-addr buf +ppc-r7+ +ppc-r14+)
        (ppc-emit-kind-addr buf +ppc-r8+ +ppc-r15+)
        (ppc-emit-li buf +ppc-r9+ 0)
        (here zl)
        (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r8+)
        (ppc-emit-bge buf zd)
        (ppc-emit-stw buf +ppc-r9+ +ppc-r7+ 0)
        (ppc-emit-addi buf +ppc-r7+ +ppc-r7+ 4)
        (ppc-emit-b buf zl)
        (here zd))
      ;; ---- swap the semispaces, count the collection ----
      (meta +ppc-r24+)
      (ppc-emit-load-word buf +ppc-r7+ +ppc-r24+ #x08)
      (ppc-emit-store-word buf +ppc-r7+ +ppc-r24+ #x00)          ; from = old to
      (ppc-emit-store-word buf +ppc-r14+ +ppc-r24+ #x08)         ; to = old from
      (ppc-emit-load-word buf +ppc-r7+ +ppc-r24+ #x20)
      (ppc-emit-addi buf +ppc-r7+ +ppc-r7+ 1)
      (ppc-emit-store-word buf +ppc-r7+ +ppc-r24+ #x20)
      ;; ---- VA = object free (already r19), VL = cons low - margin ----
      (let ((exhausted (lbl)))
        ;; margin = min(1 MB, space_size / 4), 16-aligned -- the stub's rule
        (let ((small (lbl)))
          (ppc-emit-load-word buf +ppc-r7+ +ppc-r24+ #x10)
          (ppc-emit-srli buf +ppc-r7+ +ppc-r7+ 2)
          (ppc-emit-clear-low4 buf +ppc-r7+ +ppc-r7+)
          (ppc-emit-li buf +ppc-r8+ +ppc-gc-margin-max+)
          (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r8+)
          (ppc-emit-ble buf small)
          (ppc-emit-mr buf +ppc-r7+ +ppc-r8+)
          (here small))
        (ppc-emit-subf buf +ppc-r20+ +ppc-r7+ +ppc-r20+)         ; r20 -= margin
        (ppc-emit-cmpl-word buf +ppc-r19+ +ppc-r20+)
        (ppc-emit-bge buf exhausted)
        (ppc-emit-load-word buf +ppc-r0+ +ppc-r1+ ws)
        (ppc-emit-mtlr buf +ppc-r0+)
        (dolist (r restored)
          (ppc-emit-load-word buf r +ppc-r1+ (ppc-gc-reg-slot r)))
        (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ fs)
        (ppc-emit-blr buf)
        (here exhausted)
        (when *ppc-exhausted-label* (here *ppc-exhausted-label*))
        (ppc-emit-die buf (format nil "modus: heap exhausted (raise --dynamic-space-size)~%") 3))
      ;; ================= SCAN (r3 = slot address) =================
      (let ((ret (lbl)) (isptr (lbl)) (kobj (lbl)) (kok (lbl)) (notfwd (lbl))
            (obj (lbl)) (ovf (lbl)) (cl (lbl)))
        (here scan)
        (ppc-emit-load-word buf +ppc-r4+ +ppc-r3+ 0)
        (ppc-emit-andi-dot buf +ppc-r5+ +ppc-r4+ 15)              ; tag
        (ppc-emit-cmpi-word buf +ppc-r5+ 1)
        (ppc-emit-beq buf isptr)
        (ppc-emit-cmpi-word buf +ppc-r5+ 9)
        (ppc-emit-bne buf ret)
        (here isptr)
        (ppc-emit-clear-low4 buf +ppc-r6+ +ppc-r4+)               ; address
        (ppc-emit-cmpl-word buf +ppc-r6+ +ppc-r14+)
        (ppc-emit-blt buf ret)
        (ppc-emit-cmpl-word buf +ppc-r6+ +ppc-r15+)
        (ppc-emit-bge buf ret)
        ;; a real start of the right kind, or not a root at all
        (ppc-emit-kind-addr buf +ppc-r7+ +ppc-r6+)
        (ppc-emit-lbz buf +ppc-r7+ +ppc-r7+ 0)
        (ppc-emit-cmpi-word buf +ppc-r5+ 1)
        (ppc-emit-bne buf kobj)
        (ppc-emit-cmpi-word buf +ppc-r7+ 2)
        (ppc-emit-bne buf ret)
        (ppc-emit-b buf kok)
        (here kobj)
        (ppc-emit-cmpi-word buf +ppc-r7+ 1)
        (ppc-emit-bne buf ret)
        (here kok)
        (ppc-emit-load-word buf +ppc-r8+ +ppc-r6+ 0)              ; first word
        (ppc-emit-andi-dot buf +ppc-r9+ +ppc-r8+ 15)
        (ppc-emit-cmpi-word buf +ppc-r9+ 15)
        (ppc-emit-bne buf notfwd)
        ;; already forwarded: (fwd & ~15) | tag
        (ppc-emit-clear-low4 buf +ppc-r8+ +ppc-r8+)
        (ppc-emit-or buf +ppc-r8+ +ppc-r8+ +ppc-r5+)
        (ppc-emit-store-word buf +ppc-r8+ +ppc-r3+ 0)
        (ppc-emit-blr buf)
        (here notfwd)
        (ppc-emit-cmpi-word buf +ppc-r5+ 1)
        (ppc-emit-bne buf obj)
        ;; -- cons: 16 bytes down from r20 --
        (ppc-emit-addi buf +ppc-r20+ +ppc-r20+ -16)
        (ppc-emit-cmpl-word buf +ppc-r20+ +ppc-r19+)
        (ppc-emit-blt buf ovf)
        (ppc-emit-store-word buf +ppc-r8+ +ppc-r20+ 0)            ; car
        (ppc-emit-load-word buf +ppc-r9+ +ppc-r6+ ws)
        (ppc-emit-store-word buf +ppc-r9+ +ppc-r20+ ws)           ; cdr
        (ppc-emit-ori buf +ppc-r9+ +ppc-r20+ 15)
        (ppc-emit-store-word buf +ppc-r9+ +ppc-r6+ 0)             ; forward
        (ppc-emit-ori buf +ppc-r9+ +ppc-r20+ 1)
        (ppc-emit-store-word buf +ppc-r9+ +ppc-r3+ 0)             ; update slot
        (ppc-emit-kind-addr buf +ppc-r9+ +ppc-r20+)
        (ppc-emit-li buf +ppc-r10+ 2)
        (ppc-emit-stb buf +ppc-r10+ +ppc-r9+ 0)
        (ppc-emit-blr buf)
        ;; -- object: header in r8, old base in r6 --
        (here obj)
        (ppc-emit-object-size buf +ppc-r9+ +ppc-r8+ +ppc-r10+)
        ;; a header whose object cannot lie inside from-space is a false root
        (ppc-emit-add buf +ppc-r10+ +ppc-r6+ +ppc-r9+)
        (ppc-emit-cmpl-word buf +ppc-r10+ +ppc-r15+)
        (ppc-emit-bgt buf ret)
        (ppc-emit-cmpl-word buf +ppc-r10+ +ppc-r6+)
        (ppc-emit-blt buf ret)                                    ; wrapped
        ;; room below the cons frontier, else to-space overflow
        (ppc-emit-add buf +ppc-r11+ +ppc-r19+ +ppc-r9+)
        (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r20+)
        (ppc-emit-bgt buf ovf)
        (ppc-emit-mr buf +ppc-r7+ +ppc-r19+)                      ; new base
        (ppc-emit-mr buf +ppc-r11+ +ppc-r6+)
        (here cl)
        (ppc-emit-load-word buf +ppc-r4+ +ppc-r11+ 0)
        (ppc-emit-store-word buf +ppc-r4+ +ppc-r19+ 0)
        (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ ws)
        (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ ws)
        (ppc-emit-cmpl-word buf +ppc-r11+ +ppc-r10+)
        (ppc-emit-blt buf cl)
        (ppc-emit-ori buf +ppc-r4+ +ppc-r7+ 15)
        (ppc-emit-store-word buf +ppc-r4+ +ppc-r6+ 0)             ; forward
        (ppc-emit-ori buf +ppc-r4+ +ppc-r7+ 9)
        (ppc-emit-store-word buf +ppc-r4+ +ppc-r3+ 0)             ; update slot
        (ppc-emit-kind-addr buf +ppc-r4+ +ppc-r7+)
        (ppc-emit-li buf +ppc-r10+ 1)
        (ppc-emit-stb buf +ppc-r10+ +ppc-r4+ 0)
        (here ret)
        (ppc-emit-blr buf)
        (here ovf)
        (ppc-emit-die buf (format nil "modus: collector to-space overflow~%") 3)))))

;;; ============================================================
;;; THE IN-PLACE COLLECTOR (*PPC-INPLACE-GC*)
;;; ============================================================
;;; One undivided heap; nothing ever moves.  The copying collector keeps half
;;; the heap empty and copies everything live at every collection.
;;;
;;; ALLOCATION bumps VA to VL inside a GAP, a run of free granules.  Each
;;; allocation asks for exactly its own size (PPC-EMIT-ALLOC-ROOM), so a gap
;;; can be 16 bytes, and calls here when the gap is short.
;;; MARKING sets bit #x80 of the KIND BYTE the allocator already writes for
;;; every granule that starts something, from the copying collector's roots
;;; (PPC-EMIT-GC-ROOTS).
;;; SWEEPING IS LAZY, a gap at a time from a cursor: marked granules lose the
;;; mark and are stepped over by size, unmarked kinds are zeroed.  So the pause
;;; is the marking alone, and by the next collection every mark is gone.
;;; BIG REQUESTS (over 512 bytes) look ahead of the cursor for a run that fits
;;; and take its TOP, so a short gap is not thrown away for them; the small gap
;;; is STASHED meanwhile and comes back at the next call.  An object placed
;;; ahead of the cursor is marked then, or the sweep would free it.
;;; THE MARK STACK is bounded.  A child there is no room for is deferred: marked
;;; and given bit #x40, and the kind map is searched for those afterwards.  Its
;;; entries: a tagged pointer (a cdr still to do; low 3 bits 1), or a slot
;;; cursor under its end (an object still being scanned; word-aligned).
;;;
;;; COMPACTION is the fallback: when a fresh collection leaves no run that fits
;;; (24 MB free in 200,000 gaps, none over 8 KB, was measured), or on request
;;; (word 11), the live objects slide down over the gaps, in order, in place.
;;; Bit #x20 marks every live granule; a table with one address per 512 bytes of
;;; heap -- the mark stack's memory, idle by then -- holds where each block's
;;; first live granule goes, so a pointer's new address is that plus the live
;;; granules before it in its block.  Roots are rewritten as the copying
;;; collector rewrites them, so each must be visited ONCE.
;;;
;;; A FORCED collection (%GC-COLLECT-HERE lowers VL to VA) shows as VL not
;;; being the gap's end.
;;;
;;; Registers: r14 heap start, r15 heap size, r16 K, r28 the block below,
;;; r13 bytes wanted, r2 forced, r29 live bytes, r17/r18/r21 mark stack
;;; pointer/base/end, r30/r31 the scanned object's cursor/end; r22..r27 are the
;;; root scan's.
(defconstant +ppc-igc-cursor+    1)     ; swept below, not yet above
(defconstant +ppc-igc-hint+      2)     ; where the last big search ended
(defconstant +ppc-igc-stash-va+  3)     ; the small gap set aside, or 0
(defconstant +ppc-igc-stash-vl+  4)
(defconstant +ppc-igc-stash-obj+ 5)     ; the big object it was set aside for
(defconstant +ppc-igc-ms-base+   6)
(defconstant +ppc-igc-ms-end+    7)
(defconstant +ppc-igc-live+      8)     ; bytes the last marking found
(defconstant +ppc-igc-deferred+  9)     ; the mark stack overflowed
(defconstant +ppc-igc-done+     10)     ; this call has collected: 1 the new, 2 all, 3 and slid
(defconstant +ppc-igc-request+  11)     ; the next collection: 1 compacts, 2 is minor
(defconstant +ppc-igc-limit+    12)     ; with this much alive the next is full
(defconstant +ppc-igc-dense+    13)     ; below, no gap, and all of it old
(defconstant +ppc-igc-high+     14)     ; from here up nothing was ever allocated
(defconstant +ppc-igc-old-end+  15)     ; HIGH at the last marking: nothing old from here up
(defconstant +ppc-igc-over-at+  16)     ; the object the card scan last found lying over a
(defconstant +ppc-igc-over-end+ 17)     ;   card's first byte, and its end
(defconstant +ppc-igc-slides+   18)     ; times the heap was slid: objects moved (prelude.lisp %HT-ADDR-EPOCH)
(defconstant +ppc-igc-run-end+  19)     ; the run the last big object came off still ends here
(defconstant +ppc-igc-big+ 512)

(defun ppc-emit-inplace-stack-bytes (buf dst size)
  "DST = the mark stack's bytes for a heap of SIZE (another register)."
  ;; heap / 128, in 64 KB steps, UP: rounded down, a heap above 8 MB that is no multiple of 8 MB
  ;; had a table too short for its end, and compacting it wrote past the mapping
  (ppc-emit-li buf dst #x7FFFFF)
  (ppc-emit-add buf dst dst size)
  (ppc-emit-srli buf dst dst (+ 16 7))
  (ppc-emit-slli buf dst dst 16))

(defun ppc-inplace-stack-bytes (size)
  "PPC-EMIT-INPLACE-STACK-BYTES of a SIZE known here."
  (ash (ceiling size #x800000) 16))

(defun ppc-emit-inplace-init (buf size &optional stack-at)
  "The entry stub's part: no gap yet (VL = VA), and nothing allocated above.
   SIZE: the register with the heap's bytes, the mark stack lying past the kind map; or, with STACK-AT, the mark stack's address, the number of
   bytes it is for.  Clobbers r11/r12, and r0."
  (flet ((put (r i) (ppc-emit-store-word buf r +ppc-r11+ (* i (ppc-word-size)))))
    (ppc-emit-li buf +ppc-r11+ +ppc-igc-block+)
    (ppc-emit-mr buf +ppc-r20+ +ppc-r19+)
    (put +ppc-r19+ +ppc-igc-gap-end+)
    (put +ppc-r19+ +ppc-igc-cursor+)
    (put +ppc-r19+ +ppc-igc-hint+)
    (put +ppc-r19+ +ppc-igc-run-end+)
    (put +ppc-r19+ +ppc-igc-high+)
    (put +ppc-r19+ +ppc-igc-old-end+)
    (ppc-emit-li buf +ppc-r12+ 0)
    (put +ppc-r12+ +ppc-igc-stash-va+)
    (put +ppc-r12+ +ppc-igc-live+)
    (put +ppc-r12+ +ppc-igc-limit+)                ; the first collection is full
    (put +ppc-r19+ +ppc-igc-dense+)
    (cond (stack-at
           (ppc-emit-li buf +ppc-r12+ stack-at)
           (put +ppc-r12+ +ppc-igc-ms-base+)
           (ppc-emit-li buf +ppc-r12+ (+ stack-at (ppc-inplace-stack-bytes size))))
          (t
           (ppc-emit-li buf +ppc-r12+ +ppc-gc-kind-map+)
           (ppc-emit-srli buf +ppc-r0+ size 4)
           (ppc-emit-add buf +ppc-r12+ +ppc-r12+ +ppc-r0+)
           (put +ppc-r12+ +ppc-igc-ms-base+)
           (ppc-emit-inplace-stack-bytes buf +ppc-r0+ size)
           (ppc-emit-add buf +ppc-r12+ +ppc-r12+ +ppc-r0+)))
    (put +ppc-r12+ +ppc-igc-ms-end+)
    (ppc-emit-li buf +ppc-r12+ 0)
    (put +ppc-r12+ +ppc-igc-request+)))

(defun ppc-emit-inplace-collector (buf)
  "Emit the in-place collector at *PPC-GC-LABEL*.  Entered by BL with the bytes
   wanted in r12; returns with [VA, VL) at least that, every other register as
   it was, or does not return."
  (let* ((ws (ppc-word-size))
         (fs (ppc-gc-frame-size))
         (saved (remove +ppc-r1+ (loop for r from 0 to 31 collect r)))
         (restored (set-difference saved (list +ppc-r19+ +ppc-r20+)))
         (r0 0) (r2 2) (r3 3) (r4 4) (r5 5) (r6 6) (r7 7) (r8 8) (r9 9) (r10 10) (r11 11)
         (r12 12) (r13 13) (r14 14) (r15 15) (r16 16) (r17 17) (r18 18) (r19 19) (r20 20)
         (r21 21) (r22 22) (r23 23) (r24 24) (r25 25) (r26 26) (r27 27) (r28 28) (r29 29) (r30 30) (r31 31)
         (scan (mvm-make-label)) (trace (mvm-make-label))
         (sweep (mvm-make-label)) (measure (mvm-make-label))
         (mark-all (mvm-make-label)) (moved (mvm-make-label)))
    (labels ((lbl () (mvm-make-label))
             (here (l) (ppc-emit-label buf l))
             (ld (r i) (ppc-emit-load-word buf r r28 (* i ws)))
             (put (r i) (ppc-emit-store-word buf r r28 (* i ws)))
             (li (r v) (ppc-emit-li buf r v))
             (mr (a b) (ppc-emit-mr buf a b))
             (cmpl (a b) (ppc-emit-cmpl-word buf a b))
             (cmpi (a v) (ppc-emit-cmpi-word buf a v))
             (check (x fail)
               ;; X names an unmarked start of its own tag's kind -> r5 its
               ;; address, r6 its kind byte's, r7 the kind; or to FAIL
               (let ((p (lbl)) (o (lbl)) (ok (lbl)))
                 (ppc-emit-andi-dot buf r4 x 15)
                 (cmpi r4 1)
                 (ppc-emit-beq buf p)
                 (cmpi r4 9)
                 (ppc-emit-bne buf fail)
                 (here p)
                 (ppc-emit-clear-low4 buf r5 x)
                 (ppc-emit-subf buf r8 r14 r5)
                 (cmpl r8 r15)
                 (ppc-emit-bge buf fail)
                 (ppc-emit-kind-addr buf r6 r5)
                 (ppc-emit-lbz buf r7 r6 0)
                 (cmpi r4 1)
                 (ppc-emit-bne buf o)
                 (cmpi r7 2)
                 (ppc-emit-bne buf fail)
                 (ppc-emit-b buf ok)
                 (here o)
                 (cmpi r7 1)
                 (ppc-emit-bne buf fail)
                 (here ok)))
             (mark (bits)
               (ppc-emit-ori buf r8 r7 bits)
               (ppc-emit-stb buf r8 r6 0))
             (block-start (a dst no)
               ;; DST = the table entry of the block starting at A, or to NO
               (ppc-emit-subf buf dst r14 a)
               (ppc-emit-andi-dot buf r10 dst #x1F0)
               (ppc-emit-bne buf no)
               (ppc-emit-srli buf dst dst (- 9 (ppc-log2-ws)))
               (ppc-emit-add buf dst dst r18))
             (limit ()
               ;; half way from what is alive (r29) to a full heap
               (ppc-emit-subf buf r4 r29 r15)
               (ppc-emit-srli buf r4 r4 1)
               (ppc-emit-add buf r4 r4 r29)
               (put r4 +ppc-igc-limit+))
             (card (dst a)
               ;; the address of the card of heap address A
               (ppc-emit-addis buf dst a (- (ash #x10000000 -16)))
               (ppc-emit-srli buf dst dst 9)
               (ppc-emit-addis buf dst dst (ash +ppc-card-base+ -16)))
             (olds (from to)
               ;; the cards of [FROM, TO) hold what is kept.  Clobbers r25, r26, r5
               (let ((next (lbl)) (none (lbl)))
                 (cmpl from to)
                 (ppc-emit-bge buf none)
                 (card r25 from)
                 (ppc-emit-addis buf r25 r25 (ash +ppc-card-bytes+ -16))
                 (ppc-emit-addi buf r26 to -1)
                 (card r26 r26)
                 (ppc-emit-addis buf r26 r26 (ash +ppc-card-bytes+ -16))
                 (li r5 1)
                 (here next)
                 (ppc-emit-stb buf r5 r25 0)
                 (ppc-emit-addi buf r25 r25 1)
                 (cmpl r25 r26)
                 (ppc-emit-ble buf next)
                 (here none)))
             (unolds (from to)
               ;; the cards wholly inside [FROM, TO) hold nothing kept.  Clobbers r25, r26, r5
               (let ((next (lbl)) (none (lbl)))
                 (ppc-emit-addi buf r25 from 511)
                 (card r25 r25)
                 (ppc-emit-addis buf r25 r25 (ash +ppc-card-bytes+ -16))
                 (card r26 to)
                 (ppc-emit-addis buf r26 r26 (ash +ppc-card-bytes+ -16))
                 (li r5 0)
                 (here next)
                 (cmpl r25 r26)
                 (ppc-emit-bge buf none)
                 (ppc-emit-stb buf r5 r25 0)
                 (ppc-emit-addi buf r25 r25 1)
                 (ppc-emit-b buf next)
                 (here none)))
             (defer ()
               (mark #xC0)
               (li r8 1)
               (put r8 +ppc-igc-deferred+))
             (finder (entry destructive)
               ;; from r22: the next run of r23 bytes or more -> r3 its start
               ;; (0 none), r4 = r22 its end.  DESTRUCTIVE sweeps as it goes.
               ;; A run ends 256 KB past what is asked, at a card's start, whatever
               ;; lies behind it, so that no one request walks the free heap: after a
               ;; collection of a 220 MB heap that was 9 MB of kind bytes, 60 ms on a
               ;; G4, on top of the collection's own 75.
               (let ((top (lbl)) (run (lbl)) (cons (lbl)) (none (lbl)) (high (lbl))
                     (rl (lbl)) (byte (lbl)) (rend (lbl)) (fresh (lbl)))
                 (here entry)
                 (ld r10 +ppc-igc-high+)
                 (ppc-emit-kind-addr buf r11 r10)
                 (li r12 #x98989898)
                 (when (and destructive *ppc-gen-gc*) (mr r24 r22))   ; r24: what is kept, from
                 (here top)
                 (cmpl r22 r10)
                 (ppc-emit-bge buf high)
                 (ppc-emit-kind-addr buf r7 r22)
                 (ppc-emit-lbz buf r8 r7 0)
                 (ppc-emit-andi-dot buf r9 r8 #x98)
                 (ppc-emit-beq buf run)
                 (ppc-emit-andi-dot buf r9 r8 3)
                 (when destructive
                   ;; kept: old from now on -- but what was made ahead of the
                   ;; sweep (#x08) is new
                   (cond (*ppc-gen-gc*
                          (ppc-emit-rlwinm buf r6 r8 1 27 27)
                          (ppc-emit-xori buf r6 r6 #x10)
                          (ppc-emit-or buf r6 r6 r9)
                          (ppc-emit-stb buf r6 r7 0))
                         (t (ppc-emit-stb buf r9 r7 0))))
                 (cmpi r9 2)
                 (ppc-emit-beq buf cons)
                 (ppc-emit-load-word buf r8 r22 0)
                 (ppc-emit-object-size buf r5 r8 r6)
                 (ppc-emit-add buf r22 r22 r5)
                 (ppc-emit-b buf top)
                 (here cons)
                 (ppc-emit-addi buf r22 r22 16)
                 (ppc-emit-b buf top)
                 (here run)
                 (mr r3 r22)
                 (when (and destructive *ppc-gen-gc*) (olds r24 r3))
                 (ppc-emit-srli buf r9 r23 4)
                 (ppc-emit-addi buf r9 r9 #x4000)
                 (ppc-emit-add buf r9 r9 r7)
                 (ppc-emit-rlwinm buf r0 r9 0 0 26)     ; where it ends at the latest
                 (li r9 0)
                 (here rl)
                 (cmpl r7 r11)
                 (ppc-emit-bge buf fresh)
                 (cmpl r7 r0)
                 (ppc-emit-bge buf rend)
                 (ppc-emit-andi-dot buf r8 r7 3)
                 (ppc-emit-bne buf byte)
                 (ppc-emit-lwz buf r8 r7 0)
                 (ppc-emit-and buf r8 r8 r12)
                 (cmpi r8 0)
                 (ppc-emit-bne buf byte)
                 (when destructive (ppc-emit-stw buf r9 r7 0))
                 (ppc-emit-addi buf r7 r7 4)
                 (ppc-emit-b buf rl)
                 (here byte)
                 (ppc-emit-lbz buf r8 r7 0)
                 (ppc-emit-andi-dot buf r8 r8 #x98)
                 (ppc-emit-bne buf rend)
                 (when destructive (ppc-emit-stb buf r9 r7 0))
                 (ppc-emit-addi buf r7 r7 1)
                 (ppc-emit-b buf rl)
                 (here rend)
                 (ppc-emit-subf buf r8 r16 r7)
                 (ppc-emit-slli buf r22 r8 4)
                 (mr r4 r22)
                 (when (and destructive *ppc-gen-gc*)
                   (unolds r3 r4)
                   (mr r24 r4))
                 (ppc-emit-subf buf r8 r3 r4)
                 (cmpl r8 r23)
                 (ppc-emit-blt buf top)
                 (ppc-emit-blr buf)
                 (here high)
                 (mr r3 r22)
                 (when (and destructive *ppc-gen-gc*) (olds r24 r3))
                 (here fresh)
                 (when (and destructive *ppc-gen-gc*) (unolds r3 r10))
                 (ppc-emit-add buf r4 r14 r15)
                 (ppc-emit-subf buf r8 r3 r4)
                 (cmpl r8 r23)
                 (ppc-emit-blt buf none)
                 (ppc-emit-add buf r5 r3 r23)
                 (ppc-emit-addis buf r5 r5 4)
                 (let ((last (lbl)))
                   (cmpl r5 r4)
                   (ppc-emit-bge buf last)
                   (mr r4 r5)
                   (here last))
                 ;; a run found below it can end below it: it never comes down
                 (let ((up (lbl)))
                   (cmpl r4 r10)
                   (ppc-emit-bge buf up)
                   (mr r4 r10)
                   (here up))
                 (put r4 +ppc-igc-high+)
                 (mr r22 r4)
                 (ppc-emit-blr buf)
                 (here none)
                 (li r3 0)
                 (ppc-emit-blr buf))))
      (here *ppc-gc-label*)
      ;; ---- frame: back chain, LR, every register but r1 (a root window) ----
      (if *ppc-64-bit*
          (ppc-emit-word buf (ppc-ds-form 62 +ppc-r1+ +ppc-r1+ (logand (- fs) #xFFFC) 1))
          (ppc-emit-stwu buf +ppc-r1+ +ppc-r1+ (- fs)))
      (ppc-emit-store-word buf r0 +ppc-r1+ (ppc-gc-reg-slot 0))
      (ppc-emit-mflr buf r0)
      (ppc-emit-store-word buf r0 +ppc-r1+ ws)
      (dolist (r (remove 0 saved))
        (ppc-emit-store-word buf r +ppc-r1+ (ppc-gc-reg-slot r)))
      (li r24 +ppc-gc-meta+)
      (li r28 +ppc-igc-block+)
      (ppc-emit-load-word buf r14 r24 #x00)
      (ppc-emit-load-word buf r15 r24 #x10)
      (li r16 +ppc-gc-kind-bias+)
      (ppc-emit-addi buf r13 r12 15)
      (ppc-emit-clear-low4 buf r13 r13)
      (let ((unforced (lbl)) (unstashed (lbl)) (below (lbl)) (collect (lbl)) (retry (lbl))
            (big (lbl)) (none (lbl)) (done (lbl)) (exhausted (lbl)) (take (lbl))
            (compact (lbl)) (minor (lbl)) (major (lbl)) (go (lbl)) (enough (lbl)) (slide (lbl)))
        (li r2 0)
        (put r2 +ppc-igc-done+)
        (ld r4 +ppc-igc-gap-end+)
        (cmpl r20 r4)
        (ppc-emit-beq buf unforced)
        (li r2 1)
        (here unforced)
        ;; ---- the small gap set aside for a big object comes back ----
        (ld r5 +ppc-igc-stash-va+)
        (cmpi r5 0)
        (ppc-emit-beq buf unstashed)
        (ld r6 +ppc-igc-stash-obj+)
        (ld r7 +ppc-igc-cursor+)
        (cmpl r6 r7)
        (ppc-emit-blt buf below)
        (ppc-emit-kind-addr buf r8 r6)
        (ppc-emit-lbz buf r9 r8 0)
        (cmpi r9 0)
        (ppc-emit-beq buf below)                 ; never made (a fault unwound it)
        (ppc-emit-ori buf r9 r9 #x08)
        (ppc-emit-stb buf r9 r8 0)
        (here below)
        (mr r19 r5)
        (ld r20 +ppc-igc-stash-vl+)
        (put r20 +ppc-igc-gap-end+)
        (li r5 0)
        (put r5 +ppc-igc-stash-va+)
        (here unstashed)
        (cmpi r2 0)
        (ppc-emit-bne buf collect)
        ;; ---- room? ----
        (here retry)
        (ppc-emit-subf buf r4 r19 r20)
        (cmpl r13 r4)
        (ppc-emit-ble buf done)
        (li r4 +ppc-igc-big+)
        (cmpl r13 r4)
        (ppc-emit-bgt buf big)
        ;; ---- small: sweep to the next gap that fits ----
        (ld r22 +ppc-igc-cursor+)
        (mr r23 r13)
        (ppc-emit-bl buf sweep)
        (put r22 +ppc-igc-cursor+)
        (cmpi r3 0)
        (ppc-emit-beq buf none)
        (mr r19 r3)
        (mr r20 r4)
        (put r20 +ppc-igc-gap-end+)
        (ppc-emit-b buf done)
        ;; ---- big: a run ahead of the cursor, from the hint, then from the
        ;; cursor; its top becomes the gap ----
        (here big)
        (ld r22 +ppc-igc-hint+)
        (ld r24 +ppc-igc-cursor+)
        (mr r23 r13)
        (let ((from-hint (lbl)))
          (cmpl r22 r24)
          (ppc-emit-bgt buf from-hint)
          (mr r22 r24)
          (here from-hint))
        ;; What is left of the run the last one came off, [r22, RUN-END), if it fits: MEASURE
        ;; would find that same run, but by walking all of it -- to the end of the heap, after
        ;; a collection that left the top free, for every single object (6 s for 4 MB of
        ;; 1000-word arrays).
        (let ((walk (lbl)))
          (ld r4 +ppc-igc-run-end+)
          (cmpl r4 r22)
          (ppc-emit-ble buf walk)
          (ppc-emit-subf buf r8 r22 r4)
          (cmpl r8 r23)
          (ppc-emit-blt buf walk)
          (mr r3 r22)
          (ppc-emit-b buf take)
          (here walk))
        (ppc-emit-bl buf measure)
        (cmpi r3 0)
        (ppc-emit-bne buf take)
        (mr r22 r24)
        (ppc-emit-bl buf measure)
        (cmpi r3 0)
        (ppc-emit-beq buf none)
        (here take)
        (put r3 +ppc-igc-hint+)
        (put r19 +ppc-igc-stash-va+)
        (put r20 +ppc-igc-stash-vl+)
        (mr r20 r4)
        (ppc-emit-subf buf r19 r13 r4)
        (put r19 +ppc-igc-stash-obj+)
        (put r19 +ppc-igc-run-end+)
        (put r20 +ppc-igc-gap-end+)
        (let ((top (lbl)) (byte (lbl)) (next (lbl)))   ; the dead starts under it
          (ppc-emit-kind-addr buf r7 r19)
          (ppc-emit-kind-addr buf r8 r20)
          (li r9 0)
          (here top)
          (ppc-emit-andi-dot buf r5 r7 3)
          (ppc-emit-bne buf byte)
          (ppc-emit-addi buf r6 r7 4)
          (cmpl r6 r8)
          (ppc-emit-bgt buf byte)
          (ppc-emit-stw buf r9 r7 0)
          (mr r7 r6)
          (ppc-emit-b buf next)
          (here byte)
          (ppc-emit-stb buf r9 r7 0)
          (ppc-emit-addi buf r7 r7 1)
          (here next)
          (cmpl r7 r8)
          (ppc-emit-blt buf top))
        (ppc-emit-b buf done)
        (here none)
        (ld r4 +ppc-igc-done+)
        (cmpi r4 1)
        (ppc-emit-beq buf major)
        (ppc-emit-bgt buf slide)
        ;; ================= COLLECT =================
        ;; The new only, or everything (r2)?  Everything when forced, or when old
        ;; garbage may have taken half the room the last full one left.
        (here collect)
        (when *ppc-gen-gc*
          (ld r4 +ppc-igc-request+)
          (cmpi r4 2)
          (ppc-emit-beq buf minor)
          (cmpi r4 1)
          (ppc-emit-beq buf major)
          (cmpi r2 0)
          (ppc-emit-bne buf major)
          (ld r4 +ppc-igc-live+)
          (ld r5 +ppc-igc-limit+)
          (cmpl r4 r5)
          (ppc-emit-bge buf major)
          (here minor)
          (li r2 0)
          (ppc-emit-b buf go))
        (here major)
        (li r2 1)
        (here go)
        (ppc-emit-bl buf mark-all)
        ;; ---- a new cycle: nothing swept, no gap; count it ----
        (let ((all (lbl)) (counted (lbl)))
          (cmpi r2 0)
          (ppc-emit-bne buf all)
          (ld r4 +ppc-igc-live+)
          (ppc-emit-add buf r29 r29 r4)
          (ppc-emit-b buf counted)
          (here all)
          (put r14 +ppc-igc-dense+)
          (limit)
          (here counted))
        (put r29 +ppc-igc-live+)
        (ld r19 +ppc-igc-dense+)
        (mr r20 r19)
        (put r19 +ppc-igc-cursor+)
        (put r19 +ppc-igc-hint+)
        (put r19 +ppc-igc-run-end+)
        (put r19 +ppc-igc-gap-end+)
        (ppc-emit-addi buf r4 r2 1)
        (put r4 +ppc-igc-done+)
        ;; under min(1 MB, a sixteenth) free is exhausted: it would collect at
        ;; every other allocation
        (let ((small (lbl)))
          (ppc-emit-srli buf r7 r15 4)
          (li r8 +ppc-gc-margin-max+)
          (cmpl r7 r8)
          (ppc-emit-ble buf small)
          (mr r7 r8)
          (here small)
          (ppc-emit-subf buf r4 r29 r15)
          (cmpl r4 r7)
          (ppc-emit-bge buf enough)
          (cmpi r2 0)
          (ppc-emit-beq buf major)
          (ppc-emit-b buf exhausted)
          (here enough))
        (ld r4 +ppc-igc-request+)
        (li r5 0)
        (put r5 +ppc-igc-request+)
        (cmpi r4 1)
        (ppc-emit-bne buf retry)
        (ppc-emit-b buf compact)
        (here slide)
        (cmpi r4 3)
        (ppc-emit-bge buf exhausted)
        ;; ================= COMPACT =================
        (here compact)
        (li r2 1)
        (ppc-emit-bl buf mark-all)
        (put r29 +ppc-igc-live+)
        (limit)
        (ld r18 +ppc-igc-ms-base+)
        ;; ---- 1. every live granule gets #x20, every dead start 0, and the
        ;; table each block's destination: r22 granule's address, r23 its kind
        ;; byte's, r24 the destination, r25 the map's end
        (let ((top (lbl)) (free (lbl)) (cons (lbl)) (gran (lbl)) (nob (lbl)) (over (lbl))
              (sized (lbl)) (nof (lbl)))
          (mr r22 r14)
          (ppc-emit-kind-addr buf r23 r14)
          (mr r24 r14)
          (ld r25 +ppc-igc-high+)
          (li r11 0)
          (here top)
          (cmpl r22 r25)
          (ppc-emit-bge buf over)
          (ppc-emit-lbz buf r7 r23 0)
          (ppc-emit-andi-dot buf r8 r7 #x80)
          (ppc-emit-beq buf free)
          (ppc-emit-andi-dot buf r8 r7 3)
          (cmpi r8 2)
          (ppc-emit-beq buf cons)
          (ppc-emit-load-word buf r8 r22 0)
          (ppc-emit-object-size buf r9 r8 r10)
          (ppc-emit-b buf sized)
          (here cons)
          (li r9 16)
          (here sized)
          (ppc-emit-add buf r9 r9 r22)                    ; the object's end
          (here gran)
          (block-start r22 r8 nob)
          (ppc-emit-store-word buf r24 r8 0)
          (here nob)
          (ppc-emit-lbz buf r7 r23 0)
          (ppc-emit-ori buf r7 r7 #x20)
          (ppc-emit-stb buf r7 r23 0)
          (ppc-emit-addi buf r23 r23 1)
          (ppc-emit-addi buf r22 r22 16)
          (ppc-emit-addi buf r24 r24 16)
          (cmpl r22 r9)
          (ppc-emit-blt buf gran)
          (ppc-emit-b buf top)
          (here free)
          (block-start r22 r8 nof)
          (ppc-emit-store-word buf r24 r8 0)
          (here nof)
          (ppc-emit-stb buf r11 r23 0)
          (ppc-emit-addi buf r23 r23 1)
          (ppc-emit-addi buf r22 r22 16)
          (ppc-emit-b buf top)
          (here over))
        ;; ---- 2. every pointer: the roots', then the live objects' ----
        (li r21 #x01010101)
        (ppc-emit-gc-roots buf moved)
        (let ((top (lbl)) (next (lbl)) (cons (lbl)) (over (lbl)) (slot (lbl)))
          (ppc-emit-kind-addr buf r23 r14)
          (ld r25 +ppc-igc-high+)
          (ppc-emit-kind-addr buf r25 r25)
          (here top)
          (cmpl r23 r25)
          (ppc-emit-bge buf over)
          (ppc-emit-lbz buf r7 r23 0)
          (ppc-emit-addi buf r23 r23 1)
          (ppc-emit-andi-dot buf r8 r7 #x80)
          (ppc-emit-beq buf top)
          (ppc-emit-subf buf r22 r16 r23)
          (ppc-emit-addi buf r22 r22 -1)
          (ppc-emit-slli buf r22 r22 4)
          (ppc-emit-andi-dot buf r8 r7 3)
          (cmpi r8 2)
          (ppc-emit-beq buf cons)
          (ppc-emit-load-word buf r8 r22 0)
          (ppc-emit-andi-dot buf r10 r8 #xFF)
          (dolist (st *ppc-gc-leaf-subtags*)
            (cmpi r10 st)
            (ppc-emit-beq buf top))
          (ppc-emit-srli buf r9 r8 8)
          (ppc-emit-slli buf r9 r9 (ppc-log2-ws))
          (ppc-emit-addi buf r22 r22 ws)
          (ppc-emit-add buf r26 r22 r9)
          (ppc-emit-b buf slot)
          (here cons)
          (ppc-emit-addi buf r26 r22 (* 2 ws))
          (here slot)
          (cmpl r22 r26)
          (ppc-emit-bge buf next)
          (mr r3 r22)
          (ppc-emit-bl buf moved)
          (ppc-emit-addi buf r22 r22 ws)
          (ppc-emit-b buf slot)
          (here next)
          (ppc-emit-b buf top)
          (here over))
        ;; ---- 3. the objects, upwards: each lands at or below itself, over
        ;; granules already done with.  r24 the destination, r23 / r25 as above
        (let ((top (lbl)) (cons (lbl)) (sized (lbl)) (clear (lbl)) (copy (lbl)) (over (lbl)))
          (ppc-emit-kind-addr buf r23 r14)
          (mr r24 r14)
          (li r11 0)
          (here top)
          (cmpl r23 r25)
          (ppc-emit-bge buf over)
          (ppc-emit-lbz buf r7 r23 0)
          (ppc-emit-addi buf r23 r23 1)
          (ppc-emit-andi-dot buf r8 r7 #x80)
          (ppc-emit-beq buf top)
          (ppc-emit-addi buf r23 r23 -1)
          (ppc-emit-subf buf r22 r16 r23)
          (ppc-emit-slli buf r22 r22 4)
          (ppc-emit-andi-dot buf r7 r7 3)
          (cmpi r7 2)
          (ppc-emit-beq buf cons)
          (ppc-emit-load-word buf r8 r22 0)
          (ppc-emit-object-size buf r9 r8 r10)
          (ppc-emit-b buf sized)
          (here cons)
          (li r9 16)
          (here sized)
          (ppc-emit-srli buf r10 r9 4)
          (ppc-emit-add buf r10 r10 r23)                  ; its kind bytes' end
          (here clear)
          (ppc-emit-stb buf r11 r23 0)
          (ppc-emit-addi buf r23 r23 1)
          (cmpl r23 r10)
          (ppc-emit-blt buf clear)
          (ppc-emit-kind-addr buf r8 r24)
          (when *ppc-gen-gc* (ppc-emit-ori buf r7 r7 #x10))
          (ppc-emit-stb buf r7 r8 0)
          (ppc-emit-add buf r9 r9 r24)                    ; the destination's end
          (here copy)
          (ppc-emit-load-word buf r8 r22 0)
          (ppc-emit-store-word buf r8 r24 0)
          (ppc-emit-addi buf r22 r22 ws)
          (ppc-emit-addi buf r24 r24 ws)
          (cmpl r24 r9)
          (ppc-emit-blt buf copy)
          (ppc-emit-b buf top)
          (here over))
        ;; ---- as at the start: nothing above ----
        (mr r19 r24)
        (when *ppc-gen-gc* (olds r14 r19))
        (put r19 +ppc-igc-dense+)
        (put r19 +ppc-igc-high+)
        (put r19 +ppc-igc-old-end+)
        (mr r20 r19)
        (put r20 +ppc-igc-gap-end+)
        (put r20 +ppc-igc-cursor+)
        (put r20 +ppc-igc-hint+)
        (put r20 +ppc-igc-run-end+)
        (li r4 3)
        (put r4 +ppc-igc-done+)
        (ld r4 +ppc-igc-slides+)
        (ppc-emit-addi buf r4 r4 1)
        (put r4 +ppc-igc-slides+)
        (ppc-emit-b buf retry)
        (here done)
        (ppc-emit-load-word buf r0 +ppc-r1+ ws)
        (ppc-emit-mtlr buf r0)
        (dolist (r restored)
          (ppc-emit-load-word buf r +ppc-r1+ (ppc-gc-reg-slot r)))
        (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ fs)
        (ppc-emit-blr buf)
        (here exhausted)
        (when *ppc-exhausted-label* (here *ppc-exhausted-label*))
        (ppc-emit-die buf (format nil "modus: heap exhausted (raise --dynamic-space-size)~%") 3))
      ;; ================= everything reachable: marked, and counted =========
      (here mark-all)
      (ppc-emit-mflr buf r0)
      (ppc-emit-store-word buf r0 +ppc-r1+ (ppc-gc-reg-slot 1))     ; r1's, unused
        (ld r22 +ppc-igc-cursor+)               ; the sweep's rest: no marks left
        (li r23 -1)
        (ppc-emit-bl buf sweep)
        (ld r18 +ppc-igc-ms-base+)
        (ld r21 +ppc-igc-ms-end+)
        (mr r17 r18)
        (li r29 0)
        (put r29 +ppc-igc-deferred+)
        (when *ppc-gen-gc*
          (let ((top (lbl)) (same (lbl)) (minor (lbl)))
            (cmpi r2 0)
            (ppc-emit-beq buf minor)
            ;; everything: nothing is old, and no card is marked
            (ppc-emit-kind-addr buf r22 r14)
            (ld r23 +ppc-igc-high+)
            (ppc-emit-kind-addr buf r23 r23)
            (li r5 #x10101010)
            (here top)
            (ppc-emit-lwz buf r4 r22 0)
            (ppc-emit-and buf r6 r4 r5)
            (cmpi r6 0)
            (ppc-emit-beq buf same)
            (ppc-emit-subf buf r4 r6 r4)
            (ppc-emit-stw buf r4 r22 0)
            (here same)
            (ppc-emit-addi buf r22 r22 4)
            (cmpl r22 r23)
            (ppc-emit-blt buf top)
            (card r22 r14)
            (ld r23 +ppc-igc-high+)
            (ppc-emit-addi buf r23 r23 511)
            (card r23 r23)
            (li r4 #x01010101)
            (let ((next (lbl)))
              (here next)
              (ppc-emit-stw buf r4 r22 0)
              (ppc-emit-addi buf r22 r22 4)
              (cmpl r22 r23)
              (ppc-emit-blt buf next))
            (here minor)))
        (ppc-emit-gc-roots buf scan)
        (when *ppc-gen-gc*
          ;; ---- only the new: the old objects' pointers in the marked cards are
          ;; roots too.  r22 the card, r24 / r25 the kind bytes' end and cursor in
          ;; it, r26 / r27 a slot and its end, r23 the kind map's first byte.  Storing
          ;; into a new object marks cards too -- most of those marked, where the memory
          ;; is new -- so the scan ends where the last marking's heap did, and a card
          ;; where nothing old starts is told by eight loads
          (let ((top (lbl)) (one (lbl)) (next (lbl)) (over (lbl)) (iter (lbl)) (cons (lbl)) (some (lbl)) (clean (lbl))
                (slots (lbl)) (back (lbl)) (step (lbl)) (found (lbl)) (whole (lbl)))
            (cmpi r2 0)
            (ppc-emit-bne buf over)
            (card r22 r14)
            (ppc-emit-kind-addr buf r23 r14)
            (li r4 0)
            (put r4 +ppc-igc-over-at+)
            (put r4 +ppc-igc-over-end+)
            (here top)
            (ld r4 +ppc-igc-old-end+)
            (ppc-emit-addi buf r4 r4 511)
            (card r4 r4)
            (cmpl r22 r4)
            (ppc-emit-bge buf over)
            (ppc-emit-lwz buf r4 r22 0)
            (li r5 #x01010101)
            (cmpl r4 r5)
            (ppc-emit-beq buf clean)
            (ppc-emit-addis buf r6 r22 (ash +ppc-card-bytes+ -16))
            (ppc-emit-lwz buf r6 r6 0)
            (cmpi r6 0)
            (ppc-emit-bne buf one)                  ; else nothing kept lies in the four
            (ppc-emit-stw buf r5 r22 0)
            (here clean)
            (ppc-emit-addi buf r22 r22 4)
            (ppc-emit-b buf top)
            (here one)
            (ppc-emit-lbz buf r4 r22 0)
            (li r5 1)
            (ppc-emit-stb buf r5 r22 0)
            (cmpi r4 0)
            (ppc-emit-bne buf next)                 ; clean (or never written: a new table)
            (ppc-emit-addis buf r6 r22 (ash +ppc-card-bytes+ -16))
            (ppc-emit-lbz buf r6 r6 0)
            (cmpi r6 0)
            (ppc-emit-beq buf next)
            ;; its kind bytes, 32
            (ppc-emit-addis buf r5 r22 (- (ash +ppc-card-base+ -16)))
            (ppc-emit-slli buf r5 r5 9)
            (ppc-emit-addis buf r5 r5 (ash #x10000000 -16))
            (ppc-emit-kind-addr buf r25 r5)
            (ppc-emit-addi buf r24 r25 32)
            (ppc-emit-addi buf r4 r25 128)
            (ppc-emit-word buf (logior #x7C00022C (ash r4 11)))   ; dcbt: four cards on
            (ppc-emit-lwz buf r6 r25 0)
            (mr r7 r6)
            (loop for k from 4 below 32 by 4
                  do (ppc-emit-lwz buf r8 r25 k)
                     (ppc-emit-or buf r6 r6 r8))
            (li r8 #x10101010)
            (ppc-emit-and buf r6 r6 r8)
            (cmpi r6 0)
            (ppc-emit-bne buf some)
            (ppc-emit-srli buf r7 r7 24)
            (cmpi r7 0)
            (ppc-emit-bne buf next)                 ; and nothing lies over its first byte
            (mr r24 r25)                            ; none to look at but what may
            (here some)
            ;; ---- the object that covers its first byte from before it ----
            (ppc-emit-lbz buf r7 r25 0)
            (cmpi r7 0)
            (ppc-emit-bne buf iter)                 ; starts there
            (mr r6 r25)
            (let ((search (lbl)))
              (ld r8 +ppc-igc-over-end+)
              (cmpl r5 r8)
              (ppc-emit-bge buf search)
              (ld r8 +ppc-igc-over-at+)
              (cmpl r5 r8)
              (ppc-emit-blt buf search)
              (ppc-emit-kind-addr buf r6 r8)
              (ppc-emit-lbz buf r7 r6 0)
              (ppc-emit-b buf found)
              (here search))
            (here back)
            (ppc-emit-lbz buf r7 r6 0)
            (cmpi r7 0)
            (ppc-emit-bne buf found)
            (here step)
            (cmpl r6 r23)
            (ppc-emit-ble buf iter)
            (ppc-emit-addi buf r6 r6 -1)
            (ppc-emit-andi-dot buf r8 r6 3)
            (cmpi r8 3)
            (ppc-emit-bne buf back)
            (ppc-emit-lwz buf r8 r6 -3)             ; four at a time
            (cmpi r8 0)
            (ppc-emit-bne buf back)
            (ppc-emit-addi buf r6 r6 -3)
            (ppc-emit-b buf step)
            (here found)
            (ppc-emit-andi-dot buf r8 r7 1)
            (ppc-emit-beq buf iter)                 ; a cons, which spans no card
            (ppc-emit-subf buf r9 r16 r6)
            (ppc-emit-slli buf r9 r9 4)
            (ppc-emit-load-word buf r8 r9 0)
            (put r9 +ppc-igc-over-at+)
            (ppc-emit-object-size buf r10 r8 r4)
            (ppc-emit-add buf r10 r10 r9)
            (put r10 +ppc-igc-over-end+)
            (ppc-emit-andi-dot buf r10 r7 #x10)
            (ppc-emit-beq buf iter)                 ; new
            (ppc-emit-andi-dot buf r10 r8 #xFF)
            (dolist (st *ppc-gc-leaf-subtags*)
              (cmpi r10 st)
              (ppc-emit-beq buf iter))
            (ppc-emit-srli buf r8 r8 8)
            (ppc-emit-slli buf r8 r8 (ppc-log2-ws))
            (ppc-emit-addi buf r8 r8 ws)
            (ppc-emit-add buf r27 r9 r8)            ; its end
            (mr r26 r5)
            (ppc-emit-addi buf r8 r5 512)
            (cmpl r27 r8)
            (ppc-emit-ble buf slots)
            (mr r27 r8)
            (here slots)
            (cmpl r26 r27)
            (ppc-emit-bge buf iter)
            (mr r3 r26)
            (ppc-emit-bl buf scan)
            (ppc-emit-addi buf r26 r26 ws)
            (ppc-emit-b buf slots)
            ;; ---- the objects that start in it ----
            (here iter)
            (cmpl r25 r24)
            (ppc-emit-bge buf next)
            (ppc-emit-lbz buf r7 r25 0)
            (ppc-emit-addi buf r25 r25 1)
            (ppc-emit-andi-dot buf r8 r7 #x10)
            (ppc-emit-beq buf iter)
            (ppc-emit-subf buf r26 r16 r25)
            (ppc-emit-addi buf r26 r26 -1)
            (ppc-emit-slli buf r26 r26 4)
            (ppc-emit-andi-dot buf r8 r7 3)
            (cmpi r8 2)
            (ppc-emit-beq buf cons)
            (ppc-emit-load-word buf r8 r26 0)
            (ppc-emit-andi-dot buf r10 r8 #xFF)
            (dolist (st *ppc-gc-leaf-subtags*)
              (cmpi r10 st)
              (ppc-emit-beq buf iter))
            (ppc-emit-srli buf r8 r8 8)
            (ppc-emit-slli buf r8 r8 (ppc-log2-ws))
            (ppc-emit-addi buf r26 r26 ws)
            (ppc-emit-addi buf r9 0 (+ 512 +ppc-igc-reach+))
            (cmpl r8 r9)
            (ppc-emit-ble buf whole)
            (mr r8 r9)
            (here whole)
            (ppc-emit-add buf r27 r26 r8)
            (ppc-emit-b buf slots)
            (here cons)
            (ppc-emit-addi buf r27 r26 (* 2 ws))
            (ppc-emit-b buf slots)
            (here next)
            (ppc-emit-addi buf r22 r22 1)
            (ppc-emit-andi-dot buf r8 r22 3)
            (ppc-emit-bne buf one)
            (ppc-emit-b buf top)
            (here over)
            ;; ---- the cards of what is all new: none marked, none read ----
            (let ((fill (lbl)) (full (lbl)))
              (cmpi r2 0)
              (ppc-emit-bne buf full)
              (ld r4 +ppc-igc-high+)
              (ppc-emit-addi buf r4 r4 511)
              (card r4 r4)
              (li r5 #x01010101)
              (here fill)
              (cmpl r22 r4)
              (ppc-emit-bge buf full)
              (ppc-emit-stw buf r5 r22 0)
              (ppc-emit-addi buf r22 r22 4)
              (ppc-emit-b buf fill)
              (here full))
            (ld r4 +ppc-igc-high+)
            (put r4 +ppc-igc-old-end+)))
        ;; ---- the deferred children, until a pass defers none ----
        (let ((again (lbl)) (word (lbl)) (next (lbl)) (byte (lbl)) (nb (lbl)) (over (lbl)))
          (here again)
          (ld r4 +ppc-igc-deferred+)
          (cmpi r4 0)
          (ppc-emit-beq buf over)
          (li r4 0)
          (put r4 +ppc-igc-deferred+)
          (ppc-emit-kind-addr buf r22 r14)
          (ld r23 +ppc-igc-high+)
          (ppc-emit-kind-addr buf r23 r23)
          (here word)
          (cmpl r22 r23)
          (ppc-emit-bge buf again)
          (ppc-emit-lwz buf r4 r22 0)
          (li r5 #x40404040)
          (ppc-emit-and buf r4 r4 r5)
          (cmpi r4 0)
          (ppc-emit-beq buf next)
          (ppc-emit-addi buf r24 r22 4)
          (here byte)
          (ppc-emit-lbz buf r7 r22 0)
          (ppc-emit-andi-dot buf r8 r7 #x40)
          (ppc-emit-beq buf nb)
          (ppc-emit-andi-dot buf r7 r7 #xBF)
          (ppc-emit-stb buf r7 r22 0)
          (ppc-emit-subf buf r5 r16 r22)
          (ppc-emit-slli buf r5 r5 4)
          (ppc-emit-bl buf trace)
          (here nb)
          (ppc-emit-addi buf r22 r22 1)
          (cmpl r22 r24)
          (ppc-emit-blt buf byte)
          (ppc-emit-b buf word)
          (here next)
          (ppc-emit-addi buf r22 r22 4)
          (ppc-emit-b buf word)
          (here over))
      (li r24 +ppc-gc-meta+)
      (ppc-emit-load-word buf r7 r24 #x20)
      (ppc-emit-addi buf r7 r7 1)
      (ppc-emit-store-word buf r7 r24 #x20)
      (ppc-emit-load-word buf r0 +ppc-r1+ (ppc-gc-reg-slot 1))
      (ppc-emit-mtlr buf r0)
      (ppc-emit-blr buf)
      ;; ================= MOVED: the slot at r3 names an object's new place ====
      ;; Leaves r22..r28 alone; r18 the table, r21 #x01010101.
      (let ((ret (lbl)) (p (lbl)) (o (lbl)) (ok (lbl)) (word (lbl)) (part (lbl)) (sum (lbl)))
        (here moved)
        (ppc-emit-load-word buf r9 r3 0)
        (ppc-emit-andi-dot buf r4 r9 15)
        (cmpi r4 1)
        (ppc-emit-beq buf p)
        (cmpi r4 9)
        (ppc-emit-bne buf ret)
        (here p)
        (ppc-emit-clear-low4 buf r5 r9)
        (ppc-emit-subf buf r8 r14 r5)
        (cmpl r8 r15)
        (ppc-emit-bge buf ret)
        (ppc-emit-kind-addr buf r6 r5)
        (ppc-emit-lbz buf r7 r6 0)
        (cmpi r4 1)
        (ppc-emit-bne buf o)
        (cmpi r7 #xA2)
        (ppc-emit-bne buf ret)
        (ppc-emit-b buf ok)
        (here o)
        (cmpi r7 #xA1)
        (ppc-emit-bne buf ret)
        (here ok)
        ;; r5 = its block's table entry; r7 its block's first kind byte; r6 its own
        (ppc-emit-srli buf r5 r8 9)
        (ppc-emit-slli buf r5 r5 (ppc-log2-ws))
        (ppc-emit-add buf r5 r5 r18)
        (ppc-emit-load-word buf r5 r5 0)
        (ppc-emit-srli buf r7 r8 9)
        (ppc-emit-slli buf r7 r7 9)
        (ppc-emit-add buf r7 r7 r14)
        (ppc-emit-kind-addr buf r7 r7)
        (li r11 0)                                        ; four byte sums
        (here word)
        (ppc-emit-subf buf r12 r7 r6)                     ; bytes left before it
        (cmpi r12 4)
        (ppc-emit-blt buf part)
        (ppc-emit-lwz buf r8 r7 0)
        (ppc-emit-srli buf r8 r8 5)
        (ppc-emit-and buf r8 r8 r21)
        (ppc-emit-add buf r11 r11 r8)
        (ppc-emit-addi buf r7 r7 4)
        (ppc-emit-b buf word)
        (here part)
        (cmpl r7 r6)
        (ppc-emit-bge buf sum)
        (ppc-emit-lbz buf r8 r7 0)
        (ppc-emit-srli buf r8 r8 5)
        (ppc-emit-andi-dot buf r8 r8 1)
        (ppc-emit-add buf r11 r11 r8)
        (ppc-emit-addi buf r7 r7 1)
        (ppc-emit-b buf part)
        (here sum)
        (ppc-emit-mul-word buf r11 r11 r21)
        (ppc-emit-srli buf r11 r11 24)
        (ppc-emit-andi-dot buf r11 r11 #xFF)
        (ppc-emit-slli buf r11 r11 4)
        (ppc-emit-add buf r5 r5 r11)
        (ppc-emit-or buf r5 r5 r4)
        (ppc-emit-store-word buf r5 r3 0)
        (here ret)
        (ppc-emit-blr buf))
      ;; ================= the sweep, and the look ahead =================
      (finder sweep t)
      (finder measure nil)
      ;; ================= MARK: r3 = a slot's address =================
      ;; Calls nothing; leaves r22..r28 alone.
      (let ((value (lbl)) (pop (lbl)) (ret (lbl)) (obj (lbl)) (slots (lbl)) (cdr-room (lbl))
            (car-go (lbl)) (cdr-full (lbl)) (slot-full (lbl)) (slot-go (lbl)) (frame (lbl)))
        (here scan)
        (ppc-emit-load-word buf r3 r3 0)
        (here value)
        (check r3 pop)
        (mark #x80)
        ;; -- r5 is marked; r7's low bits its kind: what it points at --
        (here trace)
        (ppc-emit-andi-dot buf r8 r7 3)
        (cmpi r8 2)
        (ppc-emit-bne buf obj)
        (ppc-emit-addi buf r29 r29 16)
        (ppc-emit-load-word buf r9 r5 0)                  ; car
        (ppc-emit-load-word buf r3 r5 ws)                 ; cdr
        (check r9 value)
        (ppc-emit-andi-dot buf r8 r3 7)
        (cmpi r8 1)
        (ppc-emit-bne buf car-go)                         ; the cdr is no pointer
        (here cdr-room)
        (cmpl r17 r21)
        (ppc-emit-bge buf cdr-full)
        (ppc-emit-store-word buf r3 r17 0)
        (ppc-emit-addi buf r17 r17 ws)
        (here car-go)
        (mark #x80)
        (ppc-emit-b buf trace)
        (here cdr-full)
        (defer)
        (ppc-emit-b buf value)
        (here obj)
        (ppc-emit-load-word buf r8 r5 0)                  ; header
        (ppc-emit-object-size buf r9 r8 r10)
        (ppc-emit-add buf r29 r29 r9)
        (ppc-emit-andi-dot buf r10 r8 #xFF)
        (dolist (st *ppc-gc-leaf-subtags*)
          (cmpi r10 st)
          (ppc-emit-beq buf pop))
        (ppc-emit-srli buf r9 r8 8)
        (ppc-emit-slli buf r9 r9 (ppc-log2-ws))
        (ppc-emit-addi buf r30 r5 ws)
        (ppc-emit-add buf r31 r30 r9)
        (here slots)
        (cmpl r30 r31)
        (ppc-emit-bge buf pop)
        (ppc-emit-load-word buf r3 r30 0)
        (ppc-emit-addi buf r30 r30 ws)
        (check r3 slots)
        (cmpl r30 r31)
        (ppc-emit-bge buf slot-go)                        ; its last slot
        (ppc-emit-addi buf r8 r17 (* 2 ws))
        (cmpl r8 r21)
        (ppc-emit-bgt buf slot-full)
        (ppc-emit-store-word buf r30 r17 0)
        (ppc-emit-store-word buf r31 r17 ws)
        (mr r17 r8)
        (here slot-go)
        (mark #x80)
        (ppc-emit-b buf trace)
        (here slot-full)
        (defer)
        (ppc-emit-b buf slots)
        (here pop)
        (cmpl r17 r18)
        (ppc-emit-ble buf ret)
        (ppc-emit-addi buf r17 r17 (- ws))
        (ppc-emit-load-word buf r3 r17 0)
        (ppc-emit-andi-dot buf r8 r3 7)
        (cmpi r8 1)
        (ppc-emit-bne buf frame)
        (ppc-emit-b buf value)
        (here frame)
        (mr r31 r3)
        (ppc-emit-addi buf r17 r17 (- ws))
        (ppc-emit-load-word buf r30 r17 0)
        (ppc-emit-b buf slots)
        (here ret)
        (ppc-emit-blr buf)))))

;;; ============================================================
;;; Main Translation Entry Point
;;; ============================================================

(defun translate-mvm-to-ppc (bytecode function-table &key (64-bit t))
  "%TRANSLATE-MVM-TO-PPC until every conditional branch reaches: each pass
   emits long the branches the last one could not reach (PPC-EMIT-BC)."
  (let ((long (make-hash-table :test 'eql)))
    (loop for pass from 1
          do (let ((*ppc-long-branch-pcs* long)
                   (*ppc-branch14-sites* (make-hash-table :test 'eql))
                   (*ppc-branch14-overflow* nil))
               (multiple-value-bind (bytes fn-map)
                   (%translate-mvm-to-ppc bytecode function-table :64-bit 64-bit)
                 (unless *ppc-branch14-overflow*
                   (return (values bytes fn-map)))
                 (format t "~&;; ppc: pass ~D: ~D conditional branches out of reach, emitted long~%"
                         pass (length *ppc-branch14-overflow*))
                 (dolist (p *ppc-branch14-overflow*) (setf (gethash p long) t)))))))

(defun %translate-mvm-to-ppc (bytecode function-table &key (64-bit t))
  "Translate MVM bytecode to PPC native code.
   When 64-BIT is T (default), emit PPC64 instructions.
   When NIL, emit PPC32 instructions.
   BYTECODE is a (vector (unsigned-byte 8)).
   FUNCTION-TABLE maps function indices to bytecode offsets.
   Returns a PPC buffer (convert with ppc-buffer-to-bytes)."
  (setf *ppc-li-const-patches* nil
        *call-pad-bytes* (if (and *ppc-native-tier* (not 64-bit)) 16 0))
  (let* ((*ppc-64-bit* 64-bit)
         (*ppc-saved-locals* nil)
         (*ppc-gc-label* (and *ppc-linux-mode* (mvm-make-label)))
         (*ppc-hstack-push-slow-label* (mvm-make-label))
         (*ppc-hstack-pop-ext-label* (and *ppc-linux-mode* (mvm-make-label)))
         (*ppc-exhausted-label* (and *ppc-linux-mode* (mvm-make-label)))
         (fn-entries (make-hash-table :test 'eql))
         (fn-locals nil)
         (buf (make-ppc-buffer))
         (label-map (make-hash-table :test 'eql))
         (bc bytecode)
         (len (length bc))
         (pc 0))

    ;; First pass: scan for branch targets and create labels
    (loop while (< pc len)
          do (let* ((decoded (decode-instruction bc pc))
                    (opcode (car decoded))
                    (operands (cadr decoded))
                    (new-pc (cddr decoded)))
               (let ((info (gethash opcode *opcode-table*)))
                 (when info
                   (let ((op-types (opcode-info-operands info)))
                     ;; Check if this instruction has a branch offset
                     (cond
                       ;; Branches with offset only (br, beq, bne, etc.)
                       ((and (member :off32 op-types)
                             (not (member :reg op-types)))
                        (let ((off (first operands)))
                          (let ((target (+ new-pc off)))
                            (unless (gethash target label-map)
                              (setf (gethash target label-map)
                                    (mvm-make-label))))))
                       ;; Branches with reg + offset (bnull, bnnull)
                       ((and (member :off32 op-types)
                             (member :reg op-types))
                        (let ((off (second operands)))
                          (let ((target (+ new-pc off)))
                            (unless (gethash target label-map)
                              (setf (gethash target label-map)
                                    (mvm-make-label))))))))))
               (setf pc new-pc)))

    ;; Register function entry points as branch targets
    (when function-table
      (maphash (lambda (idx mvm-offset)
                 (declare (ignore idx))
                 (unless (gethash mvm-offset label-map)
                   (setf (gethash mvm-offset label-map) (mvm-make-label))))
               function-table))

    ;; Emit prologue
    (ppc-emit-prologue buf)

    (when function-table
      (maphash (lambda (idx mvm-offset)
                 (declare (ignore idx))
                 (setf (gethash mvm-offset fn-entries) t))
               function-table))

    ;; Second pass: translate instructions.  Each function's local registers
    ;; (PPC-FN-LOCAL-REGS) from its entry to the next.
    (let ((starts (sort (loop for k being the hash-keys of fn-entries collect k) #'<)))
      (setf fn-locals (make-hash-table))
      (loop for (a b) on starts
            do (setf (gethash a fn-locals) (ppc-fn-local-regs bytecode a (or b len)))))
    (setf pc 0)
    (loop while (< pc len)
          do (progn
               ;; FUNCTION ENTRIES ARE 16-ALIGNED.  +op-fn-addr+ ORs the tag 3
               ;; into an entry address and everything that classifies a value
               ;; reads the low FOUR bits, so an entry at 4/8/12 mod 16 tags as
               ;; 7/B/F -- F being the collector's forwarding tag.  This port
               ;; did not align at all.  NOP padding is harmless: a function
               ;; never falls through (it ends in BLR or a branch).
               (when (gethash pc fn-entries)
                 (setf *ppc-saved-locals* (gethash pc fn-locals))
                 (ppc-maybe-emit-pool buf)
                 (when (and *ppc-native-tier* (eql pc *ppc-export-marker-offset*))
                   (ppc-emit-native-exports buf))
                 (loop while (/= 0 (mod (* 4 (ppc-buffer-word-count buf)) 16))
                       do (ppc-emit-nop buf)))
               ;; Emit label at current PC before translating
               (let ((label (gethash pc label-map)))
                 (when label
                   (ppc-emit-label buf label)))
               ;; THE CALL PAD (compiler.lisp, CALL PADS): 16 bytes, because the jump that
               ;; replaces it takes four instructions -- the code area is out of B's reach
               (when (and (plusp (call-pad-bytes)) (gethash pc fn-entries))
                 (multiple-value-bind (prepack fixed) (call-pad-notes pc)
                   (ppc-emit-word buf #x48000010)              ; b .+16
                   (ppc-emit-word buf (logior #x4B500000 (ash prepack 8) fixed))
                   (ppc-emit-word buf 0)
                   (ppc-emit-word buf 0)))
               (let* ((decoded (decode-instruction bc pc))
                      (opcode (car decoded))
                      (operands (cadr decoded))
                      (new-pc (cddr decoded)))
                 ;; Compute branch target PCs relative to end of instruction
                 (let ((*ppc-cur-mvm-pc* pc))
                   (ppc-translate-insn buf opcode operands new-pc label-map function-table))
                 (setf pc new-pc))))

    (ppc-emit-hstack-stubs buf)
    (when *ppc-gc-label*
      (if *ppc-inplace-gc*
          (ppc-emit-inplace-collector buf)
          (ppc-emit-gc-collector buf)))

    ;; Resolve label fixups
    (ppc-fixup-labels buf)

    ;; Report where each function actually LANDED.  Without this second
    ;; value cross.lisp estimates a function's native offset proportionally
    ;; from its bytecode offset — right only when there is one function, and
    ;; mid-prologue otherwise.  Each function entry already has a label from
    ;; the first pass; ppc-emit-label recorded its byte position.
    (let ((fn-map (make-hash-table :test 'eql)))
      (when function-table
        (maphash (lambda (idx mvm-offset)
                   (declare (ignore idx))
                   (let* ((label (gethash mvm-offset label-map))
                          (pos (and label (gethash label (ppc-buffer-labels buf)))))
                     (when pos
                       (setf (gethash mvm-offset fn-map) pos))))
                 function-table))
      (values (ppc-buffer-to-bytes buf) fn-map))))

;;; ============================================================
;;; Installer
;;; ============================================================

;;; HOST ONLY from here (the native tier bakes this file up to
;;; PPC-DISASSEMBLE-NATIVE).

(defun ppc-native-state-name-p (name)
  "Per-translation state, not configuration: the native tier binds these."
  (or (search "-LABEL*" name)
      (member name '("*PPC-LI-CONST-PATCHES*" "*PPC-UNIMPL-OPCODES*" "*PPC-CUR-MVM-PC*"
                     "*PPC-LONG-BRANCH-PCS*" "*PPC-BRANCH14-SITES*" "*PPC-BRANCH14-OVERFLOW*"
                     "*PPC-EXPORT-MARKER-OFFSET*")
              :test #'string=)))

(defun ppc-native-dumpable-p (v)
  (typecase v
    ((or number character string symbol) t)
    (cons (and (ppc-native-dumpable-p (car v)) (ppc-native-dumpable-p (cdr v))))
    (simple-vector (every #'ppc-native-dumpable-p v))
    (t nil)))

(defun ppc-native-coinit-text ()
  "Source text for jit-ppc-native.lisp's %NPPC-COINIT body: SETQs giving the
   image's emitter the configuration this image was translated with (a DEFVAR's
   initial value never runs in the image).  Every bound *PPC-...* special of
   MODUS.MVM that is configuration and readable data.  Called by cross.lisp's
   LATE-SOURCE-FILL, when the host's values are final."
  (let ((forms nil) (skipped nil) (pkg (find-package :modus.mvm)))
    (do-symbols (s pkg)
      (let ((n (symbol-name s)))
        (when (and (eq (symbol-package s) pkg) (boundp s)
                   (> (length n) 6) (string= "*PPC-" n :end2 5)
                   (char= (char n (1- (length n))) #\*)
                   (not (constantp s))
                   (not (ppc-native-state-name-p n)))
          (if (ppc-native-dumpable-p (symbol-value s))
              (push (cons n (let ((*package* (find-package :keyword)))
                              (format nil "'~S" (symbol-value s))))
                    forms)
              (push n skipped)))))
    (setq forms (sort forms #'string< :key #'car))
    (format t "~&;; ppc native tier: ~D emitter settings carried into the image~@[; not data: ~{~A~^ ~}~]~%"
            (length forms) (sort skipped #'string<))
    (with-output-to-string (o)
      (let ((*package* pkg) (*print-readably* nil) (*print-pretty* nil) (*print-base* 10)
            (*print-radix* nil) (*print-circle* nil))
        (format o "(progn")
        (dolist (f forms)
          (format o "~%    (setq ~A ~A)" (string-downcase (car f)) (cdr f)))
        (format o "~%    t)")))))

(defun ppc-disassemble-native (buf &key (start 0) (end nil))
  "Print a hex dump of PPC64 native code for debugging.
   Each line shows one 32-bit instruction word (big-endian)."
  (let* ((limit (or end (ppc-buffer-word-count buf))))
    (loop for i from start below limit
          do (format t "  ~4,'0X: ~4,'0X~4,'0X~%" (* i 4) (ppc-word-hi buf i) (ppc-word-lo buf i)))))

(defun ppc-set-linux-mode (on)
  "Turn hosted mode on or off, moving the convention slots with it.  One
   function so the two cannot drift apart: an unmapped slot base is a SIGSEGV on
   the first :set-nargs, which is emitted before EVERY call, so the first
   function call in the image dies rather than something subtle later.

   The bare base depends on which PPC target is installed, so this must be
   called AFTER install-ppc-translator / install-ppc32-translator; turning the
   mode OFF restores from *PPC-64-BIT*, which those installers have set."
  (setf *ppc-linux-mode* (and on t))
  (when on (setf *ppc-float-isa* :fpu))       ; qemu-ppc's default CPU has an FPU
  (setf *ppc-globals-base*
        (cond (on *ppc-hosted-globals-base*)
              (*ppc-64-bit* #x20900000)
              (t            #x00900000))))

(defun ppc-set-mac-mode (on)
  "Turn the bare-Macintosh mode on or off (*PPC-MAC-MODE*): the hosted memory
   map and convention slots (hosted mode ON), with the Mac's service traps."
  (ppc-set-linux-mode on)
  (setf *ppc-mac-mode* (and on t)))

(defun install-ppc-translator ()
  "Install the PPC64 translator into the target descriptor."
  ;; ppc64 loads at 0x20000000, so its convention slots sit just above.
  (setf *ppc-globals-base* #x20900000
        *ppc-float-isa* :fpu)
  (let ((target *target-ppc64*))
    (setf (target-translate-fn target)
          (lambda (bytecode function-table)
            (translate-mvm-to-ppc bytecode function-table :64-bit t)))
    (setf (target-emit-prologue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*ppc-64-bit* t)) (ppc-emit-prologue buf))))
    (setf (target-emit-epilogue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*ppc-64-bit* t)) (ppc-emit-epilogue buf))))
    target))

(defun install-ppc32-translator ()
  "Install the PPC32 translator into the target descriptor."
  ;; ppc32 loads at 0; cons space starts at 16MB, so 9MB is clear RAM.
  ;; mv-count must stay inside the 64MB the boot TLBs map -- see its docstring.
  (setf *ppc-globals-base* #x00900000
        *ppc-float-isa* :spe)                ; ppce500 / e500v2: no classic FPU
  (let ((target *target-ppc32*))
    (setf (target-translate-fn target)
          (lambda (bytecode function-table)
            (translate-mvm-to-ppc bytecode function-table :64-bit nil)))
    (setf (target-emit-prologue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*ppc-64-bit* nil)) (ppc-emit-prologue buf))))
    (setf (target-emit-epilogue target)
          (lambda (target buf)
            (declare (ignore target))
            (let ((*ppc-64-bit* nil)) (ppc-emit-epilogue buf))))
    target))
