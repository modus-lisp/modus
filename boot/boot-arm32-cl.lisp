;;;; boot-arm32-cl.lisp — bare-metal ARM entry for the CL image (QEMU virt)
;;;;
;;;; The CL runtime on 32 bits expects the HOSTED arm32 picture
;;;; (boot-linux-arm32.lisp): the image low, the runtime's fixed block and the
;;;; heap at #x10000000.., the collector's kind map past the largest heap
;;;; (#x1FC00000), NIL's page at #xDEAD0000, and nothing the Lisp side addresses
;;;; at or above 2^29 (a MEM-REF address travels as a TAGGED 30-bit fixnum).
;;;; QEMU virt has RAM only from #x40000000 and PCIe MMIO across
;;;; #x10000000..#x3EFFFFFF, so this stub builds that picture with the MMU and
;;;; then does what the hosted stub does after its mmaps.
;;;;
;;;; THE HEAP IS SIZED FROM THE MACHINE'S RAM, as the hosted stub sizes it from
;;;; --dynamic-space-size (boot-linux-i386's / boot-i386-cl's rule on arm32).
;;;; The RAM size is MODUS_ARM32_RAM_MB when the build names one (a board with
;;;; no device tree), else the /memory node's reg in the device tree QEMU's boot
;;;; shim passes in r2.  Physical RAM, from the bottom:
;;;;
;;;;   R .. R+#x10000            QEMU's shim; this stub's variables at R+#x1000
;;;;   R+#x10000 .. image end    the image (VA #x10000.., 1 MB sections)
;;;;   image end ..              the heap span (low block + both semispaces),
;;;;                             the kind map, the stack, NIL's page, extras --
;;;;                             each mapped with 4 KB pages at its hosted VA
;;;;   .. L1 - reserve           the L2 page tables, carved down from the L1
;;;;   top 16 KB                 the L1 table
;;;;
;;;; and the VAs:
;;;;
;;;;   VA #x00000000..           -> PA R..        image, stub variables (sections)
;;;;   VA #x0F000000 - stack ..  #x0F000000      the stack (1 MB; 256 KB under 32 MB)
;;;;   VA #x10000000 .. + 2*mid  the low block, semispace 0, semispace 1
;;;;   VA #x1FC00000 .. + span/16 the collector's kind map
;;;;   VA #x30000000             -> PA #x09000000  PL011 (device memory)
;;;;   VA R (1 MB)               -> PA R          identity, for the MMU switch
;;;;   VA #xDEAD0000             NIL's page
;;;;
;;;; The heap span is what is left, less a sixteenth for its kind map, rounded
;;;; to 256 KB, at most +LINUX-ARM32-HEAP-SIZE+ (248 MB) or MODUS_ARM32_MAX_HEAP_MB.
;;;; Too little RAM stops with "MODUS: not enough memory" on the UART.
;;;; The collector reads its geometry from the Cheney block at run time, so no
;;;; translated code depends on the size.  Translated with ARM32-SET-CL-BARE-MODE
;;;; (bare traps, hosted layout) -- see translate-arm32.lisp *ARM32-CL-BARE*.
;;;;
;;;; Word 1 of the image is its own length, written by the build once the image
;;;; is (ARM32-CL-PATCH-IMAGE-SIZE): the stub places everything after it.

(in-package :modus.mvm)

(defconstant +arm32-cl-load-va+   #x10000    "VA of image byte 0 (PA R+#x10000).")
(defconstant +arm32-cl-dev-va+    #x30000000
  "VA of the board's 1 MB device section (the UART, and the clock's timer).")

;;; THE BOARDS.  MODUS_ARM32_BOARD picks one (default :VIRT):
;;;   :VIRT        QEMU virt, Cortex-A15: ARMv7, VFP, the generic timer, RAM at
;;;                #x40000000, PL011 at #x09000000, a device tree in r2.
;;;   :VERSATILEPB QEMU versatilepb, ARM926EJ-S: ARMv5TE, no VFP (soft float),
;;;                RAM at 0, PL011 at #x101F1000, SP804 timer 0 at #x101E2000,
;;;                ATAGs in r2 (QEMU's raw-image boot) -- the phone's CPU class.
(defparameter *arm32-cl-boards*
  '((:virt        :v7 t   :ram-pa #x40000000 :uart-pa #x09000000 :clock :generic)
    (:versatilepb :v7 nil :ram-pa 0          :uart-pa #x101F1000
                  :clock (:sp804 #x101E2000 3906))
    ;; The Psion Series 5mx PRO under MAME (psion5mxp): an ARM710T (ARMv4T; the
    ;; ARMv5 image uses no v5-only instruction -- it runs identically on QEMU's
    ;; ti925t), 32 MB at #xC0000000, every Windermere register in #x800xxxxx.
    ;; Its UART is not emulated: UART1's data register takes the console's bytes,
    ;; which a MAME Lua tap reads.  No device tree or ATAGs: the RAM size comes
    ;; from MODUS_ARM32_RAM_MB, and the quickloaded ROM's pre-stub copies the
    ;; image to R + #x10000 (scripts/psion-rom.py).
    ;; :LOW-MAPS are (VA PA) 1 MB sections below #x20000000, where MEM-REF reaches: the LCD's
    ;; frame buffer in RAM's top megabyte (build with MODUS_ARM32_RAM_MB=31 so the heap stays
    ;; below it) and the Windermere's registers (vessel kernel/psion/psion-lcd.lisp).
    (:psion5mxp   :v7 nil :ram-pa #xC0000000 :uart-pa #x80000600
                  :clock (:windermere #x80000000)
                  :low-maps ((#x0E000000 #xC1F00000) (#x0E100000 #x80000000)))
    ;; The Nokia 105 (2022, TA-1423) under rohit746/nokia105-emu (Unicorn): a UNISOC SC6531E,
    ;; ARM926EJ-S (ARMv5TE, the Alcatel's class).  PSRAM at #x04000000 -- 4 MB on the phone; the
    ;; emulator is run with more (vessel tools/nokia/, MODUS_ARM32_RAM_MB to match) until a
    ;; saved core fits.  The clock is the SC6531E's millisecond counter (#x8100300C, fpdoom's
    ;; sys_timer_ms).  The phone has no console: the harness adds a PL011-style one at
    ;; #x81004000, beside the counter in its 1 MB section.  Flash holds the ROM (pre-stub +
    ;; image, tools/psion/psion-rom.lisp with DEST #x04010000) and runs from 0.
    ;; :LOW-MAPS: the frame buffer in internal SRAM, the LCDC, SPI1, the ADI bus, the keypad and
    ;; the counter/console page (vessel kernel/nokia/nokia-lcd.lisp, nokia-desk.lisp).
    (:nokia105    :v7 nil :ram-pa #x04000000 :uart-pa #x81004000
                  :clock (:up-counter #x8100300C 1000)
                  :low-maps ((#x0E000000 #x40000000) (#x0E100000 #x20D00000) (#x0E200000 #x69000000)
                             (#x0E300000 #x82000000) (#x0E400000 #x87000000) (#x0E500000 #x81000000)))))

(defvar *arm32-cl-board*
  (let* ((v (sb-ext:posix-getenv "MODUS_ARM32_BOARD"))
         (k (if (and v (plusp (length v))) (intern (string-upcase v) :keyword) :virt)))
    (unless (assoc k *arm32-cl-boards*)
      (error "MODUS_ARM32_BOARD=~A: no such board (~{~(~A~)~^, ~})" v (mapcar #'car *arm32-cl-boards*)))
    k)
  "The bare arm32 board (MODUS_ARM32_BOARD).")

(defun arm32-cl-board (key)
  (getf (cdr (assoc *arm32-cl-board* *arm32-cl-boards*)) key))

(defun arm32-cl-v7-p () (arm32-cl-board :v7))

(defun arm32-cl-dev-map (pa)
  "The VA a device register at PA has: the board's device section at
   +ARM32-CL-DEV-VA+, the UART's section; another section's PA is an error."
  (unless (= (logand pa #xFFF00000) (logand (arm32-cl-board :uart-pa) #xFFF00000))
    (error "arm32 board ~A: device #x~X is not in the UART's 1 MB section" *arm32-cl-board* pa))
  (+ +arm32-cl-dev-va+ (logand pa #xFFFFF)))

(defun arm32-cl-uart-va () (arm32-cl-dev-map (arm32-cl-board :uart-pa)))

(defun arm32-cl-clock ()
  "The bare clock for translate-arm32's traps #x0310 / #x0311: :GENERIC (the
   ARMv7 generic timer) or (:SP804 VA HZ) -- a free-running down-counter at VA
   ticking HZ times a second (the Pi reads its BCM2835 system timer the same
   way)."
  (let ((c (arm32-cl-board :clock)))
    (if (consp c) (list (first c) (arm32-cl-dev-map (second c)) (third c)) c)))
(defconstant +arm32-cl-stack-top+ #x0F000000 "Grows down.")
(defconstant +arm32-cl-vars-va+   #x1000
  "The stub's variables (VA = PA - R, in the image's section map).  Read them with
   MEM-REF :U32 (tagged): +0 RAM end PA, +4 page pool, +8 L1 PA, +12 L2 bump,
   +16 midpoint, +20 kind-map bytes, +24 stack bytes, +28 RAM bytes.")
(defconstant +arm32-cl-nil-va+    #xDEAD0000)

(defvar *arm32-cl-ram-bytes*
  (let ((v (sb-ext:posix-getenv "MODUS_ARM32_RAM_MB")))
    (if (and v (plusp (length v))) (* (parse-integer v) #x100000) 0))
  "The machine's RAM, fixed at build time (MODUS_ARM32_RAM_MB), or 0: read the
   device tree's /memory node.")

(defvar *arm32-cl-max-heap*
  (let ((v (sb-ext:posix-getenv "MODUS_ARM32_MAX_HEAP_MB")))
    (if (and v (plusp (length v))) (* (parse-integer v) #x100000) +linux-arm32-heap-size+))
  "The heap span at most (both semispaces and the low block): 248 MB, or
   MODUS_ARM32_MAX_HEAP_MB (a test knob: a small heap on a big machine).")

(defvar *arm32-cl-extra-maps* nil
  "More fixed windows to back with RAM, as (VA . BYTES), page-aligned: the
   crypto-only build's state block at #x0F900000.")

;; Page-table entry bits (ARMv7 short descriptors; ARMv5's differ -- see each).
(defun arm32-cl-coarse ()
  "L1 coarse page table, domain 0.  ARMv5 wants bit 4 set; ARMv7 calls it SBZ."
  (if (arm32-cl-v7-p) #x01 #x11))
(defun arm32-cl-small-page ()
  "Small page, cacheable and bufferable, read/write: ARMv7 AP=11 C B (#x3E);
   ARMv5 the same with AP for all four subpages (#xFFE)."
  (if (arm32-cl-v7-p) #x3E #xFFE))
(defun arm32-cl-section (va-mb pa normal-p)
  "1 MB section entry: AP=11 (domain is MANAGER anyway), Normal write-back
   (C=1 B=1) or Device.  ARMv7: Device is B=1 XN (#xC16).  ARMv5: bit 4 set,
   no XN; Device uncached, unbuffered (#xC12)."
  (declare (ignore va-mb))
  (logior (logand pa #xFFF00000)
          (if (arm32-cl-v7-p)
              (if normal-p #xC0E #xC16)
              (if normal-p #xC1E #xC12))))

(defun arm32-cl-patch-image-size (path)
  "Write PATH's own length into its word 1 (the entry stub reads it to place
   the heap after the image).  Returns the image's end VA."
  (with-open-file (s path :direction :io :element-type '(unsigned-byte 8)
                          :if-exists :overwrite)
    (let ((n (file-length s)))
      (file-position s 4)
      (dotimes (i 4) (write-byte (ldb (byte 8 (* 8 i)) n) s))
      (+ +arm32-cl-load-va+ n))))

(defun emit-arm32-cl-entry (mbuf)
  "Entry stub of the bare ARM CL image.  See the file header for the map."
  (let* ((buf (make-arm32-buffer))
         (R (arm32-cl-board :ram-pa))
         (v7 (arm32-cl-v7-p))
         (vars (+ R +arm32-cl-vars-va+))
         (kind-va (+ +linux-arm32-heap-addr+ +linux-arm32-heap-size+ +linux-arm32-gc-guard+))
         (alloc-start +linux-arm32-heap-alloc-start+)
         (extra-bytes (reduce #'+ (mapcar #'cdr *arm32-cl-extra-maps*)))
         (extra-mb (reduce #'+ (mapcar (lambda (m) (1+ (ceiling (cdr m) #x100000)))
                                       *arm32-cl-extra-maps*)))
         (skip (mvm-make-label)) (map-pages (mvm-make-label)) (fdt (mvm-make-label))
         (fatal (mvm-make-label)) (msg-noram (mvm-make-label)) (msg-nomem (mvm-make-label)))
    (labels ((w (insn) (arm32-emit buf insn))
             (lbl () (mvm-make-label))
             (here (l) (arm32-emit-label buf l))
             (imm (r v) (arm32-load-imm32 buf r v))
             (bc (cc l) (arm32-b-cond buf cc l))
             (bswap (r tmp)
               ;; ARMv4-safe byte reverse (REV is ARMv6)
               (arm32-dp-reg buf +arm-dp-eor+ tmp r r :shift-type +arm-shift-ror+ :shift-amt 16)
               (arm32-bic-imm buf tmp tmp 8 #xFF)               ; #x00FF0000
               (arm32-dp-reg buf +arm-dp-mov+ r 0 r :shift-type +arm-shift-ror+ :shift-amt 8)
               (arm32-dp-reg buf +arm-dp-eor+ r r tmp :shift-type +arm-shift-lsr+ :shift-amt 8))
             (round-down (r bits)
               (arm32-lsr-imm buf r r bits)
               (arm32-lsl-imm buf r r bits))
             (zero-words (start-reg count-reg)
               ;; clobbers START-REG, COUNT-REG and r12; COUNT-REG words > 0
               (let ((top (lbl)))
                 (arm32-mov-imm buf +arm-r12+ 0 0)
                 (here top)
                 (arm32-str buf +arm-r12+ start-reg 0)
                 (arm32-add-imm buf start-reg start-reg 0 4)
                 (arm32-sub-imm buf count-reg count-reg 0 1)
                 (arm32-cmp-imm buf count-reg 0 0)
                 (bc +arm-cc-ne+ top)))
             (string-data (label text)
               (here label)
               (let ((bytes (map 'vector #'char-code (format nil "~%~A~%" text))))
                 (loop for i from 0 below (1+ (length bytes)) by 4
                       do (w (loop for k below 4
                                   sum (ash (if (< (+ i k) (length bytes)) (aref bytes (+ i k)) 0)
                                            (* 8 k))))))))
      ;; ---- word 0: over the length word and the subroutines; word 1: length
      (arm32-b buf skip)
      (w 0)                               ; patched: the image's length in bytes

      ;; ---- MAP-PAGES: r0 VA, r1 PA, r2 bytes (4 KB multiple), r3 page bits.
      ;;      Allocates an L2 table per new MB from the bump at [vars+12].
      ;;      Clobbers r0-r2, r4-r7, r12.  MMU off.
      (let ((top (lbl)) (done (lbl)) (have (lbl)) (set (lbl)))
        (here map-pages)
        (here top)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (bc +arm-cc-eq+ done)
        (imm +arm-r5+ vars)
        (arm32-ldr buf +arm-r5+ +arm-r5+ 8)                      ; L1
        (arm32-lsr-imm buf +arm-r4+ +arm-r0+ 20)
        (arm32-dp-reg buf +arm-dp-add+ +arm-r4+ +arm-r5+ +arm-r4+
                      :shift-type +arm-shift-lsl+ :shift-amt 2)   ; r4 = &L1[va>>20]
        (arm32-ldr buf +arm-r5+ +arm-r4+ 0)
        (arm32-cmp-imm buf +arm-r5+ 0 0)
        (bc +arm-cc-ne+ have)
        (imm +arm-r6+ vars)
        (arm32-ldr buf +arm-r5+ +arm-r6+ 12)
        (arm32-sub-imm buf +arm-r5+ +arm-r5+ 11 1)               ; - 1024
        (arm32-str buf +arm-r5+ +arm-r6+ 12)
        (arm32-mov buf +arm-r6+ +arm-r5+)
        (imm +arm-r7+ 256)
        (zero-words +arm-r6+ +arm-r7+)
        (arm32-orr-imm buf +arm-r6+ +arm-r5+ 0 (arm32-cl-coarse))
        (arm32-str buf +arm-r6+ +arm-r4+ 0)
        (arm32-b buf set)
        (here have)
        (round-down +arm-r5+ 10)
        (here set)
        (arm32-lsr-imm buf +arm-r6+ +arm-r0+ 12)
        (arm32-and-imm buf +arm-r6+ +arm-r6+ 0 #xFF)
        (arm32-dp-reg buf +arm-dp-add+ +arm-r6+ +arm-r5+ +arm-r6+
                      :shift-type +arm-shift-lsl+ :shift-amt 2)
        (arm32-orr buf +arm-r7+ +arm-r1+ +arm-r3+)
        (arm32-str buf +arm-r7+ +arm-r6+ 0)
        (arm32-add-imm buf +arm-r0+ +arm-r0+ 10 1)               ; + 4096
        (arm32-add-imm buf +arm-r1+ +arm-r1+ 10 1)
        (arm32-sub-imm buf +arm-r2+ +arm-r2+ 10 1)
        (arm32-b buf top)
        (here done)
        (arm32-bx buf +arm-lr+))

      ;; ---- FDT: r0 = a flattened device tree -> r0 = the size in the first
      ;;      /memory@... node's reg (its last cell), or 0.  Clobbers r1-r7, r12.
      (let ((tok (lbl)) (begin (lbl)) (endn (lbl)) (prop (lbl)) (skipname (lbl))
            (ismem (lbl)) (next (lbl)) (len16 (lbl)) (len8 (lbl)) (fail (lbl)))
        (here fdt)
        (arm32-ldr buf +arm-r1+ +arm-r0+ 0)
        (imm +arm-r2+ #xEDFE0DD0)                                ; #xD00DFEED, BE
        (arm32-cmp buf +arm-r1+ +arm-r2+)
        (bc +arm-cc-ne+ fail)
        (arm32-ldr buf +arm-r1+ +arm-r0+ 8)  (bswap +arm-r1+ +arm-r12+)
        (arm32-add buf +arm-r1+ +arm-r0+ +arm-r1+)               ; cursor
        (arm32-ldr buf +arm-r2+ +arm-r0+ 12) (bswap +arm-r2+ +arm-r12+)
        (arm32-add buf +arm-r2+ +arm-r0+ +arm-r2+)               ; strings
        (arm32-mov-imm buf +arm-r3+ 0 0)                         ; depth
        (arm32-mov-imm buf +arm-r4+ 0 0)                         ; inside /memory
        (here tok)
        (arm32-ldr-post buf +arm-r5+ +arm-r1+ 4) (bswap +arm-r5+ +arm-r12+)
        (arm32-cmp-imm buf +arm-r5+ 0 1) (bc +arm-cc-eq+ begin)
        (arm32-cmp-imm buf +arm-r5+ 0 2) (bc +arm-cc-eq+ endn)
        (arm32-cmp-imm buf +arm-r5+ 0 3) (bc +arm-cc-eq+ prop)
        (arm32-cmp-imm buf +arm-r5+ 0 4) (bc +arm-cc-eq+ tok)
        (arm32-b buf fail)                                       ; END (9) or junk
        (here begin)
        (arm32-add-imm buf +arm-r3+ +arm-r3+ 0 1)
        (arm32-cmp-imm buf +arm-r3+ 0 2)
        (bc +arm-cc-ne+ skipname)
        (loop for c across "memory" for k from 0
              do (arm32-ldrb buf +arm-r6+ +arm-r1+ k)
                 (arm32-cmp-imm buf +arm-r6+ 0 (char-code c))
                 (bc +arm-cc-ne+ skipname))
        (arm32-ldrb buf +arm-r6+ +arm-r1+ 6)
        (arm32-cmp-imm buf +arm-r6+ 0 0) (bc +arm-cc-eq+ ismem)
        (arm32-cmp-imm buf +arm-r6+ 0 (char-code #\@)) (bc +arm-cc-ne+ skipname)
        (here ismem)
        (arm32-mov-imm buf +arm-r4+ 0 1)
        (here skipname)
        (arm32-mem buf +arm-r6+ +arm-r1+ 1 :load t :byte t :post t)
        (arm32-cmp-imm buf +arm-r6+ 0 0)
        (bc +arm-cc-ne+ skipname)
        (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 3)
        (arm32-bic-imm buf +arm-r1+ +arm-r1+ 0 3)
        (arm32-b buf tok)
        (here endn)
        (arm32-cmp-imm buf +arm-r3+ 0 2)
        (arm32-mov-imm-cond buf +arm-cc-eq+ +arm-r4+ 0 0)
        (arm32-sub-imm buf +arm-r3+ +arm-r3+ 0 1)
        (arm32-b buf tok)
        (here prop)
        (arm32-ldr buf +arm-r6+ +arm-r1+ 0) (bswap +arm-r6+ +arm-r12+)   ; len
        (arm32-ldr buf +arm-r7+ +arm-r1+ 4) (bswap +arm-r7+ +arm-r12+)   ; nameoff
        (arm32-add buf +arm-r7+ +arm-r2+ +arm-r7+)
        (arm32-add-imm buf +arm-r5+ +arm-r1+ 0 8)                ; value
        (arm32-cmp-imm buf +arm-r4+ 0 0)
        (bc +arm-cc-eq+ next)
        (loop for c in (list (char-code #\r) (char-code #\e) (char-code #\g) 0) for k from 0
              do (arm32-ldrb buf +arm-r12+ +arm-r7+ k)
                 (arm32-cmp-imm buf +arm-r12+ 0 c)
                 (bc +arm-cc-ne+ next))
        (arm32-cmp-imm buf +arm-r6+ 0 16) (bc +arm-cc-eq+ len16)
        (arm32-cmp-imm buf +arm-r6+ 0 8)  (bc +arm-cc-eq+ len8)
        (arm32-b buf fail)
        (here len16)
        (arm32-ldr buf +arm-r0+ +arm-r5+ 12) (bswap +arm-r0+ +arm-r12+)
        (arm32-bx buf +arm-lr+)
        (here len8)
        (arm32-ldr buf +arm-r0+ +arm-r5+ 4) (bswap +arm-r0+ +arm-r12+)
        (arm32-bx buf +arm-lr+)
        (here next)
        (arm32-add buf +arm-r1+ +arm-r5+ +arm-r6+)
        (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 3)
        (arm32-bic-imm buf +arm-r1+ +arm-r1+ 0 3)
        (arm32-b buf tok)
        (here fail)
        (arm32-mov-imm buf +arm-r0+ 0 0)
        (arm32-bx buf +arm-lr+))

      ;; ---- FATAL: r0 = a NUL-terminated message (PA); print it on the UART
      ;;      (MMU off) and stop.
      (let ((top (lbl)) (stop (lbl)))
        (here fatal)
        (imm +arm-r1+ (arm32-cl-board :uart-pa))
        (here top)
        (arm32-mem buf +arm-r2+ +arm-r0+ 1 :load t :byte t :post t)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (bc +arm-cc-eq+ stop)
        (arm32-str buf +arm-r2+ +arm-r1+ 0)
        (arm32-b buf top)
        (here stop)
        (arm32-b buf stop))
      (string-data msg-noram "MODUS: no RAM size (no device tree or ATAGs in r2, and no MODUS_ARM32_RAM_MB)")
      (string-data msg-nomem "MODUS: not enough memory for this image")

      ;; =================================================================
      (here skip)
      (arm32-mov buf +arm-r11+ +arm-r2+)                         ; the DTB
      ;; ---- 1. the VFP (off out of reset; see boot-arm32.lisp's raspi2b entry)
      ;;      ARMv7 only: the ARMv5 board has none, and its floats are soft
      (when v7
        (w #xEE110F50)                   ; MRC p15,0,r0,c1,c0,2   CPACR
        (w #xE380060F)                   ; ORR r0,r0,#0x00F00000  cp10+cp11
        (w #xEE010F50)                   ; MCR p15,0,r0,c1,c0,2
        (w #xF57FF06F)                   ; ISB
        (w #xE3A00101)                   ; MOV r0,#0x40000000     FPEXC.EN
        (w #xEEE80A10))                  ; VMSR FPEXC,r0
      ;; ---- 2. the RAM size, before anything overwrites the device tree ---
      (imm +arm-r8+ vars)
      (if (plusp *arm32-cl-ram-bytes*)
          (imm +arm-r0+ *arm32-cl-ram-bytes*)
          (let ((have (lbl)) (top (lbl)) (none (lbl)))
            (arm32-mov buf +arm-r0+ +arm-r11+)
            (arm32-bl buf fdt)
            (arm32-cmp-imm buf +arm-r0+ 0 0)
            (bc +arm-cc-ne+ have)
            ;; ATAGs (QEMU's raw-image boot on boards without a device tree):
            ;; ATAG_CORE first, then (size-in-words, tag, ...) up to ATAG_NONE;
            ;; ATAG_MEM (#x54410002) is (size, start)
            (arm32-mov buf +arm-r1+ +arm-r11+)
            (arm32-ldr buf +arm-r2+ +arm-r1+ 4)
            (imm +arm-r3+ #x54410001)
            (arm32-cmp buf +arm-r2+ +arm-r3+)
            (bc +arm-cc-ne+ none)
            (here top)
            (arm32-ldr buf +arm-r2+ +arm-r1+ 0)                ; size in words
            (arm32-cmp-imm buf +arm-r2+ 0 0)
            (bc +arm-cc-eq+ none)                              ; ATAG_NONE
            (arm32-ldr buf +arm-r3+ +arm-r1+ 4)
            (imm +arm-r4+ #x54410002)
            (arm32-cmp buf +arm-r3+ +arm-r4+)
            (let ((next (lbl)))
              (bc +arm-cc-ne+ next)
              (arm32-ldr buf +arm-r0+ +arm-r1+ 8)              ; the size
              (arm32-b buf have)
              (here next))
            (arm32-dp-reg buf +arm-dp-add+ +arm-r1+ +arm-r1+ +arm-r2+
                          :shift-type +arm-shift-lsl+ :shift-amt 2)
            (arm32-b buf top)
            (here none)
            (arm32-mov-imm buf +arm-r0+ 0 0)
            (here have)))
      (arm32-cmp-imm buf +arm-r0+ 0 0)
      (let ((ok (lbl)))
        (bc +arm-cc-ne+ ok)
        (arm32-emit-pcrel-addr buf +arm-r0+ msg-noram)
        (arm32-b buf fatal)
        (here ok))
      (round-down +arm-r0+ 20)                                   ; whole MB
      (arm32-str buf +arm-r0+ +arm-r8+ 28)                       ; RAM bytes
      (imm +arm-r1+ R)
      (arm32-add buf +arm-r9+ +arm-r1+ +arm-r0+)                 ; r9 = E
      (arm32-str buf +arm-r9+ +arm-r8+ 0)
      ;; ---- 3. the layout --------------------------------------------------
      ;; the core's variables start empty (RAM is not zero on a real board)
      (arm32-mov-imm buf +arm-r0+ 0 0)
      (dolist (off '(32 36 40 44 48 52 56)) (arm32-str buf +arm-r0+ +arm-r8+ off))
      ;; pool = R + #x10000 + length, up to 4 KB
      (imm +arm-r1+ (+ R +arm32-cl-load-va+))
      (arm32-ldr buf +arm-r2+ +arm-r1+ 4)
      (arm32-add buf +arm-r1+ +arm-r1+ +arm-r2+)
      ;; A SAVED CORE (scripts/arm32-core.py) ends the file: its last 16 bytes
      ;; are "MCOR", the core's offset in the image, its length, 0.  The core
      ;; itself begins "MOC1".  Its PA goes to +56 (0: none).
      (let ((none (lbl)))
        (arm32-ldr buf +arm-r5+ +arm-r1+ -16)
        (imm +arm-r6+ #x524F434D)                                ; "MCOR"
        (arm32-cmp buf +arm-r5+ +arm-r6+)
        (bc +arm-cc-ne+ none)
        (arm32-ldr buf +arm-r6+ +arm-r1+ -12)
        (imm +arm-r7+ (+ R +arm32-cl-load-va+))
        (arm32-add buf +arm-r6+ +arm-r6+ +arm-r7+)
        (arm32-ldr buf +arm-r5+ +arm-r6+ 0)
        (imm +arm-r7+ #x31434F4D)                                ; "MOC1"
        (arm32-cmp buf +arm-r5+ +arm-r7+)
        (bc +arm-cc-ne+ none)
        (arm32-str buf +arm-r6+ +arm-r8+ 56)
        (here none))
      (imm +arm-r2+ #xFFF)
      (arm32-add buf +arm-r1+ +arm-r1+ +arm-r2+)
      (round-down +arm-r1+ 12)
      (arm32-str buf +arm-r1+ +arm-r8+ 4)                        ; pool
      ;; L1 = (E - 16 KB) & ~(16 KB - 1); the L2 bump starts at it, going down
      (arm32-sub-imm buf +arm-r2+ +arm-r9+ 9 1)                  ; - #x4000
      (round-down +arm-r2+ 14)
      (arm32-str buf +arm-r2+ +arm-r8+ 8)
      (arm32-str buf +arm-r2+ +arm-r8+ 12)
      ;; reserve L2 tables: 1 KB per MB of RAM (the heap span and kind map
      ;; are both inside RAM) + 8 for the stack, NIL, the switch, the extras
      (arm32-ldr buf +arm-r3+ +arm-r8+ 28)
      (arm32-lsr-imm buf +arm-r3+ +arm-r3+ 10)
      (imm +arm-r4+ (* 1024 (+ 8 extra-mb)))
      (arm32-add buf +arm-r3+ +arm-r3+ +arm-r4+)
      (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r3+)                 ; r2 = top of the pages
      ;; the stack: 1 MB, or 256 KB under 32 MB of RAM
      (arm32-ldr buf +arm-r3+ +arm-r8+ 28)
      (imm +arm-r4+ #x2000000)
      (arm32-cmp buf +arm-r3+ +arm-r4+)
      (imm +arm-r5+ #x100000)
      (imm +arm-r6+ #x40000)
      (arm32-mov-cond buf +arm-cc-cc+ +arm-r5+ +arm-r6+)
      (arm32-str buf +arm-r5+ +arm-r8+ 24)
      (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r5+)
      (imm +arm-r4+ (+ #x1000 extra-bytes))                       ; NIL's page, extras
      (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r4+)
      ;; A CORE BOOT: the low block, the two runs and their kind bytes are the
      ;; core's own pages, mapped in place (scripts/arm32-core.py lays each out
      ;; on a page); only the semispaces from B and their kind bytes take RAM.
      (let ((cold (lbl)) (ok (lbl)) (nomem (lbl)) (laid (lbl)))
        (arm32-ldr buf +arm-r7+ +arm-r8+ 56)
        (arm32-cmp-imm buf +arm-r7+ 0 0)
        (bc +arm-cc-eq+ cold)
        (loop for (hoff voff) in '((8 32) (12 36) (16 48) (20 52) (32 44))
              do (arm32-ldr buf +arm-r4+ +arm-r7+ hoff)
                 (arm32-str buf +arm-r4+ +arm-r8+ voff))
        (arm32-ldr buf +arm-r4+ +arm-r8+ 44)                     ; B
        ;; the boot-only code's pages (header +36 / +40, VAs) are dead once
        ;; the core is restored: RAM for the semispaces' first part
        (arm32-ldr buf +arm-r5+ +arm-r7+ 40)
        (arm32-ldr buf +arm-r6+ +arm-r7+ 36)
        (arm32-sub buf +arm-r5+ +arm-r5+ +arm-r6+)
        (arm32-str buf +arm-r5+ +arm-r8+ 64)                     ; tail bytes
        (imm +arm-r0+ R)
        (arm32-add buf +arm-r6+ +arm-r6+ +arm-r0+)
        (arm32-str buf +arm-r6+ +arm-r8+ 68)                     ; tail PA
        (arm32-sub buf +arm-r3+ +arm-r2+ +arm-r1+)
        (arm32-dp-reg buf +arm-dp-add+ +arm-r3+ +arm-r3+ +arm-r5+ :s 1)
        (bc +arm-cc-mi+ nomem)
        (arm32-dp-reg buf +arm-dp-sub+ +arm-r3+ +arm-r3+ +arm-r3+
                      :shift-type +arm-shift-lsr+ :shift-amt 4)
        (round-down +arm-r3+ 16)                                 ; 64 KB steps
        (imm +arm-r5+ *arm32-cl-max-heap*)
        (arm32-cmp buf +arm-r3+ +arm-r5+)
        (arm32-mov-cond buf +arm-cc-hi+ +arm-r3+ +arm-r5+)
        (imm +arm-r5+ (+ +linux-arm32-heap-addr+ +linux-arm32-heap-size+))
        (arm32-sub buf +arm-r5+ +arm-r5+ +arm-r4+)               ; below the guard
        (arm32-cmp buf +arm-r3+ +arm-r5+)
        (arm32-mov-cond buf +arm-cc-hi+ +arm-r3+ +arm-r5+)
        (round-down +arm-r3+ 16)
        (imm +arm-r5+ #x80000)                                   ; 512 KB at least
        (arm32-cmp buf +arm-r3+ +arm-r5+)
        (bc +arm-cc-cc+ nomem)
        (arm32-lsr-imm buf +arm-r5+ +arm-r3+ 1)
        (arm32-str buf +arm-r5+ +arm-r8+ 16)                     ; semispace size
        (arm32-add buf +arm-r5+ +arm-r4+ +arm-r3+)
        (imm +arm-r6+ +linux-arm32-heap-addr+)
        (arm32-sub buf +arm-r5+ +arm-r5+ +arm-r6+)
        (arm32-lsr-imm buf +arm-r5+ +arm-r5+ 4)
        (arm32-str buf +arm-r5+ +arm-r8+ 20)                     ; kind bytes, all
        (arm32-b buf laid)
        (here cold)
      ;; avail = r2 - pool (signed: it can be negative)
      (arm32-dp-reg buf +arm-dp-sub+ +arm-r3+ +arm-r2+ +arm-r1+ :s 1)
        (bc +arm-cc-mi+ nomem)
        ;; span = avail - avail/16, to 256 KB, capped
        (arm32-dp-reg buf +arm-dp-sub+ +arm-r3+ +arm-r3+ +arm-r3+
                      :shift-type +arm-shift-lsr+ :shift-amt 4)
        (round-down +arm-r3+ 18)
        (imm +arm-r4+ *arm32-cl-max-heap*)
        (arm32-cmp buf +arm-r3+ +arm-r4+)
        (arm32-mov-cond buf +arm-cc-hi+ +arm-r3+ +arm-r4+)
        (imm +arm-r4+ #x200000)                                  ; 2 MB at least
        (arm32-cmp buf +arm-r3+ +arm-r4+)
        (bc +arm-cc-cs+ ok)
        (here nomem)
        (arm32-emit-pcrel-addr buf +arm-r0+ msg-nomem)
        (arm32-b buf fatal)
        (here ok)
      (arm32-lsr-imm buf +arm-r4+ +arm-r3+ 1)
      (arm32-str buf +arm-r4+ +arm-r8+ 16)                       ; midpoint
      (arm32-lsr-imm buf +arm-r4+ +arm-r3+ 4)
      (arm32-str buf +arm-r4+ +arm-r8+ 20)                       ; kind bytes
      (imm +arm-r4+ +linux-arm32-heap-addr+)
      (arm32-str buf +arm-r4+ +arm-r8+ 44)                       ; B: the heap's base
        (here laid))
      ;; ---- 4. the L1 table -------------------------------------------------
      (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
      (imm +arm-r1+ 4096)
      (zero-words +arm-r0+ +arm-r1+)
      (flet ((sections (va-mb pa count-reg normal-p)
               ;; COUNT-REG sections from VA-MB at PA; clobbers r0, r1, COUNT-REG
               (let ((top (lbl)))
                 (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
                 (imm +arm-r1+ (* 4 va-mb))
                 (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                 (imm +arm-r1+ (arm32-cl-section va-mb pa normal-p))
                 (here top)
                 (arm32-str buf +arm-r1+ +arm-r0+ 0)
                 (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
                 (arm32-add-imm buf +arm-r1+ +arm-r1+ 6 1)       ; += #x100000
                 (arm32-sub-imm buf count-reg count-reg 0 1)
                 (arm32-cmp-imm buf count-reg 0 0)
                 (bc +arm-cc-ne+ top))))
        ;; the image and the stub's variables: VA 0 .. pool, as sections
        (arm32-ldr buf +arm-r2+ +arm-r8+ 4)
        (imm +arm-r3+ (- #xFFFFF R))
        (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)
        (arm32-lsr-imm buf +arm-r2+ +arm-r2+ 20)
        (sections 0 R +arm-r2+ t)
        (arm32-mov-imm buf +arm-r2+ 0 1)
        (sections (ash +arm32-cl-dev-va+ -20) (logand (arm32-cl-board :uart-pa) #xFFF00000)
                  +arm-r2+ nil)
        ;; the board's low windows (:LOW-MAPS): one uncached section each
        (dolist (m (arm32-cl-board :low-maps))
          (arm32-mov-imm buf +arm-r2+ 0 1)
          (sections (ash (first m) -20) (second m) +arm-r2+ nil))
        (arm32-mov-imm buf +arm-r2+ 0 1)
        (sections (ash R -20) R +arm-r2+ t))
      ;; ---- 5. the pages, up from the pool ---------------------------------
      (flet ((pages (va bytes-fn)
               ;; VA (a constant, or a function emitting r0 = VA) for the bytes
               ;; BYTES-FN leaves in r2, at the pool; the pool moves past them
               (funcall bytes-fn)
               (if (functionp va) (funcall va) (imm +arm-r0+ va))
               (arm32-ldr buf +arm-r1+ +arm-r8+ 4)
               (arm32-add buf +arm-r10+ +arm-r1+ +arm-r2+)
               (arm32-str buf +arm-r10+ +arm-r8+ 4)
               (imm +arm-r3+ (arm32-cl-small-page))
               (arm32-bl buf map-pages)))
        (let ((cold (lbl)) (both (lbl)))
          (arm32-ldr buf +arm-r0+ +arm-r8+ 56)
          (arm32-cmp-imm buf +arm-r0+ 0 0)
          (bc +arm-cc-eq+ cold)
          ;; a core boot: the core's pages in place -- the low block, the
          ;; object run, the cons run, the static kind bytes -- through a PA
          ;; cursor at +60; then the semispaces from B and the rest of the kind
          ;; map from the pool
          (flet ((at (va-fn bytes-fn)
                   (funcall bytes-fn)
                   (funcall va-fn)
                   (arm32-ldr buf +arm-r1+ +arm-r8+ 60)
                   (arm32-add buf +arm-r10+ +arm-r1+ +arm-r2+)
                   (arm32-str buf +arm-r10+ +arm-r8+ 60)
                   (imm +arm-r3+ (arm32-cl-small-page))
                   (arm32-bl buf map-pages))
                 (pgup (r) (imm +arm-r12+ #xFFF) (arm32-add buf r r +arm-r12+) (round-down r 12)))
            (arm32-ldr buf +arm-r0+ +arm-r8+ 56)
            (arm32-add-imm buf +arm-r0+ +arm-r0+ 10 1)           ; past the header page
            (arm32-str buf +arm-r0+ +arm-r8+ 60)
            (at (lambda () (imm +arm-r0+ +linux-arm32-heap-addr+))
                (lambda () (imm +arm-r2+ alloc-start)))
            (at (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 32))
                (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 36) (pgup +arm-r2+)
                           (arm32-ldr buf +arm-r0+ +arm-r8+ 32)
                           (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r0+)))
            (at (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 48) (round-down +arm-r0+ 12))
                (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 52) (pgup +arm-r2+)
                           (arm32-ldr buf +arm-r0+ +arm-r8+ 48) (round-down +arm-r0+ 12)
                           (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r0+)))
            (at (lambda () (imm +arm-r0+ kind-va))
                (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 56)
                           (arm32-ldr buf +arm-r2+ +arm-r2+ 24))))
          ;; the semispaces [B, B + 2S): the boot-only code's pages first (up
          ;; to 2S of them), the pool for the rest
          (arm32-ldr buf +arm-r2+ +arm-r8+ 16)
          (arm32-add buf +arm-r2+ +arm-r2+ +arm-r2+)              ; 2S
          (arm32-ldr buf +arm-r4+ +arm-r8+ 64)
          (arm32-cmp buf +arm-r4+ +arm-r2+)
          (arm32-mov-cond buf +arm-cc-hi+ +arm-r4+ +arm-r2+)
          (arm32-str buf +arm-r4+ +arm-r8+ 64)                   ; min(tail, 2S)
          (arm32-ldr buf +arm-r0+ +arm-r8+ 44)
          (arm32-ldr buf +arm-r1+ +arm-r8+ 68)
          (arm32-mov buf +arm-r2+ +arm-r4+)
          (imm +arm-r3+ (arm32-cl-small-page))
          (arm32-bl buf map-pages)
          (pages (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 44)
                            (arm32-ldr buf +arm-r12+ +arm-r8+ 64)
                            (arm32-add buf +arm-r0+ +arm-r0+ +arm-r12+))
                 (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 16)
                            (arm32-add buf +arm-r2+ +arm-r2+ +arm-r2+)
                            (arm32-ldr buf +arm-r12+ +arm-r8+ 64)
                            (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r12+)))
          (pages (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 56)
                            (arm32-ldr buf +arm-r0+ +arm-r0+ 24)
                            (imm +arm-r12+ kind-va)
                            (arm32-add buf +arm-r0+ +arm-r0+ +arm-r12+))
                 (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 20)
                            (arm32-ldr buf +arm-r0+ +arm-r8+ 56)
                            (arm32-ldr buf +arm-r0+ +arm-r0+ 24)
                            (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r0+)))
          (arm32-b buf both)
          (here cold)
          (pages +linux-arm32-heap-addr+
                 (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 16)
                            (arm32-add buf +arm-r2+ +arm-r2+ +arm-r2+)))
          (pages kind-va (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 20)))
          (here both))
        (pages (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 24)
                          (imm +arm-r0+ +arm32-cl-stack-top+)
                          (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r2+))
               (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 24)))
        (pages +arm32-cl-nil-va+ (lambda () (imm +arm-r2+ #x1000)))
        (dolist (m *arm32-cl-extra-maps*)
          (pages (car m) (let ((n (cdr m))) (lambda () (imm +arm-r2+ n))))))
      ;; ---- 6. MMU on, then into VA space ----------------------------------
      (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
      (w #xEE020F10)                     ; MCR p15,0,r0,c2,c0,0   TTBR0
      (arm32-mov-imm buf +arm-r1+ 0 0)
      (when v7 (w #xEE021F50))           ; MCR p15,0,r1,c2,c0,2   TTBCR = 0 (v7)
      (w #xEE081F17)                     ; MCR p15,0,r1,c8,c7,0   TLBIALL
      (w #xE3E01000)                     ; MVN r1,#0
      (w #xEE031F10)                     ; MCR p15,0,r1,c3,c0,0   DACR: all MANAGER
      (if v7
          (progn (w #xF57FF04F)          ; DSB
                 (w #xF57FF06F))         ; ISB
          (progn (arm32-mov-imm buf +arm-r1+ 0 0)
                 (w #xEE071F9A)))        ; MCR p15,0,r1,c7,c10,4  drain the write buffer (v5)
      (w #xEE111F10)                     ; MRC p15,0,r1,c1,c0,0   SCTLR
      (w #xE3811001)                     ; ORR r1,r1,#1           M
      (w #xE3811004)                     ; ORR r1,r1,#4           C
      (w #xE3811A01)                     ; ORR r1,r1,#0x1000      I
      (w #xE3C11002)                     ; BIC r1,r1,#2           A (unaligned OK)
      (w #xEE011F10)                     ; MCR p15,0,r1,c1,c0,0
      (if v7
          (w #xF57FF06F)                 ; ISB
          (progn (w #xE1A00000)          ; NOP x2: the ARM926's pipeline
                 (w #xE1A00000)))
      ;; still at PA R+..., identity-mapped; PC reads as here+8, so this
      ;; continues at the instruction after the NOP, R lower = its VA.
      ;; With RAM at 0 (versatilepb) PA = VA already.
      (if (zerop R)
          (progn (w #xE1A00000) (w #xE1A00000))
          (let ((enc (arm32-encode-imm R)))
            (unless enc (error "arm32 board ~A: RAM base #x~X is not an ARM immediate" *arm32-cl-board* R))
            (w (logior #xE24FF000 (ash (car enc) 8) (cdr enc)))   ; SUB pc,pc,#R
            (w #xE1A00000)))                                       ; NOP (skipped)
      ;; ---- 7. what the hosted stub does after its mmaps -------------------
      ;; the clock: an SP804 counts down from #xFFFFFFFF, free-running,
      ;; 32-bit, prescale 256 (QEMU: 1 MHz / 256 = 3906 Hz; 12.7 days to wrap)
      (let ((c (arm32-cl-clock)))
        (when (and (consp c) (eq (first c) :sp804))
          (imm +arm-r0+ (second c))
          (arm32-mov-imm buf +arm-r1+ 0 0)
          (arm32-str buf +arm-r1+ +arm-r0+ 8)                    ; Control: off
          (arm32-mvn buf +arm-r1+ +arm-r1+)
          (arm32-str buf +arm-r1+ +arm-r0+ 0)                    ; Load
          (arm32-mov-imm buf +arm-r1+ 0 #x8A)                    ; enable, /256, 32-bit
          (arm32-str buf +arm-r1+ +arm-r0+ 8)))
      (imm +arm-r8+ +arm32-cl-vars-va+)
      (arm32-load-imm32 buf +arm-sp+ +arm32-cl-stack-top+)
      ;; the kind map, zeroed past what the core brought (all of it, cold);
      ;; a cold boot zeroes the fixed block (hosted: a fresh mmap)
      (let ((cold (lbl)) (done (lbl)))
        (arm32-ldr buf +arm-r7+ +arm-r8+ 56)
        (arm32-cmp-imm buf +arm-r7+ 0 0)
        (bc +arm-cc-eq+ cold)
        (imm +arm-r0+ R)
        (arm32-sub buf +arm-r7+ +arm-r7+ +arm-r0+)               ; the header's VA
        (arm32-ldr buf +arm-r2+ +arm-r7+ 24)                     ; static kind bytes
        (imm +arm-r0+ kind-va)
        (arm32-add buf +arm-r0+ +arm-r0+ +arm-r2+)
        (arm32-ldr buf +arm-r1+ +arm-r8+ 20)
        (arm32-sub buf +arm-r1+ +arm-r1+ +arm-r2+)
        (arm32-lsr-imm buf +arm-r1+ +arm-r1+ 2)
        (zero-words +arm-r0+ +arm-r1+)
        (arm32-mov-imm buf +arm-r0+ 0 1)
        (arm32-str buf +arm-r0+ +arm-r8+ 40)                     ; the core flag
        (arm32-b buf done)
        (here cold)
        (imm +arm-r0+ kind-va)
        (arm32-ldr buf +arm-r1+ +arm-r8+ 20)
        (arm32-lsr-imm buf +arm-r1+ +arm-r1+ 2)
        (zero-words +arm-r0+ +arm-r1+)
        (imm +arm-r0+ +linux-arm32-heap-addr+)
        (imm +arm-r1+ (floor alloc-start 4))
        (zero-words +arm-r0+ +arm-r1+)
        (here done))
      ;; NIL's page: 1024 words of NIL, as the hosted stub writes it
      (arm32-load-imm32 buf +arm-r0+ +arm32-cl-nil-va+)
      (arm32-load-imm32 buf +arm-r12+ +nil-value+)
      (arm32-load-imm32 buf +arm-r1+ 1024)
      (let ((fill (lbl)))
        (here fill)
        (arm32-str buf +arm-r12+ +arm-r0+ 0)
        (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
        (arm32-sub-imm buf +arm-r1+ +arm-r1+ 0 1)
        (arm32-cmp-imm buf +arm-r1+ 0 0)
        (bc +arm-cc-ne+ fill))
      ;; From the midpoint: lr = midpoint, r12 = space_size, r1 = margin
      ;; = min(1 MB, space_size/4) 16-aligned -- the collector's rule exactly
      ;; (boot-linux-arm32's EMIT-LINUX-ARM32-ENTRY).  A core boot's semispaces
      ;; start at B with nothing below them: from B, to B + S, space S.
      (arm32-ldr buf +arm-lr+ +arm-r8+ 16)
      (arm32-ldr buf +arm-r6+ +arm-r8+ 44)                       ; B
      (arm32-ldr buf +arm-r12+ +arm-r8+ 40)
      (arm32-cmp-imm buf +arm-r12+ 0 0)
      (imm +arm-r12+ alloc-start)
      (arm32-mov-imm-cond buf +arm-cc-ne+ +arm-r12+ 0 0)          ; core: no low block below
      (arm32-sub buf +arm-r12+ +arm-lr+ +arm-r12+)
      (arm32-lsr-imm buf +arm-r1+ +arm-r12+ 2)
      (arm32-bic-imm buf +arm-r1+ +arm-r1+ 0 15)
      (imm +arm-r2+ +arm32-gc-overshoot-margin+)
      (arm32-cmp buf +arm-r1+ +arm-r2+)
      (arm32-mov-cond buf +arm-cc-hi+ +arm-r1+ +arm-r2+)
      ;; allocation registers + region 0's control block
      (arm32-sub buf +arm-r2+ +arm-lr+ +arm-r12+)                ; alloc-start, or 0
      (arm32-add buf +arm-r9+ +arm-r6+ +arm-r2+)                 ; VA
      (arm32-add buf +arm-r10+ +arm-r6+ +arm-lr+)
      (arm32-sub buf +arm-r10+ +arm-r10+ +arm-r1+)               ; VL
      (imm +arm-r2+ #x10000040)
      (arm32-str buf +arm-r9+ +arm-r2+ 0)                        ; [0x40] from_start
      (arm32-add buf +arm-r3+ +arm-r6+ +arm-lr+)
      (arm32-str buf +arm-r3+ +arm-r2+ 8)                        ; [0x48] to_start
      (arm32-str buf +arm-r12+ +arm-r2+ 16)                      ; [0x50] space_size
      (arm32-mov buf +arm-r3+ +arm-sp+)
      (arm32-str buf +arm-r3+ +arm-r2+ 24)                       ; [0x58] stack_base
      (arm32-mov-imm buf +arm-r3+ 0 0)
      (arm32-ldr buf +arm-r4+ +arm-r8+ 40)
      (arm32-cmp-imm buf +arm-r4+ 0 0)
      (arm32-ldr buf +arm-r4+ +arm-r8+ 56)
      (let ((cold (lbl)))
        (bc +arm-cc-eq+ cold)
        (imm +arm-r5+ R)
        (arm32-sub buf +arm-r4+ +arm-r4+ +arm-r5+)
        (arm32-ldr buf +arm-r3+ +arm-r4+ 4)                     ; the core's count
        (here cold))
      (arm32-str buf +arm-r3+ +arm-r2+ 32)                       ; [0x60] gc_count
      (arm32-load-imm32 buf +arm-r8+ +nil-value+)
      (arm32-mov-imm buf +arm-r11+ 0 0)                          ; base frame
      (arm32-resolve-fixups buf)
      (loop for b across (arm32-buffer-to-bytes buf)
            do (mvm-emit-byte mbuf b)))))

(defun armv7-cl-boot-descriptor ()
  "Boot descriptor for the bare ARM CL image (the board's MMU-remapped
   picture): :ARMV7 on virt, :ARM32 (ARMv5) on versatilepb."
  (list :arch (if (arm32-cl-v7-p) :armv7 :arm32)
        :entry-fn #'emit-arm32-cl-entry
        :load-addr +arm32-cl-load-va+
        :stack-top +arm32-cl-stack-top+
        :cons-base +linux-arm32-heap-addr+
        :general-base (+ +linux-arm32-heap-addr+ +linux-arm32-gc-midpoint+)
        :endianness :little))
