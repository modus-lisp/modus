;;;; boot-arm32-palm-loader.lisp -- the Palm Tungsten|E2's second stage: from the SD card to RAM.
;;;;
;;;; Cocoboot (the Palm OS application that starts Linux on these handhelds) reads its kernel into
;;;; one block of Palm OS feature memory (FtrPtrNew of the file's size) and gives up when the block
;;;; does not fit -- a few MB at most on a 32 MB device, where the Modus image and its saved core
;;;; are ~20.  So Cocoboot starts this instead, a few KB (the build writes it beside the image as
;;;; OUT.loader for board palmte2), and it does what Cocoboot cannot: the image comes off the SD
;;;; card, a file MODUS.BIN in the root of its FAT16 or FAT32 volume, straight to RAM + #x10000,
;;;; where the image runs (QEMU's -kernel puts it there too), and it starts there as Cocoboot
;;;; would start it: r0 = 0, r1 = the machine number, r2 = the ATAG list.
;;;;
;;;; Entered as Cocoboot enters a raw kernel (arm/boot.c): MMU and data cache off, the
;;;; instruction cache on, interrupts off, running wherever Palm OS put the file; r1 = the machine
;;;; (844), r2 = the ATAGs at RAM + #x100.  Position-independent: it copies itself to RAM + #x4000
;;;; first (the 48 KB between the ATAGs and the image; its two sector buffers, variables and stack
;;;; follow it there), since the image is about to be read over wherever it is now.
;;;;
;;;; The card is powered off and on first (GPIO55, as Linux's palmte2 has it: Palm OS powers an
;;;; idle card off), its pins set as Linux sets them.
;;;; The SD card through the PXA255's MMC controller (#x41100000), polled, one bit wide, one
;;;; 512-byte block a command: CMD0, CMD8 (a version-1 card does not answer), CMD55 + ACMD41 until
;;;; ready (its CCS bit: block addressing), CMD2, CMD3 (the RCA), CMD7, CMD16, then CMD17 a block.
;;;; The response FIFO's halfwords (MMC_RES) start with the response's bits 47..32 -- the command's
;;;; index, then the payload's top byte (Linux's pxamci; QEMU's model packs them the same way): the
;;;; OCR's top byte and the RCA's high byte are the first halfword's low byte, the RCA's low byte
;;;; the second's high byte.
;;;;
;;;; A failure says which step on FFUART ("SDL!" and a letter) -- QEMU's console -- and on the
;;;; device fills the screen Palm OS left on (its frame through LCD DMA descriptor 0) with a colour:
;;;;   A red      the loader overlaps RAM + #x4000         F magenta  not 512-byte sectors
;;;;   B orange   the card never became ready (ACMD41)    G grey     no MODUS.BIN in the root
;;;;   C yellow   no CID (CMD2)                            H white    its cluster chain ends early
;;;;   D green    no RCA (CMD3)                            I brown    a block read's command failed
;;;;   E blue     no FAT volume (no #x55AA)                J cyan     the clock never stopped
;;;;                                                       K navy     no data from a block read
;;;;                                                       L purple   a block read never ended
;;;;                                                       M pink     the card answered ACMD41 but
;;;;                                                                  never became ready
;;;; B is the card silent to ACMD41 (no power, no clock, no card).
;;;; Tested under QEMU's tosa (vessel tools/palm/palm-sd.py: the card an -drive if=sd).

(in-package :modus.mvm)

(defconstant +palm-loader-scratch+ #x4000 "RAM + this: where the loader runs, its buffers after it.")
(defconstant +palm-loader-name+ "MODUS   BIN" "The image's 8.3 name, as a FAT directory entry has it.")

(defun palmte2-sd-loader-bytes ()
  "The second stage's bytes (see the file header)."
  (let* ((buf (make-arm32-buffer))
         (R (arm32-cl-board :ram-pa))
         (scr (+ R +palm-loader-scratch+))
         (sbuf (+ R #x6000)) (fatbuf (+ R #x6200)) (vars (+ R #x6400)) (stack (+ R #x8000))
         (image (+ R #x10000))
         (mmc #x41100000) (uart #x40100000)
         (r0 +arm-r0+) (r1 +arm-r1+) (r2 +arm-r2+) (r3 +arm-r3+) (r4 +arm-r4+) (r5 +arm-r5+)
         (r6 +arm-r6+) (r7 +arm-r7+) (r8 +arm-r8+) (r9 +arm-r9+) (r10 +arm-r10+) (r11 +arm-r11+)
         (r12 +arm-r12+) (sp +arm-sp+) (lr +arm-lr+)
         (entry (mvm-make-label)) (main (mvm-make-label)) (end (mvm-make-label))
         (fail (mvm-make-label)) (cmd (mvm-make-label)) (read-sector (mvm-make-label))
         (get16 (mvm-make-label)) (get32 (mvm-make-label)) (clus2sec (mvm-make-label))
         (next-cluster (mvm-make-label)) (scan (mvm-make-label)) (putc (mvm-make-label))
         (puts (mvm-make-label)) (name (mvm-make-label))
         (msg-hello (mvm-make-label)) (msg-load (mvm-make-label)) (msg-go (mvm-make-label))
         (msg-fail (mvm-make-label)) (colours (mvm-make-label)))
    (labels ((w (insn) (arm32-emit buf insn))
             (lbl () (mvm-make-label))
             (here (l) (arm32-emit-label buf l))
             (imm (r v) (arm32-load-imm32 buf r v))
             (bc (cc l) (arm32-b-cond buf cc l))
             (enc (v) (or (arm32-encode-imm v) (error "palm loader: #x~X is no ARM immediate" v)))
             (dpi (op rd rn v &key (s 0) (cond +arm-cc-al+))
               (let ((e (enc v))) (arm32-dp-imm buf op rd rn (car e) (cdr e) :s s :cond cond)))
             (addi (rd rn v)                    ; through r12 when V is no immediate
               (if (arm32-encode-imm v)
                   (dpi +arm-dp-add+ rd rn v)
                   (progn (imm r12 v) (arm32-add buf rd rn r12))))
             (subs (rd rn v) (dpi +arm-dp-sub+ rd rn v :s 1))
             (andi (rd rn v) (dpi +arm-dp-and+ rd rn v))
             (orri (rd rn v &key (cond +arm-cc-al+)) (dpi +arm-dp-orr+ rd rn v :cond cond))
             (movi (rd v &optional (cond +arm-cc-al+)) (dpi +arm-dp-mov+ rd 0 v :cond cond))
             (cmpi (rn v) (dpi +arm-dp-cmp+ 0 rn v :s 1))
             (tsti (rn v) (dpi +arm-dp-tst+ 0 rn v :s 1))
             (shift (rd rm type amt &optional (cond +arm-cc-al+))
               (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm :shift-type type :shift-amt amt :cond cond))
             (lo16 (rd rm)                      ; rd = rm & #xFFFF
               (shift rd rm +arm-shift-lsl+ 16) (shift rd rd +arm-shift-lsr+ 16))
             (die (code) (movi r0 code) (arm32-b buf fail))
             (wait-bit (reg off mask timeout-code &key (set t))
               ;; spin until [r4+OFF] & MASK is (SET: nonzero, else zero); TIMEOUT-CODE on giving up
               (let ((top (lbl)) (ok (lbl)))
                 (imm r12 4000000)
                 (here top)
                 (arm32-ldr buf reg r4 off)
                 (if (arm32-encode-imm mask) (tsti reg mask) (progn (imm r3 mask) (arm32-tst buf reg r3)))
                 (bc (if set +arm-cc-ne+ +arm-cc-eq+) ok)
                 (subs r12 r12 1)
                 (bc +arm-cc-ne+ top)
                 (die timeout-code)
                 (here ok)))
             (delay (ticks)
               ;; spin TICKS of the OS timer (OSCR, 3.6864 MHz; Palm OS keeps it running).  r1-r3, r12
               (let ((top (lbl)))
                 (imm r1 #x40A00010)
                 (arm32-ldr buf r2 r1 0)
                 (imm r12 ticks)
                 (here top)
                 (arm32-ldr buf r3 r1 0)
                 (arm32-sub buf r3 r3 r2)
                 (arm32-cmp buf r3 r12)
                 (bc +arm-cc-cc+ top)))
             (clock-off ()
               ;; STRPCL stop, until CLK_EN is clear: the rate (CLKRT) is changed only with it off
               (movi r3 1) (arm32-str buf r3 r4 #x00)
               (wait-bit r3 #x04 #x100 9 :set nil))
             (text (label s)
               (here label)
               (let ((bytes (map 'vector #'char-code s)))
                 (loop for i from 0 below (1+ (length bytes)) by 4
                       do (w (loop for k below 4
                                   sum (ash (if (< (+ i k) (length bytes)) (aref bytes (+ i k)) 0)
                                            (* 8 k))))))))
      ;; ==== where it was put: to RAM + #x4000 ===========================================
      (here entry)
      (arm32-mov buf r10 r1)                                     ; the machine
      (arm32-mov buf r9 r2)                                      ; the ATAGs
      (cmpi r9 0)
      (let ((have (lbl)))
        (bc +arm-cc-ne+ have)
        (imm r9 (+ R #x100))                                     ; Cocoboot's place for them
        (here have))
      (arm32-emit-pcrel-addr buf r0 entry)
      (arm32-emit-pcrel-addr buf r1 end)
      (imm r2 scr)
      (let ((copy (lbl)) (jump (lbl)) (top (lbl)))
        (arm32-cmp buf r0 r2)
        (bc +arm-cc-eq+ jump)                                    ; already there
        ;; overlap: [r0, r1) against [scr, scr + (r1 - r0))
        (arm32-sub buf r3 r1 r0)
        (arm32-add buf r3 r3 r2)                                 ; r3 = scr's end
        (arm32-cmp buf r0 r3)
        (bc +arm-cc-cs+ copy)
        (arm32-cmp buf r1 r2)
        (bc +arm-cc-ls+ copy)
        (die 0)
        (here copy)
        (arm32-mov buf r3 r0)
        (here top)
        (arm32-ldr buf r12 r3 0)
        (arm32-str buf r12 r2 0)
        (addi r3 r3 4)
        (addi r2 r2 4)
        (arm32-cmp buf r3 r1)
        (bc +arm-cc-cc+ top)
        (here jump)
        (w #xEE070F15)                                           ; MCR p15,0,r0,c7,c5,0: I-cache
        (arm32-emit-pcrel-addr buf r3 main)
        (arm32-sub buf r3 r3 r0)                                 ; main's offset
        (imm r12 scr)
        (arm32-add buf r12 r12 r3)
        (arm32-bx buf r12))

      ;; ==== at RAM + #x4000 =================================================================
      (here main)
      (imm sp stack)
      (imm r11 vars)
      (imm r4 mmc)
      ;; FFUART on (the unit-enable bit; 8N1) for QEMU's console
      (imm r0 uart)
      (movi r1 #x03) (arm32-str buf r1 r0 #x0C)
      (movi r1 #x40) (arm32-str buf r1 r0 #x04)
      (arm32-emit-pcrel-addr buf r0 msg-hello) (arm32-bl buf puts)
      ;; the MMC unit's clock (CKEN bit 12)
      (imm r0 #x41300004)
      (arm32-ldr buf r1 r0 0) (orri r1 r1 #x1000) (arm32-str buf r1 r0 0)
      ;; the pins as Linux's palmte2 has them: GPIO6 MMCLK, GPIO8 MMCCS0 (alternate function 1, out),
      ;; GPIO55 the card's power (a GPIO, out, high = on).  Palm OS powers an idle card off: power
      ;; it off for 100 ms and on, then 100 ms more, so it starts from reset whatever it was doing
      (imm r5 #x40E00000)
      (arm32-ldr buf r0 r5 #x54)                                 ; GAFR0_L
      (dpi +arm-dp-bic+ r0 r0 #x33000) (orri r0 r0 #x11000)
      (arm32-str buf r0 r5 #x54)
      (arm32-ldr buf r0 r5 #x0C) (orri r0 r0 #x140) (arm32-str buf r0 r5 #x0C)   ; GPDR0: 6, 8 out
      (arm32-ldr buf r0 r5 #x68)                                 ; GAFR1_U: GPIO55 a GPIO
      (dpi +arm-dp-bic+ r0 r0 #xC000) (arm32-str buf r0 r5 #x68)
      (arm32-ldr buf r0 r5 #x10) (orri r0 r0 #x800000) (arm32-str buf r0 r5 #x10) ; GPDR1: 55 out
      (clock-off)
      (imm r0 #x800000) (arm32-str buf r0 r5 #x28)               ; GPCR1: power off
      (delay 368640)
      (imm r5 #x40E00000) (imm r0 #x800000) (arm32-str buf r0 r5 #x1C) ; GPSR1: power on
      (delay 368640)
      (movi r0 6) (arm32-str buf r0 r4 #x08)                    ; CLKRT: 312.5 kHz
      (movi r0 0) (arm32-str buf r0 r4 #x0C)                    ; SPI off
      (imm r0 #x1FFF) (arm32-str buf r0 r4 #x28)                ; every interrupt masked
      ;; CMD0 after the 80 initial clocks (CMDAT INIT), no response
      (movi r0 0) (movi r1 0) (movi r2 #x40) (arm32-bl buf cmd)
      ;; CMD8 (2.7-3.6 V, pattern #xAA): answered by a version-2 card
      (movi r0 8) (imm r1 #x1AA) (movi r2 1) (arm32-bl buf cmd)
      (imm r5 #x00FF8000)
      (tsti r0 2)                                                ; answered: HCS
      (orri r5 r5 #x40000000 :cond +arm-cc-eq+)
      ;; ACMD41 until the card is ready (the OCR's top bit)
      (imm r6 20000)
      (movi r7 0)                                                ; any answer to ACMD41 yet
      (let ((top (lbl)) (ready (lbl)) (mute (lbl)))
        (here top)
        (movi r0 55) (movi r1 0) (movi r2 1) (arm32-bl buf cmd)
        (movi r0 41) (arm32-mov buf r1 r5) (movi r2 3) (arm32-bl buf cmd)
        (tsti r0 2) (movi r7 1 +arm-cc-eq+)
        (andi r3 r1 #xFF)
        (tsti r3 #x80)
        (bc +arm-cc-ne+ ready)
        (subs r6 r6 1)
        (bc +arm-cc-ne+ top)
        (cmpi r7 0) (bc +arm-cc-eq+ mute)
        (die 12)                                                 ; answered, never ready
        (here mute)
        (die 1)                                                  ; never answered
        (here ready)
        (andi r3 r3 #x40)                                        ; CCS: block addressing
        (arm32-str buf r3 r11 32))
      ;; CMD2 (CID, R2) and CMD3 (the RCA, R6)
      (movi r0 2) (movi r1 0) (movi r2 2) (arm32-bl buf cmd)
      (tsti r0 2) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 2) (here ok))
      (movi r0 3) (movi r1 0) (movi r2 1) (arm32-bl buf cmd)
      (tsti r0 2) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 3) (here ok))
      (andi r3 r1 #xFF)                                          ; the RCA's high byte
      (shift r12 r2 +arm-shift-lsr+ 8)                           ; ... and its low byte
      (shift r3 r3 +arm-shift-lsl+ 24)
      (arm32-dp-reg buf +arm-dp-orr+ r3 r3 r12 :shift-type +arm-shift-lsl+ :shift-amt 16)
      (arm32-str buf r3 r11 36)
      ;; CMD7 (select, R1b), CMD16 (512-byte blocks), then 20 MHz
      (movi r0 7) (arm32-ldr buf r1 r11 36) (movi r2 #x21) (arm32-bl buf cmd)
      (movi r0 16) (imm r1 512) (movi r2 1) (arm32-bl buf cmd)
      (clock-off)
      (movi r0 0) (arm32-str buf r0 r4 #x08)
      (imm r0 #xFFFFFFFF) (arm32-str buf r0 r11 40)             ; no FAT sector cached
      ;; ---- the volume: sector 0, a partition table's first entry or a boot sector itself
      (imm r7 sbuf)
      (movi r0 0) (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
      (arm32-ldrb buf r0 r7 #x1FE) (cmpi r0 #x55) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 4) (here ok))
      (arm32-ldrb buf r0 r7 #x1FF) (cmpi r0 #xAA) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 4) (here ok))
      (let ((bpb0 (lbl)) (bpb (lbl)))
        (arm32-ldrb buf r0 r7 0)
        (cmpi r0 #xEB) (bc +arm-cc-eq+ bpb0)
        (cmpi r0 #xE9) (bc +arm-cc-eq+ bpb0)
        (addi r0 r7 #x1C6) (arm32-bl buf get32)                  ; partition 1's first sector
        (arm32-str buf r0 r11 0)
        (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
        (arm32-b buf bpb)
        (here bpb0)
        (movi r0 0) (arm32-str buf r0 r11 0)
        (here bpb))
      (addi r0 r7 #x0B) (arm32-bl buf get16)
      (imm r1 512) (arm32-cmp buf r0 r1) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 5) (here ok))
      (arm32-ldrb buf r0 r7 #x0D) (arm32-str buf r0 r11 4)      ; sectors a cluster
      (addi r0 r7 #x0E) (arm32-bl buf get16)                     ; reserved sectors
      (arm32-ldr buf r1 r11 0) (arm32-add buf r0 r0 r1)
      (arm32-str buf r0 r11 8)                                   ; the FAT's first sector
      (addi r0 r7 #x16) (arm32-bl buf get16)
      (arm32-mov buf r6 r0) (movi r8 0)
      (let ((f16 (lbl)))
        (cmpi r6 0) (bc +arm-cc-ne+ f16)
        (addi r0 r7 #x24) (arm32-bl buf get32) (arm32-mov buf r6 r0)
        (movi r8 1)
        (addi r0 r7 #x2C) (arm32-bl buf get32) (arm32-str buf r0 r11 28)   ; the root's cluster
        (here f16))
      (arm32-str buf r8 r11 24)                                  ; FAT32?
      (arm32-ldrb buf r0 r7 #x10)
      (arm32-mul buf r1 r0 r6)                                   ; the FATs' sectors
      (arm32-ldr buf r2 r11 8) (arm32-add buf r1 r1 r2)
      (arm32-str buf r1 r11 16)                                  ; FAT16's root directory
      (addi r0 r7 #x11) (arm32-bl buf get16)
      (shift r0 r0 +arm-shift-lsr+ 4)
      (arm32-str buf r0 r11 20)                                  ; ... its sectors
      (arm32-ldr buf r1 r11 16) (arm32-add buf r1 r1 r0)
      (arm32-str buf r1 r11 12)                                  ; the first data sector
      ;; ---- MODUS.BIN in the root directory (r0: its entry)
      (let ((d32 (lbl)) (top16 (lbl)) (found (lbl)) (none (lbl)))
        (arm32-ldr buf r0 r11 24) (cmpi r0 0) (bc +arm-cc-ne+ d32)
        (arm32-ldr buf r5 r11 16) (arm32-ldr buf r8 r11 20)
        (here top16)
        (cmpi r8 0) (bc +arm-cc-eq+ none)
        (arm32-mov buf r0 r5) (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
        (arm32-bl buf scan)
        (cmpi r0 0) (bc +arm-cc-ne+ found)
        (addi r5 r5 1) (subs r8 r8 1) (arm32-b buf top16)
        (here d32)
        (arm32-ldr buf r6 r11 28)
        (let ((clus (lbl)) (sec (lbl)) (more (lbl)))
          (here clus)
          (arm32-mov buf r0 r6) (arm32-bl buf clus2sec) (arm32-mov buf r5 r0)
          (arm32-ldr buf r8 r11 4)
          (here sec)
          (arm32-mov buf r0 r5) (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
          (arm32-bl buf scan)
          (cmpi r0 0) (bc +arm-cc-ne+ found)
          (addi r5 r5 1) (subs r8 r8 1) (bc +arm-cc-ne+ sec)
          (arm32-mov buf r0 r6) (arm32-bl buf next-cluster)
          (cmpi r1 0) (bc +arm-cc-eq+ more)
          (arm32-b buf none)
          (here more)
          (arm32-mov buf r6 r0) (arm32-b buf clus))
        (here none) (die 6)
        (here found)
        (cmpi r0 1) (bc +arm-cc-eq+ none))                       ; 1: the directory's end
      ;; ---- the file: its clusters, a sector at a time, to RAM + #x10000
      (arm32-mov buf r7 r0)
      (addi r0 r7 #x1A) (arm32-bl buf get16) (arm32-mov buf r5 r0)
      (arm32-ldr buf r1 r11 24)
      (let ((lo (lbl)))
        (cmpi r1 0) (bc +arm-cc-eq+ lo)
        (addi r0 r7 #x14) (arm32-bl buf get16)
        (arm32-dp-reg buf +arm-dp-orr+ r5 r5 r0 :shift-type +arm-shift-lsl+ :shift-amt 16)
        (here lo))
      (addi r0 r7 #x1C) (arm32-bl buf get32) (arm32-mov buf r6 r0)   ; its bytes
      (arm32-emit-pcrel-addr buf r0 msg-load) (arm32-bl buf puts)
      (imm r7 image)
      (let ((clus (lbl)) (sec (lbl)) (done (lbl)) (more (lbl)))
        (here clus)
        (arm32-mov buf r0 r5) (arm32-bl buf clus2sec) (arm32-mov buf r8 r0)
        (arm32-ldr buf r0 r11 4) (arm32-str buf r0 r11 48)
        (here sec)
        (arm32-mov buf r0 r8) (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
        (addi r7 r7 512) (addi r8 r8 1)
        (subs r6 r6 512)
        (bc +arm-cc-le+ done)
        ;; a dot a MB on the console
        (let ((nodot (lbl)))
          (shift r0 r7 +arm-shift-lsl+ 12) (cmpi r0 0) (bc +arm-cc-ne+ nodot)
          (movi r0 46) (arm32-bl buf putc)
          (here nodot))
        (arm32-ldr buf r0 r11 48) (subs r0 r0 1) (arm32-str buf r0 r11 48)
        (bc +arm-cc-ne+ sec)
        (arm32-mov buf r0 r5) (arm32-bl buf next-cluster)
        (cmpi r1 0) (bc +arm-cc-eq+ more)
        (die 7)
        (here more)
        (arm32-mov buf r5 r0) (arm32-b buf clus)
        (here done))
      (arm32-emit-pcrel-addr buf r0 msg-go) (arm32-bl buf puts)
      ;; ---- into the image, as Cocoboot would have started it
      (w #xEE070F15)                                             ; the I-cache: the image is new
      (movi r0 0)
      (arm32-mov buf r1 r10)
      (arm32-mov buf r2 r9)
      (imm r12 image)
      (arm32-bx buf r12)

      ;; ==== CMD: r0 index, r1 argument, r2 CMDAT -> r0 STAT, r1-r3 the response's first
      ;;      halfwords.  Clobbers r12.  Clock stopped, the registers set, the clock started.
      (here cmd)
      (movi r3 1) (arm32-str buf r3 r4 #x00)                     ; STRPCL: stop
      (wait-bit r3 #x04 #x100 9 :set nil)                        ; ... until CLK_EN is clear
      (arm32-str buf r0 r4 #x30)
      (shift r3 r1 +arm-shift-lsr+ 16) (arm32-str buf r3 r4 #x34)
      (lo16 r3 r1) (arm32-str buf r3 r4 #x38)
      (movi r3 #x7F) (arm32-str buf r3 r4 #x14)                  ; RESTO
      (imm r3 #xFFFF) (arm32-str buf r3 r4 #x18)                 ; RDTO
      (arm32-str buf r2 r4 #x10)                                 ; CMDAT
      (movi r3 2) (arm32-str buf r3 r4 #x00)                     ; STRPCL: start
      (let ((top (lbl)) (ok (lbl)))
        (imm r12 4000000)
        (here top)
        (arm32-ldr buf r0 r4 #x04)
        (imm r3 #x2002) (arm32-tst buf r0 r3)                    ; END_CMD_RES | TIME_OUT_RES
        (bc +arm-cc-ne+ ok)
        (subs r12 r12 1) (bc +arm-cc-ne+ top)
        (orri r0 r0 2)                                           ; gave up: a time-out
        (here ok))
      (andi r12 r2 3)                                            ; the response's format
      (arm32-ldr buf r1 r4 #x3C) (lo16 r1 r1)
      (arm32-ldr buf r2 r4 #x3C) (lo16 r2 r2)
      (arm32-ldr buf r3 r4 #x3C) (lo16 r3 r3)
      ;; an R2 (136 bits) is eight halfwords: the rest out, or they lead the next response
      (let ((done (lbl)))
        (cmpi r12 2) (bc +arm-cc-ne+ done)
        (dotimes (i 5) (arm32-ldr buf r12 r4 #x3C))
        (here done))
      (arm32-bx buf lr)

      ;; ==== READ-SECTOR: r0 the sector, r1 where (512 bytes).  Clobbers r0-r3, r12.
      (here read-sector)
      (arm32-push buf (logior (ash 1 r5) (ash 1 lr)))
      (arm32-mov buf r5 r1)
      (arm32-ldr buf r2 r11 32) (cmpi r2 0)
      (shift r0 r0 +arm-shift-lsl+ 9 +arm-cc-eq+)                ; a byte address unless CCS
      (imm r2 512) (arm32-str buf r2 r4 #x1C)                    ; BLKLEN
      (movi r2 1) (arm32-str buf r2 r4 #x20)                     ; NUMBLK
      (arm32-mov buf r1 r0) (movi r0 17) (movi r2 5)             ; R1, data
      (arm32-bl buf cmd)
      (tsti r0 2) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 8) (here ok))
      (movi r2 16)                                               ; 16 x 32 bytes
      (let ((chunk (lbl)) (byte (lbl)))
        (here chunk)
        (wait-bit r0 #x2C #x20 10)                               ; I_REG RXFIFO_RD_REQ
        (movi r3 32)
        (here byte)
        (arm32-ldrb buf r0 r4 #x40)
        (arm32-strb buf r0 r5 0)
        (addi r5 r5 1)
        (subs r3 r3 1) (bc +arm-cc-ne+ byte)
        (subs r2 r2 1) (bc +arm-cc-ne+ chunk))
      (wait-bit r0 #x04 #x800 11)                                ; STAT DATA_TRAN_DONE
      (arm32-pop buf (logior (ash 1 r5) (ash 1 15)))

      ;; ==== GET16 / GET32: r0 an address, maybe unaligned -> r0 its little-endian value
      (here get16)
      (arm32-ldrb buf r1 r0 0) (arm32-ldrb buf r2 r0 1)
      (arm32-dp-reg buf +arm-dp-orr+ r0 r1 r2 :shift-type +arm-shift-lsl+ :shift-amt 8)
      (arm32-bx buf lr)
      (here get32)
      (arm32-ldrb buf r1 r0 0) (arm32-ldrb buf r2 r0 1)
      (arm32-dp-reg buf +arm-dp-orr+ r1 r1 r2 :shift-type +arm-shift-lsl+ :shift-amt 8)
      (arm32-ldrb buf r2 r0 2)
      (arm32-dp-reg buf +arm-dp-orr+ r1 r1 r2 :shift-type +arm-shift-lsl+ :shift-amt 16)
      (arm32-ldrb buf r2 r0 3)
      (arm32-dp-reg buf +arm-dp-orr+ r0 r1 r2 :shift-type +arm-shift-lsl+ :shift-amt 24)
      (arm32-bx buf lr)

      ;; ==== CLUS2SEC: r0 a cluster -> r0 its first sector
      (here clus2sec)
      (subs r0 r0 2)
      (arm32-ldr buf r1 r11 4)
      (arm32-mul buf r2 r0 r1)
      (arm32-ldr buf r1 r11 12)
      (arm32-add buf r0 r2 r1)
      (arm32-bx buf lr)

      ;; ==== NEXT-CLUSTER: r0 a cluster -> r0 the next, r1 nonzero at the chain's end
      (here next-cluster)
      (arm32-push buf (logior (ash 1 r5) (ash 1 r6) (ash 1 lr)))
      (arm32-ldr buf r5 r11 24)
      (cmpi r5 0)
      (shift r6 r0 +arm-shift-lsl+ 1 +arm-cc-eq+)                ; FAT16: 2 bytes an entry
      (shift r6 r0 +arm-shift-lsl+ 2 +arm-cc-ne+)                ; FAT32: 4
      (shift r0 r6 +arm-shift-lsr+ 9)
      (arm32-ldr buf r1 r11 8) (arm32-add buf r0 r0 r1)          ; its FAT sector
      (arm32-ldr buf r1 r11 40)
      (arm32-cmp buf r0 r1)
      (let ((cached (lbl)))
        (bc +arm-cc-eq+ cached)
        (arm32-str buf r0 r11 40)
        (imm r1 fatbuf) (arm32-bl buf read-sector)
        (here cached))
      (shift r6 r6 +arm-shift-lsl+ 23) (shift r6 r6 +arm-shift-lsr+ 23)   ; its offset there
      (imm r0 fatbuf) (arm32-add buf r0 r0 r6)
      (let ((f32 (lbl)) (check (lbl)) (out (lbl)))
        (cmpi r5 0) (bc +arm-cc-ne+ f32)
        (arm32-bl buf get16)
        (imm r3 #xFFF8)
        (arm32-b buf check)
        (here f32)
        (arm32-bl buf get32)
        (dpi +arm-dp-bic+ r0 r0 #xF0000000)
        (imm r3 #x0FFFFFF8)
        (here check)
        (movi r1 1)                                              ; the end: an end mark ...
        (arm32-cmp buf r0 r3) (bc +arm-cc-cs+ out)
        (cmpi r0 2) (bc +arm-cc-cc+ out)                         ; ... or a free or reserved one
        (movi r1 0)
        (here out))
      (arm32-pop buf (logior (ash 1 r5) (ash 1 r6) (ash 1 15)))

      ;; ==== SCAN: the directory sector in the sector buffer -> r0 MODUS.BIN's entry, 1 at the
      ;;      directory's end, 0 if neither here.  Clobbers r1-r3, r12.
      (here scan)
      (arm32-push buf (logior (ash 1 r5) (ash 1 r6) (ash 1 lr)))
      (imm r5 sbuf)
      (movi r6 16)
      (let ((ent (lbl)) (next (lbl)) (cmp (lbl)) (hit (lbl)) (out (lbl)))
        (here ent)
        (arm32-ldrb buf r0 r5 0)
        (cmpi r0 0) (let ((go (lbl))) (bc +arm-cc-ne+ go) (movi r0 1) (arm32-b buf out) (here go))
        (arm32-emit-pcrel-addr buf r1 name)
        (arm32-mov buf r2 r5)
        (movi r3 11)
        (here cmp)
        (arm32-ldrb buf r0 r1 0) (arm32-ldrb buf r12 r2 0)
        (arm32-cmp buf r0 r12) (bc +arm-cc-ne+ next)
        (addi r1 r1 1) (addi r2 r2 1)
        (subs r3 r3 1) (bc +arm-cc-ne+ cmp)
        (here hit)
        (arm32-mov buf r0 r5) (arm32-b buf out)
        (here next)
        (addi r5 r5 32)
        (subs r6 r6 1) (bc +arm-cc-ne+ ent)
        (movi r0 0)
        (here out))
      (arm32-pop buf (logior (ash 1 r5) (ash 1 r6) (ash 1 15)))

      ;; ==== PUTC r0 / PUTS r0 (a zero-terminated string): FFUART.  Clobber r1-r3.
      (here putc)
      (imm r1 uart)
      (let ((top (lbl)))
        (imm r3 100000)
        (here top)
        (arm32-ldr buf r2 r1 #x14) (tsti r2 #x20)                ; LSR THRE
        (let ((ok (lbl))) (bc +arm-cc-ne+ ok) (subs r3 r3 1) (bc +arm-cc-ne+ top) (here ok)))
      (arm32-str buf r0 r1 0)
      (arm32-bx buf lr)
      (here puts)
      (arm32-push buf (logior (ash 1 r5) (ash 1 lr)))
      (arm32-mov buf r5 r0)
      (let ((top (lbl)) (out (lbl)))
        (here top)
        (arm32-ldrb buf r0 r5 0) (cmpi r0 0) (bc +arm-cc-eq+ out)
        (arm32-bl buf putc) (addi r5 r5 1) (arm32-b buf top)
        (here out))
      (arm32-pop buf (logior (ash 1 r5) (ash 1 15)))

      ;; ==== FAIL: r0 the step (0 = A ...): its letter on the console, its colour on the screen
      (here fail)
      (arm32-mov buf r6 r0)
      (arm32-emit-pcrel-addr buf sp end)                         ; a stack wherever this runs:
      (imm r1 #x2000) (arm32-add buf sp sp r1)                   ; 8 KB past the code
      (arm32-emit-pcrel-addr buf r0 msg-fail) (arm32-bl buf puts)
      (addi r0 r6 65) (arm32-bl buf putc)
      (movi r0 10) (arm32-bl buf putc)
      ;; the screen Palm OS left on: LCD DMA descriptor 0's frame (FDADR0, then FSADR)
      (imm r0 #x44000200) (arm32-ldr buf r0 r0 0)
      (dpi +arm-dp-bic+ r0 r0 #xF)
      (let ((spin (lbl)) (top (lbl)))
        (cmpi r0 0) (bc +arm-cc-eq+ spin)
        (arm32-ldr buf r1 r0 4)                                  ; the frame
        (arm32-emit-pcrel-addr buf r2 colours)
        (shift r3 r6 +arm-shift-lsl+ 2) (arm32-add buf r2 r2 r3)
        (arm32-ldr buf r2 r2 0)                                  ; two RGB565 pixels
        (imm r3 (/ (* 320 320 2) 4))
        (here top)
        (arm32-str buf r2 r1 0) (addi r1 r1 4)
        (subs r3 r3 1) (bc +arm-cc-ne+ top)
        (here spin)
        (arm32-b buf spin))

      ;; ==== data
      (here colours)
      (dolist (c '(#xF800 #xFC00 #xFFE0 #x07E0 #x001F #xF81F #x8410 #xFFFF #x8200
                   #x07FF #x0010 #x8010 #xFB56))
        (w (logior c (ash c 16))))
      (here name)
      (let ((s +palm-loader-name+))
        (w (+ (char-code (char s 0)) (ash (char-code (char s 1)) 8)
              (ash (char-code (char s 2)) 16) (ash (char-code (char s 3)) 24)))
        (w (+ (char-code (char s 4)) (ash (char-code (char s 5)) 8)
              (ash (char-code (char s 6)) 16) (ash (char-code (char s 7)) 24)))
        (w (+ (char-code (char s 8)) (ash (char-code (char s 9)) 8)
              (ash (char-code (char s 10)) 16))))
      (text msg-hello (format nil "~%SDL: the Palm's second stage~%"))
      (text msg-load (format nil "SDL: MODUS.BIN~%"))
      (text msg-go (format nil "~%SDL: go~%"))
      (text msg-fail (format nil "~%SDL! "))
      (here end)
      (arm32-resolve-fixups buf)
      (let ((bytes (arm32-buffer-to-bytes buf)))
        (assert (< (length bytes) (- #x6000 +palm-loader-scratch+)) ()
                "palm loader: ~D bytes, past its buffers at RAM + #x6000" (length bytes))
        bytes))))
