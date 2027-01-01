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
;;;; THE OLD IMAGE.  An update on the device (vessel tools/palm/signer/update.lisp) leaves the image
;;;; it replaced as MODUS.OLD.  The 5-way's DOWN button, pressed at any time while the bar moves,
;;;; starts over with that file; and if either file is not there, the other is loaded.  (Not a button
;;;; held at the reset: that leaves Palm OS up, boot-arm32-palm-prc.lisp.)
;;;;
;;;; The card is powered off and on first (GPIO55, as Linux's palmte2 has it: Palm OS powers an
;;;; idle card off), its pins set as Linux sets them.
;;;; The SD card through the PXA255's MMC controller (#x41100000), polled, one bit wide, one
;;;; 512-byte block a command: CMD0, CMD8 (a version-1 card does not answer), CMD55 + ACMD41 until
;;;; ready (its CCS bit: block addressing), CMD2, CMD3 (the RCA), CMD7, CMD16, then CMD17 a block --
;;;; at 10 MHz, or slower if sector 0 does not read back whole (20 MHz did not, on the device).
;;;; The response FIFO's halfwords (MMC_RES) start with the response's bits 47..32 -- the command's
;;;; index, then the payload's top byte (Linux's pxamci; QEMU's model packs them the same way): the
;;;; OCR's top byte and the RCA's high byte are the first halfword's low byte, the RCA's low byte
;;;; the second's high byte.
;;;;
;;;; A failure says which step on FFUART ("SDL!" and a letter) -- QEMU's console -- and on the
;;;; device fills the screen Palm OS left on (its frame through LCD DMA descriptor 0) with a colour:
;;;;   A red      the loader overlaps RAM + #x4000         F magenta  not 512-byte sectors
;;;;   B orange   the card never became ready (ACMD41)    G grey     no MODUS.BIN or .OLD in it
;;;;   C yellow   no CID (CMD2)                            H white    its cluster chain ends early
;;;;   D green    no RCA (CMD3)                            I brown    a block read's command failed
;;;;   E blue     no FAT volume (no #x55AA)                J cyan     the clock never stopped
;;;;                                                       K navy     no data from a block read
;;;;                                                       L purple   a block read never ended
;;;;                                                       M pink     the card answered ACMD41 but
;;;;                                                                  never became ready
;;;;   N light grey  no answer to CMD7 (select)    O olive  no answer to CMD16
;;;;   P dark grey   MODUS.BIN too big: it would reach the loading screen's frame (RAM's last MB)
;;;; B is the card silent to ACMD41 (no power, no clock, no card).
;;;; Tested under QEMU's tosa (vessel tools/palm/palm-sd.py: the card an -drive if=sd).

(in-package :modus.mvm)

(defconstant +palm-loader-scratch+ #x4000 "RAM + this: where the loader runs, its buffers after it.")
(defconstant +palm-loader-name+ "MODUS   BIN" "The image's 8.3 name, as a FAT directory entry has it.")

(defconstant +palm-loader-old-name+ "MODUS   OLD" "The image an update replaced.")
(defconstant +palm-loader-old-button+ 21 "The GPIO (low while pressed) that asks for it: down.")

;;; THE LOADING SCREEN: the desk's paper, "modus" and a line of small text in the desk's own font
;;; (IosevkaTerm at 44 and 16, rasterized by vessel's host/kindle/make-font.lisp), a slim bar, and
;;; along the foot a hairline that grows a piece a step -- where it stopped, if it stops.  Bitmaps
;;; are two bits a pixel, 0 paper .. 3 the full colour, the leftmost pixel a byte's top bits.

(defparameter +palm-loader-title+
  '("00000000000000000000000000000054000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000000000000000000000000000001FD000000000000000000000000"
    "000040010000000050000000001001FD000000000000000005000000"
    "0BD7F81FE000006FFF9000000BFF81FD003F40001FC00006FFF90000"
    "0BEFFE3FF80002FFFFF800003FFFF1FD007F40001FD0002FFFFF8000"
    "0BFEFFBBFD000BFFFFFE0000FFFFF9FD007F40001FD000BFFFFFE000"
    "0BF07FD0FE001FF401FF4001FF402EFD007F40001FD001FF401BF400"
    "0BE02F80BE002FD0007F8003FD000BFD007F40001FD002FC0003F800"
    "0BD02F807E003F80002FC007F80003FD007F40001FD002F80002FC00"
    "0BD02F807E007F40001FD007F40002FD007F40001FD002F800000000"
    "0BD02F807E007F00000FD007F00001FD007F40001FD002FC00000000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD001FF40000000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD000BFE4000000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD0002FFF900000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD00007FFFD0000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD000006FFF8000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD0000005BFE000"
    "0BD02F807E00BF00000FE00BF00001FD007F40001FD00000001BF800"
    "0BD02F807E007F00000FD007F00001FD003F40001FD000000002FC00"
    "0BD02F807E007F00000FD007F40002FD003F80002FD000000001FC00"
    "0BD02F807E003F80002FC007F40003FD003F80002FD007F40001FC00"
    "0BD02F807E002FC0003F8003FC0007FD002FD0007FD003F80002FC00"
    "0BD02F807E001FF401FF4002FF401EFD001FF401EFD002FE000BF800"
    "0BD02F807E000BFFAFFE0000FFFAFDFD000BFFAFDFD001FFFAFFF000"
    "0BD02F807E0002FFFFF800007FFFF5FD0002FFFF5FD0007FFFFFD000"
    "0BD02F807E00006FFF9000000BFF81FD0000BFF91FD0000BFFFE0000"
    "00000000000000015400000000540000000005400000000015400000")
  "\"modus\", 112 x 34.")

(defparameter +palm-loader-glyphs+
  '((#\d "0018001C001C055C1EAC342C341C301C301C341C282C1FDC0000000000000000")
    (#\e "00000000000001401EB4382C341C3AAC35543404282C0BF40000000000000000")
    (#\f "01A4039C070407002BA42BA40700070007000700070007000000000000000000")
    (#\h "24003400340035503AB43828341C341C341C341C341C341C0000000000000000")
    (#\i "018003C0000015401B800280028002800280028002802FF80000000000000000")
    (#\l "1A8016800280028002800280028002800280028002802FF80000000000000000")
    (#\n "00000000000011503AB43828341C341C341C341C341C341C0000000000000000")
    (#\o "00000000000001401EB4382C341C300C300C341C28280BE00000000000000000")
    (#\p "00000000000011503AB4381C341C340C340C341C382837F43400340034001000")
    (#\r "00000000000004500EBC0E0D0D000D000D000D000D000D000000000000000000")
    (#\s "00000000000001501EB4281828000B9001B4001C38281FF40000000000000000")
    (#\u "0000000000001004341C341C341C341C341C341C282C0FDC0000000000000000")
    (#\v "0000000000001004341C282818240C300960069007D003C00000000000000000")
    (#\w "0000000000001004700D300C328C269826981AA41D740C300000000000000000"))
  "The small letters, 8 x 16: only those it says.")

(defparameter +palm-loader-hint+ "hold down for previous version")
(defparameter +palm-loader-old+ "previous version")

(defun palm-loader-shades (colour)
  "The four RGB565 shades from the desk's paper to COLOUR (24-bit RGB)."
  (loop for i to 3
        collect (flet ((ch (at) (round (+ (* (- 3 i) (ldb (byte 8 at) #xF7F5F0)) (* i (ldb (byte 8 at) colour))) 3)))
                  (logior (ash (ash (ch 16) -3) 11) (ash (ash (ch 8) -2) 5) (ash (ch 0) -3)))))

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
         (msg-fail (mvm-make-label)) (colours (mvm-make-label))
         (mark-sub (mvm-make-label)) (power-cycle (mvm-make-label)) (bits-sub (mvm-make-label))
         (fill-sub (mvm-make-label)) (rects-sub (mvm-make-label)) (progress-sub (mvm-make-label))
         (msg-old (mvm-make-label)) (hint-text (mvm-make-label)) (old-text (mvm-make-label)) (blank-rects (mvm-make-label))
         (find-image (mvm-make-label)) (other-image (mvm-make-label))
         (title-bits (mvm-make-label)) (glyph-bits (mvm-make-label)) (bar-rects (mvm-make-label))
         (draw-sub (mvm-make-label)) (text-sub (mvm-make-label)) (ink (mvm-make-label)) (soft (mvm-make-label)))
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
             (cmpi (rn v &optional (cond +arm-cc-al+)) (dpi +arm-dp-cmp+ 0 rn v :s 1 :cond cond))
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
             (mark (i &optional (c #xCE37))
               ;; piece I of the hairline along the screen's foot, colour C: how far it got.  r0-r3, r12
               (movi r0 i) (imm r1 (logior c (ash c 16))) (arm32-bl buf mark-sub))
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
      (mark 0)                                                   ; entered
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
      (movi r0 0) (movi r1 64)                                   ; the variables zeroed: FAIL's
      (let ((top (lbl)))                                         ; dump shows only what this run
        (here top) (subs r1 r1 1) (arm32-dp-reg buf +arm-dp-add+ r2 r11 r1 :shift-type +arm-shift-lsl+ :shift-amt 2)
        (arm32-str buf r0 r2 0) (bc +arm-cc-ne+ top))            ; wrote, not Palm OS's leftovers
      ;; ---- the loading screen.  Palm OS's own frame is inside the load area (#xA0062000 on the
      ;; device): drawn on, it turns to noise a third of a megabyte into MODUS.BIN and stays noise
      ;; until the image paints -- minutes, at a slow card clock.  So the display moves first, to
      ;; a frame at the top of RAM that the image never reaches (E = RAM's end - 1 MB, where the
      ;; boot stub keeps its own): its size from ATAG_MEM, 16 MB if none is found
      (imm r2 #x1000000)
      (let ((walk (lbl)) (next (lbl)) (done (lbl)))
        (arm32-mov buf r0 r9) (movi r3 16)                       ; at most 16 tags
        (here walk)
        (arm32-ldr buf r1 r0 0) (cmpi r1 0) (bc +arm-cc-eq+ done)
        (arm32-ldr buf r12 r0 4)
        (imm r3 #x54410002) (arm32-cmp buf r12 r3) (bc +arm-cc-ne+ next)
        (arm32-ldr buf r2 r0 8) (arm32-b buf done)
        (here next)
        (arm32-dp-reg buf +arm-dp-add+ r0 r0 r1 :shift-type +arm-shift-lsl+ :shift-amt 2)
        (arm32-ldr buf r3 r11 252) (addi r3 r3 1) (arm32-str buf r3 r11 252)
        (cmpi r3 16) (bc +arm-cc-cc+ walk)
        (here done))
      (imm r3 (- R #x100000)) (arm32-add buf r3 r3 r2)
      (arm32-str buf r3 r11 200)                                 ; E, the frame
      ;; the frame in the desk's paper colour, and a DMA descriptor after it pointing at itself
      (imm r0 #xF7BEF7BE) (arm32-mov buf r1 r3) (imm r2 (/ (* 320 320 2) 4))
      (let ((top (lbl)))
        (here top) (arm32-str buf r0 r1 0) (addi r1 r1 4) (subs r2 r2 1) (bc +arm-cc-ne+ top))
      (imm r12 (* 320 320 2)) (arm32-add buf r1 r3 r12)          ; r1 = the descriptor
      (arm32-str buf r1 r1 0) (arm32-str buf r3 r1 4)
      (movi r0 0) (arm32-str buf r0 r1 8) (arm32-str buf r12 r1 12)
      ;; Palm OS's descriptor gets ours as its next: the controller follows the chain at the end of
      ;; the frame it is drawing, without being stopped.  If it has not by ~100 ms (no display
      ;; refresh, or not a chain this way), stop it, point FDADR0 at ours and start it again.
      (imm r2 #x44000200) (arm32-ldr buf r0 r2 0) (dpi +arm-dp-bic+ r0 r0 #xF)
      (let ((off (lbl)) (wait (lbl)) (on (lbl)) (force (lbl)) (ldd (lbl)) (cold (lbl)))
        (cmpi r0 0) (bc +arm-cc-eq+ force)                       ; the LCD idle: just start it
        (arm32-str buf r1 r0 0)
        (imm r12 #x40A00010) (arm32-ldr buf r0 r12 0)             ; OSCR
        (here wait)
        (arm32-ldr buf r3 r2 4) (arm32-ldr buf r12 r11 200) (arm32-cmp buf r3 r12)
        (bc +arm-cc-eq+ on)                                      ; FSADR0 is our frame
        (imm r12 #x40A00010) (arm32-ldr buf r3 r12 0) (arm32-sub buf r3 r3 r0)
        (imm r12 368640) (arm32-cmp buf r3 r12) (bc +arm-cc-cc+ wait)
        (here force)
        (imm r2 #x44000000) (arm32-ldr buf r0 r2 0)              ; LCCR0
        (tsti r0 1) (bc +arm-cc-eq+ cold)                        ; not enabled: set it up
        (orri r3 r0 #x400) (arm32-str buf r3 r2 0)               ; DIS: stop at the frame's end
        (imm r12 2000000)
        (here ldd)
        (arm32-ldr buf r3 r2 #x38) (tsti r3 1) (bc +arm-cc-ne+ off)   ; LCSR LDD
        (subs r12 r12 1) (bc +arm-cc-ne+ ldd)
        (arm32-b buf off)
        ;; the LCD off (no Palm OS before us: the simulator): the E2 panel's timings, as the boot
        ;; stub sets them (boot-arm32-cl.lisp)
        (here cold)
        (imm r3 #x1B060D3F) (arm32-str buf r3 r2 4)              ; LCCR1
        (imm r3 #x0705013F) (arm32-str buf r3 r2 8)              ; LCCR2
        (imm r3 #x04700007) (arm32-str buf r3 r2 12)             ; LCCR3
        (imm r0 #x003008F8)                                      ; LCCR0, enabled below
        (here off)
        (imm r3 #xFFF) (arm32-str buf r3 r2 #x38)                ; LCSR cleared
        (arm32-str buf r1 r2 #x200)                              ; FDADR0: ours
        (dpi +arm-dp-bic+ r0 r0 #x400) (orri r0 r0 1)
        (arm32-str buf r0 r2 0)                                  ; enabled again, as it was set
        (here on))
      ;; the title, the bar's track, and what the button does
      (arm32-emit-pcrel-addr buf r12 ink) (arm32-str buf r12 r11 232)
      (arm32-emit-pcrel-addr buf r0 title-bits)
      (imm r1 (logior 104 (ash 112 16))) (imm r2 (logior 112 (ash 34 16))) (arm32-bl buf draw-sub)
      (imm r0 #xDF3EDF3E) (arm32-str buf r0 r11 204)
      (arm32-emit-pcrel-addr buf r0 bar-rects) (arm32-bl buf rects-sub)
      (arm32-emit-pcrel-addr buf r12 soft) (arm32-str buf r12 r11 232)
      (arm32-emit-pcrel-addr buf r0 hint-text) (arm32-bl buf text-sub)
      (mark 1)                                                   ; moved to RAM + #x4000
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
      (here power-cycle)
      (clock-off)
      (imm r5 #x40E00000)
      (imm r0 #x800000) (arm32-str buf r0 r5 #x28)               ; GPCR1: power off
      (delay 368640)
      ;; A CARD THAT ANSWERS NOTHING gets the power cut again, for longer (vars 240: which time,
      ;; half a second more each).  Palm OS using the card just before us leaves it powered and its
      ;; lines driven; 100 ms off did not reset it then (the device, 2026-12-24).  Its clock and
      ;; select pins are held low meanwhile, not to feed it
      (let ((first (lbl)) (more (lbl)))
        (arm32-ldr buf r6 r11 240) (cmpi r6 0) (bc +arm-cc-eq+ first)
        (movi r0 #x140) (arm32-str buf r0 r5 #x24)               ; GPCR0: 6, 8 low
        (arm32-ldr buf r0 r5 #x54) (dpi +arm-dp-bic+ r0 r0 #x33000) (arm32-str buf r0 r5 #x54)
        (here more)
        (delay 1843200)
        (subs r6 r6 1) (bc +arm-cc-ne+ more)
        (arm32-ldr buf r0 r5 #x54) (orri r0 r0 #x11000) (arm32-str buf r0 r5 #x54)   ; the MMC unit's
        (here first))
      (imm r0 #x800000) (arm32-str buf r0 r5 #x1C)               ; GPSR1: power on
      (delay 368640)
      (movi r0 6) (arm32-str buf r0 r4 #x08)                    ; CLKRT: 312.5 kHz
      (mark 2)                                                   ; the card powered
      (delay 3686)
      (movi r0 0) (arm32-str buf r0 r4 #x0C)                    ; SPI off
      (imm r0 #x1FFF) (arm32-str buf r0 r4 #x28)                ; every interrupt masked
      ;; CMD0 after the 80 initial clocks (CMDAT INIT), no response
      (movi r0 0) (movi r1 0) (movi r2 #x40) (arm32-bl buf cmd)
      ;; those clocks and the command take 0.41 ms, and until they are over STAT may still show the
      ;; last command's end: CMD would come back early, and the next command's stop of the clock cut
      ;; CMD0 off.  So wait it out: 2 ms.  (The marks were wide bands once, slow to draw; with the
      ;; hairline's, and no waits here, the device's card answered nothing, 2026-12-24.)
      (delay 7373)
      (mark 3)                                                   ; CMD0
      ;; CMD8 (2.7-3.6 V, pattern #xAA): answered by a version-2 card
      (movi r0 8) (imm r1 #x1AA) (movi r2 1) (arm32-bl buf cmd)
      (imm r5 #x00FF8000)
      (tsti r0 2)                                                ; answered: HCS
      (orri r5 r5 #x40000000 :cond +arm-cc-eq+)
      (mark 4)                                                   ; CMD8
      (delay 3686)                                               ; 1 ms, as the old marks gave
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
        (let ((some (lbl)))                                      ; not one answer in 500 (0.5 s):
          (cmpi r7 0) (bc +arm-cc-ne+ some)                      ; a card answers CMD55 even when busy
          (imm r3 19500) (arm32-cmp buf r6 r3) (bc +arm-cc-cc+ mute)
          (here some))
        (cmpi r6 0)
        (bc +arm-cc-ne+ top)
        (die 12)                                                 ; answered, never ready
        (here mute)
        (arm32-ldr buf r0 r11 240) (addi r0 r0 1) (arm32-str buf r0 r11 240)
        (cmpi r0 4) (bc +arm-cc-ls+ power-cycle)
        (arm32-mov buf r8 r0)                                    ; (FAIL's second row: 5)
        (die 1)                                                  ; never answered, 5 times
        (here ready)
        (andi r3 r3 #x40)                                        ; CCS: block addressing
        (arm32-str buf r3 r11 32))
      (mark 5)                                                   ; ACMD41: ready
      (delay 3686)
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
      (mark 6)                                                   ; CMD2, CMD3: the RCA
      (delay 3686)
      ;; CMD7 (select, R1b), CMD16 (512-byte blocks), then 20 MHz
      (movi r0 7) (arm32-ldr buf r1 r11 36) (movi r2 #x21) (arm32-bl buf cmd)
      (tsti r0 2) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 13) (here ok))
      (movi r0 16) (imm r1 512) (movi r2 1) (arm32-bl buf cmd)
      (tsti r0 2) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 14) (here ok))
      (imm r0 #xFFFFFFFF) (arm32-str buf r0 r11 40)             ; no FAT sector cached
      (mark 7)                                                   ; CMD7, CMD16
      (delay 3686)
      ;; ---- the volume: sector 0, a partition table's first entry or a boot sector itself.
      ;; Read at 10 MHz (CLKRT 1), then slower until it ends #x55AA: on the device, 20 MHz
      ;; (CLKRT 0) timed CMD17 out and read zeros, where 312 kHz had answered every command
      (imm r7 sbuf)
      (movi r8 1)
      (let ((try (lbl)) (bad (lbl)) (good (lbl)))
        (here try)
        (clock-off)
        (arm32-str buf r8 r4 #x08)                               ; CLKRT
        ;; CMD13 (the card's status) before and after, for FAIL's dump: vars 72.. and 84..
        (movi r0 13) (arm32-ldr buf r1 r11 36) (movi r2 1) (arm32-bl buf cmd)
        (arm32-str buf r1 r11 72) (arm32-str buf r2 r11 76) (arm32-str buf r3 r11 80)
        (movi r0 0) (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
        (movi r0 13) (arm32-ldr buf r1 r11 36) (movi r2 1) (arm32-bl buf cmd)
        (arm32-str buf r1 r11 84) (arm32-str buf r2 r11 88) (arm32-str buf r3 r11 92)
        (arm32-ldrb buf r0 r7 #x1FE) (cmpi r0 #x55) (bc +arm-cc-ne+ bad)
        (arm32-ldrb buf r0 r7 #x1FF) (cmpi r0 #xAA) (bc +arm-cc-eq+ good)
        (here bad)
        (addi r8 r8 1) (cmpi r8 6) (bc +arm-cc-ls+ try)
        (die 4)
        (here good))
      (mark 8)                                                   ; sector 0 read, #x55AA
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
      (mark 9)                                                   ; a FAT volume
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
      ;; ---- the image in the root directory (r0: its entry): the name at NAME + vars 220, 0
      ;; MODUS.BIN or 12 MODUS.OLD; vars 224 counts the changes from one to the other
      (here find-image)
      (imm r7 sbuf)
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
        (here none)
        (arm32-ldr buf r0 r11 224) (cmpi r0 2)
        (bc +arm-cc-cc+ other-image)                             ; not this one: the other?
        (die 6)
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
      (mark 10)                                                  ; MODUS.BIN found
      ;; it must end below the frame the loading screen is on
      (imm r0 image) (arm32-add buf r0 r0 r6) (arm32-ldr buf r1 r11 200)
      (arm32-cmp buf r0 r1)
      (let ((fits (lbl))) (bc +arm-cc-ls+ fits) (die 15) (here fits))
      (arm32-str buf r6 r11 216)                                 ; the bar's whole
      (movi r0 0) (arm32-str buf r0 r11 208) (arm32-str buf r0 r11 212)
      (imm r0 #x1A711A71) (arm32-str buf r0 r11 204)             ; filled in the desk's accent
      (arm32-emit-pcrel-addr buf r0 msg-load)
      (arm32-ldr buf r1 r11 220) (cmpi r1 0)
      (let ((new (lbl)))
        (bc +arm-cc-eq+ new)
        (arm32-emit-pcrel-addr buf r12 ink) (arm32-str buf r12 r11 232)
        (arm32-emit-pcrel-addr buf r0 old-text) (arm32-bl buf text-sub)
        (arm32-emit-pcrel-addr buf r0 msg-old)
        (here new))
      (arm32-bl buf puts)
      (imm r7 image)
      (let ((clus (lbl)) (sec (lbl)) (done (lbl)) (more (lbl)))
        (here clus)
        (arm32-mov buf r0 r5) (arm32-bl buf clus2sec) (arm32-mov buf r8 r0)
        (arm32-ldr buf r0 r11 4) (arm32-str buf r0 r11 48)
        (here sec)
        (arm32-ldr buf r0 r11 224) (cmpi r0 0)                   ; the button, before any change
        (let ((stay (lbl)))
          (bc +arm-cc-ne+ stay)
          (imm r1 #x40E00000) (arm32-ldr buf r0 r1 0)            ; GPLR0
          (tsti r0 (ash 1 +palm-loader-old-button+))
          (bc +arm-cc-eq+ other-image)
          (here stay))
        (arm32-mov buf r0 r8) (arm32-mov buf r1 r7) (arm32-bl buf read-sector)
        (arm32-bl buf progress-sub)                              ; the bar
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
      (mark 11)                                                  ; loaded: go
      (arm32-emit-pcrel-addr buf r0 msg-go) (arm32-bl buf puts)
      ;; ---- into the image, as Cocoboot would have started it
      (w #xEE070F15)                                             ; the I-cache: the image is new
      (movi r0 0)
      (arm32-mov buf r1 r10)
      (arm32-mov buf r2 r9)
      (imm r12 image)
      (arm32-bx buf r12)

      ;; ==== OTHER-IMAGE: the other name, the bar empty and the line under it blank, and look again
      (here other-image)
      (arm32-ldr buf r0 r11 220) (dpi +arm-dp-eor+ r0 r0 12) (arm32-str buf r0 r11 220)
      (arm32-ldr buf r0 r11 224) (addi r0 r0 1) (arm32-str buf r0 r11 224)
      (imm r0 #xF7BEF7BE) (arm32-str buf r0 r11 204)             ; the desk's paper
      (arm32-emit-pcrel-addr buf r0 blank-rects) (arm32-bl buf rects-sub)
      (imm r0 #xDF3EDF3E) (arm32-str buf r0 r11 204)
      (arm32-emit-pcrel-addr buf r0 bar-rects) (arm32-bl buf rects-sub)
      (arm32-b buf find-image)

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
      ;; the real PXA255 keeps the last command's END_CMD_RES in STAT for a few MMC clocks after
      ;; the start (QEMU's clears it at once): polled at once, the last response passes for this
      ;; one and the command is still running.  200 ticks = 54 us, 17 clocks at 312 kHz: the bit
      ;; stays set once set, so the wait only has to outlast the stale one
      (delay 200)
      (let ((top (lbl)) (ok (lbl)))
        (imm r12 4000000)
        (here top)
        (arm32-ldr buf r0 r4 #x04)
        (imm r3 #x2002) (arm32-tst buf r0 r3)                    ; END_CMD_RES | TIME_OUT_RES
        (bc +arm-cc-ne+ ok)
        (subs r12 r12 1) (bc +arm-cc-ne+ top)
        (orri r0 r0 2)                                           ; gave up: a time-out
        (here ok))
      (arm32-ldr buf r1 r4 #x3C) (lo16 r1 r1)
      (arm32-ldr buf r2 r4 #x3C) (lo16 r2 r2)
      (arm32-ldr buf r3 r4 #x3C) (lo16 r3 r3)
      ;; nine halfwords out of the response FIFO whatever the response, as Linux's pxamci reads
      ;; them: the real PXA255 does not empty it between commands (QEMU's does), and what an R2
      ;; leaves there leads the next response -- CMD3's RCA came out wrong, the card was never
      ;; selected, and CMD17 timed out with a sector of zeros
      (dotimes (i 6) (arm32-ldr buf r12 r4 #x3C))
      (arm32-bx buf lr)

      ;; ==== READ-SECTOR: r0 the sector, r1 where (512 bytes).  Clobbers r0-r3, r12.
      (here read-sector)
      (arm32-push buf (logior (ash 1 r5) (ash 1 lr)))
      (arm32-mov buf r5 r1)
      (imm r3 #x40A00010) (arm32-ldr buf r3 r3 0) (arm32-str buf r3 r11 96)   ; OSCR at CMD17
      (arm32-ldr buf r2 r11 32) (cmpi r2 0)
      (shift r0 r0 +arm-shift-lsl+ 9 +arm-cc-eq+)                ; a byte address unless CCS
      (imm r2 512) (arm32-str buf r2 r4 #x1C)                    ; BLKLEN
      (movi r2 1) (arm32-str buf r2 r4 #x20)                     ; NUMBLK
      (arm32-mov buf r1 r0) (movi r0 17) (movi r2 5)             ; R1, data
      (arm32-bl buf cmd)
      (arm32-str buf r1 r11 56) (arm32-str buf r2 r11 60) (arm32-str buf r3 r11 64) ; the R1, for FAIL
      (arm32-str buf r0 r11 120)                                 ; and CMD17's STAT
      (tsti r0 2) (let ((ok (lbl))) (bc +arm-cc-eq+ ok) (die 8) (here ok))
      (movi r2 16)                                               ; 16 x 32 bytes
      (let ((chunk (lbl)) (byte (lbl)))
        (here chunk)
        ;; 32 bytes in: STAT's RECV_FIFO_FULL, or I_REG's RXFIFO_RD_REQ.  On the device I_REG
        ;; never shows it (Palm OS leaves it masked in I_MASK) while STAT reads FIFO full, the
        ;; clock stopped for it; QEMU's model sets only I_REG
        (let ((top (lbl)) (ok (lbl)))
          (imm r12 4000000)
          (here top)
          (arm32-ldr buf r0 r4 #x04) (tsti r0 #x80) (bc +arm-cc-ne+ ok)
          (arm32-ldr buf r0 r4 #x2C) (tsti r0 #x20) (bc +arm-cc-ne+ ok)
          (subs r12 r12 1) (bc +arm-cc-ne+ top)
          (die 10)
          (here ok))
        (let ((later (lbl)))                                     ; OSCR at the first 32 bytes
          (cmpi r2 16) (bc +arm-cc-ne+ later)
          (imm r3 #x40A00010) (arm32-ldr buf r0 r3 0) (arm32-str buf r0 r11 100)
          (here later))
        (movi r3 32)
        (here byte)
        (arm32-ldrb buf r0 r4 #x40)
        (arm32-strb buf r0 r5 0)
        (addi r5 r5 1)
        (subs r3 r3 1) (bc +arm-cc-ne+ byte)
        (subs r2 r2 1) (bc +arm-cc-ne+ chunk))
      (arm32-ldr buf r0 r4 #x04) (arm32-str buf r0 r11 52)       ; STAT, for FAIL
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
      ;;      directory's end, 0 if neither here (the name: vars 220).  Clobbers r1-r3, r12.
      (here scan)
      (arm32-push buf (logior (ash 1 r5) (ash 1 r6) (ash 1 lr)))
      (imm r5 sbuf)
      (movi r6 16)
      (let ((ent (lbl)) (next (lbl)) (cmp (lbl)) (hit (lbl)) (out (lbl)))
        (here ent)
        (arm32-ldrb buf r0 r5 0)
        (cmpi r0 0) (let ((go (lbl))) (bc +arm-cc-ne+ go) (movi r0 1) (arm32-b buf out) (here go))
        (arm32-emit-pcrel-addr buf r1 name)
        (arm32-ldr buf r2 r11 220) (arm32-add buf r1 r1 r2)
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

;; ==== MARK-SUB: r0 a piece of the foot's hairline (16 x 2 pixels, 18 apart, row 316), r1 two
      ;; pixels.  On the frame LCD DMA descriptor 0 fetches (none: nothing).  r0-r3, r12
      (here mark-sub)
      (imm r2 #x44000200) (arm32-ldr buf r2 r2 0) (dpi +arm-dp-bic+ r2 r2 #xF)
      (cmpi r2 0) (w (logior (ash +arm-cc-eq+ 28) #x012FFF10 14))   ; BXEQ LR
      (arm32-ldr buf r2 r2 4)
      (movi r3 36) (arm32-mul buf r12 r0 r3) (arm32-add buf r2 r2 r12)
      (imm r12 (+ (* 316 640) 16)) (arm32-add buf r2 r2 r12)
      (movi r3 8)
      (let ((top (lbl)))
        (here top) (arm32-str buf r1 r2 0) (arm32-str buf r1 r2 640) (addi r2 r2 4) (subs r3 r3 1) (bc +arm-cc-ne+ top))
      (arm32-bx buf lr)
      ;; ==== FILL-SUB: r0 x, r1 y, r2 w, r3 h: a rectangle on the loading screen's frame (vars
      ;; 200) in its colour (vars 204).  r0-r3, r12
      (here fill-sub)
      (arm32-push buf #x40F0)                                    ; r4-r7, lr
      (arm32-ldr buf r4 r11 200)
      (imm r12 640) (arm32-mul buf r5 r1 r12) (arm32-add buf r4 r4 r5)
      (arm32-dp-reg buf +arm-dp-add+ r4 r4 r0 :shift-type +arm-shift-lsl+ :shift-amt 1)
      (arm32-ldr buf r5 r11 204)
      (let ((row (lbl)) (col (lbl)))
        (here row)
        (arm32-mov buf r6 r4) (arm32-mov buf r7 r2)
        (here col)
        (arm32-strh buf r5 r6 0) (addi r6 r6 2) (subs r7 r7 1) (bc +arm-cc-ne+ col)
        (addi r4 r4 640) (subs r3 r3 1) (bc +arm-cc-ne+ row))
      (arm32-pop buf #x80F0)                                     ; r4-r7, pc
      ;; RECTS-SUB: r0 a table -- a count, then each rectangle as two words, x | y << 16 and
      ;; w | h << 16 -- filled.  r0-r3, r12
      (here rects-sub)
      (arm32-push buf #x4030)                                    ; r4, r5, lr
      (arm32-ldr buf r5 r0 0) (addi r4 r0 4)
      (let ((top (lbl)))
        (here top)
        (arm32-ldr buf r12 r4 0) (lo16 r0 r12) (shift r1 r12 +arm-shift-lsr+ 16)
        (arm32-ldr buf r12 r4 4) (lo16 r2 r12) (shift r3 r12 +arm-shift-lsr+ 16)
        (arm32-bl buf fill-sub)
        (addi r4 r4 8) (subs r5 r5 1) (bc +arm-cc-ne+ top))
      (arm32-pop buf #x8030)                                     ; r4, r5, pc
      ;; DRAW-SUB: r0 a bitmap (two bits a pixel), r1 x | y << 16, r2 w (of 4) | h << 16, on the
      ;; loading screen's frame in the four shades at vars 232.  r0-r3, r12
      (here draw-sub)
      (arm32-push buf #x43F0)                                    ; r4-r9, lr
      (arm32-mov buf r4 r0) (lo16 r7 r2) (shift r8 r2 +arm-shift-lsr+ 16)
      (arm32-ldr buf r9 r11 232) (arm32-ldr buf r6 r11 200)
      (shift r3 r1 +arm-shift-lsr+ 16) (imm r12 640) (arm32-mul buf r0 r3 r12) (arm32-add buf r6 r6 r0)
      (lo16 r1 r1) (arm32-dp-reg buf +arm-dp-add+ r6 r6 r1 :shift-type +arm-shift-lsl+ :shift-amt 1)
      (let ((row (lbl)) (byte (lbl)) (pixel (lbl)))
        (here row)
        (arm32-mov buf r5 r6) (arm32-mov buf r1 r7)
        (here byte)
        (arm32-ldrb buf r2 r4 0) (addi r4 r4 1) (movi r3 4)
        (here pixel)
        (andi r12 r2 #xC0) (shift r12 r12 +arm-shift-lsr+ 4)     ; its shade's word
        (arm32-add buf r12 r12 r9) (arm32-ldr buf r12 r12 0)
        (arm32-strh buf r12 r5 0) (addi r5 r5 2)
        (shift r2 r2 +arm-shift-lsl+ 2) (subs r3 r3 1) (bc +arm-cc-ne+ pixel)
        (subs r1 r1 4) (bc +arm-cc-ne+ byte)
        (addi r6 r6 640) (subs r8 r8 1) (bc +arm-cc-ne+ row))
      (arm32-pop buf #x83F0)                                     ; r4-r9, pc
      ;; TEXT-SUB: r0 x | y << 16, then glyph numbers a byte each, 255 a space, 254 the end.  r0-r3, r12
      (here text-sub)
      (arm32-push buf #x4030)                                    ; r4, r5, lr
      (arm32-ldr buf r5 r0 0) (addi r4 r0 4)
      (let ((top (lbl)) (space (lbl)) (out (lbl)))
        (here top)
        (arm32-ldrb buf r0 r4 0) (addi r4 r4 1)
        (cmpi r0 254) (bc +arm-cc-eq+ out) (bc +arm-cc-hi+ space)
        (shift r3 r0 +arm-shift-lsl+ 5)                          ; 32 bytes a glyph
        (arm32-emit-pcrel-addr buf r0 glyph-bits) (arm32-add buf r0 r0 r3)
        (arm32-mov buf r1 r5) (imm r2 (logior 8 (ash 16 16))) (arm32-bl buf draw-sub)
        (here space)
        (addi r5 r5 8) (arm32-b buf top)
        (here out))
      (arm32-pop buf #x8030)                                     ; r4, r5, pc
      ;; PROGRESS-SUB: a sector loaded.  The bar is 200 columns for the file's bytes (vars 216):
      ;; each sector adds 200 x 512 to an accumulator (vars 208), and every whole file's worth of
      ;; it is one more column drawn (vars 212) -- no division.  r0-r3, r12
      (here progress-sub)
      (arm32-push buf #x40F0)                                    ; r4-r7, lr
      (arm32-ldr buf r4 r11 208) (arm32-ldr buf r5 r11 212) (arm32-ldr buf r6 r11 216)
      (let ((top (lbl)) (out (lbl)))
        (cmpi r6 0) (bc +arm-cc-eq+ out)
        (imm r12 (* 200 512)) (arm32-add buf r4 r4 r12)
        (here top)
        (arm32-cmp buf r4 r6) (bc +arm-cc-cc+ out)
        (arm32-sub buf r4 r4 r6)
        (cmpi r5 200) (bc +arm-cc-cs+ top)
        (addi r0 r5 60) (movi r1 180) (movi r2 1) (movi r3 6)
        (cmpi r5 0) (cmpi r5 199 +arm-cc-ne+)                    ; its ends rounded
        (movi r1 181 +arm-cc-eq+) (movi r3 4 +arm-cc-eq+)
        (arm32-bl buf fill-sub)
        (addi r5 r5 1) (arm32-b buf top)
        (here out))
      (arm32-str buf r4 r11 208) (arm32-str buf r5 r11 212)
      (arm32-pop buf #x80F0)                                     ; r4-r7, pc

      ;; ==== FAIL: r0 the step (0 = A ...): its letter on the console, its colour on the screen
      (here fail)
      (arm32-mov buf r6 r0)
      (imm r1 vars)                                              ; for the dump: the step, the
      (arm32-str buf r0 r1 108) (arm32-str buf r8 r1 112)        ; sector-0 try, the 32-byte
      (arm32-str buf r2 r1 116)                                  ; chunks left, I_REG and STAT
      (imm r3 mmc) (arm32-ldr buf r0 r3 #x2C) (arm32-str buf r0 r1 124)
      (arm32-ldr buf r0 r3 #x04) (arm32-str buf r0 r1 128)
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
        ;; what the last block read gave, as bits (yellow 1, black 0; a row a byte, bit 7 left):
        ;; the step and state at the failure (8 rows), the sector's first 4 bytes, its last 4, STAT (high, low), CMD17's R1 status, CMD13's
        ;; before and after the read (four rows each, bits 31..0), the OSCR ticks from CMD17 to
        ;; its first data (four rows) -- groups 3 rows apart
        (arm32-ldr buf r9 r0 4)                                  ; the frame
        (let ((row 0) (y 30))
          (flet ((byte-row (load)
                   (funcall load)                                ; -> r0
                   (imm r1 (* y 640)) (arm32-add buf r2 r9 r1)
                   (arm32-bl buf bits-sub)
                   (incf row) (incf y 7)))
            ;; the step (0 = A), the sector-0 try (CLKRT), the chunks left, I_REG and STAT (high,
            ;; low) at the failure, CMD17's own STAT (high, low)
            (dolist (o '(108 112 116 124 129 128 121 120))
              (byte-row (lambda () (imm r1 (+ vars o)) (arm32-ldrb buf r0 r1 0))))
            (incf y 3)
            (dotimes (i 4) (byte-row (lambda () (imm r1 (+ sbuf i)) (arm32-ldrb buf r0 r1 0))))
            (incf y 3)
            (dotimes (i 4) (byte-row (lambda () (imm r1 (+ sbuf #x1FC i)) (arm32-ldrb buf r0 r1 0))))
            (incf y 3)
            (byte-row (lambda () (imm r1 (+ vars 53)) (arm32-ldrb buf r0 r1 0)))
            (byte-row (lambda () (imm r1 (+ vars 52)) (arm32-ldrb buf r0 r1 0)))
            ;; three R1s, status bits 31..0 (h0's low byte, h1, h2's high byte): CMD17's, then
            ;; CMD13's before the read and after
            (dolist (base '(56 72 84))
              (incf y 3)
              (byte-row (lambda () (imm r1 (+ vars base)) (arm32-ldrb buf r0 r1 0)))
              (byte-row (lambda () (imm r1 (+ vars base 4)) (arm32-ldrb buf r0 r1 1)))
              (byte-row (lambda () (imm r1 (+ vars base 4)) (arm32-ldrb buf r0 r1 0)))
              (byte-row (lambda () (imm r1 (+ vars base 8)) (arm32-ldrb buf r0 r1 1))))
            ;; OSCR ticks (3.6864 MHz) from CMD17 to its first 32 bytes, bits 31..0
            (incf y 3)
            (imm r1 (+ vars 96)) (arm32-ldr buf r0 r1 0) (arm32-ldr buf r2 r1 4)
            (arm32-sub buf r0 r2 r0) (arm32-str buf r0 r1 8)
            (dolist (k '(3 2 1 0))
              (byte-row (lambda () (imm r1 (+ vars 104)) (arm32-ldrb buf r0 r1 k))))))
        (here spin)
        (arm32-b buf spin))
      ;; BITS-SUB: r0 a byte, r2 its row's start: 8 cells, 20 x 5 pixels, 24 apart.  r1, r3, r7, r8, r12
      (here bits-sub)
      (imm r7 #x80)
      (let ((cell (lbl)) (line (lbl)) (word (lbl)))
        (here cell)
        (imm r1 0) (imm r12 #xFFE0FFE0)
        (arm32-tst buf r0 r7)
        (arm32-dp-reg buf +arm-dp-mov+ r1 0 r12 :cond +arm-cc-ne+)
        (arm32-mov buf r8 r2) (movi r3 5)
        (here line)
        (movi r12 10)
        (here word)
        (arm32-str buf r1 r8 0) (addi r8 r8 4) (subs r12 r12 1) (bc +arm-cc-ne+ word)
        (addi r8 r8 (- 640 40)) (subs r3 r3 1) (bc +arm-cc-ne+ line)
        (addi r2 r2 48)
        (shift r7 r7 +arm-shift-lsr+ 1) (cmpi r7 0) (bc +arm-cc-ne+ cell))
      (arm32-bx buf lr)

      ;; ==== data
      (here colours)
      (dolist (c '(#xF800 #xFC00 #xFFE0 #x07E0 #x001F #xF81F #x8410 #xFFFF #x8200
                   #x07FF #x0010 #x8010 #xFB56 #xC618 #x8400 #x4208))
        (w (logior c (ash c 16))))
      (flet ((table (label rects)
               (here label)
               (w (length rects))
               (dolist (r rects)
                 (destructuring-bind (x y rw rh) r
                   (w (logior x (ash y 16))) (w (logior rw (ash rh 16)))))))
        (table bar-rects '((60 181 1 4) (61 180 198 6) (259 181 1 4)))
        (table blank-rects '((60 180 200 6) (40 204 240 16))))
      (flet ((bits (label rows)
               (here label)
               (let ((hex (apply #'concatenate 'string rows)))
                 (loop for i from 0 below (length hex) by 8
                       do (w (loop for k below 4
                                   sum (ash (parse-integer hex :start (+ i (* 2 k)) :end (+ i (* 2 k) 2) :radix 16)
                                            (* 8 k)))))))
             (line (label string)
               (here label)
               (w (logior (- 160 (* 4 (length string))) (ash 204 16)))
               (let ((v (append (loop for ch across string
                                      collect (if (char= ch #\Space) 255
                                                  (position ch +palm-loader-glyphs+ :key #'car)))
                                '(254 0 0 0))))
                 (loop for (a b c d) on v by #'cddddr
                       while d do (w (logior a (ash b 8) (ash c 16) (ash d 24)))))))
        (bits title-bits +palm-loader-title+)
        (bits glyph-bits (mapcar #'second +palm-loader-glyphs+))
        (here ink) (mapc #'w (palm-loader-shades #x1B1B1F))
        (here soft) (mapc #'w (palm-loader-shades #x77746C))
        (line hint-text +palm-loader-hint+)
        (line old-text +palm-loader-old+))
      (here name)
      (dolist (s (list +palm-loader-name+ +palm-loader-old-name+))   ; 12 bytes each
        (loop for i from 0 below 12 by 4
              do (w (loop for k below 4
                          sum (ash (if (< (+ i k) 11) (char-code (char s (+ i k))) 0) (* 8 k))))))
      (text msg-hello (format nil "~%SDL: the Palm's second stage~%"))
      (text msg-load (format nil "SDL: MODUS.BIN~%"))
      (text msg-old (format nil "SDL: MODUS.OLD~%"))
      (text msg-go (format nil "~%SDL: go~%"))
      (text msg-fail (format nil "~%SDL! "))
      (here end)
      (arm32-resolve-fixups buf)
      (let ((bytes (arm32-buffer-to-bytes buf)))
        (assert (< (length bytes) (- #x6000 +palm-loader-scratch+)) ()
                "palm loader: ~D bytes, past its buffers at RAM + #x6000" (length bytes))
        bytes))))
