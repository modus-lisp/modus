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
(defconstant +arm32-cl-ram-pa+    #x40000000 "R: QEMU virt's RAM base.")
(defconstant +arm32-cl-uart-pa+   #x09000000)
(defconstant +arm32-cl-uart-va+   #x30000000 "VA of the PL011.")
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
(defconstant +arm32-cl-coarse+      #x01  "L1 coarse page table, domain 0 (ARMv5: #x11).")
(defconstant +arm32-cl-small-page+  #x3E  "Small page, AP=11, C=1 B=1 (ARMv5: #xFFE).")
(defun arm32-cl-section (va-mb pa normal-p)
  "Short-descriptor 1 MB section entry: AP=11 (domain is MANAGER anyway),
   Normal write-back (TEX=000 C=1 B=1) or Device (B=1, XN)."
  (declare (ignore va-mb))
  (logior (logand pa #xFFF00000) (if normal-p #xC0E #xC16)))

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
         (R +arm32-cl-ram-pa+)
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
        (arm32-orr-imm buf +arm-r6+ +arm-r5+ 0 +arm32-cl-coarse+)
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
        (imm +arm-r1+ +arm32-cl-uart-pa+)
        (here top)
        (arm32-mem buf +arm-r2+ +arm-r0+ 1 :load t :byte t :post t)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (bc +arm-cc-eq+ stop)
        (arm32-str buf +arm-r2+ +arm-r1+ 0)
        (arm32-b buf top)
        (here stop)
        (arm32-b buf stop))
      (string-data msg-noram "MODUS: no RAM size (no device tree in r2, and no MODUS_ARM32_RAM_MB)")
      (string-data msg-nomem "MODUS: not enough memory for this image")

      ;; =================================================================
      (here skip)
      (arm32-mov buf +arm-r11+ +arm-r2+)                         ; the DTB
      ;; ---- 1. the VFP (off out of reset; see boot-arm32.lisp's raspi2b entry)
      (w #xEE110F50)                     ; MRC p15,0,r0,c1,c0,2   CPACR
      (w #xE380060F)                     ; ORR r0,r0,#0x00F00000  cp10+cp11
      (w #xEE010F50)                     ; MCR p15,0,r0,c1,c0,2
      (w #xF57FF06F)                     ; ISB
      (w #xE3A00101)                     ; MOV r0,#0x40000000     FPEXC.EN
      (w #xEEE80A10)                     ; VMSR FPEXC,r0
      ;; ---- 2. the RAM size, before anything overwrites the device tree ---
      (imm +arm-r8+ vars)
      (if (plusp *arm32-cl-ram-bytes*)
          (imm +arm-r0+ *arm32-cl-ram-bytes*)
          (progn (arm32-mov buf +arm-r0+ +arm-r11+)
                 (arm32-bl buf fdt)))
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
      ;; pool = R + #x10000 + length, up to 4 KB
      (imm +arm-r1+ (+ R +arm32-cl-load-va+))
      (arm32-ldr buf +arm-r2+ +arm-r1+ 4)
      (arm32-add buf +arm-r1+ +arm-r1+ +arm-r2+)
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
      ;; avail = r2 - pool (signed: it can be negative)
      (arm32-dp-reg buf +arm-dp-sub+ +arm-r3+ +arm-r2+ +arm-r1+ :s 1)
      (let ((ok (lbl)) (nomem (lbl)))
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
        (here ok))
      (arm32-lsr-imm buf +arm-r4+ +arm-r3+ 1)
      (arm32-str buf +arm-r4+ +arm-r8+ 16)                       ; midpoint
      (arm32-lsr-imm buf +arm-r4+ +arm-r3+ 4)
      (arm32-str buf +arm-r4+ +arm-r8+ 20)                       ; kind bytes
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
        (sections (ash +arm32-cl-uart-va+ -20) +arm32-cl-uart-pa+ +arm-r2+ nil)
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
               (imm +arm-r3+ +arm32-cl-small-page+)
               (arm32-bl buf map-pages)))
        (pages +linux-arm32-heap-addr+
               (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 16)
                          (arm32-add buf +arm-r2+ +arm-r2+ +arm-r2+)))
        (pages kind-va (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 20)))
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
      (w #xEE021F50)                     ; MCR p15,0,r1,c2,c0,2   TTBCR = 0
      (w #xEE081F17)                     ; MCR p15,0,r1,c8,c7,0   TLBIALL
      (w #xE3E01000)                     ; MVN r1,#0
      (w #xEE031F10)                     ; MCR p15,0,r1,c3,c0,0   DACR: all MANAGER
      (w #xF57FF04F)                     ; DSB
      (w #xF57FF06F)                     ; ISB
      (w #xEE111F10)                     ; MRC p15,0,r1,c1,c0,0   SCTLR
      (w #xE3811001)                     ; ORR r1,r1,#1           M
      (w #xE3811004)                     ; ORR r1,r1,#4           C
      (w #xE3811A01)                     ; ORR r1,r1,#0x1000      I
      (w #xE3C11002)                     ; BIC r1,r1,#2           A (unaligned OK)
      (w #xEE011F10)                     ; MCR p15,0,r1,c1,c0,0
      (w #xF57FF06F)                     ; ISB
      ;; still at PA R+..., identity-mapped; PC reads as here+8, so this
      ;; continues at the instruction after the NOP, R lower = its VA.
      (w #xE24FF101)                     ; SUB pc,pc,#0x40000000  (R)
      (w #xE1A00000)                     ; NOP (skipped)
      ;; ---- 7. what the hosted stub does after its mmaps -------------------
      (imm +arm-r8+ +arm32-cl-vars-va+)
      (arm32-load-imm32 buf +arm-sp+ +arm32-cl-stack-top+)
      ;; the fixed block (hosted: a fresh mmap)
      (imm +arm-r0+ +linux-arm32-heap-addr+)
      (imm +arm-r1+ (floor alloc-start 4))
      (zero-words +arm-r0+ +arm-r1+)
      ;; the kind map
      (imm +arm-r0+ kind-va)
      (arm32-ldr buf +arm-r1+ +arm-r8+ 20)
      (arm32-lsr-imm buf +arm-r1+ +arm-r1+ 2)
      (zero-words +arm-r0+ +arm-r1+)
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
      ;; (boot-linux-arm32's EMIT-LINUX-ARM32-ENTRY).
      (arm32-ldr buf +arm-lr+ +arm-r8+ 16)
      (imm +arm-r12+ alloc-start)
      (arm32-sub buf +arm-r12+ +arm-lr+ +arm-r12+)
      (arm32-lsr-imm buf +arm-r1+ +arm-r12+ 2)
      (arm32-bic-imm buf +arm-r1+ +arm-r1+ 0 15)
      (imm +arm-r2+ +arm32-gc-overshoot-margin+)
      (arm32-cmp buf +arm-r1+ +arm-r2+)
      (arm32-mov-cond buf +arm-cc-hi+ +arm-r1+ +arm-r2+)
      ;; allocation registers + region 0's control block
      (imm +arm-r6+ +linux-arm32-heap-addr+)
      (imm +arm-r2+ alloc-start)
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
      (arm32-str buf +arm-r3+ +arm-r2+ 32)                       ; [0x60] gc_count
      (arm32-load-imm32 buf +arm-r8+ +nil-value+)
      (arm32-mov-imm buf +arm-r11+ 0 0)                          ; base frame
      (arm32-resolve-fixups buf)
      (loop for b across (arm32-buffer-to-bytes buf)
            do (mvm-emit-byte mbuf b)))))

(defun armv7-cl-boot-descriptor ()
  "Boot descriptor for the bare ARMv7 CL image (QEMU virt, MMU-remapped)."
  (list :arch :armv7
        :entry-fn #'emit-arm32-cl-entry
        :load-addr +arm32-cl-load-va+
        :stack-top +arm32-cl-stack-top+
        :cons-base +linux-arm32-heap-addr+
        :general-base (+ +linux-arm32-heap-addr+ +linux-arm32-gc-midpoint+)
        :endianness :little))
