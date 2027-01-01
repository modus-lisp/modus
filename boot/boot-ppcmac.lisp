;;;; boot-ppcmac.lisp — bare PowerPC Macintosh entry for the CL image.
;;;;
;;;; Open Firmware (a New World Mac's, or QEMU mac99's OpenBIOS) loads the image
;;;; as an ELF from an HFS volume (scripts/ppcmac-disk.lisp) and enters it with
;;;; the MMU on under OF's own translations, r5 = the client interface, r1 = an
;;;; OF stack.  The CL runtime on 32 bits expects the HOSTED ppc32 picture
;;;; (boot-linux-ppc.lisp): the image low, the runtime's fixed block and the heap
;;;; at #x10000000.., the collector's kind map at #x1FC00000, NIL's page at
;;;; #xDEAD0000, and nothing the Lisp side addresses at or above 2^29.  This
;;;; stub builds that picture with four BATs, which every 32-bit PowerPC from
;;;; the 601 on has, and then does what the hosted stub does after its mmaps:
;;;;
;;;;   VA = PA #x00000000..#x07FFFFFF  IBAT0 + DBAT0   image (#x10000..), stack,
;;;;                                                   handler-frame extension
;;;;   VA = PA #x10000000..#x1FFFFFFF  DBAT1           fixed block, heap, kind map
;;;;   VA #xDEAC0000..#xDEADFFFF       DBAT2 -> PA #x07800000  NIL's page
;;;;   VA #x08000000..#x09FFFFFF       DBAT3 -> PA #x80000000.., uncached: mac-io
;;;;                                   (VA #x08000000: the ESCC, the VIA) and, on
;;;;                                   QEMU mac99, the framebuffer (VA #x09000000)
;;;;
;;;; THE DEVICES ARE LOW because Lisp reaches them with MEM-REF, whose address
;;;; travels as a 30-bit fixnum: nothing at or above 2^29 can be named.  (The
;;;; translator's own console traps could use any address; drivers in Lisp --
;;;; the CUDA/ADB keyboard and mouse, the screen -- cannot.)
;;;;
;;;; Memory (all below 512 MB, so -m 512 or more; QEMU mac99 runs with -m 1024):
;;;;   #x00010000..  the image (35 MB) -- Open Firmware loads the file at its
;;;;                 load-base (#x04000000 on OpenBIOS) and copies the segment,
;;;;                 so the file's buffer is dead once the stub runs
;;;;   #x04800000..#x06800000  the boot payload (scripts/ppcmac-disk.lisp), up to 32 MB
;;;;   #x06800000..#x07000000  the stack, down from +PPCMAC-STACK-TOP+ (8 MB; nothing
;;;;                           checks its floor)
;;;;   #x07000000..#x07200000  the handler-frame extension (fixed, 64K frames)
;;;;   #x07800000..#x07820000  NIL's 128 KB BAT block
;;;;   #x07A00000..#x07A10000  the first stage (modus-boot.elf), dead once here
;;;;   #x07B00000..#x07C00000  Open Firmware's device tree, copied (+PPCMAC-DT+)
;;;;   #x07C00000..#x07D00000  USB's DMA: OHCI's HCCA, descriptors, buffers
;;;;   #x07D00000..#x07D10000  the mutex arena (%BARE-SYNC-ARENA)
;;;;   #x07E00000, #x07F00000  the CLI's scratch pages
;;;;   #x0C000000..#x10000000  the low window (+PPCMAC-LOW-WINDOW+, DBAT5 + IBAT5): with
;;;;                           the 224 MB heap only -- the static region (16 MB), the
;;;;                           gateway's disk (32 MB), the second native code area (15 MB)
;;;;   #x10000000..            the heap: +PPCMAC-HEAP-SIZE-G4E-BIG+ (224 MB) on a G4e
;;;;                           with 640 MB or more, +PPCMAC-HEAP-SIZE-G4E+ (128 MB) on a G4e,
;;;;                           +PPCMAC-HEAP-SIZE+ (64 MB) on a G3 / 7400
;;;;   #x1FC00000..            the kind map (heap/16: to #x20000000, or #x20400000
;;;;                           on a G4e, its top 4 MB through DBAT6)
;;;;
;;;; Interrupts stay off (MSR[EE] = 0) and Open Firmware's vectors stay in place:
;;;; a fault lands in OF.  Translated with PPC-SET-MAC-MODE (Mac traps, hosted
;;;; layout) -- see translate-ppc.lisp *PPC-MAC-MODE*.

(in-package :modus.mvm)

;; the registers the firmware query and the first stage use past translate-ppc's
(macrolet ((regs (&rest ns)
             `(progn ,@(loop for n in ns
                             for sym = (intern (format nil "+PPC-R~D+" n) :modus.mvm)
                             collect `(unless (boundp ',sym) (defconstant ,sym ,n))))))
  (regs 22 23 24 25 26 27 28 29 30))

(defconstant +ppcmac-load-addr+   #x10000    "Image byte 0 (the ELF header).")
(defconstant +ppcmac-stack-top+   #x07000000 "Grows down; the extension is above.")
(defconstant +ppcmac-heap-size+   #x4000000
  "64 MB: two 32 MB semispaces, and a kind map (size/16) that ends exactly at
   #x20000000, the top of DBAT1.  The heap of a CPU with four BATs (G3, 7400).")
(defconstant +ppcmac-heap-size-g4e+ #x8000000
  "128 MB on a G4e (7447/745x: every aluminium PowerBook): the desk's live set
   is ~25 MB, and at 32 MB a semispace a start-up spike or a burst of the native
   tier's translation ran out.  Its kind map is 8 MB, to #x20400000: DBAT6 maps
   the 4 MB past #x20000000 (only the collector's native code reaches them),
   to PA #x04400000 -- below the payload, beside the small-RAM kind map.")
(defconstant +ppcmac-heap-size-g4e-big+ #xE000000
  "224 MB on a G4e whose RAM reaches +PPCMAC-BIG-RAM+ (a PowerBook with its DIMM): the desk
   with the WebRTC gateway's libraries outgrew 64 MB semispaces (the desk alone keeps ~34 MB).
   The heap ends at #x1E000000, below the kind map's base; the kind map (14 MB) runs to
   #x20A00000, its part past #x20000000 identity-mapped by DBAT6 (16 MB).")
(defconstant +ppcmac-big-ram+ #x28000000
  "RAM ending here or higher (640 MB) gets +PPCMAC-HEAP-SIZE-G4E-BIG+ on a G4e: its heap and kind
   map are then real memory at their own addresses.")
(defconstant +ppcmac-nil-pa+      #x07800000 "PA behind VA #xDEAC0000 (128 KB).")
(defconstant +ppcmac-fb-va+       #x09000000
  "VA of a framebuffer that is not beside mac-io: DBAT4's 16 MB (a G4e).")
(defconstant +ppcmac-enet-va+     #x0A000000
  "VA of the Ethernet's 16 MB when it is not in mac-io's window: DBAT7 (a G4e).")
(defconstant +ppcmac-enet-pa-slot+ #x07BFFF00
  "Where the firmware query leaves the enet alias's register PA (0: none) for
   the BAT code, and at +4 its local-mac-address (six bytes, zero when none):
   in the device-tree page it claimed, past the walk's stack.  The GMAC driver
   (vessel net/sungem.lisp) reads both.")
(defconstant +ppcmac-device-va+   #x08000000
  "VA of PA #x80000000 (mac-io, then QEMU's framebuffer at +#x1000000): 32 MB.")
(defconstant +ppcmac-hstack-ext-frames+ #x10000
  "Frames in the fixed extension: 64K x 32 bytes = 2 MB at #x07000000.")

(defun ppcmac-mtspr (buf spr rs)
  (ppc-emit-word buf (logior (ash 31 26) (ash rs 21) (ash (logand spr 31) 16)
                             (ash (ash spr -5) 11) (ash 467 1))))

(defconstant +ppcmac-boot-info+ #x07F80000
  "What Open Firmware said, written by the stub: \"PPCM\", then the framebuffer's
   VA (0: none), width, height, bytes per row, depth; mac-io's VA; the VIA's
   kind (1 CUDA, 2 PMU, 0 unknown); RAM bytes; the framebuffer's and mac-io's PAs;
   the PVR; 1 when Open Firmware's console was a serial port; the device window
   (VA +PPCMAC-DEVICE-VA+): its PA and size; the timebase's frequency; the
   Ethernet's window (VA +PPCMAC-ENET-VA+), its PA and size (0 when the
   Ethernet is inside the device window, or there is none); at +72 the low
   window (+PPCMAC-LOW-WINDOW+ when mapped, else 0); at +76 1 when this boot
   restored a saved core (+PPCMAC-CORE+), else 0.  A word each, from +4.")

;;; THE SAVED CORE (scripts/ppcmac/core-save.py).  Loading the payload's libraries takes a G4
;;; minutes, so the build boots the image once under QEMU with them, collects into the lower
;;; semispace and stops; the harness reads the machine's RAM and makes an image of it.  Its
;;; first segment is this one as it was THEN -- the image with everything patched into it, and
;;; its BSS -- its ELF header marked "MCOR" at byte 12 (e_ident's padding), so a core left in RAM
;;; by the boot before is never taken for this one's.  What the stub below clears, or a firmware
;;; may be living in, comes in one more segment at +PPCMAC-CORE+ -- in the upper semispace, which
;;; nothing has written yet -- and the stub copies it to its place: the low block, the live heap
;;; and its kind bytes, the native tier's second area, the threads' page, the mutexes.  Nothing
;;; is relocated: the heap is at one address on every Mac with the 224 MB heap, which a core
;;; needs (and which QEMU's G4e with 1 GB has too).
(defconstant +ppcmac-core+ #x18000000
  "Where a core's segment is loaded: \"MCOR\", the count of runs, VA, VL, the semispace size,
   then (to, from, bytes) per run, whole words.")
(defconstant +ppcmac-core-mark+ #x4D434F52 "\"MCOR\".")

(defconstant +ppcmac-low-window+ #x0C000000
  "VA = PA #x0C000000..#x0FFFFFFF: RAM below the heap that the big-heap G4e map
   (640 MB or more) gives Lisp through DBAT5 for what no collector may move -- the
   static region and a RAM disk (net/ppcmac-sync.lisp %STATIC-REGION, the gateway).
   VA #x08000000..#x0BFFFFFF is devices (DBAT3/4/7), so this is the RAM there is.")
(defconstant +ppcmac-boot-low-window+ 72
  "The boot info's word for the low window: +PPCMAC-LOW-WINDOW+ when mapped, else 0.")

(defun ppcmac-emit-mfspr (buf rt spr)
  (ppc-emit-word buf (logior (ash 31 26) (ash rt 21) (ash (logand spr 31) 16)
                             (ash (ash spr -5) 11) (ash 339 1))))

(defun ppcmac-emit-put-hex (buf r)
  "' ' and register R in hex on the ESCC.  r9..r12, r0 and CTR."
  (let ((top (mvm-make-label)) (dig (mvm-make-label)))
    (ppc-emit-li buf +ppc-r11+ 32) (ppc-emit-mac-putc buf +ppc-r11+)
    (ppc-emit-mr buf +ppc-r9+ r)
    (ppc-emit-li buf +ppc-r11+ 8) (ppc-emit-mtctr buf +ppc-r11+)
    (ppc-emit-label buf top)
    (ppc-emit-rlwinm buf +ppc-r9+ +ppc-r9+ 4 0 31)
    (ppc-emit-andi-dot buf +ppc-r11+ +ppc-r9+ 15)
    (ppc-emit-cmpwi buf +ppc-r11+ 10)
    (ppc-emit-blt buf dig)
    (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 7)
    (ppc-emit-label buf dig)
    (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 48)
    (ppc-emit-mac-putc buf +ppc-r11+)
    (ppc-emit-bc buf 16 0 top)))                                 ; bdnz

(defparameter *ppcmac-of-strings*
  '("finddevice" "getprop" "child" "peer" "open" "call-method" "screen" "address"
    "assigned-addresses" "width" "height" "linebytes" "depth" "mac-io" "name"
    "/memory" "reg" "color!" "/chosen" "stdout" "instance-to-package" "device_type"
    "nextprop" "getproplen" "claim" "/cpus" "timebase-frequency" "quiesce" "enet" "local-mac-address" "/pci/ethernet"
    "parent" "package-to-path" "config-w@" "config-w!" "close"))

(defconstant +ppcmac-dt+ #x07B00000
  "Open Firmware's device tree, copied by the stub for Lisp (PPCMAC-EMIT-DT-DUMP):
   \"DTRE\", then records of words -- 1 a node begins (its properties, then its
   children, follow), 2 a property: its NUL-terminated name in 32 bytes, its
   length, the length kept (at most 1 KB), the data padded to a word -- 3 a node
   ends, 9 the end.")
(defconstant +ppcmac-dt-limit+ #x07BE0000 "No property record starts past here.")
(defconstant +ppcmac-dt-stack+ #x07BF0000 "The walk's stack of parent phandles.")

(defun ppcmac-emit-dt-dump (buf cif li)
  "Copy Open Firmware's device tree to +PPCMAC-DT+ (its format there).  A
   depth-first walk: child, then peer, a stack of parents at +PPCMAC-DT-STACK+;
   each node's properties by nextprop / getproplen / getprop.  CIF and LI are
   PPCMAC-EMIT-OF-QUERY's helpers; r14 = the cursor, r15 = the node, r16 = the
   stack, r17 = the previous property's name, r18, r19, r28 scratch."
  (flet ((cif (&rest a) (apply cif a)) (li (r v) (funcall li r v)))
    (let ((node (mvm-make-label)) (prop (mvm-make-label)) (props-done (mvm-make-label))
          (leaf (mvm-make-label)) (up (mvm-make-label)) (pop (mvm-make-label))
          (finish (mvm-make-label)) (none (mvm-make-label)))
      (cif "claim" (list (list :imm +ppcmac-dt+) (list :imm #x100000) (list :imm 0)) 1)
      (li +ppc-r14+ +ppcmac-dt+)
      (li +ppc-r3+ #x44545245) (ppc-emit-stw buf +ppc-r3+ +ppc-r14+ 0)   ; "DTRE"
      (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 4)
      (li +ppc-r16+ +ppcmac-dt-stack+)
      (li +ppc-r3+ 0) (ppc-emit-stw buf +ppc-r3+ +ppc-r16+ -4)        ; "" for the first nextprop
      (cif "peer" (list (list :imm 0)) 1 +ppc-r15+)                    ; the root
      (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-beq buf finish)
      (ppc-emit-cmpwi buf +ppc-r15+ -1) (ppc-emit-beq buf finish)
      ;; a node: 1, its properties
      (ppc-emit-label buf node)
      (li +ppc-r3+ 1) (ppc-emit-stw buf +ppc-r3+ +ppc-r14+ 0)
      (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 4)
      (li +ppc-r19+ +ppcmac-dt-stack+) (ppc-emit-addi buf +ppc-r17+ +ppc-r19+ -4)
      (ppc-emit-label buf prop)
      (li +ppc-r3+ +ppcmac-dt-limit+)
      (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r3+) (ppc-emit-bge buf props-done)
      (li +ppc-r3+ 2) (ppc-emit-stw buf +ppc-r3+ +ppc-r14+ 0)
      (ppc-emit-addi buf +ppc-r28+ +ppc-r14+ 4)
      (cif "nextprop" (list +ppc-r15+ +ppc-r17+ +ppc-r28+) 1 +ppc-r18+)
      (ppc-emit-cmpwi buf +ppc-r18+ 1) (ppc-emit-bne buf props-done)
      (ppc-emit-addi buf +ppc-r17+ +ppc-r14+ 4)                       ; the next one's previous
      (cif "getproplen" (list +ppc-r15+ +ppc-r17+) 1 +ppc-r18+)
      (ppc-emit-stw buf +ppc-r18+ +ppc-r14+ 36)
      (ppc-emit-mr buf +ppc-r19+ +ppc-r18+)
      (let ((pos (mvm-make-label)) (small (mvm-make-label)) (get (mvm-make-label)) (skip (mvm-make-label)))
        (ppc-emit-cmpwi buf +ppc-r19+ 0) (ppc-emit-bge buf pos)
        (li +ppc-r19+ 0)
        (ppc-emit-label buf pos)
        (ppc-emit-cmpwi buf +ppc-r19+ 1024) (ppc-emit-ble buf small)
        (li +ppc-r19+ 1024)
        (ppc-emit-label buf small)
        (ppc-emit-stw buf +ppc-r19+ +ppc-r14+ 40)
        (ppc-emit-cmpwi buf +ppc-r19+ 0) (ppc-emit-beq buf skip)
        (ppc-emit-label buf get)
        (ppc-emit-addi buf +ppc-r28+ +ppc-r14+ 44)
        (cif "getprop" (list +ppc-r15+ +ppc-r17+ +ppc-r28+ +ppc-r19+) 1)
        (ppc-emit-label buf skip))
      (ppc-emit-addi buf +ppc-r19+ +ppc-r19+ 3)
      (ppc-emit-rlwinm buf +ppc-r19+ +ppc-r19+ 0 0 29)                ; to a word
      (ppc-emit-add buf +ppc-r14+ +ppc-r14+ +ppc-r19+)
      (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 44)
      (ppc-emit-b buf prop)
      ;; its children: down, the node on the stack
      (ppc-emit-label buf props-done)
      (cif "child" (list +ppc-r15+) 1 +ppc-r18+)
      (ppc-emit-cmpwi buf +ppc-r18+ 0) (ppc-emit-beq buf leaf)
      (ppc-emit-cmpwi buf +ppc-r18+ -1) (ppc-emit-beq buf leaf)
      (ppc-emit-stw buf +ppc-r15+ +ppc-r16+ 0)
      (ppc-emit-addi buf +ppc-r16+ +ppc-r16+ 4)
      (ppc-emit-mr buf +ppc-r15+ +ppc-r18+)
      (ppc-emit-b buf node)
      ;; no children: 3, then the peer, or up
      (ppc-emit-label buf leaf)
      (li +ppc-r3+ 3) (ppc-emit-stw buf +ppc-r3+ +ppc-r14+ 0)
      (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 4)
      (ppc-emit-label buf up)
      (cif "peer" (list +ppc-r15+) 1 +ppc-r18+)
      (ppc-emit-cmpwi buf +ppc-r18+ 0) (ppc-emit-beq buf pop)
      (ppc-emit-cmpwi buf +ppc-r18+ -1) (ppc-emit-beq buf pop)
      (ppc-emit-mr buf +ppc-r15+ +ppc-r18+)
      (ppc-emit-b buf node)
      (ppc-emit-label buf pop)
      (li +ppc-r3+ +ppcmac-dt-stack+)
      (ppc-emit-cmpl-word buf +ppc-r16+ +ppc-r3+) (ppc-emit-ble buf finish)
      (ppc-emit-addi buf +ppc-r16+ +ppc-r16+ -4)
      (ppc-emit-lwz buf +ppc-r15+ +ppc-r16+ 0)
      (li +ppc-r3+ 3) (ppc-emit-stw buf +ppc-r3+ +ppc-r14+ 0)
      (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 4)
      (ppc-emit-b buf up)
      (ppc-emit-label buf finish)
      (li +ppc-r3+ 9) (ppc-emit-stw buf +ppc-r3+ +ppc-r14+ 0)
      (ppc-emit-label buf none))))

(defun ppcmac-emit-of-query (buf)
  "Ask Open Firmware's client interface (r5 at entry) what this Mac is, before
   the stub takes the MMU: the framebuffer of the \"screen\" alias (its \"address\",
   else the first 32-bit memory range of its \"assigned-addresses\" -- QEMU's
   QEMU,VGA has no \"address\"), its width, height, linebytes and depth; mac-io's
   first assigned address; whether a child of mac-io is via-pmu or via-cuda;
   /memory's first size.  Into r20..r27 (see EMIT-PPCMAC-ENTRY); a value the
   firmware lacks is 0.  On an 8-bit screen the CLUT gets a 6x6x6 colour cube,
   index = 36r + 6g + b, through the display's COLOR! (Linux's prom_init sets its
   palette the same way, arguments index b g r).  Uses OF's stack, a 2 KB frame:
   the arguments at +64, a buffer at +512; r14..r19, r28..r30."
  (let* ((strs *ppcmac-of-strings*)
         (offs (let ((o 0) (h nil))
                 (dolist (s strs h)
                   (push (cons s o) h)
                   (incf o (* 4 (ceiling (1+ (length s)) 4))))))
         (past (mvm-make-label)))
    (labels ((off (s) (cdr (assoc s offs :test #'string=)))
             (li (r v) (ppc-emit-li buf r v))
             (arg (i spec)
               ;; SPEC: an integer register, (:imm v), (:str s) or (:buf k)
               (cond ((integerp spec) (ppc-emit-mr buf +ppc-r3+ spec))
                     ((eq (car spec) :imm) (li +ppc-r3+ (second spec)))
                     ((eq (car spec) :str) (ppc-emit-addi buf +ppc-r3+ +ppc-r29+ (off (second spec))))
                     ((eq (car spec) :buf) (ppc-emit-addi buf +ppc-r3+ +ppc-r1+ (+ 512 (second spec)))))
               (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ (+ 76 (* 4 i))))
             (cif (service args nret &optional into)
               ;; INTO: the register for the first result
               (ppc-emit-addi buf +ppc-r3+ +ppc-r29+ (off service))
               (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 64)
               (li +ppc-r3+ (length args)) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 68)
               (li +ppc-r3+ nret) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 72)
               (loop for a in args for i from 0 do (arg i a))
               (ppc-emit-addi buf +ppc-r3+ +ppc-r1+ 64)
               (ppc-emit-mtctr buf +ppc-r30+)
               (ppc-emit-bctrl buf)
               (when into
                 (ppc-emit-lwz buf into +ppc-r1+ (+ 76 (* 4 (length args))))))
             (prop (phandle name into &optional (len 4))
               ;; INTO = the property's first word, or 0 when it has no such
               (let ((no (mvm-make-label)) (done (mvm-make-label)))
                 (li +ppc-r3+ 0) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 512)
                 (cif "getprop" (list phandle (list :str name) (list :buf 0) (list :imm len)) 1 +ppc-r15+)
                 (ppc-emit-cmpwi buf +ppc-r15+ 4)
                 (ppc-emit-blt buf no)
                 (ppc-emit-lwz buf into +ppc-r1+ 512)
                 (ppc-emit-b buf done)
                 (ppc-emit-label buf no)
                 (li into 0)
                 (ppc-emit-label buf done))))
      (ppc-emit-mr buf +ppc-r30+ +ppc-r5+)
      (ppc-emit-stwu buf +ppc-r1+ +ppc-r1+ (logand -2048 #xFFFF))
      ;; the strings, in the code: r29 = their address
      (ppc-emit-bl buf past)
      (dolist (s strs)
        (let ((bytes (append (map 'list #'char-code s)
                             (make-list (- (* 4 (ceiling (1+ (length s)) 4)) (length s)) :initial-element 0))))
          (loop for (a b c d) on bytes by #'cddddr
                do (ppc-emit-word buf (logior (ash a 24) (ash b 16) (ash c 8) d)))))
      (ppc-emit-label buf past)
      (ppc-emit-mflr buf +ppc-r29+)
      ;; ---- the whole tree, for Lisp's drivers (USB's controllers, ...)
      (ppcmac-emit-dt-dump buf #'cif #'li)
      (dolist (r (list +ppc-r20+ +ppc-r21+ +ppc-r22+ +ppc-r23+ +ppc-r24+ +ppc-r25+ +ppc-r26+ +ppc-r27+))
        (li r 0))
      ;; ---- the screen
      (let ((none (mvm-make-label)) (have (mvm-make-label)) (scan (mvm-make-label))
            (found (mvm-make-label)))
        (cif "finddevice" (list (list :str "screen")) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ -1)
        (ppc-emit-beq buf none)
        (prop +ppc-r28+ "address" +ppc-r20+)
        (ppc-emit-cmpwi buf +ppc-r20+ 0)
        (ppc-emit-bne buf have)
        ;; assigned-addresses: 5-word entries; the first 32-bit memory space
        (cif "getprop" (list +ppc-r28+ (list :str "assigned-addresses") (list :buf 0) (list :imm 200)) 1 +ppc-r15+)
        (ppc-emit-addi buf +ppc-r14+ +ppc-r1+ 512)
        (ppc-emit-label buf scan)
        (ppc-emit-cmpwi buf +ppc-r15+ 20)
        (ppc-emit-blt buf have)
        (ppc-emit-lwz buf +ppc-r16+ +ppc-r14+ 0)
        (ppc-emit-rlwinm buf +ppc-r16+ +ppc-r16+ 8 30 31)        ; space code
        (ppc-emit-cmpwi buf +ppc-r16+ 2)
        (ppc-emit-beq buf found)
        (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 20)
        (ppc-emit-addi buf +ppc-r15+ +ppc-r15+ -20)
        (ppc-emit-b buf scan)
        (ppc-emit-label buf found)
        (ppc-emit-lwz buf +ppc-r20+ +ppc-r14+ 8)
        (ppc-emit-label buf have)
        (prop +ppc-r28+ "width" +ppc-r21+)
        (prop +ppc-r28+ "height" +ppc-r22+)
        (prop +ppc-r28+ "linebytes" +ppc-r23+)
        (prop +ppc-r28+ "depth" +ppc-r24+)
        ;; an 8-bit screen: the colour cube in its CLUT
        (let ((not8 (mvm-make-label)) (loop-top (mvm-make-label)))
          (ppc-emit-cmpwi buf +ppc-r24+ 8)
          (ppc-emit-bne buf not8)
          (cif "open" (list (list :str "screen")) 1 +ppc-r19+)
          (ppc-emit-cmpwi buf +ppc-r19+ 0)
          (ppc-emit-beq buf not8)
          (li +ppc-r18+ 0)                                       ; index
          (ppc-emit-label buf loop-top)
          ;; r14 = r = i/36, r15 = g = i/6 - 6r, r16 = b = i - 6(i/6), each x51
          (li +ppc-r17+ 36) (ppc-emit-divw buf +ppc-r14+ +ppc-r18+ +ppc-r17+)
          (li +ppc-r17+ 6)  (ppc-emit-divw buf +ppc-r16+ +ppc-r18+ +ppc-r17+)   ; i/6
          (ppc-emit-mullw buf +ppc-r15+ +ppc-r14+ +ppc-r17+)
          (ppc-emit-subf buf +ppc-r15+ +ppc-r15+ +ppc-r16+)                    ; i/6 - 6r
          (ppc-emit-mullw buf +ppc-r16+ +ppc-r16+ +ppc-r17+)
          (ppc-emit-subf buf +ppc-r16+ +ppc-r16+ +ppc-r18+)                    ; i - 6(i/6)
          (li +ppc-r17+ 51)
          (ppc-emit-mullw buf +ppc-r14+ +ppc-r14+ +ppc-r17+)
          (ppc-emit-mullw buf +ppc-r15+ +ppc-r15+ +ppc-r17+)
          (ppc-emit-mullw buf +ppc-r16+ +ppc-r16+ +ppc-r17+)
          (cif "call-method" (list (list :str "color!") +ppc-r19+ +ppc-r18+ +ppc-r16+ +ppc-r15+ +ppc-r14+) 1)
          (ppc-emit-addi buf +ppc-r18+ +ppc-r18+ 1)
          (ppc-emit-cmpwi buf +ppc-r18+ 216)
          (ppc-emit-blt buf loop-top)
          (ppc-emit-label buf not8))
        (ppc-emit-label buf none))
      ;; ---- mac-io, and its VIA
      (let ((none (mvm-make-label)) (kid (mvm-make-label)) (next (mvm-make-label))
            (cuda (mvm-make-label)))
        (cif "finddevice" (list (list :str "mac-io")) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ -1)
        (ppc-emit-beq buf none)
        (cif "getprop" (list +ppc-r28+ (list :str "assigned-addresses") (list :buf 0) (list :imm 200)) 1 +ppc-r15+)
        (ppc-emit-cmpwi buf +ppc-r15+ 12)
        (ppc-emit-blt buf kid)
        (ppc-emit-lwz buf +ppc-r25+ +ppc-r1+ (+ 512 8))
        (ppc-emit-label buf kid)
        (cif "child" (list +ppc-r28+) 1 +ppc-r28+)
        (let ((top (mvm-make-label)))
          (ppc-emit-label buf top)
          (ppc-emit-cmpwi buf +ppc-r28+ 0)
          (ppc-emit-beq buf none)
          (ppc-emit-cmpwi buf +ppc-r28+ -1)
          (ppc-emit-beq buf none)
          (li +ppc-r3+ 0) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 512) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 516)
          (cif "getprop" (list +ppc-r28+ (list :str "name") (list :buf 0) (list :imm 16)) 1)
          (ppc-emit-lwz buf +ppc-r14+ +ppc-r1+ 512)
          (li +ppc-r15+ #x7669612D)                              ; "via-"
          (ppc-emit-cmpw buf +ppc-r14+ +ppc-r15+)
          (ppc-emit-bne buf next)
          (ppc-emit-lbz buf +ppc-r14+ +ppc-r1+ 516)
          (ppc-emit-cmpwi buf +ppc-r14+ (char-code #\c))
          (ppc-emit-beq buf cuda)
          (ppc-emit-cmpwi buf +ppc-r14+ (char-code #\p))
          (ppc-emit-bne buf next)
          (li +ppc-r26+ 2)
          (ppc-emit-b buf none)
          (ppc-emit-label buf cuda)
          (li +ppc-r26+ 1)
          (ppc-emit-b buf none)
          (ppc-emit-label buf next)
          (cif "peer" (list +ppc-r28+) 1 +ppc-r28+)
          (ppc-emit-b buf top))
        (ppc-emit-label buf none))
;; ---- the Ethernet's registers: the "enet" alias's first 32-bit memory
      ;; range, its PA kept at +PPCMAC-ENET-PA-SLOT+ (in the claimed device-tree
      ;; page) for PPCMAC-EMIT-DEVICE-BATS -- on a PowerBook the GMAC is on
      ;; Uni-N's internal PCI bus (#xF5000000), outside mac-io's window
      (let ((none (mvm-make-label)) (scan (mvm-make-label)) (found (mvm-make-label)))
        (li +ppc-r3+ 0) (li +ppc-r4+ +ppcmac-enet-pa-slot+)
        (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 4)
        (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 8) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 12)
        ;; Apple's firmware has the alias; QEMU's OpenBIOS has the node only
        (let ((have (mvm-make-label)) (try2 (mvm-make-label)))
          (cif "finddevice" (list (list :str "enet")) 1 +ppc-r28+)
          (ppc-emit-cmpwi buf +ppc-r28+ -1) (ppc-emit-beq buf try2)
          (ppc-emit-cmpwi buf +ppc-r28+ 0) (ppc-emit-bne buf have)
          (ppc-emit-label buf try2)
          (cif "finddevice" (list (list :str "/pci/ethernet")) 1 +ppc-r28+)
          (ppc-emit-cmpwi buf +ppc-r28+ -1) (ppc-emit-beq buf none)
          (ppc-emit-cmpwi buf +ppc-r28+ 0) (ppc-emit-beq buf none)
          (ppc-emit-label buf have))
        ;; its MAC address, six bytes at slot+4 (zero when the firmware has none)
        (cif "getprop" (list +ppc-r28+ (list :str "local-mac-address")
                             (list :imm (+ +ppcmac-enet-pa-slot+ 4)) (list :imm 6)) 1)
        (cif "getprop" (list +ppc-r28+ (list :str "assigned-addresses") (list :buf 0) (list :imm 200)) 1 +ppc-r15+)
        (ppc-emit-addi buf +ppc-r14+ +ppc-r1+ 512)
        (ppc-emit-label buf scan)
        (ppc-emit-cmpwi buf +ppc-r15+ 20) (ppc-emit-blt buf none)
        (ppc-emit-lwz buf +ppc-r16+ +ppc-r14+ 0)
        (ppc-emit-rlwinm buf +ppc-r16+ +ppc-r16+ 8 30 31)        ; space code
        (ppc-emit-cmpwi buf +ppc-r16+ 2) (ppc-emit-beq buf found)
        (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 20)
        (ppc-emit-addi buf +ppc-r15+ +ppc-r15+ -20)
        (ppc-emit-b buf scan)
        (ppc-emit-label buf found)
        (ppc-emit-lwz buf +ppc-r16+ +ppc-r14+ 8)
        (li +ppc-r4+ +ppcmac-enet-pa-slot+) (ppc-emit-stw buf +ppc-r16+ +ppc-r4+ 0)
        ;; its PCI command register: Memory and Bus Master on (| 6), through the
        ;; parent bus's config-w@ / config-w! -- a GMAC the firmware never used
        ;; (QEMU's) cannot DMA without it, and QEMU then reads its descriptors as
        ;; zeros.  The config address: "reg"'s phys.hi bus/dev/fn, register 4.
        ;; call-method's first stack argument is the top of the stack.
        (let ((skip (mvm-make-label)) (shut (mvm-make-label)))
          (cif "getprop" (list +ppc-r28+ (list :str "reg") (list :buf 0) (list :imm 20)) 1 +ppc-r15+)
          (ppc-emit-cmpwi buf +ppc-r15+ 4) (ppc-emit-blt buf skip)
          (ppc-emit-lwz buf +ppc-r17+ +ppc-r1+ 512)
          (ppc-emit-rlwinm buf +ppc-r17+ +ppc-r17+ 0 8 23)            ; bus / dev / fn
          (ppc-emit-ori buf +ppc-r17+ +ppc-r17+ 4)
          ;; until the firmware's method has done it: the config address, marked,
          ;; for the stub's own Uni-N config cycle (EMIT-PPCMAC-ENTRY, step 1b)
          (ppc-emit-oris buf +ppc-r3+ +ppc-r17+ #x8000)
          (li +ppc-r4+ +ppcmac-enet-pa-slot+) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 12)
          (cif "parent" (list +ppc-r28+) 1 +ppc-r15+)
          (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-beq buf skip)
          (ppc-emit-cmpwi buf +ppc-r15+ -1) (ppc-emit-beq buf skip)
          (cif "package-to-path" (list +ppc-r15+ (list :buf 256) (list :imm 255)) 1 +ppc-r16+)
          (ppc-emit-cmpwi buf +ppc-r16+ 0) (ppc-emit-ble buf skip)
          (ppc-emit-addi buf +ppc-r3+ +ppc-r1+ (+ 512 256))
          (ppc-emit-add buf +ppc-r3+ +ppc-r3+ +ppc-r16+)
          (li +ppc-r4+ 0) (ppc-emit-stb buf +ppc-r4+ +ppc-r3+ 0)
          (cif "open" (list (list :buf 256)) 1 +ppc-r16+)
          (ppc-emit-cmpwi buf +ppc-r16+ 0) (ppc-emit-beq buf skip)
          ;; config-w@ ( addr -- w ): three arguments (+76..+84), so the
          ;; catch-result is at +88 and w at +92
          (cif "call-method" (list (list :str "config-w@") +ppc-r16+ +ppc-r17+) 2)
          (ppc-emit-lwz buf +ppc-r3+ +ppc-r1+ 88)
          (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-bne buf shut)
          (ppc-emit-lwz buf +ppc-r18+ +ppc-r1+ 92)
          (ppc-emit-ori buf +ppc-r18+ +ppc-r18+ 6)
          (cif "call-method" (list (list :str "config-w!") +ppc-r16+ +ppc-r17+ +ppc-r18+) 1)
          (ppc-emit-lwz buf +ppc-r3+ +ppc-r1+ 92)                     ; catch-result
          (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-bne buf shut)
          (li +ppc-r3+ 0) (li +ppc-r4+ +ppcmac-enet-pa-slot+) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 12)
          (ppc-emit-label buf shut)
          (cif "close" (list +ppc-r16+) 0)
          (ppc-emit-label buf skip))
        (ppc-emit-label buf none))
      ;; ---- is Open Firmware's console a serial port?  r19 = 1 if so: then the
      ;; image's console is too, and its REPL useful; else (a PowerBook's screen)
      ;; the desk keeps the machine
      (let ((no (mvm-make-label)))
        (li +ppc-r19+ 0)
        (cif "finddevice" (list (list :str "/chosen")) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ -1) (ppc-emit-beq buf no)
        (prop +ppc-r28+ "stdout" +ppc-r14+)
        (ppc-emit-cmpwi buf +ppc-r14+ 0) (ppc-emit-beq buf no)
        (cif "instance-to-package" (list +ppc-r14+) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ -1) (ppc-emit-beq buf no)
        (prop +ppc-r28+ "device_type" +ppc-r14+ 16)
        (li +ppc-r15+ #x73657269)                                ; "seri"
        (ppc-emit-cmpw buf +ppc-r14+ +ppc-r15+) (ppc-emit-bne buf no)
        (li +ppc-r19+ 1)
        (ppc-emit-label buf no))
      ;; ---- RAM: where /memory's RAM ends -- its first (base, size), or its second bank's
      ;; base + size when that is higher.  A PowerBook6,4 has 256 MB on the board at 0 and
      ;; its DIMM (1 GB) at #x10000000: the first size alone made a 1.25 GB machine a 256 MB
      ;; one, and its heap the small-RAM layout.
      (let ((none (mvm-make-label)))
        (cif "finddevice" (list (list :str "/memory")) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ -1)
        (ppc-emit-beq buf none)
        (cif "getprop" (list +ppc-r28+ (list :str "reg") (list :buf 0) (list :imm 16)) 1 +ppc-r14+)
        (ppc-emit-lwz buf +ppc-r27+ +ppc-r1+ (+ 512 4))
        (ppc-emit-cmpwi buf +ppc-r14+ 16) (ppc-emit-blt buf none)
        (ppc-emit-lwz buf +ppc-r15+ +ppc-r1+ (+ 512 8))
        (ppc-emit-lwz buf +ppc-r3+ +ppc-r1+ (+ 512 12))
        (ppc-emit-add buf +ppc-r15+ +ppc-r15+ +ppc-r3+)
        (ppc-emit-cmpl-word buf +ppc-r15+ +ppc-r27+) (ppc-emit-blt buf none)
        (ppc-emit-mr buf +ppc-r27+ +ppc-r15+)
        (ppc-emit-label buf none))
      ;; ---- the timebase's rate: the first CPU's timebase-frequency, into r28
      ;; (QEMU's 100 MHz when the firmware does not say)
      (let ((none (mvm-make-label)) (have (mvm-make-label)))
        (cif "finddevice" (list (list :str "/cpus")) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ -1) (ppc-emit-beq buf none)
        (cif "child" (list +ppc-r28+) 1 +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ 0) (ppc-emit-beq buf none)
        (ppc-emit-cmpwi buf +ppc-r28+ -1) (ppc-emit-beq buf none)
        (prop +ppc-r28+ "timebase-frequency" +ppc-r28+)
        (ppc-emit-cmpwi buf +ppc-r28+ 0) (ppc-emit-bne buf have)
        (ppc-emit-label buf none)
        (li +ppc-r28+ 100000000)
        (ppc-emit-label buf have))
      ;; ---- the last word with the firmware: QUIESCE.  A real Mac's Open
      ;; Firmware leaves its devices running -- an OHCI writes its frame number
      ;; into OF's HCCA every millisecond, Ethernet after a network boot keeps
      ;; receiving -- and that memory becomes the heap (on a PowerBook6,4 a Lisp
      ;; object was overwritten under BIGNUM-ASH).  Linux's prom_init does the
      ;; same; a firmware without the service returns -1, harmless.  r28 kept.
      (ppc-emit-mr buf +ppc-r14+ +ppc-r28+)
      (cif "quiesce" nil 0)
      (ppc-emit-mr buf +ppc-r28+ +ppc-r14+)
      (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 2048))))

(defun ppcmac-emit-device-bats (buf)
  "DBAT3 (and on a G4e DBAT4) for mac-io (PA r25, #x80000000 when the firmware
   gave none) and the framebuffer (PA r20).  r17 = mac-io's VA, r18 = the
   framebuffer's.  When the framebuffer is within 28 MB of mac-io's 32 MB-aligned
   base (QEMU mac99: #x81000000), ONE 32 MB BAT at +PPCMAC-DEVICE-VA+ maps both.
   Otherwise (a real Mac's graphics card) mac-io's 16 MB-aligned 16 MB go there
   (the PCI devices beside it too: USB's controllers) and, on a G4e
   (PVR in r16), DBAT4 maps the framebuffer's 16 MB-aligned 16 MB at
   +PPCMAC-FB-VA+ with HID0[HIGH_BAT_EN]; on a 7400/7410 there is no BAT left
   and the framebuffer is not mapped (r18 = 0).  All cache-inhibited, guarded."
  (let ((have-io (mvm-make-label)) (split (mvm-make-label)) (done (mvm-make-label))
        (no-fb (mvm-make-label)))
    (flet ((li (r v) (ppc-emit-li buf r v)))
      (ppc-emit-cmpwi buf +ppc-r25+ 0)
      (ppc-emit-bne buf have-io)
      (li +ppc-r25+ #x80000000)
      (ppc-emit-label buf have-io)
      (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r25+ 0 0 6)             ; 32 MB-aligned base
      (ppc-emit-subf buf +ppc-r15+ +ppc-r14+ +ppc-r20+)          ; fb - base
      (li +ppc-r3+ #x01C00000)
      (ppc-emit-cmpl-word buf +ppc-r15+ +ppc-r3+)
      (ppc-emit-bge buf split)
      (ppc-emit-cmpwi buf +ppc-r20+ 0)
      (ppc-emit-beq buf split)
      ;; one BAT: both
      (li +ppc-r3+ +ppcmac-boot-info+)                             ; the window, for Lisp
      (ppc-emit-stw buf +ppc-r14+ +ppc-r3+ 52)
      (li +ppc-r4+ #x02000000) (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 56)
      (ppc-emit-ori buf +ppc-r3+ +ppc-r14+ #x2A) (ppcmac-mtspr buf 543 +ppc-r3+)
      (li +ppc-r3+ (logior +ppcmac-device-va+ #x3FF)) (ppcmac-mtspr buf 542 +ppc-r3+)
      (ppc-emit-subf buf +ppc-r17+ +ppc-r14+ +ppc-r25+)
      (ppc-emit-addis buf +ppc-r17+ +ppc-r17+ (ash +ppcmac-device-va+ -16))
      (ppc-emit-addis buf +ppc-r18+ +ppc-r15+ (ash +ppcmac-device-va+ -16))
      (ppc-emit-b buf done)
      ;; mac-io alone: its 16 MB (and the PCI devices beside it: USB's controllers)
      (ppc-emit-label buf split)
      (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r25+ 0 0 7)             ; 16 MB-aligned
      (li +ppc-r3+ +ppcmac-boot-info+)                             ; the window, for Lisp
      (ppc-emit-stw buf +ppc-r14+ +ppc-r3+ 52)
      (li +ppc-r4+ #x01000000) (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 56)
      (ppc-emit-ori buf +ppc-r3+ +ppc-r14+ #x2A) (ppcmac-mtspr buf 543 +ppc-r3+)
      (li +ppc-r3+ (logior +ppcmac-device-va+ #x1FF)) (ppcmac-mtspr buf 542 +ppc-r3+)
      (ppc-emit-subf buf +ppc-r17+ +ppc-r14+ +ppc-r25+)
      (ppc-emit-addis buf +ppc-r17+ +ppc-r17+ (ash +ppcmac-device-va+ -16))
      (li +ppc-r18+ 0)
      ;; the framebuffer: DBAT4 on a G4e
      (ppc-emit-cmpwi buf +ppc-r20+ 0)
      (ppc-emit-beq buf done)
      (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r16+ 16 16 31)
      (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (logand (- #x8000) #xFFFF))
      (li +ppc-r4+ 5)
      (ppc-emit-cmpl-word buf +ppc-r3+ +ppc-r4+)
      (ppc-emit-bge buf no-fb)
      (ppcmac-emit-mfspr buf +ppc-r3+ 1008)                       ; HID0
      (ppc-emit-oris buf +ppc-r3+ +ppc-r3+ #x0080)                ; HIGH_BAT_EN
      (ppcmac-mtspr buf 1008 +ppc-r3+)
      (ppc-emit-word buf #x4C00012C)                              ; isync
      (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r20+ 0 0 7)             ; 16 MB-aligned
      (ppc-emit-ori buf +ppc-r3+ +ppc-r14+ #x2A) (ppcmac-mtspr buf 569 +ppc-r3+)
      (li +ppc-r3+ (logior +ppcmac-fb-va+ #x1FF)) (ppcmac-mtspr buf 568 +ppc-r3+)
      (ppc-emit-subf buf +ppc-r18+ +ppc-r14+ +ppc-r20+)
      (ppc-emit-addis buf +ppc-r18+ +ppc-r18+ (ash +ppcmac-fb-va+ -16))
      (ppc-emit-b buf done)
      (ppc-emit-label buf no-fb)
      (li +ppc-r18+ 0)
      (ppc-emit-label buf done)
      ;; the Ethernet, when it is outside that window: DBAT7, 16 MB at
      ;; +PPCMAC-ENET-VA+ (a G4e; HIGH_BAT_EN is set by PPCMAC-EMIT-HEAP-BATS);
      ;; boot info +64 / +68 its window's PA and size, 0 when none
      (let ((none (mvm-make-label)))
        (li +ppc-r3+ +ppcmac-boot-info+)
        (li +ppc-r4+ 0) (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 64) (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 68)
        (li +ppc-r4+ +ppcmac-enet-pa-slot+) (ppc-emit-lwz buf +ppc-r14+ +ppc-r4+ 0)
        (ppc-emit-cmpwi buf +ppc-r14+ 0) (ppc-emit-beq buf none)
        (ppc-emit-lwz buf +ppc-r4+ +ppc-r3+ 52) (ppc-emit-lwz buf +ppc-r5+ +ppc-r3+ 56)
        (ppc-emit-subf buf +ppc-r6+ +ppc-r4+ +ppc-r14+)
        (ppc-emit-cmpl-word buf +ppc-r6+ +ppc-r5+) (ppc-emit-blt buf none)   ; inside: mapped already
        (ppc-emit-rlwinm buf +ppc-r4+ +ppc-r16+ 16 16 31)
        (ppc-emit-addi buf +ppc-r4+ +ppc-r4+ (logand (- #x8000) #xFFFF))
        (li +ppc-r5+ 5)
        (ppc-emit-cmpl-word buf +ppc-r4+ +ppc-r5+) (ppc-emit-bge buf none)    ; not a G4e: no BAT
        (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r14+ 0 0 7)                    ; 16 MB-aligned
        (ppc-emit-stw buf +ppc-r14+ +ppc-r3+ 64)
        (li +ppc-r4+ #x01000000) (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 68)
        (ppc-emit-ori buf +ppc-r4+ +ppc-r14+ #x2A) (ppcmac-mtspr buf 575 +ppc-r4+)   ; DBAT7L
        (li +ppc-r4+ (logior +ppcmac-enet-va+ #x1FF)) (ppcmac-mtspr buf 574 +ppc-r4+) ; DBAT7U
        (ppc-emit-label buf none)))))

(defun ppcmac-emit-heap-bats (buf)
  "DBAT1 for VA #x10000000.., the fixed block, the heap and the kind map.  With
   512 MB or more (r27, /memory's size; 0 when the firmware said nothing) it is
   identity, 256 MB.  With less, on a G4e: DBAT1 maps the heap's 128 MB at PA
   #x08000000 (so 256 MB is the least) and DBAT5 the kind map's 4 MB at
   #x1FC00000 to PA #x04000000, below the stack and above the native tier's
   code area.  A PowerBook G4 ships with 256 or 512 MB.  On a 7400/7410 with
   less than 512 MB there are no BATs for it: the identity map stands."
  (let ((big (mvm-make-label)) (done (mvm-make-label)) (not-g4e (mvm-make-label)))
    (flet ((li (r v) (ppc-emit-li buf r v)))
      ;; the low window (+PPCMAC-LOW-WINDOW+): none until the big-heap branch maps it
      (li +ppc-r3+ +ppcmac-boot-info+) (li +ppc-r4+ 0)
      (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ +ppcmac-boot-low-window+)
      ;; a G4e's 128 MB heap: its kind map's top 4 MB through DBAT6
      ;; (+PPCMAC-HEAP-SIZE-G4E+)
      (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r16+ 16 16 31)
      (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (logand (- #x8000) #xFFFF))
      (li +ppc-r4+ 5)
      (ppc-emit-cmpl-word buf +ppc-r3+ +ppc-r4+)
      (ppc-emit-bge buf not-g4e)
      (ppcmac-emit-mfspr buf +ppc-r3+ 1008)                       ; HID0: HIGH_BAT_EN
      (ppc-emit-oris buf +ppc-r3+ +ppc-r3+ #x0080)
      (ppcmac-mtspr buf 1008 +ppc-r3+)
      (ppc-emit-word buf #x4C00012C)
      (let ((big6 (mvm-make-label)) (done6 (mvm-make-label)))
        (li +ppc-r4+ +ppcmac-big-ram+)
        (ppc-emit-cmpl-word buf +ppc-r27+ +ppc-r4+)
        (ppc-emit-bge buf big6)
        (li +ppc-r3+ #x04400002) (ppcmac-mtspr buf 573 +ppc-r3+)  ; DBAT6L: PA #x04400000
        (li +ppc-r3+ #x2000007F) (ppcmac-mtspr buf 572 +ppc-r3+)  ; DBAT6U: #x20000000, 4 MB
        (ppc-emit-b buf done6)
        ;; the big heap's kind map: #x20000000.. identity, 16 MB (+PPCMAC-HEAP-SIZE-G4E-BIG+)
        (ppc-emit-label buf big6)
        (li +ppc-r3+ #x20000002) (ppcmac-mtspr buf 573 +ppc-r3+)  ; DBAT6L: PA #x20000000
        (li +ppc-r3+ #x200001FF) (ppcmac-mtspr buf 572 +ppc-r3+)  ; DBAT6U: #x20000000, 16 MB
        ;; and the low window, identity, 64 MB, through DBAT5 (which only the small-RAM
        ;; G4e map below uses): where Lisp keeps what no collector may move
        (li +ppc-r3+ (logior +ppcmac-low-window+ 2)) (ppcmac-mtspr buf 571 +ppc-r3+)   ; DBAT5L
        (li +ppc-r3+ (logior +ppcmac-low-window+ #x7FF)) (ppcmac-mtspr buf 570 +ppc-r3+) ; DBAT5U: 64 MB
        ;; and executable (IBAT5, the same pair): its last 16 MB is the native tier's
        ;; second code area (jit-ppc-native.lisp +NPPC-AREA2-ADDR+)
        (li +ppc-r3+ (logior +ppcmac-low-window+ 2)) (ppcmac-mtspr buf 563 +ppc-r3+)   ; IBAT5L
        (li +ppc-r3+ (logior +ppcmac-low-window+ #x7FF)) (ppcmac-mtspr buf 562 +ppc-r3+) ; IBAT5U
        (li +ppc-r3+ +ppcmac-boot-info+) (li +ppc-r4+ +ppcmac-low-window+)
        (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ +ppcmac-boot-low-window+)
        (ppc-emit-label buf done6))
      (ppc-emit-label buf not-g4e)
      (ppc-emit-cmpwi buf +ppc-r27+ 0)
      (ppc-emit-beq buf big)
      (li +ppc-r3+ #x20000000)
      (ppc-emit-cmpl-word buf +ppc-r27+ +ppc-r3+)
      (ppc-emit-bge buf big)
      (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r16+ 16 16 31)          ; a G4e?
      (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (logand (- #x8000) #xFFFF))
      (li +ppc-r4+ 5)
      (ppc-emit-cmpl-word buf +ppc-r3+ +ppc-r4+)
      (ppc-emit-bge buf big)
      (ppcmac-emit-mfspr buf +ppc-r3+ 1008)                       ; HID0: HIGH_BAT_EN
      (ppc-emit-oris buf +ppc-r3+ +ppc-r3+ #x0080)
      (ppcmac-mtspr buf 1008 +ppc-r3+)
      (ppc-emit-word buf #x4C00012C)
      (li +ppc-r3+ #x08000002) (ppcmac-mtspr buf 539 +ppc-r3+)    ; DBAT1L: PA 128 MB
      (li +ppc-r3+ #x10000FFF) (ppcmac-mtspr buf 538 +ppc-r3+)    ; DBAT1U: 128 MB
      (li +ppc-r3+ #x04000002) (ppcmac-mtspr buf 571 +ppc-r3+)    ; DBAT5L: PA 64 MB
      (li +ppc-r3+ #x1FC0007F) (ppcmac-mtspr buf 570 +ppc-r3+)    ; DBAT5U: 4 MB
      (ppc-emit-b buf done)
      (ppc-emit-label buf big)
      (li +ppc-r3+ #x10000002) (ppcmac-mtspr buf 539 +ppc-r3+)    ; identity, 256 MB
      (li +ppc-r3+ #x10001FFF) (ppcmac-mtspr buf 538 +ppc-r3+)
      (ppc-emit-label buf done))))

(defun ppcmac-space-end (size)
  "Where the first space of a heap of SIZE ends, from the heap's base: its middle,
   or with the in-place collector the mark stack, which takes the last bytes."
  (if *ppc-inplace-gc* (- size (ppc-inplace-stack-bytes size)) (ash size -1)))

(defun ppcmac-emit-core-restore (buf)
  "Put a saved core's runs back, when the image is one (+PPCMAC-CORE+), with the heap just made
   for it: VA and VL (r19, r20) are the core's, the stack's base this boot's.  r3..r12, r0."
  (flet ((li (r v) (ppc-emit-li buf r v)))
    (let ((none (mvm-make-label)) (done (mvm-make-label)) (bad (mvm-make-label)) (hang (mvm-make-label))
          (run (mvm-make-label)) (copy (mvm-make-label)) (copied (mvm-make-label))
          (flush (mvm-make-label)) (flushed (mvm-make-label)))
      (li +ppc-r11+ +ppcmac-boot-info+)
      (li +ppc-r12+ 0) (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ 76)
      (li +ppc-r3+ +ppcmac-core-mark+)
      (li +ppc-r4+ (+ +ppcmac-load-addr+ 12)) (ppc-emit-lwz buf +ppc-r5+ +ppc-r4+ 0)
      (ppc-emit-cmpl-word buf +ppc-r5+ +ppc-r3+) (ppc-emit-bne buf none)
      ;; the 224 MB heap, and a core there
      (li +ppc-r4+ (+ +linux-ppc-heap-addr+ #x50)) (ppc-emit-lwz buf +ppc-r5+ +ppc-r4+ 0)
      (li +ppc-r6+ (- (ppcmac-space-end +ppcmac-heap-size-g4e-big+) (linux-ppc-alloc-start)))
      (ppc-emit-cmpl-word buf +ppc-r5+ +ppc-r6+) (ppc-emit-bne buf bad)
      (li +ppc-r10+ +ppcmac-core+)
      (ppc-emit-lwz buf +ppc-r5+ +ppc-r10+ 0)
      (ppc-emit-cmpl-word buf +ppc-r5+ +ppc-r3+) (ppc-emit-bne buf bad)
      (ppc-emit-lwz buf +ppc-r5+ +ppc-r10+ 16)
      (ppc-emit-cmpl-word buf +ppc-r5+ +ppc-r6+) (ppc-emit-bne buf bad)
      (ppc-emit-lwz buf +ppc-r9+ +ppc-r10+ 4)                              ; runs
      (ppc-emit-lwz buf +ppc-r19+ +ppc-r10+ 8)
      (ppc-emit-lwz buf +ppc-r20+ +ppc-r10+ 12)
      (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ 20)
      (ppc-emit-label buf run)
      (ppc-emit-cmpwi buf +ppc-r9+ 0) (ppc-emit-beq buf done)
      (ppc-emit-lwz buf +ppc-r3+ +ppc-r10+ 0)
      (ppc-emit-lwz buf +ppc-r4+ +ppc-r10+ 4)
      (ppc-emit-lwz buf +ppc-r5+ +ppc-r10+ 8)
      (ppc-emit-add buf +ppc-r6+ +ppc-r3+ +ppc-r5+)                        ; its end
      (ppc-emit-mr buf +ppc-r7+ +ppc-r3+)
      (ppc-emit-label buf copy)
      (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r6+) (ppc-emit-bge buf copied)
      (ppc-emit-lwz buf +ppc-r8+ +ppc-r4+ 0) (ppc-emit-stw buf +ppc-r8+ +ppc-r7+ 0)
      (ppc-emit-addi buf +ppc-r4+ +ppc-r4+ 4) (ppc-emit-addi buf +ppc-r7+ +ppc-r7+ 4)
      (ppc-emit-b buf copy)
      (ppc-emit-label buf copied)
      ;; a run can be code (the native tier's second area): the caches over each
      (ppc-emit-rlwinm buf +ppc-r7+ +ppc-r3+ 0 0 26)
      (ppc-emit-label buf flush)
      (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r6+) (ppc-emit-bge buf flushed)
      (ppc-emit-word buf (logior #x7C00006C (ash +ppc-r7+ 11)))              ; dcbst 0,r7
      (ppc-emit-sync buf)
      (ppc-emit-word buf (logior #x7C0007AC (ash +ppc-r7+ 11)))              ; icbi 0,r7
      (ppc-emit-addi buf +ppc-r7+ +ppc-r7+ 32)
      (ppc-emit-b buf flush)
      (ppc-emit-label buf flushed)
      (ppc-emit-sync buf)
      (ppc-emit-word buf #x4C00012C)                                         ; isync
      (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ 12)
      (ppc-emit-addi buf +ppc-r9+ +ppc-r9+ -1)
      (ppc-emit-b buf run)
      ;; a core on a Mac it does not fit: say so (this image cannot start cold)
      (ppc-emit-label buf bad)
      (let ((*ppc-mac-mode* t))
        (loop for c across (format nil "~%core: this Mac has not the 224 MB heap it was made with~%")
              do (li +ppc-r11+ (char-code c)) (ppc-emit-mac-putc buf +ppc-r11+)))
      (ppc-emit-label buf hang)
      (ppc-emit-b buf hang)
      (ppc-emit-label buf done)
      (li +ppc-r4+ (+ +linux-ppc-heap-addr+ #x58)) (ppc-emit-stw buf +ppc-r1+ +ppc-r4+ 0)   ; stack_base
      ;; its heap was slid together, all of it old: no card is marked, whatever
      ;; this RAM held (zeros mark every one, and the first collection reads it all)
      (when (and *ppc-inplace-gc* *ppc-gen-gc*)
        (let ((top (mvm-make-label)))
          (li +ppc-r3+ +ppc-card-base+)
          (li +ppc-r4+ #x01010101)
          (li +ppc-r5+ (ash +ppc-card-bytes+ -1))      ; and +PPC-OLD-BASE+'s after it: kept
          (ppc-emit-mtctr buf +ppc-r5+)
          (ppc-emit-label buf top)
          (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 0)
          (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ 4)
          (ppc-emit-bdnz buf top)))
      (li +ppc-r11+ +ppcmac-boot-info+)
      (li +ppc-r12+ 1) (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ 76)
      (ppc-emit-label buf none))))

(defun emit-ppcmac-entry (mbuf)
  "Entry stub of the bare PowerPC Mac CL image.  See the file header."
  (let* ((*ppc-64-bit* nil)
         (buf (make-ppc-buffer))
         (base +linux-ppc-heap-addr+)
         (alloc-start (linux-ppc-alloc-start)))
    (labels ((li (r v) (ppc-emit-li buf r v))
           (fill-range (start bytes value)
             ;; r3 = cursor, r4 = value, CTR = words
             (let ((top (mvm-make-label)))
               (ppc-emit-li buf +ppc-r3+ start)
               (ppc-emit-li buf +ppc-r4+ value)
               (ppc-emit-li buf +ppc-r5+ (floor bytes 4))
               (ppc-emit-mtctr buf +ppc-r5+)
               (ppc-emit-label buf top)
               (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 0)
               (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ 4)
               (ppc-emit-bc buf 16 0 top)))                       ; bdnz
           (heap (size)
             ;; a heap of SIZE at BASE: its kind map zeroed, VA / VL / VN, and
             ;; the Cheney block at #x10000040 (r1 is the stack by now)
             ;; (in place: one space up to the mark stack, the heap's last bytes)
             (let* ((mid (ppcmac-space-end size))
                    (space (- mid alloc-start))
                    (margin (if *ppc-inplace-gc*
                                0
                                (min +linux-ppc-gc-margin-max+ (logand (ash space -2) (lognot 15))))))
               (fill-range +ppc-gc-kind-map+ (ash size -4) 0)
               (ppc-emit-li buf +ppc-r19+ (+ base alloc-start))
               (ppc-emit-li buf +ppc-r20+ (- (+ base mid) margin))
               (ppc-emit-li buf +ppc-r21+ +nil-value+)
               (ppc-emit-li buf +ppc-r11+ (+ base #x40))
               (ppc-emit-stw buf +ppc-r19+ +ppc-r11+ #x00)          ; from_start
               (ppc-emit-li buf +ppc-r12+ (+ base (if *ppc-inplace-gc* alloc-start mid)))
               (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ #x08)          ; to_start
               (ppc-emit-li buf +ppc-r12+ space)
               (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ #x10)          ; space_size
               (ppc-emit-stw buf +ppc-r1+ +ppc-r11+ #x18)           ; stack_base
               (ppc-emit-li buf +ppc-r12+ 0)
               (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ #x20)          ; gc_count
               (when *ppc-inplace-gc* (ppc-emit-inplace-init buf size (+ base mid))))))
      ;; ---- 0. ask Open Firmware, while it is still there (PPCMAC-EMIT-OF-QUERY):
      ;; r20 fb PA, r21 width, r22 height, r23 linebytes, r24 depth, r25 mac-io PA,
      ;; r26 the VIA's kind, r27 RAM; on an 8-bit screen, a colour cube in its CLUT
      (ppcmac-emit-of-query buf)
      ;; ---- 1. translation off (and EE off), under OF's identity mapping ----
      (ppc-emit-word buf #x7C6000A6)                             ; mfmsr r3
      (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ 0 28 25)            ; IR, DR off
      (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ 0 17 15)            ; EE off
      (ppc-emit-word buf #x7C600124)                             ; mtmsr r3
      (ppc-emit-word buf #x4C00012C)                             ; isync
      ;; ---- 1b. the Ethernet's PCI command register, when the firmware had no
      ;; config-w! to set it with (OpenBIOS): Memory | Bus Master by a Uni-N
      ;; type-0 config cycle on the main bus -- address (1 << dev) | fn << 8 |
      ;; 4 to #xF2800000, the half-word at #xF2C00000 + (4 & 7): Uni-N takes
      ;; the offset's low bits from the data port's address (Linux's
      ;; macrisc_cfg_map_bus; QEMU's unin_get_config_reg).  In real mode: the stub maps nothing at #xF2.
      (let ((done (mvm-make-label)))
        (li +ppc-r4+ (+ +ppcmac-enet-pa-slot+ 12)) (ppc-emit-lwz buf +ppc-r14+ +ppc-r4+ 0)
        (ppc-emit-cmpwi buf +ppc-r14+ 0) (ppc-emit-bge buf done)             ; bit 31 clear: done
        (ppc-emit-rlwinm buf +ppc-r5+ +ppc-r14+ 21 27 31)                    ; dev
        (li +ppc-r6+ 1)
        (ppc-emit-word buf (logior (ash 31 26) (ash +ppc-r6+ 21) (ash +ppc-r6+ 16) (ash +ppc-r5+ 11) (ash 24 1))) ; slw r6,r6,r5
        (ppc-emit-rlwinm buf +ppc-r7+ +ppc-r14+ 0 21 23)                     ; fn << 8
        (ppc-emit-or buf +ppc-r6+ +ppc-r6+ +ppc-r7+)
        (ppc-emit-ori buf +ppc-r6+ +ppc-r6+ 4)
        (li +ppc-r8+ #xF2800000)
        (ppc-emit-word buf (logior (ash 31 26) (ash +ppc-r6+ 21) (ash +ppc-r8+ 11) (ash 662 1)))   ; stwbrx r6,0,r8
        (ppc-emit-sync buf)
        (li +ppc-r9+ #xF2C00004)                             ; data + (offset & 7)
        (ppc-emit-word buf (logior (ash 31 26) (ash +ppc-r10+ 21) (ash +ppc-r9+ 11) (ash 790 1)))  ; lhbrx r10,0,r9
        (ppc-emit-ori buf +ppc-r10+ +ppc-r10+ 6)
        (ppc-emit-word buf (logior (ash 31 26) (ash +ppc-r10+ 21) (ash +ppc-r9+ 11) (ash 918 1)))  ; sthbrx r10,0,r9
        (ppc-emit-sync buf)
        (ppc-emit-label buf done))
      ;; ---- 2. the BATs: all off, then ours (lower word first) --------------
      (ppcmac-emit-mfspr buf +ppc-r16+ 287)                      ; r16 = PVR
      (li +ppc-r0+ 0)
      (loop for spr from 528 to 543 do (ppcmac-mtspr buf spr +ppc-r0+))
      (let ((not-g4e (mvm-make-label)))
        ;; a G4e (745x / 7447 / 7448: PVR #x8000..#x8004) has BATs 4-7 too
        (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r16+ 16 16 31)       ; PVR >> 16
        (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (logand (- #x8000) #xFFFF))
        (ppc-emit-li buf +ppc-r4+ 5)
        (ppc-emit-cmpl-word buf +ppc-r3+ +ppc-r4+)
        (ppc-emit-bge buf not-g4e)
        (ppc-emit-li buf +ppc-r0+ 0)
        (loop for spr from 560 to 575 do (ppcmac-mtspr buf spr +ppc-r0+))
        (ppc-emit-label buf not-g4e))
      (ppc-emit-word buf #x4C00012C)                             ; isync
      (dolist (bat `((528 529 #x00000FFF #x00000002)   ; IBAT0: 0..128 MB
                     (536 537 #x00000FFF #x00000002)   ; DBAT0: 0..128 MB
                     (540 541 #xDEAC0003 ,(logior +ppcmac-nil-pa+ 2))))  ; DBAT2: NIL
        (destructuring-bind (u l uval lval) bat
          (li +ppc-r3+ lval) (ppcmac-mtspr buf l +ppc-r3+)
          (li +ppc-r3+ uval) (ppcmac-mtspr buf u +ppc-r3+)))
      ;; the devices: r17 = mac-io's VA, r18 = the framebuffer's (0: none)
      (ppcmac-emit-device-bats buf)
      ;; the heap window: identity on 512 MB, moved down on less (PPCMAC-EMIT-HEAP-BATS)
      (ppcmac-emit-heap-bats buf)
      (ppc-emit-word buf #x4C00012C)                             ; isync
      ;; ---- 3. translation on: the BATs, and FP ------------------------------
      (ppc-emit-word buf #x7C6000A6)                             ; mfmsr r3
      (ppc-emit-ori buf +ppc-r3+ +ppc-r3+ #x2030)                ; FP | IR | DR
      (ppc-emit-word buf #x7C600124)                             ; mtmsr r3
      (ppc-emit-word buf #x4C00012C)                             ; isync
      ;; ---- 3c. PMC1 counting processor cycles (MMCR0's PMC1SEL, event 1),
      ;; the fine clock of a jitter noise source (TRAP #x0313, %CYCLE-COUNTER)
      (li +ppc-r3+ 0) (ppcmac-mtspr buf 953 +ppc-r3+)               ; PMC1 = 0
      (li +ppc-r3+ #x40) (ppcmac-mtspr buf 952 +ppc-r3+)            ; MMCR0
      ;; ---- 3a. the clocks QUIESCE took: Uni-N's UNI_N_CLOCK_CNTL (#xF8000020,
      ;; big-endian) gates the internal PCI bus (bit 0) and the GMAC on it (bit
      ;; 1); Apple's firmware stops them, and the first GMAC register read then
      ;; faults (the PowerBook6,4 died reading GREG_SWRST; the USB cells the
      ;; same way at its first boot).  Linux's core99_gmac_enable sets bit 1 and
      ;; waits 20 us.  A G4e borrows DBAT7 (every BAT is spoken for on a
      ;; PowerBook) for 128 KB at +PPCMAC-ENET-VA+, then gives it back to the
      ;; Ethernet's window (boot info +64/+68) or turns it off.
      (let ((not-g4e (mvm-make-label)) (wait (mvm-make-label)) (off (mvm-make-label)))
        (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r16+ 16 16 31)
        (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (logand (- #x8000) #xFFFF))
        (li +ppc-r4+ 5)
        (ppc-emit-cmpl-word buf +ppc-r3+ +ppc-r4+) (ppc-emit-bge buf not-g4e)
        (li +ppc-r4+ 0) (ppcmac-mtspr buf 574 +ppc-r4+)
        (ppc-emit-word buf #x4C00012C)
        (li +ppc-r4+ #xF800002A) (ppcmac-mtspr buf 575 +ppc-r4+)          ; DBAT7L: Uni-N, I+G
        (li +ppc-r4+ (logior +ppcmac-enet-va+ 3)) (ppcmac-mtspr buf 574 +ppc-r4+) ; 128 KB
        (ppc-emit-word buf #x4C00012C)
        (li +ppc-r5+ (+ +ppcmac-enet-va+ #x20))
        (ppc-emit-lwz buf +ppc-r6+ +ppc-r5+ 0)
        (ppc-emit-ori buf +ppc-r6+ +ppc-r6+ 3)
        (ppc-emit-stw buf +ppc-r6+ +ppc-r5+ 0)
        (ppc-emit-sync buf)
        (ppc-emit-lwz buf +ppc-r6+ +ppc-r5+ 0)                             ; as Linux: read back
        (li +ppc-r7+ 200000) (ppc-emit-mtctr buf +ppc-r7+)                ; and wait (>20 us)
        (ppc-emit-label buf wait)
        (ppc-emit-bc buf 16 0 wait)                                        ; bdnz
        (li +ppc-r4+ 0) (ppcmac-mtspr buf 574 +ppc-r4+)
        (ppc-emit-word buf #x4C00012C)
        (li +ppc-r3+ +ppcmac-boot-info+)
        (ppc-emit-lwz buf +ppc-r4+ +ppc-r3+ 68)
        (ppc-emit-cmpwi buf +ppc-r4+ 0) (ppc-emit-beq buf off)
        (ppc-emit-lwz buf +ppc-r14+ +ppc-r3+ 64)
        (ppc-emit-ori buf +ppc-r4+ +ppc-r14+ #x2A) (ppcmac-mtspr buf 575 +ppc-r4+)
        (li +ppc-r4+ (logior +ppcmac-enet-va+ #x1FF)) (ppcmac-mtspr buf 574 +ppc-r4+)
        (ppc-emit-label buf off)
        (ppc-emit-word buf #x4C00012C)
        (ppc-emit-label buf not-g4e))
      ;; ---- 3b. what the firmware said, where Lisp reads it (+PPCMAC-BOOT-INFO+)
      (li +ppc-r11+ +ppcmac-boot-info+)
      (li +ppc-r12+ #x5050434D) (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ 0)   ; "PPCM"
      (li +ppc-r12+ 0) (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ #x114)          ; the serial port: alive
      ;; the timebase's rate for #x0311 (translate-ppc +PPC-MAC-TB-RATE+):
      ;; r28 >> 16, tagged = r28 >> 15 with bit 0 clear; and in the boot info
      (ppc-emit-rlwinm buf +ppc-r12+ +ppc-r28+ 17 14 30)
      (ppc-emit-stw buf +ppc-r12+ +ppc-r11+ #x118)
      (ppc-emit-stw buf +ppc-r28+ +ppc-r11+ 60)
      (loop for (r off) in (list (list +ppc-r18+ 4) (list +ppc-r21+ 8) (list +ppc-r22+ 12)
                                 (list +ppc-r23+ 16) (list +ppc-r24+ 20) (list +ppc-r17+ 24)
                                 (list +ppc-r26+ 28) (list +ppc-r27+ 32) (list +ppc-r20+ 36)
                                 (list +ppc-r25+ 40) (list +ppc-r16+ 44) (list +ppc-r19+ 48))
            do (ppc-emit-stw buf r +ppc-r11+ off))
      ;; and on the console: the PVR, the framebuffer PA and VA, its depth, mac-io
      ;; PA, the VIA kind (1 CUDA, 2 PMU), the RAM
      (let ((*ppc-mac-mode* t))
        (dolist (r (list +ppc-r16+ +ppc-r20+ +ppc-r18+ +ppc-r24+ +ppc-r25+ +ppc-r26+ +ppc-r27+ +ppc-r19+ +ppc-r28+))
          (ppcmac-emit-put-hex buf r)))
      ;; the progress bar the first stage began (30% .. 35%: the stub is in
      ;; charge), in the framebuffer it found: r18 its VA (0: none), r21
      ;; width, r22 height, r23 linebytes, r24 depth.  Ink #xFF on 8 bits, 0
      ;; deeper; the band's 8 rows end 16 above the bottom.  r3..r12, r0, CTR.
      (let ((skip (mvm-make-label)) (row (mvm-make-label)) (px (mvm-make-label)) (deep (mvm-make-label)))
        (ppc-emit-cmpwi buf +ppc-r18+ 0) (ppc-emit-beq buf skip)
        (li +ppc-r9+ 100)
        (li +ppc-r6+ 30) (ppc-emit-mullw buf +ppc-r6+ +ppc-r6+ +ppc-r21+) (ppc-emit-divw buf +ppc-r6+ +ppc-r6+ +ppc-r9+)
        (li +ppc-r7+ 35) (ppc-emit-mullw buf +ppc-r7+ +ppc-r7+ +ppc-r21+) (ppc-emit-divw buf +ppc-r7+ +ppc-r7+ +ppc-r9+)
        (ppc-emit-rlwinm buf +ppc-r11+ +ppc-r24+ 29 3 31)            ; bytes a pixel
        (ppc-emit-mullw buf +ppc-r6+ +ppc-r6+ +ppc-r11+)
        (ppc-emit-mullw buf +ppc-r7+ +ppc-r7+ +ppc-r11+)
        (ppc-emit-subf buf +ppc-r7+ +ppc-r6+ +ppc-r7+)
        (ppc-emit-cmpwi buf +ppc-r7+ 0) (ppc-emit-ble buf skip)
        (li +ppc-r0+ 0)
        (ppc-emit-cmpwi buf +ppc-r11+ 1) (ppc-emit-bne buf deep)
        (li +ppc-r0+ #xFF)
        (ppc-emit-label buf deep)
        (ppc-emit-addi buf +ppc-r8+ +ppc-r22+ -24)
        (ppc-emit-mullw buf +ppc-r9+ +ppc-r8+ +ppc-r23+)
        (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r18+)
        (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r6+)
        (li +ppc-r8+ 8)
        (ppc-emit-label buf row)
        (ppc-emit-mr buf +ppc-r10+ +ppc-r9+)
        (ppc-emit-mtctr buf +ppc-r7+)
        (ppc-emit-label buf px)
        (ppc-emit-stb buf +ppc-r0+ +ppc-r10+ 0)
        (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ 1)
        (ppc-emit-bc buf 16 0 px)
        (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r23+)
        (ppc-emit-addi buf +ppc-r8+ +ppc-r8+ -1)
        (ppc-emit-cmpwi buf +ppc-r8+ 0)
        (ppc-emit-bgt buf row)
        (ppc-emit-label buf skip))
      ;; ---- 4. what the hosted stub does after its mmaps ----------------------
      (li +ppc-r1+ (- +ppcmac-stack-top+ 64))
      (li +ppc-r0+ 0)
      (ppc-emit-stw buf +ppc-r0+ +ppc-r1+ 0)                     ; back chain 0
      (fill-range base #x28000 0)                                ; the fixed block, argv
      (fill-range #xDEAC0000 #x20000 +nil-value+)                ; NIL's page (and block)
      (fill-range #x07D00000 #x10000 0)                          ; the mutex arena
      ;; the cooperative threads' page (net/ppcmac-threads.lisp): the parked
      ;; table the collector reads, the "on" flag at +#xFF0.  A real Mac's RAM
      ;; is not zeroed: a PowerBook6,4's collector walked a garbage table there
      ;; at its first collection, before any thread existed, and died
      (fill-range #x07240000 #x1000 0)
      ;; the handler-frame extension: fixed (translate-ppc's Mac arm), capped
      (li +ppc-r3+ +ppc-hstack-ext-limit-addr+)
      (li +ppc-r4+ +ppcmac-hstack-ext-frames+)
      (ppc-emit-stw buf +ppc-r4+ +ppc-r3+ 0)
      ;; the heap: 128 MB on a G4e (PVR in r16; DBAT6 maps its kind map's top
      ;; 4 MB, PPCMAC-EMIT-HEAP-BATS), 64 MB on a CPU with four BATs
      (let ((small (mvm-make-label)) (done (mvm-make-label)))
        (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r16+ 16 16 31)
        (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ (logand (- #x8000) #xFFFF))
        (li +ppc-r4+ 5)
        (ppc-emit-cmpl-word buf +ppc-r3+ +ppc-r4+)
        (ppc-emit-bge buf small)
        (let ((g4e (mvm-make-label)))
          (li +ppc-r4+ +ppcmac-big-ram+)
          (ppc-emit-cmpl-word buf +ppc-r27+ +ppc-r4+)
          (ppc-emit-blt buf g4e)
          (heap +ppcmac-heap-size-g4e-big+)
          (ppc-emit-b buf done)
          (ppc-emit-label buf g4e))
        (heap +ppcmac-heap-size-g4e+)
        (ppc-emit-b buf done)
        (ppc-emit-label buf small)
        (heap +ppcmac-heap-size+)
        (ppc-emit-label buf done))
      (ppcmac-emit-core-restore buf)
      ;; VFP needs a frame before the first prologue runs
      (ppc-emit-mr buf +ppc-r31+ +ppc-r1+)
      ;; a first byte on the console, before any Lisp: the stub ran
      (li +ppc-r11+ (char-code #\M))
      (let ((*ppc-mac-mode* t)) (ppc-emit-mac-putc buf +ppc-r11+))
      (ppc-fixup-labels buf)
      (loop for b across (ppc-buffer-to-bytes buf)
            do (mvm-emit-byte mbuf b)))))

(defun ppcmac-cl-boot-descriptor ()
  "Boot descriptor for the bare PowerPC Mac CL image: the hosted ppc32 ELF's
   shape (Open Firmware loads ELF), the Mac's entry stub."
  (list :arch :ppc32
        :entry-fn #'emit-ppcmac-entry
        :elf-machine 20                 ; EM_PPC
        :elf-class 32
        :load-addr +ppcmac-load-addr+
        :stack-top +ppcmac-stack-top+
        :heap-base +linux-ppc-heap-addr+
        :cons-base +linux-ppc-heap-addr+
        :endianness :big))

;;; ============================================================
;;; THE FIRST STAGE: modus-boot.elf
;;; ============================================================
;;;
;;; A 37 MB ELF cannot simply be Open Firmware's `boot' file on a real Mac.
;;; Apple's firmware reads the whole file at its load-base (#x800000) and then
;;; copies each segment into place -- and our first segment goes at #x10000,
;;; inside that buffer.  (OpenBIOS reads at #x04000000, which is why QEMU never
;;; minded; and OpenBIOS rejects `to load-base' from a boot script.)  So, as
;;; yaboot does for Linux, the firmware boots a small loader instead, linked
;;; at +PPCMAC-LOADER-BASE+ clear of everything the image uses; it opens the
;;; image named by /chosen's bootargs through the client interface, claims and
;;; reads each PT_LOAD straight into place (a dot a megabyte on the firmware's
;;; console), zeroes its BSS, flushes the caches over it, and jumps to e_entry
;;; with r5 = the client interface -- the handoff EMIT-PPCMAC-ENTRY expects.
;;; scripts/ppcmac-disk.lisp puts both files on the disk; bootinfo.txt boots
;;; the loader with the image's path as its argument.

(defconstant +ppcmac-netboot-buf+ #x08000000
  "Where a network boot's image lands whole (Open Firmware's TFTP only LOADs a
   file): 128 MB, above everything the image puts below it, and free until the
   heap moves in (PPCMAC-EMIT-HEAP-BATS).  Booting from the network:
     boot enet:SERVER,modus-boot.elf,CLIENT enet:SERVER,modus.elf,CLIENT")
(defconstant +ppcmac-netboot-max+ #x03000000
  "48 MB: room for the image a network boot takes.  (TFTP's 512-byte blocks
   number at most 65535: a file past 32 MB needs a server and firmware that
   roll the block number over.)")

(defconstant +ppcmac-loader-base+ #x07A00000
  "Where modus-boot.elf runs: above the handler-frame extension and NIL's block
   (#x07800000..), below the mutex arena (#x07D00000).  64 KB: its code, then a
   header buffer at +#x8000 and the image's path at +#x9000.")

(defvar *ppcmac-loader-default* nil
  "What a network boot leaves as the firmware's boot-device (a string, \"hd:2,\\\\:tbxi\"), or
   NIL: the network, where it came from.  MODUS_PPCMAC_DEFAULT: a loader that hands a Mac over
   to its own disk, from the next start on, with nobody at its keyboard.")

(defun ppcmac-loader-code ()
  "modus-boot.elf's code, as bytes (it runs at +PPCMAC-LOADER-BASE+)."
  (let* ((*ppc-64-bit* nil)
         (buf (make-ppc-buffer))
         (strs '("finddevice" "getprop" "open" "read" "seek" "close" "claim" "write" "exit"
                 "/chosen" "bootargs" "stdout" "." "hd:,\\modus.elf"
                 "instance-to-package" "device_type" "call-method" "load" " tftp "
                 "interpret" "/options" "bootpath" "boot-device" "boot-file" "auto-boot?" "true"
                 "setenv " " " "oem-banner" "setenv oem-banner " "screen" "address" "width" "height" "linebytes" "depth"))
         (strs (if *ppcmac-loader-default* (append strs (list *ppcmac-loader-default*)) strs))
         (msgs `(("boot" . ,(format nil "~C~Cmodus: loading " #\Return #\Newline))
                 ("fail" . ,(format nil "~C~Cmodus: cannot read the image~C~C" #\Return #\Newline #\Return #\Newline))
                 ("go" . ,(format nil " ok~C~C" #\Return #\Newline))))
         (all (append strs (mapcar #'cdr msgs)))
         (offs (let ((o 0) (h nil))
                 (dolist (s all h)
                   (push (cons s o) h)
                   (incf o (* 4 (ceiling (1+ (length s)) 4))))))
         (hdr (+ +ppcmac-loader-base+ #x8000))
         (path (+ +ppcmac-loader-base+ #x9000))
         (netf (+ path #x200))            ; 1: the image came whole, over the network, to NETBUF
         (fbi (+ path #x300))             ; the screen: address, width, height, linebytes, bytes a pixel, ink
         (netbuf +ppcmac-netboot-buf+)
         (past (mvm-make-label)) (fail (mvm-make-label))
         ;; the compressed image (MDZ1): the decoder, its registers' save area,
         ;; its return-address slots and its probabilities, past the path/fbi
         (decode (mvm-make-label)) (segs-done (mvm-make-label))
         (lz-save (+ +ppcmac-loader-base+ #xB000)) (lz-slots (+ +ppcmac-loader-base+ #xB100))
         (lz-probs (+ +ppcmac-loader-base+ #xC000)))
    (labels ((off (s) (cdr (assoc s offs :test #'string=)))
             (msg (k) (cdr (assoc k msgs :test #'string=)))
             (li (r v) (ppc-emit-li buf r v))
             (arg (i spec)
               (cond ((integerp spec) (ppc-emit-mr buf +ppc-r3+ spec))
                     ((eq (car spec) :imm) (li +ppc-r3+ (second spec)))
                     ((eq (car spec) :str) (ppc-emit-addi buf +ppc-r3+ +ppc-r29+ (off (second spec)))))
               (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ (+ 76 (* 4 i))))
             (cif (service args nret &optional into)
               (ppc-emit-addi buf +ppc-r3+ +ppc-r29+ (off service))
               (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 64)
               (li +ppc-r3+ (length args)) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 68)
               (li +ppc-r3+ nret) (ppc-emit-stw buf +ppc-r3+ +ppc-r1+ 72)
               (loop for a in args for i from 0 do (arg i a))
               (ppc-emit-addi buf +ppc-r3+ +ppc-r1+ 64)
               (ppc-emit-mtctr buf +ppc-r30+)
               (ppc-emit-bctrl buf)
               (when into (ppc-emit-lwz buf into +ppc-r1+ (+ 76 (* 4 (length args))))))
             (bar (from to)
               ;; THE BOOT'S PROGRESS BAR, a band across the bottom of the screen from
               ;; FROM% to TO% of its width (numbers, or (:reg R)), drawn into the
               ;; framebuffer the firmware named (FBI; 0: none, nothing drawn).  On
               ;; a Mac booting itself there is no other sign of life: the firmware
               ;; shows its grey until something draws.  r5..r12, r0, CTR.
               (let ((skip (mvm-make-label)) (row (mvm-make-label)) (px (mvm-make-label)))
                 ;; a number, or (:reg R)
                 (if (consp from) (ppc-emit-mr buf +ppc-r6+ (second from)) (li +ppc-r6+ from))
                 (if (consp to) (ppc-emit-mr buf +ppc-r7+ (second to)) (li +ppc-r7+ to))
                 (li +ppc-r10+ fbi)
                 (ppc-emit-lwz buf +ppc-r5+ +ppc-r10+ 0)
                 (ppc-emit-cmpwi buf +ppc-r5+ 0) (ppc-emit-beq buf skip)
                 (ppc-emit-lwz buf +ppc-r8+ +ppc-r10+ 4)                   ; width
                 (li +ppc-r9+ 100)
                 (ppc-emit-mullw buf +ppc-r6+ +ppc-r6+ +ppc-r8+) (ppc-emit-divw buf +ppc-r6+ +ppc-r6+ +ppc-r9+)
                 (ppc-emit-mullw buf +ppc-r7+ +ppc-r7+ +ppc-r8+) (ppc-emit-divw buf +ppc-r7+ +ppc-r7+ +ppc-r9+)
                 (ppc-emit-cmpw buf +ppc-r7+ +ppc-r6+) (ppc-emit-ble buf skip)
                 (ppc-emit-lwz buf +ppc-r11+ +ppc-r10+ 16)                 ; bytes a pixel
                 (ppc-emit-mullw buf +ppc-r6+ +ppc-r6+ +ppc-r11+)
                 (ppc-emit-mullw buf +ppc-r7+ +ppc-r7+ +ppc-r11+)
                 (ppc-emit-subf buf +ppc-r7+ +ppc-r6+ +ppc-r7+)            ; bytes a row
                 (ppc-emit-lwz buf +ppc-r8+ +ppc-r10+ 8)
                 (ppc-emit-addi buf +ppc-r8+ +ppc-r8+ -24)                 ; y0: height - 24
                 (ppc-emit-lwz buf +ppc-r12+ +ppc-r10+ 12)                 ; linebytes
                 (ppc-emit-mullw buf +ppc-r9+ +ppc-r8+ +ppc-r12+)
                 (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r5+)
                 (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r6+)
                 (ppc-emit-lwz buf +ppc-r0+ +ppc-r10+ 20)                  ; ink
                 (li +ppc-r8+ 8)                                            ; 8 rows
                 (ppc-emit-label buf row)
                 (ppc-emit-mr buf +ppc-r11+ +ppc-r9+)
                 (ppc-emit-mtctr buf +ppc-r7+)
                 (ppc-emit-label buf px)
                 (ppc-emit-stb buf +ppc-r0+ +ppc-r11+ 0)
                 (ppc-emit-addi buf +ppc-r11+ +ppc-r11+ 1)
                 (ppc-emit-bc buf 16 0 px)                                  ; bdnz
                 (ppc-emit-add buf +ppc-r9+ +ppc-r9+ +ppc-r12+)
                 (ppc-emit-addi buf +ppc-r8+ +ppc-r8+ -1)
                 (ppc-emit-cmpwi buf +ppc-r8+ 0)
                 (ppc-emit-bgt buf row)
                 (ppc-emit-label buf skip)))
             (say (s)
               ;; write(stdout, s, len) when there is a stdout
               (let ((skip (mvm-make-label)))
                 (ppc-emit-cmpwi buf +ppc-r27+ 0)
                 (ppc-emit-beq buf skip)
                 (cif "write" (list +ppc-r27+ (list :str s) (list :imm (length s))) 1)
                 (ppc-emit-label buf skip))))
      (ppc-emit-mr buf +ppc-r30+ +ppc-r5+)
      (ppc-emit-stwu buf +ppc-r1+ +ppc-r1+ (logand -1024 #xFFFF))
      (ppc-emit-bl buf past)
      (dolist (s all)
        (let ((bytes (append (map 'list #'char-code s)
                             (make-list (- (* 4 (ceiling (1+ (length s)) 4)) (length s)) :initial-element 0))))
          (loop for (a b c d) on bytes by #'cddddr
                do (ppc-emit-word buf (logior (ash a 24) (ash b 16) (ash c 8) d)))))
      (ppc-emit-label buf past)
      (ppc-emit-mflr buf +ppc-r29+)
      ;; /chosen: stdout (r27, for messages) and bootargs (the image's path)
      (cif "finddevice" (list (list :str "/chosen")) 1 +ppc-r28+)
      (li +ppc-r27+ 0)
      (li +ppc-r3+ 0) (li +ppc-r4+ path) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
      (cif "getprop" (list +ppc-r28+ (list :str "stdout") (list :imm (+ path #x100)) (list :imm 4)) 1 +ppc-r15+)
      (let ((no (mvm-make-label)))
        (ppc-emit-cmpwi buf +ppc-r15+ 4) (ppc-emit-bne buf no)
        (li +ppc-r4+ (+ path #x100)) (ppc-emit-lwz buf +ppc-r27+ +ppc-r4+ 0)
        (ppc-emit-label buf no))
      (cif "getprop" (list +ppc-r28+ (list :str "bootargs") (list :imm path) (list :imm 255)) 1 +ppc-r15+)
      (let ((have (mvm-make-label)) (copy (mvm-make-label)))
        (li +ppc-r4+ path) (ppc-emit-lbz buf +ppc-r3+ +ppc-r4+ 0)
        (ppc-emit-cmpwi buf +ppc-r15+ 2) (ppc-emit-blt buf copy)
        (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-bne buf have)
        ;; no bootargs: the default, hd:,\modus.elf
        (ppc-emit-label buf copy)
        (let ((top (mvm-make-label)) (s "hd:,\\modus.elf"))
          (ppc-emit-addi buf +ppc-r5+ +ppc-r29+ (off s))
          (li +ppc-r6+ (1+ (length s))) (ppc-emit-mtctr buf +ppc-r6+)
          (ppc-emit-label buf top)
          (ppc-emit-lbz buf +ppc-r3+ +ppc-r5+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r4+ 0)
          (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ 1) (ppc-emit-addi buf +ppc-r4+ +ppc-r4+ 1)
          (ppc-emit-bc buf 16 0 top))
        (ppc-emit-label buf have))
      ;; A|TAG|B: image A, but once: the firmware's settings keep TAG (in oem-banner, which
      ;; nothing else uses) from before A is started, and a start that finds it there takes B.
      ;; So a new version that hangs is gone after the next power cycle (scripts/ppcmac/
      ;; ppcmac-slots.lisp).  B too when TAG cannot be kept.  PATH is then what was started.
      (let ((done (mvm-make-label)) (other (mvm-make-label)) (keep (mvm-make-label))
            (tag (+ path #x1F8)) (b (+ path #x1FC)) (cur (+ hdr #x2200)) (cmd (+ hdr #x2400)))
        (flet ((part (slot)
                 ;; the next "|" from r4 on becomes NUL, what follows it SLOT's; or DONE
                 (let ((top (mvm-make-label)) (bar (mvm-make-label)))
                   (ppc-emit-label buf top)
                   (ppc-emit-lbz buf +ppc-r3+ +ppc-r4+ 0)
                   (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-beq buf done)
                   (ppc-emit-cmpwi buf +ppc-r3+ 124) (ppc-emit-beq buf bar)
                   (ppc-emit-addi buf +ppc-r4+ +ppc-r4+ 1)
                   (ppc-emit-b buf top)
                   (ppc-emit-label buf bar)
                   (li +ppc-r3+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r4+ 0)
                   (ppc-emit-addi buf +ppc-r4+ +ppc-r4+ 1)
                   (li +ppc-r5+ slot) (ppc-emit-stw buf +ppc-r4+ +ppc-r5+ 0)))
               (kept (same)
                 ;; to SAME when oem-banner is TAG
                 (let ((top (mvm-make-label)) (differ (mvm-make-label)))
                   (li +ppc-r3+ 0) (li +ppc-r4+ cur) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
                   (cif "getprop" (list +ppc-r22+ (list :str "oem-banner") (list :imm cur) (list :imm 255)) 1 +ppc-r15+)
                   (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-ble buf differ)
                   (ppc-emit-cmpwi buf +ppc-r15+ 255) (ppc-emit-bgt buf differ)
                   (li +ppc-r4+ cur) (ppc-emit-add buf +ppc-r4+ +ppc-r4+ +ppc-r15+)
                   (li +ppc-r3+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r4+ 0)
                   (li +ppc-r5+ cur) (li +ppc-r6+ tag) (ppc-emit-lwz buf +ppc-r6+ +ppc-r6+ 0)
                   (ppc-emit-label buf top)
                   (ppc-emit-lbz buf +ppc-r7+ +ppc-r5+ 0) (ppc-emit-lbz buf +ppc-r8+ +ppc-r6+ 0)
                   (ppc-emit-cmpw buf +ppc-r7+ +ppc-r8+) (ppc-emit-bne buf differ)
                   (ppc-emit-cmpwi buf +ppc-r7+ 0) (ppc-emit-beq buf same)
                   (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ 1) (ppc-emit-addi buf +ppc-r6+ +ppc-r6+ 1)
                   (ppc-emit-b buf top)
                   (ppc-emit-label buf differ)))
               (copy ()
                 ;; the string at r6, its NUL too, to r5
                 (let ((top (mvm-make-label)))
                   (ppc-emit-label buf top)
                   (ppc-emit-lbz buf +ppc-r7+ +ppc-r6+ 0) (ppc-emit-stb buf +ppc-r7+ +ppc-r5+ 0)
                   (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ 1) (ppc-emit-addi buf +ppc-r6+ +ppc-r6+ 1)
                   (ppc-emit-cmpwi buf +ppc-r7+ 0) (ppc-emit-bne buf top))))
          (li +ppc-r4+ path)
          (part tag)
          (part b)
          (cif "finddevice" (list (list :str "/options")) 1 +ppc-r22+)
          (ppc-emit-cmpwi buf +ppc-r22+ -1) (ppc-emit-beq buf other)
          (ppc-emit-cmpwi buf +ppc-r22+ 0) (ppc-emit-beq buf other)
          (kept other)
          (li +ppc-r5+ cmd)
          (ppc-emit-addi buf +ppc-r6+ +ppc-r29+ (off "setenv oem-banner ")) (copy)
          (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ -1)
          (li +ppc-r6+ tag) (ppc-emit-lwz buf +ppc-r6+ +ppc-r6+ 0) (copy)
          (cif "interpret" (list (list :imm cmd)) 1)
          (kept keep)
          (ppc-emit-label buf other)
          (li +ppc-r5+ path) (li +ppc-r6+ b) (ppc-emit-lwz buf +ppc-r6+ +ppc-r6+ 0) (copy)
          (ppc-emit-label buf keep)
          (ppc-emit-label buf done)))
      ;; /chosen's bootpath NOW, before the image is opened: the firmware sets it
      ;; to whatever was opened last (on the PowerBook6,4 it then named the
      ;; image, and became a boot-device the firmware could not boot)
      (let ((none (mvm-make-label)) (bp (+ hdr #x2000)))
        (li +ppc-r3+ 0) (li +ppc-r4+ bp) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
        (cif "getprop" (list +ppc-r28+ (list :str "bootpath") (list :imm bp) (list :imm 255)) 1 +ppc-r15+)
        (ppc-emit-cmpwi buf +ppc-r15+ 1) (ppc-emit-blt buf none)
        (li +ppc-r4+ bp) (ppc-emit-add buf +ppc-r4+ +ppc-r4+ +ppc-r15+)
        (li +ppc-r3+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r4+ 0)
        (ppc-emit-label buf none))
      ;; the screen, for the progress bar: the "screen" alias's address (its
      ;; virtual address under the firmware's map), width, height, linebytes,
      ;; depth -> bytes a pixel; ink #xFF on 8 bits (black in the Mac palette
      ;; the firmware leaves), 0 (black) deeper
      (let ((none (mvm-make-label)) (deep (mvm-make-label)) (ink (mvm-make-label)))
        (li +ppc-r3+ 0) (li +ppc-r4+ fbi) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
        (cif "finddevice" (list (list :str "screen")) 1 +ppc-r15+)
        (ppc-emit-cmpwi buf +ppc-r15+ -1) (ppc-emit-beq buf none)
        (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-beq buf none)
        (loop for (prop off) in '(("width" 4) ("height" 8) ("linebytes" 12) ("depth" 16) ("address" 0))
              do (cif "getprop" (list +ppc-r15+ (list :str prop) (list :imm (+ fbi off)) (list :imm 4)) 1))
        (li +ppc-r4+ fbi)
        (ppc-emit-lwz buf +ppc-r3+ +ppc-r4+ 16)
        (ppc-emit-rlwinm buf +ppc-r3+ +ppc-r3+ 29 3 31)                   ; depth / 8
        (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 16)
        (ppc-emit-cmpwi buf +ppc-r3+ 1) (ppc-emit-bne buf deep)
        (li +ppc-r3+ #xFF) (ppc-emit-b buf ink)
        (ppc-emit-label buf deep)
        (li +ppc-r3+ 0)
        (ppc-emit-label buf ink)
        (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 20)
        (ppc-emit-label buf none))
      (bar 0 5)
      (say (msg "boot"))
      ;; open the image; read its ELF header and program headers
      (cif "open" (list (list :imm path)) 1 +ppc-r28+)
      (ppc-emit-cmpwi buf +ppc-r28+ 0) (ppc-emit-beq buf fail)
      ;; a network device (device_type "network": enet:SERVER,FILE,CLIENT) cannot
      ;; seek or read a file -- its TFTP package only LOADs one whole: so into
      ;; NETBUF, and the segments are copied from there (NETF = 1)
      (let ((disk (mvm-make-label)) (have-hdr (mvm-make-label)))
        (li +ppc-r3+ 0) (li +ppc-r4+ netf) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
        (li +ppc-r4+ (+ path #x100)) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
        (cif "instance-to-package" (list +ppc-r28+) 1 +ppc-r15+)
        (cif "getprop" (list +ppc-r15+ (list :str "device_type") (list :imm (+ path #x100)) (list :imm 16)) 1)
        (li +ppc-r4+ (+ path #x100)) (ppc-emit-lwz buf +ppc-r3+ +ppc-r4+ 0)
        (li +ppc-r5+ #x6E657477)                                   ; "netw"
        (ppc-emit-cmpw buf +ppc-r3+ +ppc-r5+) (ppc-emit-bne buf disk)
        (say " tftp ")
        (cif "claim" (list (list :imm netbuf) (list :imm +ppcmac-netboot-max+) (list :imm 0)) 1 +ppc-r15+)
        (li +ppc-r5+ netbuf)
        (ppc-emit-cmpw buf +ppc-r15+ +ppc-r5+) (ppc-emit-bne buf fail)
        ;; call-method load ( addr -- len ): catch-result at +88, len at +92
        (cif "call-method" (list (list :str "load") +ppc-r28+ (list :imm netbuf)) 2)
        (ppc-emit-lwz buf +ppc-r3+ +ppc-r1+ 88)
        (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-bne buf fail)
        (ppc-emit-lwz buf +ppc-r15+ +ppc-r1+ 92)
        (ppc-emit-cmpwi buf +ppc-r15+ 52) (ppc-emit-blt buf fail)
        (bar 5 30)
        (li +ppc-r3+ 1) (li +ppc-r4+ netf) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
        (li +ppc-r26+ netbuf)
        (ppc-emit-b buf have-hdr)
        (ppc-emit-label buf disk)
        (cif "seek" (list +ppc-r28+ (list :imm 0) (list :imm 0)) 1)
        (cif "read" (list +ppc-r28+ (list :imm hdr) (list :imm 4096)) 1 +ppc-r15+)
        (ppc-emit-cmpwi buf +ppc-r15+ 52) (ppc-emit-blt buf fail)
        (li +ppc-r26+ hdr)
        (ppc-emit-label buf have-hdr))
      ;; ---- A COMPRESSED IMAGE (MDZ1; scripts/ppcmac-disk.lisp --compress):
      ;;   +0 "MDZ1", +4 the entry, +8 the segment count, then per segment
      ;;   (address, compressed size, size, memory size), then the streams.
      ;; Whole in NETBUF (a disk's is read there first), each segment claimed,
      ;; decoded into place, its BSS zeroed and its caches flushed.
      (let ((elf (mvm-make-label)) (inbuf (mvm-make-label)) (rd (mvm-make-label)) (rdone (mvm-make-label))
            (seg (mvm-make-label)) (z (mvm-make-label)) (zd (mvm-make-label)) (d (mvm-make-label)) (i (mvm-make-label)))
        (ppc-emit-lwz buf +ppc-r3+ +ppc-r26+ 0)
        (li +ppc-r4+ #x4D445A31)                                    ; "MDZ1"
        (ppc-emit-cmpw buf +ppc-r3+ +ppc-r4+) (ppc-emit-bne buf elf)
        (li +ppc-r4+ netbuf)
        (ppc-emit-cmpw buf +ppc-r26+ +ppc-r4+) (ppc-emit-beq buf inbuf)
        ;; from a disk: into NETBUF, a megabyte a read, as far as the header says the
        ;; streams go (-> r22): a version's file is longer, its rest zeros
        (let ((sum (mvm-make-label)) (summed (mvm-make-label)))
          (ppc-emit-lwz buf +ppc-r23+ +ppc-r26+ 8)
          (ppc-emit-cmpwi buf +ppc-r23+ 1) (ppc-emit-blt buf fail)
          (ppc-emit-cmpwi buf +ppc-r23+ 64) (ppc-emit-bgt buf fail)
          (ppc-emit-addi buf +ppc-r21+ +ppc-r26+ 12)
          (ppc-emit-rlwinm buf +ppc-r22+ +ppc-r23+ 4 0 27)
          (ppc-emit-addi buf +ppc-r22+ +ppc-r22+ 12)
          (ppc-emit-label buf sum)
          (ppc-emit-cmpwi buf +ppc-r23+ 0) (ppc-emit-beq buf summed)
          (ppc-emit-lwz buf +ppc-r3+ +ppc-r21+ 4) (ppc-emit-add buf +ppc-r22+ +ppc-r22+ +ppc-r3+)
          (ppc-emit-addi buf +ppc-r21+ +ppc-r21+ 16) (ppc-emit-addi buf +ppc-r23+ +ppc-r23+ -1)
          (ppc-emit-b buf sum)
          (ppc-emit-label buf summed)
          (li +ppc-r3+ +ppcmac-netboot-max+)
          (ppc-emit-cmpl-word buf +ppc-r22+ +ppc-r3+) (ppc-emit-bgt buf fail)
          (li +ppc-r3+ netbuf) (ppc-emit-add buf +ppc-r22+ +ppc-r22+ +ppc-r3+))
        (cif "claim" (list (list :imm netbuf) (list :imm +ppcmac-netboot-max+) (list :imm 0)) 1 +ppc-r15+)
        (li +ppc-r5+ netbuf)
        (ppc-emit-cmpw buf +ppc-r15+ +ppc-r5+) (ppc-emit-bne buf fail)
        (cif "seek" (list +ppc-r28+ (list :imm 0) (list :imm 0)) 1)
        (li +ppc-r14+ netbuf)
        (ppc-emit-label buf rd)
        (cif "read" (list +ppc-r28+ +ppc-r14+ (list :imm #x100000)) 1 +ppc-r25+)
        (ppc-emit-cmpwi buf +ppc-r25+ 0) (ppc-emit-ble buf rdone)
        (ppc-emit-add buf +ppc-r14+ +ppc-r14+ +ppc-r25+)
        (say ".")
        (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r22+) (ppc-emit-bge buf rdone)
        (li +ppc-r0+ #x100000)
        (ppc-emit-cmpw buf +ppc-r25+ +ppc-r0+) (ppc-emit-bge buf rd)
        (ppc-emit-label buf rdone)
        (li +ppc-r26+ netbuf)
        (ppc-emit-label buf inbuf)
        (ppc-emit-lwz buf +ppc-r20+ +ppc-r26+ 4)                    ; the entry
        (ppc-emit-lwz buf +ppc-r23+ +ppc-r26+ 8)                    ; segments
        (ppc-emit-addi buf +ppc-r21+ +ppc-r26+ 12)
        (ppc-emit-rlwinm buf +ppc-r24+ +ppc-r23+ 4 0 27)            ; 16 * n
        (ppc-emit-add buf +ppc-r24+ +ppc-r24+ +ppc-r21+)            ; the first stream
        (ppc-emit-label buf seg)
        (ppc-emit-cmpwi buf +ppc-r23+ 0) (ppc-emit-beq buf segs-done)
        (ppc-emit-lwz buf +ppc-r17+ +ppc-r21+ 0)
        (ppc-emit-lwz buf +ppc-r22+ +ppc-r21+ 4)
        (ppc-emit-lwz buf +ppc-r18+ +ppc-r21+ 8)
        (ppc-emit-lwz buf +ppc-r19+ +ppc-r21+ 12)
        (cif "claim" (list +ppc-r17+ +ppc-r19+ (list :imm 0)) 1)
        (ppc-emit-mr buf +ppc-r3+ +ppc-r24+) (ppc-emit-mr buf +ppc-r4+ +ppc-r17+)
        (ppc-emit-mr buf +ppc-r5+ +ppc-r18+) (li +ppc-r6+ lz-probs)
        (ppc-emit-bl buf decode)
        ;; the BSS
        (ppc-emit-add buf +ppc-r14+ +ppc-r17+ +ppc-r18+)
        (ppc-emit-add buf +ppc-r15+ +ppc-r17+ +ppc-r19+)
        (li +ppc-r3+ 0)
        (ppc-emit-label buf z)
        (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r15+) (ppc-emit-bge buf zd)
        (ppc-emit-stb buf +ppc-r3+ +ppc-r14+ 0) (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 1)
        (ppc-emit-b buf z)
        (ppc-emit-label buf zd)
        ;; the caches over what was written
        (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r17+ 0 0 26)
        (ppc-emit-add buf +ppc-r15+ +ppc-r17+ +ppc-r18+)
        (ppc-emit-label buf d)
        (ppc-emit-word buf (logior #x7C00006C (ash +ppc-r14+ 11)))   ; dcbst 0,r14
        (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 32)
        (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r15+) (ppc-emit-blt buf d)
        (ppc-emit-sync buf)
        (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r17+ 0 0 26)
        (ppc-emit-label buf i)
        (ppc-emit-word buf (logior #x7C0007AC (ash +ppc-r14+ 11)))   ; icbi 0,r14
        (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 32)
        (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r15+) (ppc-emit-blt buf i)
        (ppc-emit-sync buf)
        (ppc-emit-word buf #x4C00012C)                               ; isync
        (ppc-emit-add buf +ppc-r24+ +ppc-r24+ +ppc-r22+)
        (ppc-emit-addi buf +ppc-r21+ +ppc-r21+ 16)
        (ppc-emit-addi buf +ppc-r23+ +ppc-r23+ -1)
        (bar 5 30)
        (ppc-emit-b buf seg)
        (ppc-emit-label buf elf))
      (ppc-emit-lwz buf +ppc-r20+ +ppc-r26+ 24)                 ; e_entry
      (ppc-emit-lwz buf +ppc-r22+ +ppc-r26+ 28)                 ; e_phoff
      (ppc-emit-lhz buf +ppc-r23+ +ppc-r26+ 44)                 ; e_phnum
      (ppc-emit-add buf +ppc-r21+ +ppc-r26+ +ppc-r22+)          ; first phdr
      (let ((ph (mvm-make-label)) (next (mvm-make-label)) (done (mvm-make-label)))
        (ppc-emit-label buf ph)
        (ppc-emit-cmpwi buf +ppc-r23+ 0) (ppc-emit-beq buf done)
        (ppc-emit-lwz buf +ppc-r3+ +ppc-r21+ 0)
        (ppc-emit-cmpwi buf +ppc-r3+ 1) (ppc-emit-bne buf next)  ; PT_LOAD only
        (ppc-emit-lwz buf +ppc-r16+ +ppc-r21+ 4)                ; p_offset
        (ppc-emit-lwz buf +ppc-r17+ +ppc-r21+ 8)                ; p_vaddr
        (ppc-emit-lwz buf +ppc-r18+ +ppc-r21+ 16)               ; p_filesz
        (ppc-emit-lwz buf +ppc-r19+ +ppc-r21+ 20)               ; p_memsz
        (cif "claim" (list +ppc-r17+ +ppc-r19+ (list :imm 0)) 1)
        (let ((chunk (mvm-make-label)) (small (mvm-make-label)) (rd (mvm-make-label)) (rdone (mvm-make-label))
              (from-disk (mvm-make-label)) (copy (mvm-make-label)))
          ;; loaded whole: copy FILESZ bytes from NETBUF + p_offset
          (li +ppc-r4+ netf) (ppc-emit-lwz buf +ppc-r3+ +ppc-r4+ 0)
          (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-beq buf from-disk)
          (li +ppc-r5+ netbuf) (ppc-emit-add buf +ppc-r5+ +ppc-r5+ +ppc-r16+)
          (ppc-emit-mr buf +ppc-r14+ +ppc-r17+) (ppc-emit-mr buf +ppc-r15+ +ppc-r18+)
          (ppc-emit-label buf copy)
          (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-ble buf rdone)
          (ppc-emit-lbz buf +ppc-r3+ +ppc-r5+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r14+ 0)
          (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ 1) (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 1)
          (ppc-emit-addi buf +ppc-r15+ +ppc-r15+ -1)
          (ppc-emit-b buf copy)
          (ppc-emit-label buf from-disk)
          (cif "seek" (list +ppc-r28+ (list :imm 0) +ppc-r16+) 1)
          ;; read in megabytes: r14 = where, r15 = left
          (ppc-emit-mr buf +ppc-r14+ +ppc-r17+) (ppc-emit-mr buf +ppc-r15+ +ppc-r18+)
          (ppc-emit-label buf chunk)
          (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-ble buf rdone)
          (li +ppc-r24+ #x100000)
          (ppc-emit-cmpw buf +ppc-r15+ +ppc-r24+) (ppc-emit-bge buf rd)
          (ppc-emit-label buf small)
          (ppc-emit-mr buf +ppc-r24+ +ppc-r15+)
          (ppc-emit-label buf rd)
          (cif "read" (list +ppc-r28+ +ppc-r14+ +ppc-r24+) 1 +ppc-r25+)
          (ppc-emit-cmpwi buf +ppc-r25+ 0) (ppc-emit-ble buf fail)
          (ppc-emit-add buf +ppc-r14+ +ppc-r14+ +ppc-r25+)
          (ppc-emit-subf buf +ppc-r15+ +ppc-r25+ +ppc-r15+)
          (say ".")
          ;; the bar: 5% + 25% of this segment read (r14 - r17 of r18)
          (ppc-emit-subf buf +ppc-r3+ +ppc-r17+ +ppc-r14+)
          (li +ppc-r4+ 25) (ppc-emit-mullw buf +ppc-r3+ +ppc-r3+ +ppc-r4+)
          (ppc-emit-divw buf +ppc-r3+ +ppc-r3+ +ppc-r18+)
          (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ 5)
          (bar 5 (list :reg +ppc-r3+))
          (ppc-emit-b buf chunk)
          (ppc-emit-label buf rdone))
        ;; the BSS: [vaddr+filesz, vaddr+memsz) zeroed
        (let ((z (mvm-make-label)) (zd (mvm-make-label)))
          (ppc-emit-add buf +ppc-r14+ +ppc-r17+ +ppc-r18+)
          (ppc-emit-add buf +ppc-r15+ +ppc-r17+ +ppc-r19+)
          (li +ppc-r3+ 0)
          (ppc-emit-label buf z)
          (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r15+) (ppc-emit-bge buf zd)
          (ppc-emit-stb buf +ppc-r3+ +ppc-r14+ 0)
          (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 1)
          (ppc-emit-b buf z)
          (ppc-emit-label buf zd))
        ;; the caches over what was read: dcbst, sync, icbi, isync
        (let ((d (mvm-make-label)) (i (mvm-make-label)))
          (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r17+ 0 0 26)
          (ppc-emit-add buf +ppc-r15+ +ppc-r17+ +ppc-r18+)
          (ppc-emit-label buf d)
          (ppc-emit-word buf (logior #x7C00006C (ash +ppc-r14+ 11)))   ; dcbst 0,r14
          (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 32)
          (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r15+) (ppc-emit-blt buf d)
          (ppc-emit-sync buf)
          (ppc-emit-rlwinm buf +ppc-r14+ +ppc-r17+ 0 0 26)
          (ppc-emit-label buf i)
          (ppc-emit-word buf (logior #x7C0007AC (ash +ppc-r14+ 11)))   ; icbi 0,r14
          (ppc-emit-addi buf +ppc-r14+ +ppc-r14+ 32)
          (ppc-emit-cmpl-word buf +ppc-r14+ +ppc-r15+) (ppc-emit-blt buf i)
          (ppc-emit-sync buf)
          (ppc-emit-word buf #x4C00012C))                                ; isync
        (ppc-emit-label buf next)
        (ppc-emit-addi buf +ppc-r21+ +ppc-r21+ 32)
        (ppc-emit-addi buf +ppc-r23+ +ppc-r23+ -1)
        (ppc-emit-b buf ph)
        (ppc-emit-label buf done))
      (ppc-emit-label buf segs-done)
      (cif "close" (list +ppc-r28+) 0)
      ;; Booted from the network: make it the firmware's default, so a restart
      ;; (Lisp's REBOOT, the power key) comes straight back here -- boot-device
      ;; what the firmware just booted (/chosen's bootpath), boot-file the image's
      ;; path (BOOT with no arguments hands it over as the bootargs), auto-boot?
      ;; true.  Each by SETENV through the client interface's INTERPRET, and only
      ;; when /options holds something else (the NVRAM is flash).  Option at the
      ;; chime still picks another disk; Cmd-Opt-P-R forgets all of it.
      (let ((skip-all (mvm-make-label)) (bp (+ hdr #x2000)) (cur (+ hdr #x2200)) (cmd (+ hdr #x2400)))
        (labels ((copy-from-r6 ()
                   ;; the NUL-terminated string at r6 to r5 (no NUL), r5 past it
                   (let ((top (mvm-make-label)) (end (mvm-make-label)))
                     (ppc-emit-label buf top)
                     (ppc-emit-lbz buf +ppc-r7+ +ppc-r6+ 0)
                     (ppc-emit-cmpwi buf +ppc-r7+ 0) (ppc-emit-beq buf end)
                     (ppc-emit-stb buf +ppc-r7+ +ppc-r5+ 0)
                     (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ 1) (ppc-emit-addi buf +ppc-r6+ +ppc-r6+ 1)
                     (ppc-emit-b buf top)
                     (ppc-emit-label buf end)))
                 (val-to-r6 (val)
                   (if (integerp val) (li +ppc-r6+ val) (ppc-emit-addi buf +ppc-r6+ +ppc-r29+ (off val))))
                 (setvar (name val)
                   ;; VAL: an address, or a string of the loader's
                   (let ((skip (mvm-make-label)) (cmp (mvm-make-label)) (differ (mvm-make-label)) (noterm (mvm-make-label)))
                     (cif "finddevice" (list (list :str "/options")) 1 +ppc-r22+)
                     (li +ppc-r3+ 0) (li +ppc-r4+ cur) (ppc-emit-stw buf +ppc-r3+ +ppc-r4+ 0)
                     (ppc-emit-cmpwi buf +ppc-r22+ -1) (ppc-emit-beq buf noterm)
                     (cif "getprop" (list +ppc-r22+ (list :str name) (list :imm cur) (list :imm 255)) 1 +ppc-r15+)
                     (ppc-emit-cmpwi buf +ppc-r15+ 0) (ppc-emit-ble buf noterm)
                     (li +ppc-r4+ cur) (ppc-emit-add buf +ppc-r4+ +ppc-r4+ +ppc-r15+)
                     (li +ppc-r3+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r4+ 0)
                     (ppc-emit-label buf noterm)
                     ;; the same string already?
                     (li +ppc-r5+ cur) (val-to-r6 val)
                     (ppc-emit-label buf cmp)
                     (ppc-emit-lbz buf +ppc-r7+ +ppc-r5+ 0) (ppc-emit-lbz buf +ppc-r8+ +ppc-r6+ 0)
                     (ppc-emit-cmpw buf +ppc-r7+ +ppc-r8+) (ppc-emit-bne buf differ)
                     (ppc-emit-cmpwi buf +ppc-r7+ 0) (ppc-emit-beq buf skip)
                     (ppc-emit-addi buf +ppc-r5+ +ppc-r5+ 1) (ppc-emit-addi buf +ppc-r6+ +ppc-r6+ 1)
                     (ppc-emit-b buf cmp)
                     ;; no: "setenv NAME VAL", interpreted
                     (ppc-emit-label buf differ)
                     (li +ppc-r5+ cmd)
                     (ppc-emit-addi buf +ppc-r6+ +ppc-r29+ (off "setenv ")) (copy-from-r6)
                     (ppc-emit-addi buf +ppc-r6+ +ppc-r29+ (off name)) (copy-from-r6)
                     (ppc-emit-addi buf +ppc-r6+ +ppc-r29+ (off " ")) (copy-from-r6)
                     (val-to-r6 val) (copy-from-r6)
                     (li +ppc-r3+ 0) (ppc-emit-stb buf +ppc-r3+ +ppc-r5+ 0)
                     (cif "interpret" (list (list :imm cmd)) 1)
                     (ppc-emit-label buf skip))))
          (li +ppc-r4+ netf) (ppc-emit-lwz buf +ppc-r3+ +ppc-r4+ 0)
          (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-beq buf skip-all)
          ;; the bootpath read at the start (empty: leave boot-device alone)
          (let ((no-dev (mvm-make-label)))
            (li +ppc-r4+ bp) (ppc-emit-lbz buf +ppc-r3+ +ppc-r4+ 0)
            (ppc-emit-cmpwi buf +ppc-r3+ 0) (ppc-emit-beq buf no-dev)
            (setvar "boot-device" (or *ppcmac-loader-default* bp))
            (ppc-emit-label buf no-dev))
          (setvar "boot-file" path)
          (setvar "auto-boot?" "true")
          (ppc-emit-label buf skip-all)))
      (say (msg "go"))
      ;; into the image: r5 = the client interface, OF's stack, r3 = r4 = 0
      (ppc-emit-mr buf +ppc-r5+ +ppc-r30+)
      (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ 1024)
      (li +ppc-r3+ 0) (li +ppc-r4+ 0)
      (ppc-emit-mtctr buf +ppc-r20+)
      (ppc-emit-bctr buf)
      ;; failure: say so and return to the firmware
      (ppc-emit-label buf fail)
      (say (msg "fail"))
      (cif "exit" nil 0)
      (ppc-emit-word buf #x48000000)                            ; b .
      (ppcmac-emit-lzma buf decode lz-save lz-slots)
      (ppc-fixup-labels buf)
      (coerce (ppc-buffer-to-bytes buf) '(vector (unsigned-byte 8))))))

;;; ============================================================
;;; LZMA IN THE FIRST STAGE: the compressed image (scripts/ppcmac-disk.lisp
;;; --compress writes an MDZ1 container of raw LZMA1 streams, cram's
;;; LZMA-COMPRESS, lc 3 lp 0 pb 2, no end marker, the size known)
;;; ============================================================
;;;
;;; cram's LZMA-DECOMPRESS (cram/src/lzma.lisp), step for step, as a PowerPC
;;; subroutine -- the canonical decoder the stream was made for; the 68k boot
;;; floppy's is vessel's scripts/mac68k-lzma.inc, the same algorithm.
;;;   in:  r3 the stream, r4 where the output goes, r5 its size, r6 the
;;;        probabilities (+PPCMAC-LZMA-PROBS+ entries of 16 bits)
;;;   out: the output written; every register but r3..r12, r0, CTR kept (saved
;;;        at SAVE), LR saved there too.  SLOTS: three words, the return
;;;        addresses of its TREE, LEN and TREE-REVERSE subroutines (the first
;;;        stage runs on Open Firmware's stack with no frames of its own).
;;; Registers while decoding: r3 the stream, r4 output start, r5 output end,
;;; r7 the output pointer, r8 range, r9 code, r10 state, r11 rep0, r12 rep1,
;;; r14 rep2, r15 rep3, r16 a probability's address and r17 its bit (DBIT),
;;; r20 / r21 / r22 a tree's base, bits and value, r25 a length, r26 the
;;; position state, r27 the literal's symbol, r28 / r29 match byte and offset.

(defconstant +ppcmac-lzma-probs+ 7990
  "1846 for the match, rep, position and length models, then the literal
   coder's #x300 << (lc + lp) = 6144 (lc 3, lp 0).")

(defun ppcmac-emit-lzma (buf decode save slots)
  "Emit the decoder at label DECODE (a BL target); SAVE: 76 bytes, SLOTS: 12."
  (let ((dbit (mvm-make-label)) (tree (mvm-make-label)) (trev (mvm-make-label))
        (direct (mvm-make-label)) (lenf (mvm-make-label))
        ;; the model's offsets, in entries
        (is-rep 192) (is-rep-g0 204) (is-rep-g1 216) (is-rep-g2 228) (is-rep0-long 240)
        (pos-slot 432) (spec-pos 688) (align 802) (len-off 818) (rep-len 1332) (lit 1846))
    (labels ((li (r v) (ppc-emit-li buf r v))
             (lbl () (mvm-make-label))
             (here (l) (ppc-emit-label buf l))
             (srli (d s n) (ppc-emit-rlwinm buf d s (- 32 n) n 31))
             (slli (d s n) (ppc-emit-rlwinm buf d s n 0 (- 31 n)))
             (normalize ()
               ;; range < 2^24: range <<= 8, code = code << 8 | the next byte
               (let ((ok (lbl)))
                 (li +ppc-r0+ #x1000000)
                 (ppc-emit-cmpl-word buf +ppc-r8+ +ppc-r0+) (ppc-emit-bge buf ok)
                 (slli +ppc-r8+ +ppc-r8+ 8)
                 (ppc-emit-lbz buf +ppc-r0+ +ppc-r3+ 0) (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ 1)
                 (slli +ppc-r9+ +ppc-r9+ 8) (ppc-emit-or buf +ppc-r9+ +ppc-r9+ +ppc-r0+)
                 (here ok)))
             (prob (reg-index-bytes off)
               ;; r16 = probs + REG (already in bytes) + 2*OFF
               (ppc-emit-add buf +ppc-r16+ +ppc-r6+ reg-index-bytes)
               (ppc-emit-addi buf +ppc-r16+ +ppc-r16+ (* 2 off)))
             (save-lr (k) (ppc-emit-mflr buf +ppc-r0+) (li +ppc-r30+ slots) (ppc-emit-stw buf +ppc-r0+ +ppc-r30+ (* 4 k)))
             (ret-lr (k) (li +ppc-r30+ slots) (ppc-emit-lwz buf +ppc-r0+ +ppc-r30+ (* 4 k))
               (ppc-emit-mtlr buf +ppc-r0+) (ppc-emit-blr buf)))
      ;; ---- DBIT: r16 a probability's address -> r17 the bit ------------------
      (let ((one (lbl)) (norm (lbl)))
        (here dbit)
        (ppc-emit-lhz buf +ppc-r18+ +ppc-r16+ 0)
        (srli +ppc-r19+ +ppc-r8+ 11)
        (ppc-emit-mullw buf +ppc-r19+ +ppc-r19+ +ppc-r18+)                ; bound
        (ppc-emit-cmpl-word buf +ppc-r9+ +ppc-r19+) (ppc-emit-bge buf one)
        (ppc-emit-mr buf +ppc-r8+ +ppc-r19+)
        (li +ppc-r0+ 2048) (ppc-emit-subf buf +ppc-r0+ +ppc-r18+ +ppc-r0+)
        (srli +ppc-r0+ +ppc-r0+ 5) (ppc-emit-add buf +ppc-r18+ +ppc-r18+ +ppc-r0+)
        (ppc-emit-sth buf +ppc-r18+ +ppc-r16+ 0)
        (li +ppc-r17+ 0) (ppc-emit-b buf norm)
        (here one)
        (ppc-emit-subf buf +ppc-r8+ +ppc-r19+ +ppc-r8+)
        (ppc-emit-subf buf +ppc-r9+ +ppc-r19+ +ppc-r9+)
        (srli +ppc-r0+ +ppc-r18+ 5) (ppc-emit-subf buf +ppc-r18+ +ppc-r0+ +ppc-r18+)
        (ppc-emit-sth buf +ppc-r18+ +ppc-r16+ 0)
        (li +ppc-r17+ 1)
        (here norm)
        (normalize)
        (ppc-emit-blr buf))
      ;; ---- TREE: r20 base (probs[base]'s address), r21 bits -> r22 ------------
      (let ((top (lbl)))
        (here tree)
        (save-lr 0)
        (li +ppc-r22+ 1) (ppc-emit-mtctr buf +ppc-r21+)
        (here top)
        (slli +ppc-r16+ +ppc-r22+ 1) (ppc-emit-add buf +ppc-r16+ +ppc-r16+ +ppc-r20+)
        (ppc-emit-bl buf dbit)
        (slli +ppc-r22+ +ppc-r22+ 1) (ppc-emit-add buf +ppc-r22+ +ppc-r22+ +ppc-r17+)
        (ppc-emit-bc buf 16 0 top)
        (li +ppc-r0+ 1) (ppc-emit-slw buf +ppc-r0+ +ppc-r0+ +ppc-r21+)
        (ppc-emit-subf buf +ppc-r22+ +ppc-r0+ +ppc-r22+)
        (ret-lr 0))
      ;; ---- TREE-REVERSE: r20 base, r21 bits -> r22 ---------------------------
      (let ((top (lbl)))
        (here trev)
        (save-lr 2)
        (li +ppc-r23+ 1) (li +ppc-r22+ 0) (li +ppc-r24+ 0)
        (ppc-emit-mtctr buf +ppc-r21+)
        (here top)
        (slli +ppc-r16+ +ppc-r23+ 1) (ppc-emit-add buf +ppc-r16+ +ppc-r16+ +ppc-r20+)
        (ppc-emit-bl buf dbit)
        (slli +ppc-r23+ +ppc-r23+ 1) (ppc-emit-add buf +ppc-r23+ +ppc-r23+ +ppc-r17+)
        (ppc-emit-slw buf +ppc-r0+ +ppc-r17+ +ppc-r24+) (ppc-emit-or buf +ppc-r22+ +ppc-r22+ +ppc-r0+)
        (ppc-emit-addi buf +ppc-r24+ +ppc-r24+ 1)
        (ppc-emit-bc buf 16 0 top)
        (ret-lr 2))
      ;; ---- DIRECT: r21 bits -> r22 (a leaf) ----------------------------------
      (let ((top (lbl)) (zero (lbl)) (next (lbl)))
        (here direct)
        (li +ppc-r22+ 0) (ppc-emit-mtctr buf +ppc-r21+)
        (here top)
        (srli +ppc-r8+ +ppc-r8+ 1)
        (slli +ppc-r22+ +ppc-r22+ 1)
        (ppc-emit-cmpl-word buf +ppc-r9+ +ppc-r8+) (ppc-emit-blt buf zero)
        (ppc-emit-subf buf +ppc-r9+ +ppc-r8+ +ppc-r9+)
        (ppc-emit-ori buf +ppc-r22+ +ppc-r22+ 1)
        (here zero)
        (normalize)
        (here next)
        (ppc-emit-bc buf 16 0 top)
        (ppc-emit-blr buf))
      ;; ---- LEN: r20 the length coder's base (its entry 0) -> r25 -------------
      ;; choice 0: 2 + low[ps] (3 bits); choice2 0: 10 + mid[ps]; else 18 + high (8)
      (let ((c1 (lbl)) (c2 (lbl)) (done (lbl)))
        (here lenf)
        (save-lr 1)
        (ppc-emit-mr buf +ppc-r27+ +ppc-r20+)
        (ppc-emit-mr buf +ppc-r16+ +ppc-r27+) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf c1)
        (slli +ppc-r0+ +ppc-r26+ 4) (ppc-emit-add buf +ppc-r20+ +ppc-r27+ +ppc-r0+)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r20+ 2)                       ; 2*(2 + 8ps - 1)
        (li +ppc-r21+ 3) (ppc-emit-bl buf tree)
        (ppc-emit-addi buf +ppc-r25+ +ppc-r22+ 2) (ppc-emit-b buf done)
        (here c1)
        (ppc-emit-addi buf +ppc-r16+ +ppc-r27+ 2) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf c2)
        (slli +ppc-r0+ +ppc-r26+ 4) (ppc-emit-add buf +ppc-r20+ +ppc-r27+ +ppc-r0+)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r20+ 258)                     ; 2*(130 + 8ps - 1)
        (li +ppc-r21+ 3) (ppc-emit-bl buf tree)
        (ppc-emit-addi buf +ppc-r25+ +ppc-r22+ 10) (ppc-emit-b buf done)
        (here c2)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r27+ 514)                     ; 2*(258 - 1)
        (li +ppc-r21+ 8) (ppc-emit-bl buf tree)
        (ppc-emit-addi buf +ppc-r25+ +ppc-r22+ 18)
        (here done)
        (ret-lr 1))
      ;; ---- DECODE ------------------------------------------------------------
      (let ((loop-top (lbl)) (fin (lbl)) (match (lbl)) (rep (lbl)) (copy (lbl))
            (l0 (lbl)) (lmatched (lbl)) (ls (lbl)) (lm (lbl)) (lm1 (lbl)) (ldone (lbl))
            (s1 (lbl)) (s2 (lbl)) (m1 (lbl)) (m2 (lbl)) (m3 (lbl)) (mend (lbl)) (ms (lbl))
            (g1 (lbl)) (g2 (lbl)) (g3 (lbl)) (gset (lbl)) (rlen (lbl)) (rs1 (lbl))
            (sr1 (lbl)) (sr2 (lbl)) (cp (lbl)) (pinit (lbl)))
        (here decode)
        (li +ppc-r12+ save)
        (loop for r from 14 to 31 for o from 0 by 4 do (ppc-emit-stw buf r +ppc-r12+ o))
        (ppc-emit-mflr buf +ppc-r0+) (ppc-emit-stw buf +ppc-r0+ +ppc-r12+ 72)
        (ppc-emit-mr buf +ppc-r7+ +ppc-r4+)
        (ppc-emit-add buf +ppc-r5+ +ppc-r4+ +ppc-r5+)
        ;; every probability 1024
        (li +ppc-r0+ 1024) (li +ppc-r12+ +ppcmac-lzma-probs+) (ppc-emit-mtctr buf +ppc-r12+)
        (ppc-emit-mr buf +ppc-r16+ +ppc-r6+)
        (here pinit)
        (ppc-emit-sth buf +ppc-r0+ +ppc-r16+ 0) (ppc-emit-addi buf +ppc-r16+ +ppc-r16+ 2)
        (ppc-emit-bc buf 16 0 pinit)
        ;; range, code (five bytes, the first 0)
        (li +ppc-r8+ -1) (li +ppc-r9+ 0)
        (dotimes (i 5)
          (slli +ppc-r9+ +ppc-r9+ 8)
          (ppc-emit-lbz buf +ppc-r0+ +ppc-r3+ 0) (ppc-emit-addi buf +ppc-r3+ +ppc-r3+ 1)
          (ppc-emit-or buf +ppc-r9+ +ppc-r9+ +ppc-r0+))
        (li +ppc-r10+ 0)
        (li +ppc-r11+ 1) (li +ppc-r12+ 1) (li +ppc-r14+ 1) (li +ppc-r15+ 1)
        (here loop-top)
        (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r5+) (ppc-emit-bge buf fin)
        (ppc-emit-subf buf +ppc-r26+ +ppc-r4+ +ppc-r7+)
        (ppc-emit-andi-dot buf +ppc-r26+ +ppc-r26+ 3)                   ; pos state (pb 2)
        ;; is-match[state*16 + ps]
        (slli +ppc-r0+ +ppc-r10+ 5) (slli +ppc-r31+ +ppc-r26+ 1)
        (ppc-emit-add buf +ppc-r0+ +ppc-r0+ +ppc-r31+)
        (prob +ppc-r0+ 0) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf match)
        ;; ---- a literal: base = lit + #x300 * (prev >> 5), in bytes
        (li +ppc-r28+ 0)
        (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r4+) (ppc-emit-ble buf l0)
        (ppc-emit-lbz buf +ppc-r28+ +ppc-r7+ -1)
        (here l0)
        (srli +ppc-r0+ +ppc-r28+ 5) (li +ppc-r29+ #x600)
        (ppc-emit-mullw buf +ppc-r0+ +ppc-r0+ +ppc-r29+)
        (ppc-emit-add buf +ppc-r30+ +ppc-r6+ +ppc-r0+)
        (ppc-emit-addi buf +ppc-r30+ +ppc-r30+ (* 2 lit))
        (li +ppc-r27+ 1)
        (ppc-emit-cmpwi buf +ppc-r10+ 7) (ppc-emit-bge buf lmatched)
        (here ls)
        (ppc-emit-cmpwi buf +ppc-r27+ #x100) (ppc-emit-bge buf ldone)
        (slli +ppc-r16+ +ppc-r27+ 1) (ppc-emit-add buf +ppc-r16+ +ppc-r16+ +ppc-r30+)
        (ppc-emit-bl buf dbit)
        (slli +ppc-r27+ +ppc-r27+ 1) (ppc-emit-add buf +ppc-r27+ +ppc-r27+ +ppc-r17+)
        (ppc-emit-b buf ls)
        ;; the matched literal: the byte at rep0 steers the first bits
        (here lmatched)
        ;; (not through r0: as a load's base register r0 is the number 0)
        (ppc-emit-subf buf +ppc-r24+ +ppc-r11+ +ppc-r7+)
        (ppc-emit-lbz buf +ppc-r28+ +ppc-r24+ 0)
        (li +ppc-r29+ #x100)
        (here lm)
        (ppc-emit-cmpwi buf +ppc-r27+ #x100) (ppc-emit-bge buf ldone)
        (slli +ppc-r28+ +ppc-r28+ 1)
        (ppc-emit-and buf +ppc-r24+ +ppc-r28+ +ppc-r29+)               ; mb
        (ppc-emit-add buf +ppc-r16+ +ppc-r29+ +ppc-r24+)
        (ppc-emit-add buf +ppc-r16+ +ppc-r16+ +ppc-r27+)
        (slli +ppc-r16+ +ppc-r16+ 1) (ppc-emit-add buf +ppc-r16+ +ppc-r16+ +ppc-r30+)
        (ppc-emit-bl buf dbit)
        (slli +ppc-r27+ +ppc-r27+ 1) (ppc-emit-add buf +ppc-r27+ +ppc-r27+ +ppc-r17+)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf lm1)
        (ppc-emit-subf buf +ppc-r29+ +ppc-r24+ +ppc-r29+)              ; offs & ~mb
        (ppc-emit-b buf lm)
        (here lm1)
        (ppc-emit-mr buf +ppc-r29+ +ppc-r24+)                           ; offs & mb
        (ppc-emit-b buf lm)
        (here ldone)
        (ppc-emit-stb buf +ppc-r27+ +ppc-r7+ 0) (ppc-emit-addi buf +ppc-r7+ +ppc-r7+ 1)
        (ppc-emit-cmpwi buf +ppc-r10+ 4) (ppc-emit-bge buf s1)
        (li +ppc-r10+ 0) (ppc-emit-b buf loop-top)
        (here s1)
        (ppc-emit-cmpwi buf +ppc-r10+ 10) (ppc-emit-bge buf s2)
        (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ -3) (ppc-emit-b buf loop-top)
        (here s2)
        (ppc-emit-addi buf +ppc-r10+ +ppc-r10+ -6) (ppc-emit-b buf loop-top)
        ;; ---- a match or a rep
        (here match)
        (slli +ppc-r0+ +ppc-r10+ 1) (prob +ppc-r0+ is-rep) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf rep)
        ;; a match: its length, its distance's slot, the distance
        (ppc-emit-addi buf +ppc-r20+ +ppc-r6+ (* 2 len-off)) (ppc-emit-bl buf lenf)
        (ppc-emit-addi buf +ppc-r0+ +ppc-r25+ -2)
        (ppc-emit-cmpwi buf +ppc-r0+ 3) (ppc-emit-ble buf m1)
        (li +ppc-r0+ 3)
        (here m1)
        (slli +ppc-r0+ +ppc-r0+ 7)                                       ; 64 entries * 2
        (ppc-emit-add buf +ppc-r20+ +ppc-r6+ +ppc-r0+)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r20+ (* 2 (- pos-slot 1)))
        (li +ppc-r21+ 6) (ppc-emit-bl buf tree)
        (ppc-emit-mr buf +ppc-r27+ +ppc-r22+)                           ; the slot
        (ppc-emit-cmpwi buf +ppc-r27+ 4) (ppc-emit-bge buf m2)
        (ppc-emit-mr buf +ppc-r29+ +ppc-r27+) (ppc-emit-b buf mend)
        (here m2)
        (srli +ppc-r21+ +ppc-r27+ 1) (ppc-emit-addi buf +ppc-r21+ +ppc-r21+ -1)   ; footer
        (ppc-emit-andi-dot buf +ppc-r0+ +ppc-r27+ 1) (ppc-emit-ori buf +ppc-r0+ +ppc-r0+ 2)
        (ppc-emit-slw buf +ppc-r28+ +ppc-r0+ +ppc-r21+)                 ; base
        (ppc-emit-cmpwi buf +ppc-r27+ 14) (ppc-emit-bge buf m3)
        (ppc-emit-subf buf +ppc-r0+ +ppc-r27+ +ppc-r28+)                ; base - slot
        (slli +ppc-r0+ +ppc-r0+ 1) (ppc-emit-add buf +ppc-r20+ +ppc-r6+ +ppc-r0+)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r20+ (* 2 (- spec-pos 1)))
        (ppc-emit-bl buf trev)
        (ppc-emit-add buf +ppc-r29+ +ppc-r28+ +ppc-r22+) (ppc-emit-b buf mend)
        (here m3)
        (ppc-emit-addi buf +ppc-r21+ +ppc-r21+ -4) (ppc-emit-bl buf direct)
        (slli +ppc-r29+ +ppc-r22+ 4) (ppc-emit-add buf +ppc-r29+ +ppc-r29+ +ppc-r28+)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r6+ (* 2 align)) (li +ppc-r21+ 4)
        (ppc-emit-bl buf trev)
        (ppc-emit-add buf +ppc-r29+ +ppc-r29+ +ppc-r22+)
        (here mend)
        (ppc-emit-cmpwi buf +ppc-r29+ -1) (ppc-emit-beq buf fin)        ; the end marker
        (ppc-emit-mr buf +ppc-r15+ +ppc-r14+) (ppc-emit-mr buf +ppc-r14+ +ppc-r12+)
        (ppc-emit-mr buf +ppc-r12+ +ppc-r11+) (ppc-emit-addi buf +ppc-r11+ +ppc-r29+ 1)
        (ppc-emit-cmpwi buf +ppc-r10+ 7) (ppc-emit-blt buf ms)
        (li +ppc-r10+ 10) (ppc-emit-b buf copy)
        (here ms)
        (li +ppc-r10+ 7) (ppc-emit-b buf copy)
        ;; a rep: rep0 (short or long), rep1, rep2 or rep3
        (here rep)
        (slli +ppc-r0+ +ppc-r10+ 1) (prob +ppc-r0+ is-rep-g0) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf g1)
        (slli +ppc-r0+ +ppc-r10+ 5) (slli +ppc-r31+ +ppc-r26+ 1)
        (ppc-emit-add buf +ppc-r0+ +ppc-r0+ +ppc-r31+)
        (prob +ppc-r0+ is-rep0-long) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf rlen)
        (ppc-emit-cmpwi buf +ppc-r10+ 7) (ppc-emit-blt buf sr1)          ; a short rep
        (li +ppc-r10+ 11) (ppc-emit-b buf sr2)
        (here sr1)
        (li +ppc-r10+ 9)
        (here sr2)
        (li +ppc-r25+ 1) (ppc-emit-b buf copy)
        (here g1)
        (slli +ppc-r0+ +ppc-r10+ 1) (prob +ppc-r0+ is-rep-g1) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf g2)
        (ppc-emit-mr buf +ppc-r29+ +ppc-r12+) (ppc-emit-b buf gset)
        (here g2)
        (slli +ppc-r0+ +ppc-r10+ 1) (prob +ppc-r0+ is-rep-g2) (ppc-emit-bl buf dbit)
        (ppc-emit-cmpwi buf +ppc-r17+ 0) (ppc-emit-bne buf g3)
        (ppc-emit-mr buf +ppc-r29+ +ppc-r14+) (ppc-emit-mr buf +ppc-r14+ +ppc-r12+)
        (ppc-emit-b buf gset)
        (here g3)
        (ppc-emit-mr buf +ppc-r29+ +ppc-r15+) (ppc-emit-mr buf +ppc-r15+ +ppc-r14+)
        (ppc-emit-mr buf +ppc-r14+ +ppc-r12+)
        (here gset)
        (ppc-emit-mr buf +ppc-r12+ +ppc-r11+) (ppc-emit-mr buf +ppc-r11+ +ppc-r29+)
        (here rlen)
        (ppc-emit-addi buf +ppc-r20+ +ppc-r6+ (* 2 rep-len)) (ppc-emit-bl buf lenf)
        (ppc-emit-cmpwi buf +ppc-r10+ 7) (ppc-emit-blt buf rs1)
        (li +ppc-r10+ 11) (ppc-emit-b buf copy)
        (here rs1)
        (li +ppc-r10+ 8)
        ;; ---- copy r25 bytes from rep0 back (not past the end)
        (here copy)
        (ppc-emit-subf buf +ppc-r28+ +ppc-r11+ +ppc-r7+)
        (here cp)
        (ppc-emit-cmpwi buf +ppc-r25+ 0) (ppc-emit-ble buf loop-top)
        (ppc-emit-cmpl-word buf +ppc-r7+ +ppc-r5+) (ppc-emit-bge buf loop-top)
        (ppc-emit-lbz buf +ppc-r0+ +ppc-r28+ 0) (ppc-emit-stb buf +ppc-r0+ +ppc-r7+ 0)
        (ppc-emit-addi buf +ppc-r7+ +ppc-r7+ 1) (ppc-emit-addi buf +ppc-r28+ +ppc-r28+ 1)
        (ppc-emit-addi buf +ppc-r25+ +ppc-r25+ -1)
        (ppc-emit-b buf cp)
        ;; ---- done: the caller's registers back
        (here fin)
        (li +ppc-r12+ save)
        (ppc-emit-lwz buf +ppc-r0+ +ppc-r12+ 72) (ppc-emit-mtlr buf +ppc-r0+)
        (loop for r from 14 to 31 for o from 0 by 4 do (ppc-emit-lwz buf r +ppc-r12+ o))
        (ppc-emit-blr buf)))))

(defun ppcmac-loader-elf ()
  "modus-boot.elf: an ELF32 big-endian executable, one PT_LOAD at
   +PPCMAC-LOADER-BASE+ (file offset #x1000), 64 KB in memory."
  (let* ((code (ppcmac-loader-code))
         (out (make-array (+ #x1000 (length code)) :element-type '(unsigned-byte 8) :initial-element 0)))
    (flet ((u16 (o v) (setf (aref out o) (ldb (byte 8 8) v) (aref out (1+ o)) (ldb (byte 8 0) v)))
           (u32 (o v) (dotimes (i 4) (setf (aref out (+ o i)) (ldb (byte 8 (- 24 (* 8 i))) v)))))
      (replace out #(#x7F #x45 #x4C #x46 1 2 1 0))
      (u16 16 2) (u16 18 20) (u32 20 1) (u32 24 +ppcmac-loader-base+) (u32 28 52)
      (u16 40 52) (u16 42 32) (u16 44 1)
      (u32 52 1) (u32 56 #x1000) (u32 60 +ppcmac-loader-base+) (u32 64 +ppcmac-loader-base+)
      (u32 68 (length code)) (u32 72 #x10000) (u32 76 7) (u32 80 #x1000)
      (replace out code :start1 #x1000)
      out)))
