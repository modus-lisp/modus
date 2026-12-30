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
  '((:virt        :v7 t   :ram-pa #x40000000 :uart-pa #x09000000 :clock :generic
                  ;; PCI for a network build (vessel kernel/net/arch-arm32-cl.lisp): ECAM bus 0
                  ;; (highmem=off) and the PCI memory window's first megabyte, where its BARs go
                  ;; and the second NOR flash's first 4 MB (-drive if=pflash,unit=1), read in place
                  :low-maps ((#x0E000000 #x3F000000) (#x0E100000 #x10000000)
                             (#x0E200000 #x04000000) (#x0E300000 #x04100000)
                             (#x0E400000 #x04200000) (#x0E500000 #x04300000)))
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
    ;; :PAGED: a flash written by tools/nokia/nokia-pack.lisp pages its code in (see
    ;; EMIT-ARM32-CL-ENTRY's pager); the flash (4 sections) and the LZMA engine mapped low.
    (:nokia105    :v7 nil :ram-pa #x04000000 :uart-pa #x81004000
                  :clock (:up-counter #x8100300C 1000)
                  :paged t
                  :low-maps ((#x0E000000 #x40000000) (#x0E100000 #x20D00000) (#x0E200000 #x69000000)
                             (#x0E300000 #x82000000) (#x0E400000 #x87000000) (#x0E500000 #x81000000)
                             (#x0D000000 #x10000000) (#x0D100000 #x10100000) (#x0D200000 #x10200000)
                             (#x0D300000 #x10300000) (#x0E600000 #x20E00000)))
    ;; The iPhone 3G (and the first iPod touch): Samsung's S5L8900, an ARM1176JZF-S (ARMv6;
    ;; the ARMv5 image runs as is, with its VFP), 128 MB of DRAM at #x08000000 whose
    ;; top 2 MB hold the LCD's frame buffer (#x0FE00000): build with MODUS_ARM32_RAM_MB=126.
    ;; Under devos50's qemu-ios (machine iPod-Touch, run with bare=on) the ROM -- pre-stub +
    ;; image -- loads where iBoot would, #x18000000, and copies the image to R + #x10000.
    ;; Console: UART0, a Samsung UART (:UART :SAMSUNG -- translate-arm32 *ARM32-UART-KIND*),
    ;; the dock connector's serial pins on the phone.  Clock: the timer block's 64-bit tick
    ;; counter, 6 MHz under qemu-ios, >> 7 = 46875 Hz exactly (its own device section).
    (:iphone3g    :v7 nil :vfp t :ram-pa #x08000000 :uart-pa #x3CC00000 :uart :samsung
                  :clock (:s5l-ticks #x3E200000 7 46875)
                  ;; the frame buffer, the display controller and UART0 (vessel kernel/iphone/)
                  :low-maps ((#x0E000000 #x0FE00000) (#x0E100000 #x38900000) (#x0E200000 #x3CC00000)
                             ;; the touch screen: SPI2 and the system interrupt controller
                             (#x0E300000 #x3D200000) (#x0E400000 #x39A00000)
                             ;; USB Ethernet: the OTG core and its PHY (vessel kernel/iphone/iphone-usb.lisp)
                             (#x0E500000 #x38400000) (#x0E600000 #x3C400000)
                             ;; the boot payload (vessel kernel/iphone/iphone-payload.lisp): 8 MB
                             ;; above a 118 MB heap
                             (#x0C000000 #x0F600000) (#x0C100000 #x0F700000) (#x0C200000 #x0F800000)
                             (#x0C300000 #x0F900000) (#x0C400000 #x0FA00000) (#x0C500000 #x0FB00000)
                             (#x0C600000 #x0FC00000) (#x0C700000 #x0FD00000)))
    ;; A Kindle Paperwhite 4 (2018): an NXP i.MX6SLL -- a CORTEX-A9 (ARMv7, VFPv3; no hardware
    ;; divide, :IDIV NIL; no generic timer, so the clock is GPT1: (:GPT PA HZ), which the stub
    ;; starts on the 32 kHz reference prescaled to HZ, its CCM gates opened), 512 MB at
    ;; #x80000000, UART1 at #x02020000 (an i.MX UART, :UART :IMX), the EPDC at #x020F4000,
    ;; the A9 MPCore's GIC (distributor #x00A01000, CPU interface #x00A00100, :GICC) -- AIPS-1's
    ;; first megabyte and the MPCore page.  (Mainline Linux arch/arm/boot/dts/nxp/imx/imx6sll.dtsi
    ;; and drivers/clk/imx/clk-imx6sll.c for the numbers.)  Build with MODUS_ARM32_RAM_MB=496: the
    ;; top 16 MB of RAM are the EPDC's, outside the heap -- the frame (2 MB at #x9F000000), the
    ;; working buffer (4 MB at #x9F200000) and the waveform (5 MB at #x9F600000; vessel
    ;; kernel/kindle/kindle-epdc.lisp).  :SNVS T: the secure RTC is there to read.
    ;; :LOW-MAPS: AIPS-1's first MB, the MPCore page and those eleven sections, where MEM-REF
    ;; reaches them; and for the simulator's USB touch and keyboard (vessel kernel/kindle/
    ;; kindle-usb.lisp) a megabyte of DMA memory at #x9FB00000 and AIPS-2 (#x02100000: the
    ;; ChipIdea controllers at #x02184000 / #x02184200).
    (:kindle      :v7 t   :idiv nil :ram-pa #x80000000 :uart-pa #x02020000 :uart :imx
                  :clock (:gpt #x02098000 1024) :gicc #x00A00100 :snvs t
                  :low-maps #1=((#x0E000000 #x02000000)
                                (#x0EC00000 #x00A00000)                                  ; the GIC
                                (#x0E100000 #x9F000000) (#x0E200000 #x9F100000)          ; frame
                                (#x0E300000 #x9F200000) (#x0E400000 #x9F300000)          ; working
                                (#x0E500000 #x9F400000) (#x0E600000 #x9F500000)          ;  buffer
                                (#x0E700000 #x9F600000) (#x0E800000 #x9F700000)          ; waveform
                                (#x0E900000 #x9F800000) (#x0EA00000 #x9F900000) (#x0EB00000 #x9FA00000)
                                (#x0ED00000 #x9FB00000)                                  ; USB DMA
                                (#x0EE00000 #x02100000)))                                ; AIPS-2
    ;; A Kindle 8th generation (2016, "KT3", board Heisenberg): an i.MX6SL rev1.3 at 792 MHz -- the
    ;; same Cortex-A9, RAM at #x80000000 (512 MB), UART1 (its console, ttymxc0, 115200), GPT1, A9 GIC
    ;; and EPDC addresses as the PW4's 6SLL; a 6" 600 x 800 panel (vessel's desk takes its geometry
    ;; from the build: %KINDLE-TEXT).  The latest Kindle whose U-Boot is reachable: a 1.8 V serial
    ;; console on its pads (MobileRead t=267541, a KT3 boot log in post #548), from which an image can
    ;; be loaded and run.  MODUS_ARM32_RAM_MB=496, as the PW4.
    (:kindle-kt3  :v7 t   :idiv nil :ram-pa #x80000000 :uart-pa #x02020000 :uart :imx
                  :clock (:gpt #x02098000 1024) :gicc #x00A00100 :snvs t
                  :low-maps #1#)
    ;; Its stand-in: QEMU's sabrelite, an i.MX6Q -- the same Cortex-A9 (SDIV undefined, no generic
    ;; timer), A9 GIC, UART1 and GPT1, and no SNVS (an access faults).  Booted as Linux is booted
    ;; there: -kernel IMAGE -dtb imx6q-sabrelite.dtb, the image at RAM's base + #x10000 and the RAM's
    ;; size from the device tree's /memory (no MODUS_ARM32_RAM_MB).  RAM starts at #x10000000, the
    ;; hosted heap's VA, so the MMU switch runs in a trampoline (ARM32-CL-IDENTITY-PA).  Run with
    ;; -m 2560: RAM then reaches past the EPDC's buffers at #x9F000000 (the stub uses its first GB).
    ;; vessel tools/kindle/bare-harness.py.
    (:kindle-sabrelite :v7 t :idiv nil :ram-pa #x10000000 :uart-pa #x02020000 :uart :imx
                  :clock (:gpt #x02098000 1024) :gicc #x00A00100 :snvs nil
                  :low-maps #1#)
    ;; The iPhone 4 (Apple A4, S5L8930X: Cortex-A8, ARMv7 with VFPv3), 512 MB at #x40000000,
    ;; under qemu-ios's iPhone4 machine (vessel tools/iphone/qemu-ios-bare.patch: hw/arm/iphone4.c,
    ;; -kernel IMAGE at RAM + #x10000).  Register map from openiBoot's plat-a4.  UART0 is
    ;; Samsung's, as on the 3G; no hardware divide (:IDIV NIL); the clock is the PMGR's 24 MHz tick counter (+#x2000 low,
    ;; +#x2004 high), >> 9 = 46875 Hz exactly.  :LOW-MAPS: the frame buffer (640 x 960 x 4,
    ;; openiBoot's, RAM's top), display pipe 0 and UART0 (vessel kernel/iphone4/); USB OTG and its
    ;; PHY (kernel/iphone/iphone-usb.lisp, at the 3G's VAs); the boot payload, 8 MB at PA
    ;; #x5E000000 (kernel/iphone/iphone-payload.lisp, at the 3G's VA).
    (:iphone4     :v7 t :idiv nil :vfp t :ram-pa #x40000000 :uart-pa #x82500000 :uart :samsung
                  :clock (:s5l-ticks #xBF102000 9 46875 4 0)
                  :low-maps ((#x0E000000 #x5F700000) (#x0E100000 #x5F800000) (#x0E200000 #x5F900000)
                             (#x0E300000 #x89000000) (#x0E400000 #x82500000)
                             (#x0E500000 #x86100000) (#x0E600000 #x86000000)
                             ;; the touch screen under qemu-ios: SPI1 and its interrupt block
                             (#x0E700000 #x82100000) (#x0E800000 #xBFA00000)
                             (#x0C000000 #x5E000000) (#x0C100000 #x5E100000) (#x0C200000 #x5E200000)
                             (#x0C300000 #x5E300000) (#x0C400000 #x5E400000) (#x0C500000 #x5E500000)
                             (#x0C600000 #x5E600000) (#x0C700000 #x5E700000)))
    ;; The PALM TUNGSTEN|E2 (2005): an Intel PXA255 (XScale, ARMv5TE, no VFP) at 200 MHz, RAM at
    ;; #xA0000000; Linux's palmte2 (arch/arm/mach-pxa/palmte2.c, to 5.x).  On the device, Cocoboot (a
    ;; Palm OS application) starts an image as it starts Linux; under QEMU, -M tosa -- the same PXA255,
    ;; whose own LCD controller QEMU emulates -- is its stand-in, 64 MB, -kernel at RAM + #x10000.
    ;; FFUART (16550-like, a register a word: LSR +#x14) is the console: :UART :PXA.  The clock is the
    ;; OS timer's OSCR (3.6864 MHz, 32 bits, wrapping every 19 minutes), carried to 64 bits by the trap
    ;; and shifted down 12: 900 Hz (:OSCR, translate-arm32).  :LOW-MAPS, below #x20000000 where MEM-REF
    ;; reaches (vessel kernel/palm/): the frame buffer (RAM's top megabyte, :RAM-TOP: 320 x 320 x 16
    ;; bits, its DMA descriptor, the desk's words), the LCD controller, GPIO, FFUART, the AC97
    ;; controller (the touch digitiser, a WM9712, behind it), the clock manager (CKEN), the MMC
    ;; controller (the SD card: the desk's MODUS.DAT), the USB device controller (the card as a USB
    ;; disk), the OS timer and the interrupt controller (the desk's idle, asleep), the HWUART (the
    ;; Bluetooth radio's, on GPIO 42-45 AF3), BTUART and STUART, and the boot
    ;; payload, 4 MB in flash at PA 0 (kernel/iphone/iphone-payload.lisp; QEMU's loader puts it there).
    ;; The RAM's size is the ATAGs' (QEMU's 64 MB, the device's 16 from Cocoboot): build with no
    ;; MODUS_ARM32_RAM_MB, and one image runs on both; the top megabyte is the screen's
    ;; (:RAM-TOP-RESERVE).  Build small, as the Nokia 105 is (MODUS_SHAKE=1 MODUS_SMALL_IMAGE=1
    ;; MODUS_NARROW_STRINGS=1): a 10.7 MB image, not 16.  The native tier's code area (:JIT-AREA;
    ;; the default, at 36 MB, would leave no heap) is VA 16 MB, 8 MB, past the image's 13 with the
    ;; tier: unpaged (the core's save, at 48 MB) it is RAM there, the heap from 24; paged, the stub
    ;; maps the core's code and the slack after it from RAM wherever the packer and the pool put
    ;; them, and the area's top -- interpreted modules' bytecode a save moved there (jit-arm32-
    ;; native %JIT-PAGE-OUT-BYTECODE) -- is paged code, as the image's is.
    ;; :PAGED :LZ4: a MODUS.BIN packed by vessel tools/palm/palm-pack.lisp keeps its code LZ4-
    ;; compressed in RAM and pages it into a cache (7.3 MB, not the core image's 14.7, which still
    ;; boots as is, and is where the core is saved from).  :PTWIN-VA: #x0E700000 is the UDC here.
    ;; :FIQ-RX (UART-VA RING-VA): the radio's HWUART, drained by FIQ (OS timer match 3) into a ring
    ;; in RAM's top megabyte -- see EMIT-RX-DRAIN.
    ;; :PALM-SLEEP (OFFSET BYTES): the :PALM-SLEEP routine below, and the RAM the Palm's ROM clears
    ;; (its screens) at every start.  VA #x0EE00000 is the power manager, #x0C400000 and #x0C500000 PWM 0 and 1.
    (:palmte2    :v7 nil :ram-pa #xA0000000 :uart-pa #x40100000 :uart :pxa
                  :clock (:oscr #x40A00010 12 900 #x40900000) :jit-area (#x01000000 #x00800000)
                  :ram-top-reserve #x100000 :boot-marks :pxa-lcd :palm-return t :no-net-block t
                  :palm-sleep (#x30000 #xC8000)
                  :paged :lz4 :ptwin-va #x0ED00000 :fatal-fb #x0E000000
                  :fiq-rx (#x0EA00000 #x0E0D0000)
                  :low-maps ((#x0E000000 :ram-top) (#x0E100000 #x44000000) (#x0E200000 #x40E00000)
                             (#x0E300000 #x40100000) (#x0E400000 #x40500000) (#x0E500000 #x41300000)
                             (#x0E600000 #x41100000) (#x0E700000 #x40600000)
                             (#x0E800000 #x40A00000) (#x0E900000 #x40D00000)
                             (#x0EA00000 #x41600000) (#x0EB00000 #x40200000) (#x0EC00000 #x40700000)
                             (#x0EE00000 #x40F00000)
                             (#x0C000000 #x00000000) (#x0C100000 #x00100000) (#x0C200000 #x00200000)
                             (#x0C300000 #x00300000)
                             (#x0C400000 #x40B00000) (#x0C500000 #x40C00000)))))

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

(defconstant +arm32-cl-trampoline-pa+ #x2F000000
  "Where the MMU switch runs when VA R is the hosted layout's: a megabyte whose VA nothing uses --
   above the collector's kind map (which ends by #x20C00000) and below the device sections
   (+ARM32-CL-DEV-VA+, #x30000000).  It must be RAM: R + RAM's size beyond it.")

(defun arm32-cl-identity-pa (r)
  "The megabyte identity-mapped for the MMU switch: R's own, unless VA R is part of the hosted
   layout -- the low windows and stack (#x0C000000..), the heap (#x10000000..), its kind map, the
   device sections -- as it is for a board whose RAM starts at #x10000000 (QEMU's sabrelite, the
   way Linux is booted there: -kernel at RAM's base).  There the identity section sat on the heap's
   first megabyte, and mapping the heap's pages wrote L2 entries through it: the switch then runs in
   a trampoline at +ARM32-CL-TRAMPOLINE-PA+ instead."
  (if (and (>= r #x0C000000) (< r #x31000000)) +arm32-cl-trampoline-pa+ r))

(defconstant +arm32-net-block-end+ #x03C00000
  "A network build's net block, VA #x03800000 .. here (vessel kernel/net/arch-arm32-cl.lisp).")
(defun arm32-cl-net-p ()
  "MODUS_NET_BUILD=1: the stub keeps the net block out of its page pool -- unless the board's net
   state lives elsewhere (:NO-NET-BLOCK: the Palm's 16 MB end below the block, and its Bluetooth
   PAN link keeps its state in RAM's top megabyte, vessel kernel/palm/palm-net.lisp)."
  (and (equal (sb-ext:posix-getenv "MODUS_NET_BUILD") "1")
       (not (arm32-cl-board :no-net-block))))

(defun arm32-cl-native-tier-p ()
  "MODUS_ARM32_JIT=1: the image carries the native tier (mvm/jit-arm32-native.lisp), whose
   code area the stub keeps out of its page pool."
  (equal (sb-ext:posix-getenv "MODUS_ARM32_JIT") "1"))

(defun arm32-cl-dev-sections ()
  "The board's device sections' PAs, mapped one after another from +ARM32-CL-DEV-VA+:
   the UART's, then the clock's timer's when that is another one (the S5L8900's), then an
   :OSCR clock's RTC's (the PXA's)."
  (let ((c (arm32-cl-board :clock)))
    (remove-duplicates
     (list* (logand (arm32-cl-board :uart-pa) #xFFF00000)
            (append (and (consp c) (list (logand (second c) #xFFF00000)))
                    (and (consp c) (eq (first c) :oscr) (fifth c)
                         (list (logand (fifth c) #xFFF00000)))))
     :from-end t)))

(defun arm32-cl-dev-map (pa)
  "The VA a device register at PA has: in the board's device sections (ARM32-CL-DEV-SECTIONS)
   from +ARM32-CL-DEV-VA+; another section's PA is an error."
  (let ((k (position (logand pa #xFFF00000) (arm32-cl-dev-sections))))
    (unless k
      (error "arm32 board ~A: device #x~X is not in the UART's or the clock's 1 MB section"
             *arm32-cl-board* pa))
    (+ +arm32-cl-dev-va+ (ash k 20) (logand pa #xFFFFF))))

(defun arm32-cl-uart-kind () (or (arm32-cl-board :uart) :pl011))

(defun arm32-cl-uart-va () (arm32-cl-dev-map (arm32-cl-board :uart-pa)))

(defun arm32-cl-clock ()
  "The bare clock for translate-arm32's traps #x0310 / #x0311: :GENERIC (the
   ARMv7 generic timer) or (:SP804 VA HZ) -- a free-running down-counter at VA
   ticking HZ times a second (the Pi reads its BCM2835 system timer the same
   way).  A board's (:GPT PA HZ) -- an i.MX GPT the stub starts at HZ -- is an
   (:UP-COUNTER VA HZ) on its counter register (+#x24)."
  (let ((c (arm32-cl-board :clock)))
    (cond ((and (consp c) (eq (first c) :gpt))
           (list :up-counter (arm32-cl-dev-map (+ (second c) #x24)) (third c)))
          ((and (consp c) (eq (first c) :oscr))
           (list :oscr (arm32-cl-dev-map (second c)) (third c) (fourth c) (arm32-cl-dev-map (fifth c))))
          ((consp c) (list* (first c) (arm32-cl-dev-map (second c)) (cddr c)))
          (t c))))
(defconstant +arm32-cl-stack-top+ #x0F000000 "Grows down.")
(defconstant +arm32-cl-vars-va+   #x1000
  "The stub's variables (VA = PA - R, in the image's section map).  Read them with
   MEM-REF :U32 (tagged): +0 RAM end PA, +4 page pool, +8 L1 PA, +12 L2 bump,
   +16 midpoint, +20 kind-map bytes, +24 stack bytes, +28 RAM bytes, +140 a paged image's blob (0: not paged),
   +160 the MIDR, +180/+184/+188 its patched call pads (mvm/jit-pads.lisp: two
   list heads, and which one counts, 0 or 4), +168/+172 an
   :OSCR clock's RTC seconds and counter at boot.")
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

;;; PAGED IMAGES (a board with :PAGED, the Nokia 105): the code is not in RAM but in flash, LZMA
;;; streams the SC6531E's hardware decompressor reads, one per 8 KB page of the image, paged in on
;;; demand by an abort handler here (vessel tools/nokia/nokia-pack.lisp writes the flash).  The
;;; packer's descriptor at flash +#x200 (u32s): "MPAG"; H, the resident head's bytes (image
;;; [0, H) is copied to RAM by the flash's pre-stub, with the core decompressed after it); the code's
;;; end VA; the index's flash offset (u32 stream offsets per 8 KB page, one more than the pages; an
;;; empty stream is a page that is not there -- the boot-only code); the page cache's bytes.  The
;;; stub maps the code range with invalid 4 KB entries and the head over them, carves the cache
;;; from RAM after the core, and installs high vectors (SCTLR.V) whose prefetch and data aborts
;;; land in the pager.  Code is read-only, so a frame is reused without writing it back.
(defconstant +arm32-paged-desc-pa+ #x10000200 "The packer's descriptor, MMU off (the flash's PA).")
(defconstant +arm32-flash-va+  #x0D000000 "The flash, 4 MB, uncached sections.")
(defconstant +arm32-lzma-va+   #x0E600000 "The SC6531E's LZMA decompressor (PA #x20E00000).")
(defconstant +arm32-ptwin-va+  #x0E700000 "RAM's top MB (the L1 and the code's L2 tables), uncached.")
(defconstant +arm32-vectors-va+ #xFFFF0000 "High vectors: the table, the frame owners (+#x400), the abort stack (top).")
(defconstant +arm32-page-bytes+ #x2000 "A paged image's page: 8 KB, two small pages.")

(defun arm32-cl-lz4-p ()
  "A board whose pages are LZ4 streams in RAM, decoded in software (:PAGED :LZ4, the Palm)."
  (eq (arm32-cl-board :paged) :lz4))
(defun arm32-cl-ptwin-va ()
  "The pager's page-table window: +ARM32-PTWIN-VA+, or the board's :PTWIN-VA where that is taken."
  (or (arm32-cl-board :ptwin-va) +arm32-ptwin-va+))

;;; SOFTWARE-DECODED PAGES (:PAGED :LZ4, the Palm Tungsten|E2: no decompressor on the chip, and
;;; no flash -- the loader reads the whole file into RAM).  The file is the head, the core and its
;;; trailer (what word 1 says), then, from the next 4 KB, the packer's blob: its descriptor at +#x200
;;; as a flash's (+#x44: the blob's bytes), the index, the streams, all offsets from the blob's
;;; start.  The stub finds it there (vars +136 its descriptor's PA), maps it cached at
;;; +ARM32-FLASH-VA+ (+140: the blob's VA) and starts the pool past it.  Each page's stream is an
;;; LZ4 block: sequences of a token (the literals' count in its high nibble, the match's length - 4
;;; in its low, 15 meaning more bytes follow, each added, until one is not 255), the literals, then
;;; a 16-bit little-endian offset back into what is already decoded; the last sequence literals
;;; alone (vessel tools/palm/palm-pack.lisp writes them).  An offset past the page's start is into
;;; THE DICTIONARY, up to 56 KB every page shares: the descriptor's word 6 (+#x18) is where it ends
;;; in the blob (0: none, no stream has such an offset), and no match runs from it into the page.
;;; The pager's decoder: position-independent ARMv4 words, entered with r0 = r1 = the destination,
;;; r2 = the stream, r3 = its length, r6 = the stub's variables; r1 ends past the output.
;;; Clobbers r2-r5, r7, r12.
(defun arm32-lz4-decoder-words ()
  (let ((code '()) (labels '()) (fix '()) (pc 0))
    (labels ((emit (x) (push x code) (incf pc 4))
             (here (l) (push (cons l pc) labels))
             (b (cc l) (push (cons pc l) fix) (emit (ash cc 28)))
             (ldrb+ (rt rn) (emit (logior #xE4D00001 (ash rn 16) (ash rt 12))))   ; LDRB rt, [rn], #1
             (strb+ (rt rn) (emit (logior #xE4C00001 (ash rn 16) (ash rt 12))))   ; STRB rt, [rn], #1
             (ldri (rd rn i) (emit (logior #xE5900000 (ash rn 16) (ash rd 12) i)))
             (add (rd rn rm) (emit (logior #xE0800000 (ash rn 16) (ash rd 12) rm)))
             (addi (rd rn i) (emit (logior #xE2800000 (ash rn 16) (ash rd 12) i)))
             (sub (rd rn rm) (emit (logior #xE0400000 (ash rn 16) (ash rd 12) rm)))
             (subsi (rd rn i) (emit (logior #xE2500000 (ash rn 16) (ash rd 12) i)))
             (cmpi (rn i) (emit (logior #xE3500000 (ash rn 16) i)))
             (cmp (rn rm) (emit (logior #xE1500000 (ash rn 16) rm)))
             (andi (rd rn i) (emit (logior #xE2000000 (ash rn 16) (ash rd 12) i)))
             (lsr4 (rd rm) (emit (logior #xE1A00220 (ash rd 12) rm)))             ; MOV rd, rm, LSR #4
             (orr-lsl8 (rd rn rm) (emit (logior #xE1800400 (ash rn 16) (ash rd 12) rm)))
             (more (r)                  ; R += the following bytes, up to one that is not 255
               (let ((top (gensym)))
                 (here top) (ldrb+ 12 2) (add r r 12) (cmpi 12 255) (b #x0 top)))   ; BEQ
             (copy (from)               ; r5 bytes from FROM to r1
               (let ((top (gensym)))
                 (here top) (ldrb+ 12 from) (strb+ 12 1) (subsi 5 5 1) (b #x1 top))))  ; BNE
      (add 3 2 3)                                   ; r3 = the stream's end
      (here 'seq)
      (ldrb+ 4 2)                                   ; the token
      (lsr4 5 4)                                    ; the literals
      (cmpi 5 15) (b #x1 'lits) (more 5)
      (here 'lits)
      (cmpi 5 0) (b #x0 'lits-done) (copy 2)
      (here 'lits-done)
      (cmp 2 3) (b #x2 'done)                       ; BCS: the stream used up
      (ldrb+ 7 2) (ldrb+ 12 2) (orr-lsl8 7 7 12)    ; the offset
      (sub 7 1 7)                                   ; r7 = the match
      (cmp 7 0) (b #x2 'here)                       ; BCS: in this page; else it is in the dictionary,
      (ldri 12 6 140) (ldri 5 12 #x218)             ; which ends as if the page followed it: + the
      (add 7 7 12) (add 7 7 5) (sub 7 7 0)          ; blob's VA + its end there - the page
      (here 'here)
      (andi 5 4 15)
      (cmpi 5 15) (b #x1 'mlen) (more 5)
      (here 'mlen)
      (addi 5 5 4) (copy 7)
      (b #xE 'seq)
      (here 'done))
    (let ((v (coerce (nreverse code) 'vector)))
      (loop for (at . l) in fix
            do (setf (aref v (floor at 4))
                     (logior (aref v (floor at 4)) #x0A000000
                             (ldb (byte 24 0) (floor (- (cdr (assoc l labels)) (+ at 8)) 4)))))
      (coerce v 'list))))

(defun emit-arm32-cl-entry (mbuf)
  "Entry stub of the bare ARM CL image.  See the file header for the map."
  (let* ((buf (make-arm32-buffer))
         (R (arm32-cl-board :ram-pa))
         (v7 (arm32-cl-v7-p))
         (vars (+ R +arm32-cl-vars-va+))
         (paged (arm32-cl-board :paged))
         (lz4 (arm32-cl-lz4-p))
         (pager-pabt (mvm-make-label)) (pager-dabt (mvm-make-label)) (pager-undef (mvm-make-label))
         (pager-hang (mvm-make-label))
         (vec-entries (loop repeat 5 collect (mvm-make-label)))
         (kind-va (+ +linux-arm32-heap-addr+ +linux-arm32-heap-size+ +linux-arm32-gc-guard+))
         (alloc-start +linux-arm32-heap-alloc-start+)
         (extra-bytes (reduce #'+ (mapcar #'cdr *arm32-cl-extra-maps*)))
         (extra-mb (reduce #'+ (mapcar (lambda (m) (1+ (ceiling (cdr m) #x100000)))
                                       *arm32-cl-extra-maps*)))
         (skip (mvm-make-label)) (map-pages (mvm-make-label)) (fdt (mvm-make-label))
         (fatal (mvm-make-label)) (msg-noram (mvm-make-label)) (msg-nomem (mvm-make-label)) (msg-area (mvm-make-label)))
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
             (paged-split (unpaged-fn paged-fn)
               ;; a core's layout: UNPAGED-FN's code, or PAGED-FN's for a packed core.  A Nokia's
               ;; core is always packed; a :PAGED :LZ4 board's may be either (the core is saved
               ;; from an unpaged boot): +84 says which.  Clobbers r0 there.
               (cond ((not paged) (funcall unpaged-fn))
                     ((not lz4) (funcall paged-fn))
                     (t (let ((un (lbl)) (done (lbl)))
                          (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
                          (arm32-cmp-imm buf +arm-r0+ 0 0)
                          (bc +arm-cc-eq+ un)
                          (funcall paged-fn)
                          (arm32-b buf done)
                          (here un)
                          (funcall unpaged-fn)
                          (here done)))))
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
             (rgb565-pair (rgb)
               (let ((p (logior (ash (ldb (byte 5 19) rgb) 11) (ash (ldb (byte 6 10) rgb) 5)
                                (ldb (byte 5 3) rgb))))
                 (logior p (ash p 16))))
             (fill-words (rgb words)
               ;; r0 the address (advanced), r1 r2 clobbered
               (let ((top (lbl)))
                 (imm +arm-r1+ (rgb565-pair rgb))
                 (imm +arm-r2+ words)
                 (here top)
                 (arm32-str buf +arm-r1+ +arm-r0+ 0)
                 (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
                 (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 1)
                 (arm32-cmp-imm buf +arm-r2+ 0 0)
                 (bc +arm-cc-ne+ top)))
             (boot-mark (n rgb where)
               ;; :BOOT-MARKS boards: piece 12 + N of the hairline the second stage draws along the
               ;; screen's foot (boot-arm32-palm-loader.lisp MARK-SUB: 16 x 2 pixels, 18 apart, row
               ;; 316) -- how far the boot got, on a device with no serial console; :FATAL, the
               ;; last 24 lines, whole.  WHERE :PA (MMU off: r12 is dead
               ;; there and saves r0-r3 in the vars) or :STACK (MMU on, sp set)
               (when (arm32-cl-board :boot-marks)
                 (ecase where
                   (:pa (imm +arm-r12+ vars)
                    (dotimes (i 4) (arm32-str buf i +arm-r12+ (+ 240 (* 4 i))))
                    (imm +arm-r0+ (+ R #xF00000)))                      ; the stub's frame
                   (:stack (arm32-push buf #x100F)
                    (imm +arm-r0+ #x0E000000)))                         ; :RAM-TOP's window
                 (imm +arm-r1+ (if (eq n :fatal) (* 296 640) (+ (* 316 640) 16 (* 36 (+ 12 n)))))
                 (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                 (cond ((eq n :fatal) (fill-words rgb (* 24 160)))
                       (t (fill-words rgb 8)
                          (imm +arm-r1+ (- 640 32))
                          (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                          (fill-words rgb 8)))
                 (ecase where
                   (:pa (imm +arm-r12+ vars)
                    (dotimes (i 4) (arm32-ldr buf i +arm-r12+ (+ 240 (* 4 i)))))
                   (:stack (arm32-pop buf #x100F)))))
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
        (boot-mark :fatal #x808080 :pa)                              ; grey, at the foot: FATAL
        (imm +arm-r1+ (arm32-cl-board :uart-pa))
        (here top)
        (arm32-emit-uart-tx-wait buf +arm-r1+ +arm-r3+)
        (arm32-mem buf +arm-r2+ +arm-r0+ 1 :load t :byte t :post t)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (bc +arm-cc-eq+ stop)
        (arm32-str buf +arm-r2+ +arm-r1+ (arm32-uart-tx-off))
        (arm32-b buf top)
        (here stop)
        (arm32-b buf stop))
      (string-data msg-noram "MODUS: no RAM size (no device tree or ATAGs in r2, and no MODUS_ARM32_RAM_MB)")
      (string-data msg-nomem "MODUS: not enough memory for this image")
      (string-data msg-area "MODUS: the image reaches the native code area (+ARM32-NATIVE-AREA-ADDR+)")

      ;; ---- THE PAGER (paged boards): abort mode, MMU on, its stack at the top of the vector
      ;;      page.  r0 = the fault's VA; in the code range [head end, code end) it maps the 8 KB
      ;;      page there, decoding its stream into the next frame (round-robin; the frame's old
      ;;      page unmapped, its TLB entries and data-cache lines invalidated), and retries the
      ;;      instruction.  Anything else -- and an undefined instruction -- is fatal: a message
      ;;      on the console.  Vars: +72 frames' PA, +76 their count, +80 the next, +88 faults,
      ;;      +92 the page-table window's PA.
      (when paged
        (let ((common (lbl)) (fresh (lbl)) (poll (lbl)) (bad (lbl)) (dinv (lbl))
              (msg-abort (lbl)) (msg-undef (lbl)) (hex (lbl)) (puts (lbl)) (die (lbl))
              (show (lbl)) (row (lbl)) (whys '())
              (fb (arm32-cl-board :fatal-fb))
              (rx (arm32-cl-board :fiq-rx))
              (uart (arm32-cl-uart-va)))
          (flet ((sample-unmask ()
                   ;; :FATAL-FB boards, the sampler on (vars +192) or the radio's ring (vars +200,
                   ;; :FIQ-RX): back with FIQ unmasked
                   (when fb
                     (imm +arm-r7+ (+ +arm32-cl-vars-va+ 192))
                     (arm32-ldr buf +arm-r7+ +arm-r7+ 0)
                     (when rx
                       (imm +arm-r6+ (+ +arm32-cl-vars-va+ 200))
                       (arm32-ldr buf +arm-r6+ +arm-r6+ 0)
                       (arm32-orr buf +arm-r7+ +arm-r7+ +arm-r6+))
                     (arm32-cmp-imm buf +arm-r7+ 0 0)
                     (w #x114F7000)                                     ; MRSNE r7, SPSR
                     (w #x13C77040)                                     ; BICNE r7, r7, #F
                     (w #x1161F007)))                                   ; MSRNE SPSR_c, r7
                 (bad-why (n)
                   ;; a label that sets r10 = N (why the abort is fatal) and goes to BAD
                   (or (cdr (assoc n whys))
                       (let ((l (lbl))) (push (cons n l) whys) l)))
                 (emit-rx-drain (next)
                   ;; THE RADIO'S RING (:FIQ-RX, armed from Lisp: vessel kernel/palm/palm-bt.lisp
                   ;; BT-RING-START, with vars +200 set): on OS timer match 3, routed to FIQ, what
                   ;; the HWUART holds goes into the ring -- +0 head (written here only), +4 tail
                   ;; (Lisp's), +8 FIQs, +12 times it was full, bytes from +#x100, #x8000 of them
                   ;; (one always empty) -- and OSMR3 = OSCR + 4 ms again.  A full ring leaves the
                   ;; rest in the FIFO: the UART's flow control (AFE) then holds the radio, as it
                   ;; did when nothing read it.  So whatever the core does -- seconds of TLS
                   ;; arithmetic, a page decoded, a collection -- the radio is read.  FIQ's own
                   ;; r8-r13 only; any other FIQ goes on to NEXT.
                   (let ((top (lbl)) (full (lbl)) (done (lbl)) (again (lbl)))
                     (imm +arm-r8+ #x0E800000)                          ; the OS timer
                     (arm32-ldr buf +arm-r9+ +arm-r8+ #x14)             ; OSSR
                     (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r9+ 0 8 :s 1)
                     (bc +arm-cc-eq+ next)
                     (imm +arm-r10+ (first rx))
                     (imm +arm-r11+ (second rx))
                     (arm32-ldr buf +arm-r12+ +arm-r11+ 0)              ; head
                     (here top)
                     (arm32-ldr buf +arm-r9+ +arm-r10+ #x14)            ; LSR
                     (arm32-dp-imm buf +arm-dp-tst+ 0 +arm-r9+ 0 1 :s 1) ; DR
                     (bc +arm-cc-eq+ done)
                     (arm32-add-imm buf +arm-r9+ +arm-r12+ 0 1)
                     (arm32-lsl-imm buf +arm-r9+ +arm-r9+ 17)
                     (arm32-lsr-imm buf +arm-r9+ +arm-r9+ 17)           ; next = head+1 mod #x8000
                     (arm32-ldr buf +arm-r8+ +arm-r11+ 4)               ; tail
                     (arm32-cmp buf +arm-r9+ +arm-r8+)
                     (bc +arm-cc-eq+ full)
                     (arm32-ldr buf +arm-r8+ +arm-r10+ 0)               ; RBR
                     (arm32-add buf +arm-sp+ +arm-r11+ +arm-r12+)    ; r13_fiq: an address, not a stack
                     (arm32-strb buf +arm-r8+ +arm-sp+ #x100)
                     (arm32-mov buf +arm-r12+ +arm-r9+)
                     (arm32-b buf top)
                     (here full)
                     (arm32-ldr buf +arm-r8+ +arm-r11+ 12)
                     (arm32-add-imm buf +arm-r8+ +arm-r8+ 0 1)
                     (arm32-str buf +arm-r8+ +arm-r11+ 12)
                     (here done)
                     (arm32-str buf +arm-r12+ +arm-r11+ 0)
                     (arm32-ldr buf +arm-r8+ +arm-r11+ 8)
                     (arm32-add-imm buf +arm-r8+ +arm-r8+ 0 1)
                     (arm32-str buf +arm-r8+ +arm-r11+ 8)
                     (imm +arm-r8+ #x0E800000)
                     ;; A match already past when it is set, or gone with the clearing of the last,
                     ;; comes when OSCR has gone round: 19 minutes without the radio (an emulator
                     ;; whose computer was busy for those 4 ms).  So: set, clear, and again if late.
                     (here again)
                     (arm32-ldr buf +arm-r9+ +arm-r8+ #x10)             ; OSCR
                     (imm +arm-r10+ 14746)                              ; 4 ms of 3.6864 MHz
                     (arm32-add buf +arm-r9+ +arm-r9+ +arm-r10+)
                     (arm32-str buf +arm-r9+ +arm-r8+ #x0C)             ; OSMR3
                     (arm32-mov-imm buf +arm-r10+ 0 8)
                     (arm32-str buf +arm-r10+ +arm-r8+ #x14)            ; OSSR: M3 cleared
                     (arm32-ldr buf +arm-r10+ +arm-r8+ #x10)            ; OSCR now
                     (arm32-cmp buf +arm-r10+ +arm-r9+)                 ; N: before the match (mod 2^32)
                     (bc +arm-cc-pl+ again)
                     (arm32-ldr buf +arm-r9+ +arm-r8+ #x14)             ; read back: the write has arrived
                     (w #xE25EF004)))                                   ; SUBS pc, lr, #4
                 (emit-stray-fiq (sampler)
                   ;; AN FIQ NOBODY ASKED FOR, the sampler off (vars +192 zero): on the real chip the
                   ;; controller holds the line a moment after OSSR's M3 is cleared, so the ring's FIQ
                   ;; can come again with nothing to do.  Not the sampler's: it drew over the Palm's
                   ;; screen and slowed it to a crawl.  The ring's source alone is left unmasked, so
                   ;; that some other one, still asserted, cannot come for ever.  FIQ's r8-r13 only.
                   (imm +arm-r8+ (+ +arm32-cl-vars-va+ 192))
                   (arm32-ldr buf +arm-r8+ +arm-r8+ 0)
                   (arm32-cmp-imm buf +arm-r8+ 0 0)
                   (bc +arm-cc-ne+ sampler)
                   (imm +arm-r8+ #x0E900000)                            ; the interrupt controller
                   (imm +arm-r9+ #x20000000)                            ; timer match 3
                   (arm32-str buf +arm-r9+ +arm-r8+ 4)                  ; ICMR
                   (arm32-ldr buf +arm-r9+ +arm-r8+ 4)
                   (w #xE25EF004))                                      ; SUBS pc, lr, #4
                 (emit-sampler ()
                   ;; THE SAMPLER (FIQ: OS timer match 2, routed to FIQ, armed from Lisp with vars
                   ;; +192 set, which has the pager return with FIQ unmasked): the interrupted pc
                   ;; drawn as row (count mod 8) of 8, the count as row 8, the SPSR as row 9, in
                   ;; ROW's hex digits; OSMR2 = OSCR + 100 ms again.  r0-r7 kept at vars +512.
                   (w #xE24EE004)                                       ; SUB lr, lr, #4
                   (arm32-mov buf +arm-r9+ +arm-lr+)
                   (w #xE14FA000)                                       ; MRS r10, SPSR
                   (imm +arm-r8+ (+ +arm32-cl-vars-va+ 512))
                   (w #xE88800FF)                                       ; STMIA r8, {r0-r7}
                   (imm +arm-r11+ (+ +arm32-cl-vars-va+ 196))
                   (arm32-ldr buf +arm-r0+ +arm-r11+ 0)
                   (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 1)
                   (arm32-str buf +arm-r0+ +arm-r11+ 0)
                   (arm32-and-imm buf +arm-r2+ +arm-r0+ 0 7)
                   (imm +arm-r3+ (* 24 640))
                   (w #xE0040392)                                       ; MUL r4, r2, r3
                   (imm +arm-r1+ (+ fb (* 8 640)))
                   (arm32-add buf +arm-r1+ +arm-r1+ +arm-r4+)
                   (arm32-mov buf +arm-r0+ +arm-r9+) (arm32-bl buf row)
                   (imm +arm-r1+ (+ fb (* 8 640) (* 8 24 640)))
                   (arm32-ldr buf +arm-r0+ +arm-r11+ 0) (arm32-bl buf row)
                   (arm32-mov buf +arm-r0+ +arm-r10+) (arm32-bl buf row)
                   (imm +arm-r0+ fb)
                   (let ((top (lbl)))
                     (here top)
                     (w #xEE070F3A)                                     ; clean r0's line
                     (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 32)
                     (arm32-cmp buf +arm-r0+ +arm-r1+)
                     (bc +arm-cc-cc+ top))
                   (arm32-mov-imm buf +arm-r0+ 0 0)
                   (w #xEE070F9A)                                       ; drain
                   (imm +arm-r8+ #x0E800000)                            ; the OS timer
                   (arm32-ldr buf +arm-r0+ +arm-r8+ #x10)
                   (imm +arm-r1+ 368640)
                   (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                   (arm32-str buf +arm-r0+ +arm-r8+ #x08)               ; OSMR2
                   (arm32-mov-imm buf +arm-r0+ 0 4)
                   (arm32-str buf +arm-r0+ +arm-r8+ #x14)               ; OSSR: M2 cleared
                   (imm +arm-r8+ (+ +arm32-cl-vars-va+ 512))
                   (w #xE89800FF)                                       ; LDMIA r8, {r0-r7}
                   (arm32-mov buf +arm-lr+ +arm-r9+)
                   (w #xE1B0F00E))                                      ; MOVS pc, lr
                 (tlb-inv (r)
                   ;; the TLB entries of the page at R: MCR c8,c7,1 (XScale has none: c8,c5,1 for
                   ;; the I-TLB's, c8,c6,1 for the D-TLB's)
                   (if lz4
                       (progn (w (logior #xEE080F35 (ash r 12))) (w (logior #xEE080F36 (ash r 12))))
                       (w (logior #xEE080F37 (ash r 12)))))
                 (desc (r)
                   ;; R = the descriptor's VA
                   (if lz4
                       (progn (arm32-ldr buf r +arm-r6+ 140) (arm32-add-imm buf r r 12 2)) ; + #x200
                       (imm r (+ +arm32-flash-va+ #x200))))
                 (ldr-reg (rt rn rm lsl &optional store)
                   ;; LDR/STR Rt, [Rn, Rm, LSL #lsl]
                   (w (logior (if store #xE7800000 #xE7900000) (ash rn 16) (ash rt 12) (ash lsl 7) rm)))
                 (entry-va (va-reg)
                   ;; r12 = the VA of VA-REG's L2 entry, through the page-table window; clobbers r7
                   (arm32-ldr buf +arm-r7+ +arm-r6+ 8)                  ; L1 PA
                   (arm32-lsr-imm buf +arm-r12+ va-reg 20)
                   (arm32-dp-reg buf +arm-dp-add+ +arm-r12+ +arm-r7+ +arm-r12+
                                 :shift-type +arm-shift-lsl+ :shift-amt 2)
                   (arm32-ldr buf +arm-r7+ +arm-r6+ 92)
                   (arm32-sub buf +arm-r12+ +arm-r12+ +arm-r7+)
                   (imm +arm-r7+ (arm32-cl-ptwin-va))
                   (arm32-add buf +arm-r12+ +arm-r12+ +arm-r7+)
                   (arm32-ldr buf +arm-r12+ +arm-r12+ 0)                ; the L1 entry
                   (round-down +arm-r12+ 10)                            ; its L2 table's PA
                   (arm32-lsr-imm buf +arm-r7+ va-reg 12)
                   (arm32-and-imm buf +arm-r7+ +arm-r7+ 0 #xFF)
                   (arm32-dp-reg buf +arm-dp-add+ +arm-r12+ +arm-r12+ +arm-r7+
                                 :shift-type +arm-shift-lsl+ :shift-amt 2)
                   (arm32-ldr buf +arm-r7+ +arm-r6+ 92)
                   (arm32-sub buf +arm-r12+ +arm-r12+ +arm-r7+)
                   (imm +arm-r7+ (arm32-cl-ptwin-va))
                   (arm32-add buf +arm-r12+ +arm-r12+ +arm-r7+)))
            (here pager-pabt)
            (w #xE24EE004)                     ; SUB lr, lr, #4: the instruction that faulted
            (w #xE92D50FF)                     ; STMFD sp!, {r0-r7, r12, lr}
            (arm32-mov buf +arm-r0+ +arm-lr+)
            (arm32-b buf common)
            (here pager-dabt)
            (w #xE24EE008)                     ; SUB lr, lr, #8
            (w #xE92D50FF)
            (w #xEE160F10)                     ; MRC p15,0,r0,c6,c0,0   FAR
            (here common)
            (imm +arm-r6+ +arm32-cl-vars-va+)
            ;; DEMAND-ZERO: a write to the low block's or the stack's read-only zero page takes a
            ;; frame from the demand pool, mapped read/write and zeroed; then the write again
            (let ((not-dz (lbl)) (take (lbl)) (second (lbl)) (zl (lbl)))
              (imm +arm-r1+ +linux-arm32-heap-addr+)
              (arm32-cmp buf +arm-r0+ +arm-r1+)
              (bc +arm-cc-cc+ not-dz)
              (imm +arm-r1+ (+ +linux-arm32-heap-addr+ alloc-start))
              (arm32-cmp buf +arm-r0+ +arm-r1+)
              (bc +arm-cc-cc+ take)
              (here not-dz)
              (imm +arm-r1+ +arm32-cl-stack-top+)
              (arm32-cmp buf +arm-r0+ +arm-r1+)
              (bc +arm-cc-cs+ second)                                  ; not the stack either
              (arm32-ldr buf +arm-r2+ +arm-r6+ 24)
              (arm32-sub buf +arm-r1+ +arm-r1+ +arm-r2+)
              (arm32-cmp buf +arm-r0+ +arm-r1+)
              (bc +arm-cc-cs+ take)
              (arm32-b buf second)
              (here take)
              ;; a frame: the first pool, then the second
              (arm32-ldr buf +arm-r1+ +arm-r6+ 112)
              (arm32-ldr buf +arm-r2+ +arm-r6+ 116)
              (arm32-cmp buf +arm-r1+ +arm-r2+)
              (let ((have (lbl)))
                (bc +arm-cc-cc+ have)
                (arm32-ldr buf +arm-r1+ +arm-r6+ 120)
                (arm32-ldr buf +arm-r2+ +arm-r6+ 124)
                (arm32-cmp buf +arm-r1+ +arm-r2+)
                (bc +arm-cc-cs+ (bad-why 1))                                     ; out of pages
                (arm32-add-imm buf +arm-r2+ +arm-r1+ 10 1)
                (arm32-str buf +arm-r2+ +arm-r6+ 120)
                (arm32-b buf zl)
                (here have)
                (arm32-add-imm buf +arm-r2+ +arm-r1+ 10 1)
                (arm32-str buf +arm-r2+ +arm-r6+ 112))
              (here zl)
              ;; map it at the fault's page, read/write
              (arm32-lsr-imm buf +arm-r0+ +arm-r0+ 12)
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 12)
              (entry-va +arm-r0+)
              (imm +arm-r7+ (arm32-cl-small-page))
              (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r7+)
              (arm32-str buf +arm-r1+ +arm-r12+ 0)
              (arm32-mov-imm buf +arm-r7+ 0 0)
              (w (logior #xEE070F9A (ash +arm-r7+ 12)))                  ; drain the write buffer
              (tlb-inv +arm-r0+)                  ; TLB: the page's entry
              ;; its old lines (the zero page's, at this VA) out of the data cache, then zeros
              (imm +arm-r12+ 128)
              (arm32-mov buf +arm-r1+ +arm-r0+)
              (let ((inv (lbl)))
                (here inv)
                (w (logior #xEE070F36 (ash +arm-r1+ 12)))
                (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 32)
                (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 1)
                (arm32-cmp-imm buf +arm-r12+ 0 0)
                (bc +arm-cc-ne+ inv))
              (imm +arm-r12+ 1024)
              (arm32-mov-imm buf +arm-r7+ 0 0)
              (let ((z (lbl)))
                (here z)
                (arm32-str buf +arm-r7+ +arm-r0+ 0)
                (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
                (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 1)
                (arm32-cmp-imm buf +arm-r12+ 0 0)
                (bc +arm-cc-ne+ z))
              (arm32-ldr buf +arm-r7+ +arm-r6+ 128)
              (arm32-add-imm buf +arm-r7+ +arm-r7+ 0 1)
              (arm32-str buf +arm-r7+ +arm-r6+ 128)                       ; demand-zero pages
              (sample-unmask)
              (w #xE8BD50FF)                     ; LDMFD sp!, {r0-r7, r12, lr}
              (w #xE1B0F00E)                     ; MOVS pc, lr
              (here second))
            (desc +arm-r1+)
            (arm32-ldr buf +arm-r2+ +arm-r1+ 4)
            (imm +arm-r3+ +arm32-cl-load-va+)
            (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)                 ; the head's end
            (arm32-cmp buf +arm-r0+ +arm-r2+)
            (bc +arm-cc-cc+ (bad-why 2))
            (arm32-ldr buf +arm-r3+ +arm-r1+ 8)                        ; the code's end
            (arm32-cmp buf +arm-r0+ +arm-r3+)
            (bc +arm-cc-cs+ (bad-why 3))
            (imm +arm-r3+ +arm32-cl-load-va+)
            (arm32-sub buf +arm-r4+ +arm-r0+ +arm-r3+)
            (arm32-lsr-imm buf +arm-r4+ +arm-r4+ 13)                   ; r4 = the page
            ;; SOFT FAULT: the page is in a frame the clock hand soft-unmapped (its owner word's
            ;; bit 31) and is wanted again -- map it back, no decoding
            (let ((scan (lbl)) (hard (lbl)))
              (imm +arm-r12+ (+ +arm32-vectors-va+ #x400))
              (arm32-ldr buf +arm-r1+ +arm-r6+ 76)
              (arm32-mov-imm buf +arm-r5+ 0 0)
              (arm32-orr-imm buf +arm-r7+ +arm-r4+ 1 2)                ; the page | #x80000000
              (here scan)
              (arm32-cmp buf +arm-r5+ +arm-r1+)
              (bc +arm-cc-cs+ hard)
              (ldr-reg +arm-r2+ +arm-r12+ +arm-r5+ 2)
              (arm32-cmp buf +arm-r2+ +arm-r7+)
              (let ((next (lbl)))
                (bc +arm-cc-ne+ next)
                (ldr-reg +arm-r4+ +arm-r12+ +arm-r5+ 2 t)              ; mapped again
                (arm32-ldr buf +arm-r1+ +arm-r6+ 72)
                (arm32-dp-reg buf +arm-dp-add+ +arm-r1+ +arm-r1+ +arm-r5+
                              :shift-type +arm-shift-lsl+ :shift-amt 13)
                (arm32-lsr-imm buf +arm-r0+ +arm-r0+ 13)
                (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 13)
                (entry-va +arm-r0+)
                (imm +arm-r7+ (arm32-cl-small-page))
                (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r7+)
                (arm32-str buf +arm-r1+ +arm-r12+ 0)
                (arm32-add-imm buf +arm-r1+ +arm-r1+ 10 1)
                (arm32-str buf +arm-r1+ +arm-r12+ 4)
                (arm32-mov-imm buf +arm-r7+ 0 0)
                (w (logior #xEE070F9A (ash +arm-r7+ 12)))              ; drain the write buffer
                (tlb-inv +arm-r0+)              ; TLB: the page's entries
                (arm32-add-imm buf +arm-r0+ +arm-r0+ 10 1)
                (tlb-inv +arm-r0+)
                (arm32-ldr buf +arm-r7+ +arm-r6+ 132)
                (arm32-add-imm buf +arm-r7+ +arm-r7+ 0 1)
                (arm32-str buf +arm-r7+ +arm-r6+ 132)                   ; soft faults
                (sample-unmask)
                (w #xE8BD50FF)                   ; LDMFD sp!, {r0-r7, r12, lr}
                (w #xE1B0F00E)                   ; MOVS pc, lr
                (here next))
              (arm32-add-imm buf +arm-r5+ +arm-r5+ 0 1)
              (arm32-b buf scan)
              (here hard))
            ;; HARD FAULT: the page's stream
            (desc +arm-r1+)
            (arm32-ldr buf +arm-r5+ +arm-r1+ 12)                       ; the index's offset
            (if lz4
                (arm32-ldr buf +arm-r3+ +arm-r6+ 140)                  ; offsets from the blob
                (imm +arm-r3+ +arm32-flash-va+))
            (arm32-add buf +arm-r5+ +arm-r5+ +arm-r3+)
            (arm32-dp-reg buf +arm-dp-add+ +arm-r5+ +arm-r5+ +arm-r4+
                          :shift-type +arm-shift-lsl+ :shift-amt 2)
            (arm32-ldr buf +arm-r2+ +arm-r5+ 0)                        ; the stream's offset
            (arm32-ldr buf +arm-r3+ +arm-r5+ 4)
            (arm32-dp-reg buf +arm-dp-sub+ +arm-r3+ +arm-r3+ +arm-r2+ :s 1) ; its length
            (bc +arm-cc-eq+ (bad-why 4))                                       ; a page not there
            ;; the frame, by CLOCK: the hand takes a frame that is free or soft-unmapped (not
            ;; touched since the hand last passed); a mapped one it soft-unmaps -- entries gone,
            ;; TLB and data-cache lines invalidated, bit 31 set -- and passes over
            (let ((hand (lbl)) (take (lbl)))
              (here hand)
              (arm32-ldr buf +arm-r5+ +arm-r6+ 80)
              (arm32-ldr buf +arm-r12+ +arm-r6+ 76)
              (arm32-add-imm buf +arm-r1+ +arm-r5+ 0 1)
              (arm32-cmp buf +arm-r1+ +arm-r12+)
              (arm32-mov-imm-cond buf +arm-cc-cs+ +arm-r1+ 0 0)
              (arm32-str buf +arm-r1+ +arm-r6+ 80)
              (imm +arm-r12+ (+ +arm32-vectors-va+ #x400))
              (ldr-reg +arm-r7+ +arm-r12+ +arm-r5+ 2)                  ; its page
              (w #xE3770001)                     ; CMN r7, #1: free?
              (bc +arm-cc-eq+ take)
              (w #xE3170102)                     ; TST r7, #0x80000000: soft-unmapped?
              (bc +arm-cc-ne+ take)
              (arm32-orr-imm buf +arm-r1+ +arm-r7+ 1 2)
              (ldr-reg +arm-r1+ +arm-r12+ +arm-r5+ 2 t)                ; now soft-unmapped
              (arm32-lsl-imm buf +arm-r1+ +arm-r7+ 13)
              (imm +arm-r12+ +arm32-cl-load-va+)
              (arm32-add buf +arm-r1+ +arm-r1+ +arm-r12+)              ; r1 = its VA
              (entry-va +arm-r1+)
              (arm32-mov-imm buf +arm-r7+ 0 0)
              (arm32-str buf +arm-r7+ +arm-r12+ 0)
              (arm32-str buf +arm-r7+ +arm-r12+ 4)
              (tlb-inv +arm-r1+)                ; TLB: r1's entry
              (arm32-add-imm buf +arm-r7+ +arm-r1+ 10 1)
              (tlb-inv +arm-r7+)                ; and r1 + 4 KB's
              ;; its data-cache lines (read-only code: none dirty): 256 x 32 bytes
              (imm +arm-r12+ 256)
              (here dinv)
              (w (logior #xEE070F36 (ash +arm-r1+ 12)))
              (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 32)
              (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 1)
              (arm32-cmp-imm buf +arm-r12+ 0 0)
              (bc +arm-cc-ne+ dinv)
              (arm32-b buf hand)
              (here take)
              (imm +arm-r12+ (+ +arm32-vectors-va+ #x400))
              (ldr-reg +arm-r4+ +arm-r12+ +arm-r5+ 2 t))               ; the frame's new page
            (here fresh)
            (if lz4
                (progn
                  ;; LZ4 (:PAGED :LZ4): the frame mapped at the page first, then the stream decoded
                  ;; there (r2 its offset from the blob, r3 its length), checked for 8 KB, and its
                  ;; lines cleaned out of the data cache before anything fetches from it
                  (arm32-ldr buf +arm-r1+ +arm-r6+ 72)
                  (arm32-dp-reg buf +arm-dp-add+ +arm-r1+ +arm-r1+ +arm-r5+
                                :shift-type +arm-shift-lsl+ :shift-amt 13)
                  (round-down +arm-r0+ 13)
                  (entry-va +arm-r0+)
                  (imm +arm-r7+ (arm32-cl-small-page))
                  (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r7+)
                  (arm32-str buf +arm-r1+ +arm-r12+ 0)
                  (arm32-add-imm buf +arm-r1+ +arm-r1+ 10 1)
                  (arm32-str buf +arm-r1+ +arm-r12+ 4)
                  (arm32-mov-imm buf +arm-r7+ 0 0)
                  (w (logior #xEE070F9A (ash +arm-r7+ 12)))            ; drain the write buffer
                  (tlb-inv +arm-r0+)
                  (arm32-add-imm buf +arm-r7+ +arm-r0+ 10 1)
                  (tlb-inv +arm-r7+)
                  (arm32-ldr buf +arm-r7+ +arm-r6+ 140)
                  (arm32-add buf +arm-r2+ +arm-r2+ +arm-r7+)
                  (arm32-mov buf +arm-r1+ +arm-r0+)
                  (dolist (x (arm32-lz4-decoder-words)) (w x))
                  (arm32-sub buf +arm-r1+ +arm-r1+ +arm-r0+)
                  (imm +arm-r7+ +arm32-page-bytes+)
                  (arm32-cmp buf +arm-r1+ +arm-r7+)
                  (bc +arm-cc-ne+ (bad-why 5))                                 ; not a page's bytes
                  ;; the page's patched call pads: (NEXT PAD WORD WORD) from +180 or +184
                  (let ((next (lbl)) (skip (lbl)) (done (lbl)))
                    (arm32-ldr buf +arm-r1+ +arm-r6+ 188)
                    (arm32-add buf +arm-r1+ +arm-r1+ +arm-r6+)
                    (arm32-ldr buf +arm-r1+ +arm-r1+ 180)
                    (here next)
                    (arm32-cmp-imm buf +arm-r1+ 0 0)
                    (bc +arm-cc-eq+ done)
                    (arm32-ldr buf +arm-r2+ +arm-r1+ 4)
                    (arm32-sub buf +arm-r3+ +arm-r2+ +arm-r0+)
                    (arm32-cmp buf +arm-r3+ +arm-r7+)                  ; r7: a page's bytes
                    (bc +arm-cc-cs+ skip)
                    (arm32-ldr buf +arm-r12+ +arm-r1+ 8)
                    (arm32-str buf +arm-r12+ +arm-r2+ 0)
                    (arm32-ldr buf +arm-r12+ +arm-r1+ 12)
                    (arm32-str buf +arm-r12+ +arm-r2+ 4)
                    (here skip)
                    (arm32-ldr buf +arm-r1+ +arm-r1+ 0)
                    (arm32-b buf next)
                    (here done))
                  (arm32-mov buf +arm-r1+ +arm-r0+)
                  (imm +arm-r12+ 256)
                  (let ((top (lbl)))
                    (here top)
                    (w (logior #xEE070F3A (ash +arm-r1+ 12)))          ; clean the D line
                    (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 32)
                    (arm32-sub-imm buf +arm-r12+ +arm-r12+ 0 1)
                    (arm32-cmp-imm buf +arm-r12+ 0 0)
                    (bc +arm-cc-ne+ top))
                  (arm32-mov-imm buf +arm-r7+ 0 0)
                  (w (logior #xEE070F9A (ash +arm-r7+ 12)))            ; drain the write buffer
                  (w (logior #xEE070F15 (ash +arm-r7+ 12))))           ; invalidate I-cache, BTB
                (progn
                  ;; decode the stream into the frame: r1 = the frame's PA
                  (arm32-ldr buf +arm-r1+ +arm-r6+ 72)
                  (arm32-dp-reg buf +arm-dp-add+ +arm-r1+ +arm-r1+ +arm-r5+
                                :shift-type +arm-shift-lsl+ :shift-amt 13)
                  (imm +arm-r12+ +arm32-lzma-va+)
                  (imm +arm-r7+ #x1F00)
                  (arm32-str buf +arm-r7+ +arm-r12+ 8)                       ; clear its status
                  (imm +arm-r7+ #x10000000)
                  (arm32-add buf +arm-r7+ +arm-r7+ +arm-r2+)
                  (arm32-str buf +arm-r7+ +arm-r12+ #x0C)                    ; source (PA)
                  (arm32-str buf +arm-r1+ +arm-r12+ #x10)                    ; destination (PA)
                  (arm32-str buf +arm-r3+ +arm-r12+ #x14)                    ; source length
                  (imm +arm-r7+ +arm32-page-bytes+)
                  (arm32-str buf +arm-r7+ +arm-r12+ #x18)                    ; destination length
                  (arm32-mov-imm buf +arm-r7+ 0 1)
                  (arm32-str buf +arm-r7+ +arm-r12+ 0)                       ; start
                  (here poll)
                  (arm32-ldr buf +arm-r7+ +arm-r12+ 8)
                  (arm32-lsr-imm buf +arm-r7+ +arm-r7+ 24)
                  (arm32-and-imm buf +arm-r7+ +arm-r7+ 0 #x1F)
                  (arm32-cmp-imm buf +arm-r7+ 0 0)
                  (bc +arm-cc-eq+ poll)
                  (arm32-cmp-imm buf +arm-r7+ 0 1)
                  (bc +arm-cc-ne+ (bad-why 6))                                       ; an error bit
                  ;; map the page: r0 = its VA (the fault's, down to 8 KB)
                  (arm32-lsr-imm buf +arm-r0+ +arm-r0+ 13)
                  (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 13)
                  (entry-va +arm-r0+)
                  (imm +arm-r7+ (arm32-cl-small-page))
                  (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r7+)
                  (arm32-str buf +arm-r1+ +arm-r12+ 0)
                  (arm32-add-imm buf +arm-r1+ +arm-r1+ 10 1)
                  (arm32-str buf +arm-r1+ +arm-r12+ 4)
                  (arm32-mov-imm buf +arm-r7+ 0 0)
                  (w (logior #xEE070F9A (ash +arm-r7+ 12)))                  ; drain the write buffer
                  (w (logior #xEE070F15 (ash +arm-r7+ 12)))                  ; invalidate the I-cache
                  (tlb-inv +arm-r0+)                  ; TLB: the page's entries
                  (arm32-add-imm buf +arm-r0+ +arm-r0+ 10 1)
                  (tlb-inv +arm-r0+)))
            (arm32-ldr buf +arm-r7+ +arm-r6+ 88)
            (arm32-add-imm buf +arm-r7+ +arm-r7+ 0 1)
            (arm32-str buf +arm-r7+ +arm-r6+ 88)                       ; faults
            (sample-unmask)
            (w #xE8BD50FF)                     ; LDMFD sp!, {r0-r7, r12, lr}
            (w #xE1B0F00E)                     ; MOVS pc, lr: back, the CPSR from the SPSR
            ;; ---- fatal: an abort outside the code range, or an undefined instruction
            (here pager-undef)
            (w #xE24EE004)
            (w #xE92D50FF)
            (arm32-mov-imm buf +arm-r10+ 0 #x11)
            (arm32-mov buf +arm-r0+ +arm-lr+)
            (arm32-emit-pcrel-addr buf +arm-r1+ msg-undef)
            (arm32-b buf die)
            (loop for (n . l) in whys
                  do (here l) (arm32-mov-imm buf +arm-r10+ 0 n) (arm32-b buf bad))
            (here bad)
            (arm32-emit-pcrel-addr buf +arm-r1+ msg-abort)
            (here die)
            ;; the message, r0, then " " and the faulting pc; then stop
            (arm32-bl buf puts)
            (arm32-bl buf hex)
            (imm +arm-r2+ uart)
            (arm32-mov-imm buf +arm-r1+ 0 32)
            (arm32-str buf +arm-r1+ +arm-r2+ (arm32-uart-tx-off))
            (arm32-ldr buf +arm-r0+ +arm-sp+ 36)                       ; the saved lr
            (arm32-bl buf hex)
            (imm +arm-r2+ uart)
            (arm32-mov-imm buf +arm-r1+ 0 10)
            (arm32-str buf +arm-r1+ +arm-r2+ (arm32-uart-tx-off))
            (arm32-ldr buf +arm-r9+ +arm-sp+ 36)
            (arm32-b buf show)
            ;; the other vectors (reset, SWI, reserved, IRQ, FIQ): r10 = #x10 + the vector
            (loop for l in vec-entries for k in '(0 2 5 6 7)
                  do (here l)
                     (if (and fb (= k 7))
                         (if rx
                             (let ((stray (lbl)) (smp (lbl)))
                               (emit-rx-drain stray)
                               (here stray)
                               (emit-stray-fiq smp)
                               (here smp)
                               (emit-sampler))
                             (emit-sampler))
                         (progn (arm32-mov buf +arm-r9+ +arm-lr+)
                                (arm32-mov-imm buf +arm-r10+ 0 (+ #x10 k))
                                (arm32-b buf show))))
            ;; SHOW: the fatal state on the screen (a :FATAL-FB board: 320 x 16-bit pixels), as
            ;; rows of 8 hex digits, for a photo: r10 (why:
            ;; 1 out of demand-zero pages, 2/3 below/beyond the paged code, 4 a page not there,
            ;; 5 a stream not a page long, 6 an error bit, #x11 an undefined instruction, #x10+n
            ;; vector n), r9 (the pc), FAR, FSR, SPSR, CPSR, the faults (+88).  Then stop.
            (here show)
            (when fb
              (w #xE14FB000)                                           ; MRS r11, SPSR
              (imm +arm-r1+ (+ fb (* 8 640)))
              (arm32-mov buf +arm-r0+ +arm-r10+) (arm32-bl buf row)
              (arm32-mov buf +arm-r0+ +arm-r9+) (arm32-bl buf row)
              (w #xEE160F10) (arm32-bl buf row)                        ; FAR
              (w #xEE150F10) (arm32-bl buf row)                        ; FSR
              (arm32-mov buf +arm-r0+ +arm-r11+) (arm32-bl buf row)
              (w #xE10F0000) (arm32-bl buf row)                        ; CPSR
              (imm +arm-r0+ (+ +arm32-cl-vars-va+ 88))
              (arm32-ldr buf +arm-r0+ +arm-r0+ 0) (arm32-bl buf row)
              ;; out of the data cache to the screen
              (imm +arm-r0+ fb)
              (let ((top (lbl)))
                (here top)
                (w #xEE070F3A)                                         ; MCR c7,c10,1: clean r0's line
                (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 32)
                (arm32-cmp buf +arm-r0+ +arm-r1+)
                (bc +arm-cc-cc+ top))
              (arm32-mov-imm buf +arm-r0+ 0 0)
              (w #xEE070F9A))                                          ; drain the write buffer
            (here pager-hang)
            (arm32-b buf pager-hang)
;; row: r0 as 8 hex digits (a 5x7 font at 3x: 18 x 24 pixels each) from x 8 of the
            ;; 24 lines at r1, then r1 = 24 lines on; clobbers r2-r8, r12
            (when fb
              (let ((gyl (lbl)) (rep (lbl)) (digit (lbl)) (px (lbl)) (font (lbl)))
                (here row)
                (arm32-mov-imm buf +arm-r2+ 0 0)                       ; r2 = the glyph row, 0..7
                (arm32-add-imm buf +arm-r5+ +arm-r1+ 0 16)            ; r5 = the pixel, x 8
                (here gyl)
                (arm32-mov-imm buf +arm-r12+ 0 0)                      ; each glyph row 3 lines
                (here rep)
                (arm32-mov buf +arm-r4+ +arm-r0+)
                (arm32-mov-imm buf +arm-r3+ 0 8)
                (here digit)
                (arm32-lsr-imm buf +arm-r7+ +arm-r4+ 28)
                (arm32-lsl-imm buf +arm-r7+ +arm-r7+ 3)
                (arm32-add buf +arm-r7+ +arm-r7+ +arm-r2+)
                (arm32-emit-pcrel-addr buf +arm-r6+ font)
                (w #xE7D66007)                                         ; LDRB r6, [r6, r7]
                (arm32-mov-imm buf +arm-r8+ 0 6)                       ; 5 columns and a gap
                (here px)
                (w #xE3160010)                                         ; TST r6, #x10
                (w #x13A07000)                                         ; MOVNE r7, #0: ink
                (w #x03E07000)                                         ; MVNEQ r7, #0: paper
                (w #xE0C570B2) (w #xE0C570B2) (w #xE0C570B2)          ; STRH r7, [r5], #2 x 3
                (arm32-lsl-imm buf +arm-r6+ +arm-r6+ 1)
                (arm32-sub-imm buf +arm-r8+ +arm-r8+ 0 1)
                (arm32-cmp-imm buf +arm-r8+ 0 0)
                (bc +arm-cc-ne+ px)
                (arm32-lsl-imm buf +arm-r4+ +arm-r4+ 4)
                (arm32-sub-imm buf +arm-r3+ +arm-r3+ 0 1)
                (arm32-cmp-imm buf +arm-r3+ 0 0)
                (bc +arm-cc-ne+ digit)
                (imm +arm-r8+ (- 640 288))                             ; to the next line
                (arm32-add buf +arm-r5+ +arm-r5+ +arm-r8+)
                (arm32-add-imm buf +arm-r12+ +arm-r12+ 0 1)
                (arm32-cmp-imm buf +arm-r12+ 0 3)
                (bc +arm-cc-ne+ rep)
                (arm32-add-imm buf +arm-r2+ +arm-r2+ 0 1)
                (arm32-cmp-imm buf +arm-r2+ 0 8)
                (bc +arm-cc-ne+ gyl)
                (imm +arm-r2+ (* 24 640))
                (arm32-add buf +arm-r1+ +arm-r1+ +arm-r2+)
                (arm32-bx buf +arm-lr+)
                ;; 0-F, 7 rows of 5 bits (bit 4 the left) and a blank eighth
                (here font)
                (w #x1513110E)
                (w #x000E1119)
                (w #x04040C04)
                (w #x000E0404)
                (w #x0201110E)
                (w #x001F0804)
                (w #x0204021F)
                (w #x000E1101)
                (w #x120A0602)
                (w #x0002021F)
                (w #x011E101F)
                (w #x000E1101)
                (w #x1E100806)
                (w #x000E1111)
                (w #x0402011F)
                (w #x00080808)
                (w #x0E11110E)
                (w #x000E1111)
                (w #x0F11110E)
                (w #x000C0201)
                (w #x1F11110E)
                (w #x00111111)
                (w #x1E11111E)
                (w #x001E1111)
                (w #x1010110E)
                (w #x000E1110)
                (w #x1111121C)
                (w #x001C1211)
                (w #x1E10101F)
                (w #x001F1010)
                (w #x1E10101F)
                (w #x00101010)))
            ;; puts: r1 = a NUL-terminated string; clobbers r1-r3
            (here puts)
            (imm +arm-r2+ uart)
            (let ((top (lbl)) (end (lbl)))
              (here top)
              (arm32-mem buf +arm-r3+ +arm-r1+ 1 :load t :byte t :post t)
              (arm32-cmp-imm buf +arm-r3+ 0 0)
              (bc +arm-cc-eq+ end)
              (arm32-str buf +arm-r3+ +arm-r2+ (arm32-uart-tx-off))
              (arm32-b buf top)
              (here end)
              (arm32-bx buf +arm-lr+))
            ;; hex: r0 as 8 hex digits; clobbers r0-r4
            (here hex)
            (imm +arm-r2+ uart)
            (arm32-mov-imm buf +arm-r4+ 0 8)
            (let ((top (lbl)))
              (here top)
              (arm32-lsr-imm buf +arm-r1+ +arm-r0+ 28)
              (arm32-cmp-imm buf +arm-r1+ 0 10)
              (arm32-add-imm buf +arm-r1+ +arm-r1+ 0 48)
              (w #x22811007)                   ; ADDCS r1, r1, #7: A..F
              (arm32-str buf +arm-r1+ +arm-r2+ (arm32-uart-tx-off))
              (arm32-lsl-imm buf +arm-r0+ +arm-r0+ 4)
              (arm32-sub-imm buf +arm-r4+ +arm-r4+ 0 1)
              (arm32-cmp-imm buf +arm-r4+ 0 0)
              (bc +arm-cc-ne+ top)
              (arm32-bx buf +arm-lr+))
            (string-data msg-abort "MODUS: abort outside the paged code, at")
            (string-data msg-undef "MODUS: undefined instruction at"))))

      ;; =================================================================
      (here skip)
      ;; ---- 00. out of HYP, into SVC.  QEMU enters some boards' kernels at EL2 (mcimx6ul-evk
      ;;      does: PSR mode #x1A), where the MMU this stub programs -- the PL1 regime -- does
      ;;      nothing, and the jump to the image's VA lands on nothing.  A bootloader that hands
      ;;      over in SVC (Linux's convention, and the Kindle's) skips this.  ARMv7 boards only.
      (when v7
        (let ((svc (lbl)))
          (w #xE10F0000)                 ; MRS r0, CPSR
          (w #xE200101F)                 ; AND r1, r0, #0x1F
          (w #xE351001A)                 ; CMP r1, #0x1A          HYP?
          (bc +arm-cc-ne+ svc)
          (w #xE3C0001F)                 ; BIC r0, r0, #0x1F
          (w #xE38000D3)                 ; ORR r0, r0, #0xD3      SVC, IRQ and FIQ masked
          (w #xE16FF000)                 ; MSR SPSR_cxsf, r0      (SPSR_hyp: we are in HYP;
                                         ;  the banked form is UNDEFINED from HYP itself)
          (w #xE28FE004)                 ; ADD lr, pc, #4         -> past the ERET
          (w #xE12EF30E)                 ; MSR ELR_hyp, lr
          (w #xE160006E)                 ; ERET
          (here svc)))
      (arm32-mov buf +arm-r11+ +arm-r2+)                         ; the DTB
      ;; :BOOT-MARKS (:PXA-LCD): the screen ours, first thing -- a frame at R + 15 MB (E, RAM's
      ;; top megabyte, on the 16 MB device, where the Lisp draws; under QEMU's 64 MB the Lisp
      ;; moves the screen to its own E later).  The second stage's loading screen is that frame, up
      ;; already: then it stays.  Else the controller stopped (DIS, then LCSR.LDD, or a timeout if it
      ;; was off), its descriptor at E + #x32000, Linux's mode (the Lisp's IPHONE-LCD-INIT), filled
      ;; with the desk's paper
      (when (eq (arm32-cl-board :boot-marks) :pxa-lcd)
        (let ((wait (lbl)) (off (lbl)) (ours (lbl)) (cold (lbl)))
          (imm +arm-r12+ vars)
          (dotimes (i 4) (arm32-str buf i +arm-r12+ (+ 240 (* 4 i))))
          (imm +arm-r1+ #x44000000)
          (arm32-ldr buf +arm-r0+ +arm-r1+ 0)
          (arm32-mov-imm buf +arm-r3+ 0 1)
          (arm32-tst buf +arm-r0+ +arm-r3+)                           ; LCCR0 ENB
          (bc +arm-cc-eq+ cold)
          (arm32-ldr buf +arm-r2+ +arm-r1+ #x204)                     ; FSADR0: the frame shown
          (imm +arm-r3+ (+ R #xF00000))
          (arm32-cmp buf +arm-r2+ +arm-r3+)
          (bc +arm-cc-eq+ ours)
          (here cold)
          (arm32-orr-imm buf +arm-r0+ +arm-r0+ 11 1)                  ; DIS (#x400)
          (arm32-str buf +arm-r0+ +arm-r1+ 0)
          (imm +arm-r2+ #x200000)
          (arm32-mov-imm buf +arm-r3+ 0 1)
          (here wait)
          (arm32-ldr buf +arm-r0+ +arm-r1+ #x38)                      ; LCSR
          (arm32-tst buf +arm-r0+ +arm-r3+)                           ; LDD
          (bc +arm-cc-ne+ off)
          (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 1)
          (arm32-cmp-imm buf +arm-r2+ 0 0)
          (bc +arm-cc-ne+ wait)
          (here off)
          (arm32-mov-imm buf +arm-r0+ 0 0)
          (arm32-str buf +arm-r0+ +arm-r1+ 0)                         ; LCCR0: off
          (imm +arm-r0+ #xFFF)
          (arm32-str buf +arm-r0+ +arm-r1+ #x38)                      ; LCSR: its sticky bits
          (imm +arm-r0+ (+ R #xF00000))
          (fill-words #xF7F5F0 (/ (* 320 320 2) 4))
          (imm +arm-r1+ #x44000000)
          (imm +arm-r0+ (+ R #xF00000))
          (imm +arm-r3+ #x32000)
          (arm32-add buf +arm-r2+ +arm-r0+ +arm-r3+)
          (arm32-str buf +arm-r2+ +arm-r2+ 0)                         ; FDADR: itself
          (arm32-str buf +arm-r0+ +arm-r2+ 4)                         ; FSADR: the frame
          (arm32-mov-imm buf +arm-r3+ 0 0)
          (arm32-str buf +arm-r3+ +arm-r2+ 8)                         ; FIDR
          (imm +arm-r3+ (* 320 320 2))
          (arm32-str buf +arm-r3+ +arm-r2+ 12)                        ; LDCMD
          (imm +arm-r3+ #x1B060D3F) (arm32-str buf +arm-r3+ +arm-r1+ 4)
          (imm +arm-r3+ #x0705013F) (arm32-str buf +arm-r3+ +arm-r1+ 8)
          (imm +arm-r3+ #x04700007) (arm32-str buf +arm-r3+ +arm-r1+ 12)
          (arm32-str buf +arm-r2+ +arm-r1+ #x200)                     ; FDADR0
          (imm +arm-r3+ #x003008F9) (arm32-str buf +arm-r3+ +arm-r1+ 0) ; LCCR0: on
          (here ours)
          (dotimes (i 4) (arm32-ldr buf i +arm-r12+ (+ 240 (* 4 i))))))
      (boot-mark 0 #xC8C4BA :pa)                                     ; the stub runs
      ;; ---- 0. an i.MX UART on, if nothing before us turned it on (QEMU's is off out of reset;
      ;;      a bootloader's stays as it set it, baud and all): UCR1.UARTEN, UCR2's TXEN RXEN SRST
      (when (eq (arm32-cl-board :uart) :imx)
        (imm +arm-r1+ (arm32-cl-board :uart-pa))
        (arm32-ldr buf +arm-r0+ +arm-r1+ #x80)
        (arm32-orr-imm buf +arm-r0+ +arm-r0+ 0 1)
        (arm32-str buf +arm-r0+ +arm-r1+ #x80)
        (arm32-ldr buf +arm-r0+ +arm-r1+ #x84)
        (arm32-orr-imm buf +arm-r0+ +arm-r0+ 0 #x27)              ; SRST RXEN TXEN, WS (8 bits)
        (arm32-str buf +arm-r0+ +arm-r1+ #x84))
      ;; ---- 0. ... a PXA UART on: its clock (CKEN bit 6, FFUART), 115200 (DLL 8), IER.UUE (the
      ;;      unit enable), LCR 8N1.  Palm OS leaves FFUART's clock off: its LSR never says the
      ;;      transmitter has room, and the first byte the Lisp writes waits for ever (QEMU's is
      ;;      always ready)
      (when (eq (arm32-cl-board :uart) :pxa)
        (imm +arm-r1+ #x41300004)                                 ; CKEN
        (arm32-ldr buf +arm-r0+ +arm-r1+ 0)
        (arm32-orr-imm buf +arm-r0+ +arm-r0+ 0 #x40)
        (arm32-str buf +arm-r0+ +arm-r1+ 0)
        (imm +arm-r1+ (arm32-cl-board :uart-pa))
        (arm32-mov-imm buf +arm-r0+ 0 #x83)
        (arm32-str buf +arm-r0+ +arm-r1+ #x0C)                    ; LCR: DLAB, 8 bits
        (arm32-mov-imm buf +arm-r0+ 0 8)
        (arm32-str buf +arm-r0+ +arm-r1+ #x00)                    ; DLL: 14.7456 MHz / 16 / 8
        (arm32-mov-imm buf +arm-r0+ 0 0)
        (arm32-str buf +arm-r0+ +arm-r1+ #x04)                    ; DLH
        (arm32-mov-imm buf +arm-r0+ 0 3)
        (arm32-str buf +arm-r0+ +arm-r1+ #x0C)                    ; LCR: 8 bits, no parity
        (arm32-mov-imm buf +arm-r0+ 0 #x40)
        (arm32-str buf +arm-r0+ +arm-r1+ #x04))                   ; IER: UUE, no interrupts
      ;; ---- 0'. an i.MX GPT as the clock (:CLOCK (:GPT PA HZ)): its CCM gates open (CCGR1,
      ;;      gpt1_bus bits 21:20 and gpt1_serial 23:22: clk-imx6sll.c), then counting the 32 kHz
      ;;      reference (CKIL, CLKSRC 4) prescaled to HZ, free-running, on in WAIT and STOP -- before
      ;;      anything reads the time.  One word access each (the GPT takes a half-word write as a
      ;;      whole one).
      (let ((c (arm32-cl-board :clock)))
        (when (and (consp c) (eq (first c) :gpt))
          (imm +arm-r1+ #x020C406C)                                ; CCM_CCGR1
          (arm32-ldr buf +arm-r0+ +arm-r1+ 0)
          (arm32-orr-imm buf +arm-r0+ +arm-r0+ 6 #xF)                ; #x00F00000 (#xF ROR 12)
          (arm32-str buf +arm-r0+ +arm-r1+ 0)
          (imm +arm-r1+ (second c))
          (arm32-mov-imm buf +arm-r0+ 0 0)
          (arm32-str buf +arm-r0+ +arm-r1+ 0)                      ; CR: stopped
          (imm +arm-r0+ (1- (floor 32768 (third c))))
          (arm32-str buf +arm-r0+ +arm-r1+ 4)                      ; PR: 32768 / HZ
          (imm +arm-r0+ #x3F)
          (arm32-str buf +arm-r0+ +arm-r1+ 8)                      ; SR: all clear
          (imm +arm-r0+ (logior #x100 #x200 #x28 #x2))             ; CLKSRC 32k, FRR, WAIT/STOPEN, ENMOD
          (arm32-str buf +arm-r0+ +arm-r1+ 0)
          (imm +arm-r0+ (logior #x100 #x200 #x28 #x2 #x1))         ; ... EN
          (arm32-str buf +arm-r0+ +arm-r1+ 0)))
      ;; ---- 1. the VFP (off out of reset; see boot-arm32.lisp's raspi2b entry)
      ;;      ARMv7, and an ARMv6 board with one (:VFP, the iPhone's ARM1176JZF-S: VFPv2,
      ;;      every VFP instruction translate-arm32 emits); the ARMv5 boards have none,
      ;;      and their floats are soft
      (when (or v7 (arm32-cl-board :vfp))
        (w #xEE110F50)                   ; MRC p15,0,r0,c1,c0,2   CPACR
        (w #xE380060F)                   ; ORR r0,r0,#0x00F00000  cp10+cp11
        (w #xEE010F50)                   ; MCR p15,0,r0,c1,c0,2
        (if v7
            (w #xF57FF06F)               ; ISB
            (w #xEE070F95))              ; MCR p15,0,r0,c7,c5,4   flush prefetch (v6's ISB)
        (w #xE3A00101)                   ; MOV r0,#0x40000000     FPEXC.EN
        (w #xEEE80A10))                  ; VMSR FPEXC,r0
      ;; ---- 2. the RAM size, before anything overwrites the device tree ---
      (imm +arm-r8+ vars)
      ;; the core's MIDR, for MACHINE-VERSION (mvm/build-cli-common.lisp %MACHINE-TYPE-SOURCE):
      ;; readable at PL1 and in HYP, on every ARM with CP15 (the ARM710T's ID register included)
      (w #xEE100F10)                     ; MRC p15,0,r0,c0,c0,0   MIDR
      (arm32-str buf +arm-r0+ +arm-r8+ 160)
      ;; an :OSCR clock's RTC seconds and counter now (translate-arm32's trap #x0310 counts the
      ;; counter's wraps from them), read at their PAs: the MMU is still off
      (let ((c (arm32-cl-board :clock)))
        (when (and (consp c) (eq (first c) :oscr))
          (imm +arm-r1+ (fifth c))
          (imm +arm-r2+ (second c))
          (arm32-ldr buf +arm-r0+ +arm-r1+ 0)
          (arm32-ldr buf +arm-r3+ +arm-r2+ 0)
          (arm32-str buf +arm-r0+ +arm-r8+ 168)
          (arm32-str buf +arm-r3+ +arm-r8+ 172)))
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
      ;; at most 1 GB: the layout arithmetic below is signed, and 2 GB or more read as negative --
      ;; "not enough memory" (QEMU's sabrelite with -m 2560, to reach the Kindle's EPDC buffers at
      ;; #x9F000000).  A heap is 248 MB at most; the rest of RAM is the board's (its :LOW-MAPS).
      (imm +arm-r1+ #x40000000)
      (arm32-cmp buf +arm-r0+ +arm-r1+)
      (arm32-mov-cond buf +arm-cc-hi+ +arm-r0+ +arm-r1+)
      (round-down +arm-r0+ 20)                                   ; whole MB
      ;; :RAM-TOP-RESERVE: RAM's top megabytes are the board's (the Palm's frame buffer), not the
      ;; heap's -- E stops below them, and a :LOW-MAPS window at :RAM-TOP maps them at E
      (let ((rsv (arm32-cl-board :ram-top-reserve)))
        (when rsv
          (imm +arm-r1+ rsv)
          (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r1+)))
      (arm32-str buf +arm-r0+ +arm-r8+ 28)                       ; RAM bytes
      (imm +arm-r1+ R)
      (arm32-add buf +arm-r9+ +arm-r1+ +arm-r0+)                 ; r9 = E
      (arm32-str buf +arm-r9+ +arm-r8+ 0)
      (boot-mark 1 #xC8C4BA :pa)                                     ; the RAM's size
      ;; ---- 3. the layout --------------------------------------------------
      ;; the core's variables start empty (RAM is not zero on a real board)
      (arm32-mov-imm buf +arm-r0+ 0 0)
      (dolist (off '(32 36 40 44 48 52 56 140 180 188)) (arm32-str buf +arm-r0+ +arm-r8+ off))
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
      ;; THE NATIVE TIER's code area (MODUS_ARM32_JIT=1, translate-arm32
      ;; *ARM32-NATIVE-AREA*, a board's :JIT-AREA): the pool starts past it; an image (and its core)
      ;; reaching into it stops here
      ;; Where the tier may put code goes to +176 (the area's end VA, jit-arm32-native
      ;; %NARM-LIMIT): the whole area on a cold boot; from a saved core that carries code
      ;; (scripts/arm32-core.py: the trailer's last word, its length), that code and
      ;; +ARM32-NATIVE-SLACK+ more -- the core itself follows in the file, and the pool
      ;; follows the file, so a small machine keeps the rest of the area as heap
      (when (arm32-cl-native-tier-p)
        (let ((area (first *arm32-native-area*)) (cold (lbl)) (done (lbl)))
          (imm +arm-r3+ (+ area (second *arm32-native-area*)))
          (arm32-str buf +arm-r3+ +arm-r8+ 176)
          (imm +arm-r2+ (+ R area))
          (arm32-cmp buf +arm-r1+ +arm-r2+)
          (bc +arm-cc-ls+ cold)
          (imm +arm-r3+ (+ R +arm32-cl-load-va+))
          (arm32-ldr buf +arm-r2+ +arm-r3+ 4)
          (arm32-add buf +arm-r3+ +arm-r3+ +arm-r2+)
          (arm32-ldr buf +arm-r2+ +arm-r3+ -4)
          (arm32-cmp-imm buf +arm-r2+ 0 0)
          (let ((ok (lbl)))
            (bc +arm-cc-ne+ ok)
            (arm32-emit-pcrel-addr buf +arm-r0+ msg-area)
            (arm32-b buf fatal)
            (here ok))
          (imm +arm-r3+ #xFFF)
          (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)
          (round-down +arm-r2+ 12)
          (imm +arm-r3+ (+ area +arm32-native-slack+))
          (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)
          (arm32-str buf +arm-r2+ +arm-r8+ 176)
          (imm +arm-r3+ R)
          (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)
          (arm32-cmp buf +arm-r1+ +arm-r2+)
          (arm32-mov-cond buf +arm-cc-cc+ +arm-r1+ +arm-r2+)
          (arm32-b buf done)
          (here cold)
          (imm +arm-r1+ (+ R area (second *arm32-native-area*)))
          (here done)))
      ;; A NETWORK BUILD's net block (vessel kernel/net/arch-arm32-cl.lisp: rings, buffers, state)
      ;; at VA #x03800000 .. #x03C00000, RAM the devices DMA into: the pool starts past it
      (when (arm32-cl-net-p)
        (imm +arm-r2+ (+ R +arm32-net-block-end+))
        (arm32-cmp buf +arm-r1+ +arm-r2+)
        (arm32-mov-cond buf +arm-cc-cc+ +arm-r1+ +arm-r2+))
      (arm32-str buf +arm-r1+ +arm-r8+ 4)                        ; pool
      ;; A PAGED IMAGE (the packer's descriptor in flash): the page cache's frames come first,
      ;; from the pool; +84 says paging is on, +88 counts faults, +92 the page-table window
      (when paged
        (let ((no (lbl)))
          (arm32-mov-imm buf +arm-r0+ 0 0)
          (dolist (off '(72 76 80 84 88 128 132)) (arm32-str buf +arm-r0+ +arm-r8+ off))
          (if lz4
              ;; :PAGED :LZ4: the blob from the 4 KB past what word 1 says; +136 its descriptor's PA
              (progn
                (imm +arm-r5+ (+ R +arm32-cl-load-va+))
                (arm32-ldr buf +arm-r6+ +arm-r5+ 4)
                (arm32-add buf +arm-r5+ +arm-r5+ +arm-r6+)
                (imm +arm-r6+ #xFFF)
                (arm32-add buf +arm-r5+ +arm-r5+ +arm-r6+)
                (round-down +arm-r5+ 12)
                (arm32-add-imm buf +arm-r5+ +arm-r5+ 12 2)           ; + #x200
                (arm32-str buf +arm-r5+ +arm-r8+ 136))
              (imm +arm-r5+ +arm32-paged-desc-pa+))
          (arm32-ldr buf +arm-r6+ +arm-r5+ 0)
          (imm +arm-r7+ #x4741504D)                              ; "MPAG"
          (arm32-cmp buf +arm-r6+ +arm-r7+)
          (bc +arm-cc-ne+ no)
          (when lz4
            ;; the pool past the blob (+#x44: its bytes), which must end below E; +140 its VA,
            ;; at +ARM32-FLASH-VA+ plus its offset in its first megabyte
            (arm32-ldr buf +arm-r6+ +arm-r5+ #x44)
            (arm32-add buf +arm-r6+ +arm-r6+ +arm-r5+)
            (imm +arm-r7+ (- #xFFF #x200))
            (arm32-add buf +arm-r6+ +arm-r6+ +arm-r7+)
            (round-down +arm-r6+ 12)
            (when (arm32-cl-native-tier-p)
              ;; THE NATIVE TIER, paged: the area is not RAM at its VA (the code range's pages
              ;; come and go below it), so the stub maps it: the core's native code -- the
              ;; packer's, after the blob, its length the core trailer's last word -- in place,
              ;; then +ARM32-NATIVE-SLACK+ of RAM right after it (+144 the PA of both, +148 the
              ;; code's bytes to 4 KB); +176 the end of that.  The pool from there, not past the
              ;; whole area -- the slack counted here, before the heap is sized from the pool.
              (imm +arm-r3+ (+ R +arm32-cl-load-va+))
              (arm32-ldr buf +arm-r2+ +arm-r3+ 4)
              (arm32-add buf +arm-r3+ +arm-r3+ +arm-r2+)
              (arm32-ldr buf +arm-r2+ +arm-r3+ -4)                 ; the code's bytes
              (imm +arm-r3+ #xFFF)
              (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)
              (round-down +arm-r2+ 12)
              (arm32-str buf +arm-r6+ +arm-r8+ 144)
              ;; the descriptor's word 5, when not 0: the packer made the code's pages paged
              ;; ones, that many bytes (8 KB pages), so nothing is mapped in place (+144 0) and
              ;; the file holds none of it; the slack follows them
              (let ((in-file (lbl)) (both (lbl)))
                (arm32-ldr buf +arm-r3+ +arm-r5+ 20)
                (arm32-cmp-imm buf +arm-r3+ 0 0)
                (bc +arm-cc-eq+ in-file)
                (arm32-mov buf +arm-r2+ +arm-r3+)
                (arm32-b buf both)
                (here in-file)
                (arm32-add buf +arm-r6+ +arm-r6+ +arm-r2+)
                (here both))
              (arm32-str buf +arm-r2+ +arm-r8+ 148)
              (imm +arm-r3+ (+ (first *arm32-native-area*) +arm32-native-slack+))
              (arm32-add buf +arm-r3+ +arm-r3+ +arm-r2+)
              (arm32-str buf +arm-r3+ +arm-r8+ 176)
              (imm +arm-r3+ +arm32-native-slack+)
              (arm32-add buf +arm-r6+ +arm-r6+ +arm-r3+)
              (arm32-mov buf +arm-r1+ +arm-r6+))
            (arm32-cmp buf +arm-r6+ +arm-r9+)
            (let ((ok (lbl)))
              (bc +arm-cc-ls+ ok)
              (arm32-emit-pcrel-addr buf +arm-r0+ msg-nomem)
              (arm32-b buf fatal)
              (here ok))
            (arm32-cmp buf +arm-r1+ +arm-r6+)
            (arm32-mov-cond buf +arm-cc-cc+ +arm-r1+ +arm-r6+)
            (arm32-sub-imm buf +arm-r6+ +arm-r5+ 12 2)
            (arm32-lsl-imm buf +arm-r6+ +arm-r6+ 12)
            (arm32-lsr-imm buf +arm-r6+ +arm-r6+ 12)
            (imm +arm-r7+ +arm32-flash-va+)
            (arm32-add buf +arm-r6+ +arm-r6+ +arm-r7+)
            (arm32-str buf +arm-r6+ +arm-r8+ 140))
          (arm32-str buf +arm-r1+ +arm-r8+ 72)                   ; frames' PA
          (arm32-ldr buf +arm-r6+ +arm-r5+ 16)                   ; the cache's bytes
          (arm32-add buf +arm-r1+ +arm-r1+ +arm-r6+)
          (arm32-str buf +arm-r1+ +arm-r8+ 4)                    ; the pool, past them
          (arm32-lsr-imm buf +arm-r6+ +arm-r6+ 13)
          (arm32-str buf +arm-r6+ +arm-r8+ 76)                   ; frames
          (arm32-mov-imm buf +arm-r6+ 0 1)
          (arm32-str buf +arm-r6+ +arm-r8+ 84)
          (imm +arm-r6+ #x100000)
          (arm32-sub buf +arm-r6+ +arm-r9+ +arm-r6+)
          (arm32-str buf +arm-r6+ +arm-r8+ 92)                   ; window: RAM's top MB
          ;; DEMAND-ZERO PAGES (the low block's zero pages, the stack): the shared zero page
          ;; (+104), then the pool their writes take frames from -- the 56 KB below the image,
          ;; R+#x2000.. (+112 cursor, +116 end), then the descriptor's +#x38 bytes from the pool
          ;; (+120 cursor, +124 end)
          (arm32-ldr buf +arm-r1+ +arm-r8+ 4)
          (arm32-str buf +arm-r1+ +arm-r8+ 104)
          (arm32-mov buf +arm-r0+ +arm-r1+)
          (imm +arm-r6+ 1024)
          (zero-words +arm-r0+ +arm-r6+)
          (arm32-add-imm buf +arm-r1+ +arm-r1+ 10 1)              ; + 4 KB
          (arm32-str buf +arm-r1+ +arm-r8+ 120)
          (if lz4 (arm32-ldr buf +arm-r5+ +arm-r8+ 136) (imm +arm-r5+ +arm32-paged-desc-pa+))
          (arm32-ldr buf +arm-r6+ +arm-r5+ #x38)
          (arm32-add buf +arm-r1+ +arm-r1+ +arm-r6+)
          (arm32-str buf +arm-r1+ +arm-r8+ 124)
          (arm32-str buf +arm-r1+ +arm-r8+ 4)                    ; the pool, past them
          (imm +arm-r6+ (+ R #x2000))
          (arm32-str buf +arm-r6+ +arm-r8+ 112)
          (imm +arm-r6+ (+ R #x10000))
          (arm32-str buf +arm-r6+ +arm-r8+ 116)
          (here no)))
      ;; L1 = (E - 16 KB) & ~(16 KB - 1); the L2 bump starts at it, going down
      (arm32-sub-imm buf +arm-r2+ +arm-r9+ 9 1)                  ; - #x4000
      (round-down +arm-r2+ 14)
      (arm32-str buf +arm-r2+ +arm-r8+ 8)
      (arm32-str buf +arm-r2+ +arm-r8+ 12)
      ;; reserve L2 tables: 1 KB per MB of RAM (the heap span and kind map
      ;; are both inside RAM) + 8 for the stack, NIL, the switch, the extras
      (arm32-ldr buf +arm-r3+ +arm-r8+ 28)
      (arm32-lsr-imm buf +arm-r3+ +arm-r3+ 10)
      (imm +arm-r4+ (* 1024 (+ 8 extra-mb (if paged 17 0) (if (and lz4 (arm32-cl-native-tier-p))
                                                       (ash (second *arm32-native-area*) -20)
                                                       0))))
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
      (when paged                         ; demand-zero below its top page
        (arm32-ldr buf +arm-r6+ +arm-r8+ 84)
        (arm32-cmp-imm buf +arm-r6+ 0 0)
        (arm32-mov-imm-cond buf +arm-cc-ne+ +arm-r5+ 10 1))       ; #x1000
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
        ;; (paged: the header's kind bytes and count too, +96 / +100 -- after the MMU is on the
        ;; header's VA is in the paged code range, not the core)
        (loop for (hoff voff) in (append '((8 32) (12 36) (16 48) (20 52) (32 44))
                                         (when paged '((24 96) (4 100))))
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
        (imm +arm-r5+ (if paged #x40000 #x80000))               ; 512 KB at least (paged: 256)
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
        ;; the image and the stub's variables: VA 0 .. pool, as sections -- not when paged: the
        ;; code range's 4 KB pages are mapped below, its L1 entries their tables
        (let ((skip-image (lbl)))
          (when paged
            (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
            (arm32-cmp-imm buf +arm-r0+ 0 0)
            (bc +arm-cc-ne+ skip-image))
          (arm32-ldr buf +arm-r2+ +arm-r8+ 4)
          (imm +arm-r3+ (- #xFFFFF R))
          (arm32-add buf +arm-r2+ +arm-r2+ +arm-r3+)
          (arm32-lsr-imm buf +arm-r2+ +arm-r2+ 20)
          (sections 0 R +arm-r2+ t)
          (here skip-image))
        ;; paged: the page-table window, RAM's top MB uncached (the pager writes L2 entries)
        (when paged
          (let ((no (lbl)))
            (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
            (arm32-cmp-imm buf +arm-r0+ 0 0)
            (bc +arm-cc-eq+ no)
            (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
            (imm +arm-r1+ (* 4 (ash (arm32-cl-ptwin-va) -20)))
            (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
            (arm32-ldr buf +arm-r1+ +arm-r8+ 92)
            (imm +arm-r2+ (arm32-cl-section 0 0 nil))
            (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r2+)
            (arm32-str buf +arm-r1+ +arm-r0+ 0)
            (when lz4
              ;; the blob, cached sections at +ARM32-FLASH-VA+ from its first megabyte
              (let ((top (lbl)))
                (arm32-ldr buf +arm-r3+ +arm-r8+ 136)
                (arm32-sub-imm buf +arm-r3+ +arm-r3+ 12 2)          ; its PA
                (arm32-ldr buf +arm-r2+ +arm-r3+ #x244)             ; its bytes
                (arm32-lsl-imm buf +arm-r1+ +arm-r3+ 12)
                (arm32-lsr-imm buf +arm-r1+ +arm-r1+ 12)
                (arm32-add buf +arm-r2+ +arm-r2+ +arm-r1+)
                (imm +arm-r1+ #xFFFFF)
                (arm32-add buf +arm-r2+ +arm-r2+ +arm-r1+)
                (arm32-lsr-imm buf +arm-r2+ +arm-r2+ 20)            ; its megabytes
                (round-down +arm-r3+ 20)
                (imm +arm-r1+ (arm32-cl-section (ash +arm32-flash-va+ -20) 0 t))
                (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r3+)
                (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
                (imm +arm-r3+ (* 4 (ash +arm32-flash-va+ -20)))
                (arm32-add buf +arm-r0+ +arm-r0+ +arm-r3+)
                (here top)
                (arm32-str buf +arm-r1+ +arm-r0+ 0)
                (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
                (arm32-add-imm buf +arm-r1+ +arm-r1+ 6 1)          ; += #x100000
                (arm32-sub-imm buf +arm-r2+ +arm-r2+ 0 1)
                (arm32-cmp-imm buf +arm-r2+ 0 0)
                (bc +arm-cc-ne+ top)))
            (here no)))
        (arm32-mov-imm buf +arm-r2+ 0 1)
        (loop for pa in (arm32-cl-dev-sections) for k from 0
              do (unless (zerop k) (arm32-mov-imm buf +arm-r2+ 0 1))
                 (sections (+ (ash +arm32-cl-dev-va+ -20) k) pa +arm-r2+ nil))
        ;; the board's low windows (:LOW-MAPS): one uncached section each
        (dolist (m (arm32-cl-board :low-maps))
          (if (eq (second m) :ram-top)
              ;; RAM's top, past E (:RAM-TOP-RESERVE): its PA known only now, so one
              ;; section by hand -- the descriptor for PA 0 with E's megabyte ORed in
              (progn
                (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
                (imm +arm-r1+ (* 4 (ash (first m) -20)))
                (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                (imm +arm-r1+ (arm32-cl-section (ash (first m) -20) 0 nil))
                (arm32-ldr buf +arm-r2+ +arm-r8+ 0)                  ; E
                (arm32-orr buf +arm-r1+ +arm-r1+ +arm-r2+)
                (arm32-str buf +arm-r1+ +arm-r0+ 0))
              (progn
                (arm32-mov-imm buf +arm-r2+ 0 1)
                (sections (ash (first m) -20) (second m) +arm-r2+ nil))))
        (arm32-mov-imm buf +arm-r2+ 0 1)
        (sections (ash (arm32-cl-identity-pa R) -20) (arm32-cl-identity-pa R) +arm-r2+ t))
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
        ;; PAGED: the code range VA 0 .. its end in 4 KB entries, all invalid (page bits 0) -- so
        ;; its L2 tables come first, just below the L1, inside the window -- then the head over
        ;; them (VA 0 .. #x10000 + H: the stub's variables, the stub, the pager); the vector page
        (when paged
          (let ((no (lbl)))
            (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
            (arm32-cmp-imm buf +arm-r0+ 0 0)
            (bc +arm-cc-eq+ no)
            (if lz4 (arm32-ldr buf +arm-r5+ +arm-r8+ 136) (imm +arm-r5+ +arm32-paged-desc-pa+))
            (arm32-ldr buf +arm-r2+ +arm-r5+ 8)                  ; the code's end VA
            (arm32-mov-imm buf +arm-r0+ 0 0)
            (imm +arm-r1+ R)
            (arm32-mov-imm buf +arm-r3+ 0 0)
            (arm32-bl buf map-pages)
            (if lz4 (arm32-ldr buf +arm-r5+ +arm-r8+ 136) (imm +arm-r5+ +arm32-paged-desc-pa+))
            (arm32-ldr buf +arm-r2+ +arm-r5+ 4)                  ; H
            (imm +arm-r0+ +arm32-cl-load-va+)
            (arm32-add buf +arm-r2+ +arm-r2+ +arm-r0+)
            (arm32-mov-imm buf +arm-r0+ 0 0)
            (imm +arm-r1+ R)
            (imm +arm-r3+ (arm32-cl-small-page))
            (arm32-bl buf map-pages)
            (pages +arm32-vectors-va+ (lambda () (imm +arm-r2+ #x1000)))
            (when (and lz4 (arm32-cl-native-tier-p))
              ;; the native tier's area: the core's code in place, and its slack after it, from
              ;; +144; when the code is paged (the descriptor's word 5) only the slack, at its
              ;; end -- its pages are the pager's
              (let ((in-file (lbl)) (both (lbl)))
                (imm +arm-r0+ (first *arm32-native-area*))
                (arm32-ldr buf +arm-r1+ +arm-r8+ 144)
                (imm +arm-r2+ +arm32-native-slack+)
                (arm32-ldr buf +arm-r5+ +arm-r8+ 136)
                (arm32-ldr buf +arm-r3+ +arm-r5+ 20)
                (arm32-ldr buf +arm-r12+ +arm-r8+ 148)
                (arm32-cmp-imm buf +arm-r3+ 0 0)
                (bc +arm-cc-eq+ in-file)
                (arm32-add buf +arm-r0+ +arm-r0+ +arm-r12+)          ; the slack's VA
                (arm32-b buf both)
                (here in-file)
                (arm32-add buf +arm-r2+ +arm-r2+ +arm-r12+)          ; code + slack
                (here both)
                (imm +arm-r3+ (arm32-cl-small-page))
                (arm32-bl buf map-pages)))
            (here no)))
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
            (paged-split
                (lambda ()
                  (at (lambda () (imm +arm-r0+ +linux-arm32-heap-addr+))
                      (lambda () (imm +arm-r2+ alloc-start))))
                (lambda ()
                  ;; PAGED: the packer kept only the low block's non-zero pages; the header's byte
                  ;; map at +64 (one a page, 1: kept) says which.  A kept page in place; the others
                  ;; the zero page, read-only -- a write takes a frame (the pager's demand-zero path)
                  (let ((top (lbl)) (zero (lbl)) (next (lbl)))
                    (arm32-mov-imm buf +arm-r11+ 0 0)
                    (here top)
                    (imm +arm-r0+ +linux-arm32-heap-addr+)
                    (arm32-dp-reg buf +arm-dp-add+ +arm-r0+ +arm-r0+ +arm-r11+
                                  :shift-type +arm-shift-lsl+ :shift-amt 12)
                    (arm32-ldr buf +arm-r2+ +arm-r8+ 56)
                    (arm32-add buf +arm-r2+ +arm-r2+ +arm-r11+)
                    (arm32-ldrb buf +arm-r2+ +arm-r2+ 64)
                    (arm32-cmp-imm buf +arm-r2+ 0 0)
                    (bc +arm-cc-eq+ zero)
                    (arm32-ldr buf +arm-r1+ +arm-r8+ 60)
                    (arm32-add-imm buf +arm-r2+ +arm-r1+ 10 1)
                    (arm32-str buf +arm-r2+ +arm-r8+ 60)
                    (imm +arm-r2+ #x1000)
                    (imm +arm-r3+ (arm32-cl-small-page))
                    (arm32-bl buf map-pages)
                    (arm32-b buf next)
                    (here zero)
                    (arm32-ldr buf +arm-r1+ +arm-r8+ 104)
                    (imm +arm-r2+ #x1000)
                    (imm +arm-r3+ #x00E)                             ; small page, AP 00: read-only
                    (arm32-bl buf map-pages)
                    (here next)
                    (arm32-add-imm buf +arm-r11+ +arm-r11+ 0 1)
                    (arm32-cmp-imm buf +arm-r11+ 0 (floor alloc-start #x1000))
                    (bc +arm-cc-ne+ top))))
            (at (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 32))
                (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 36) (pgup +arm-r2+)
                           (arm32-ldr buf +arm-r0+ +arm-r8+ 32)
                           (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r0+)))
            (at (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 48) (round-down +arm-r0+ 12))
                (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 52) (pgup +arm-r2+)
                           (arm32-ldr buf +arm-r0+ +arm-r8+ 48) (round-down +arm-r0+ 12)
                           (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r0+)))
            (paged-split
                (lambda ()
                  (at (lambda () (imm +arm-r0+ kind-va))
                      (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 56)
                                 (arm32-ldr buf +arm-r2+ +arm-r2+ 24))))
                (lambda ()
                  ;; PAGED: the packer cut the kind bytes' all-zero gap (the span between the object
                  ;; run and the cons run, where nothing lives, so nothing writes them) out of the
                  ;; core, saying where in the header's +44 / +48 (kind-byte offsets, 4 KB-aligned):
                  ;; the bytes before the gap in place, the gap's pages all one zeroed page, the rest
                  ;; in place
                  (let ((gap (lbl)) (done (lbl)))
                    (at (lambda () (imm +arm-r0+ kind-va))
                        (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 56)
                                   (arm32-ldr buf +arm-r2+ +arm-r2+ 44)))
                    ;; (the zero page, +104, made with the frames)
                    (arm32-ldr buf +arm-r2+ +arm-r8+ 56)
                    (arm32-ldr buf +arm-r0+ +arm-r2+ 44)
                    (arm32-ldr buf +arm-r11+ +arm-r2+ 48)
                    (arm32-sub buf +arm-r11+ +arm-r11+ +arm-r0+)
                    (arm32-lsr-imm buf +arm-r11+ +arm-r11+ 12)              ; the gap's pages
                    (imm +arm-r1+ kind-va)
                    (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                    (arm32-str buf +arm-r0+ +arm-r8+ 108)                   ; its first VA
                    (here gap)
                    (arm32-cmp-imm buf +arm-r11+ 0 0)
                    (bc +arm-cc-eq+ done)
                    (arm32-ldr buf +arm-r0+ +arm-r8+ 108)
                    (arm32-add-imm buf +arm-r1+ +arm-r0+ 10 1)
                    (arm32-str buf +arm-r1+ +arm-r8+ 108)
                    (arm32-ldr buf +arm-r1+ +arm-r8+ 104)
                    (imm +arm-r2+ #x1000)
                    (imm +arm-r3+ (arm32-cl-small-page))
                    (arm32-bl buf map-pages)
                    (arm32-sub-imm buf +arm-r11+ +arm-r11+ 0 1)
                    (arm32-b buf gap)
                    (here done)
                    (at (lambda () (arm32-ldr buf +arm-r0+ +arm-r8+ 56)
                                   (arm32-ldr buf +arm-r0+ +arm-r0+ 48)
                                   (imm +arm-r1+ kind-va)
                                   (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+))
                        (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 56)
                                   (arm32-ldr buf +arm-r0+ +arm-r2+ 48)
                                   (arm32-ldr buf +arm-r2+ +arm-r2+ 24)
                                   (arm32-sub buf +arm-r2+ +arm-r2+ +arm-r0+)))))))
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
        (let ((unpaged (lbl)) (done (lbl)))
          (when paged
            (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
            (arm32-cmp-imm buf +arm-r0+ 0 0)
            (bc +arm-cc-eq+ unpaged)
            (pages (- +arm32-cl-stack-top+ #x1000) (lambda () (imm +arm-r2+ #x1000)))
            (let ((top (lbl)))
              (arm32-ldr buf +arm-r11+ +arm-r8+ 24)
              (arm32-sub-imm buf +arm-r11+ +arm-r11+ 10 1)          ; the rest, below the top page
              (here top)
              (arm32-cmp-imm buf +arm-r11+ 0 0)
              (bc +arm-cc-eq+ done)
              (imm +arm-r0+ +arm32-cl-stack-top+)
              (arm32-sub-imm buf +arm-r0+ +arm-r0+ 10 1)
              (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r11+)
              (arm32-ldr buf +arm-r1+ +arm-r8+ 104)
              (imm +arm-r2+ #x1000)
              (imm +arm-r3+ #x00E)
              (arm32-bl buf map-pages)
              (arm32-sub-imm buf +arm-r11+ +arm-r11+ 10 1)
              (arm32-b buf top))
            (here unpaged))
          (pages (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 24)
                            (imm +arm-r0+ +arm32-cl-stack-top+)
                            (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r2+))
                 (lambda () (arm32-ldr buf +arm-r2+ +arm-r8+ 24)))
          (here done))
        (pages +arm32-cl-nil-va+ (lambda () (imm +arm-r2+ #x1000)))
        (dolist (m *arm32-cl-extra-maps*)
          (pages (car m) (let ((n (cdr m))) (lambda () (imm +arm-r2+ n))))))
      ;; PAGED: the low block's and the stack's megabytes in domain 1, a CLIENT (DACR below), so
      ;; their read-only zero pages fault on a write; every other mapping stays domain 0, MANAGER
      (when paged
        (let ((no (lbl)))
          (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
          (arm32-cmp-imm buf +arm-r0+ 0 0)
          (bc +arm-cc-eq+ no)
          (dolist (mb (list (ash +linux-arm32-heap-addr+ -20) (ash (1- +arm32-cl-stack-top+) -20)))
            (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
            (imm +arm-r1+ (* 4 mb))
            (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
            (arm32-ldr buf +arm-r1+ +arm-r0+ 0)
            (arm32-orr-imm buf +arm-r1+ +arm-r1+ 0 #x20)          ; domain 1
            (arm32-str buf +arm-r1+ +arm-r0+ 0))
          (here no)))
      ;; ---- :PALM-RETURN: the way back to Palm OS (the Tungsten|E2) --------
      ;; Palm OS keeps its dynamic heap and caches in RAM across a reset; after Modus they are
      ;; garbage, and a soft reset stops at a Fatal Exception.  So the way back is as if the
      ;; battery had run out: the RAM Modus was given zeroed, then the watchdog's reset.  This
      ;; routine does it, and its VA goes to the variables at +228 for the Lisp's
      ;; (JUMP-TO-ADDRESS (MEM-REF #x10E4 :U32)) -- vessel kernel/palm/.  Entered at its VA (VA 0
      ;; is PA R), it adds R to the PC: on to its PA, which VA R's identity megabyte maps (the
      ;; stub is within it).  There: interrupts off; the MMU and the data cache off (nothing in
      ;; RAM is kept, so nothing is cleaned); RAM zeroed from R to the variables' RAM end and the
      ;; screen's megabyte above it (:RAM-TOP-RESERVE), but for
      ;; this routine's own 8 KB; OSMR3 = OSCR + 64 K ticks (18 ms) with OWER's WME; waiting.
      (when (arm32-cl-board :palm-return)
        (let ((ret (lbl)) (gone (lbl)) (skip (lbl)) (top (lbl)) (next (lbl)) (enc (arm32-encode-imm R)))
          (arm32-emit-pcrel-addr buf +arm-r0+ ret)                    ; its PA (the MMU is off)
          (imm +arm-r1+ R) (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r1+)   ; its VA
          (arm32-str buf +arm-r0+ +arm-r8+ 228)
          (arm32-b buf skip)
          (here ret)
          (w (logior #xE28FF000 (ash (car enc) 8) (cdr enc)))        ; ADD pc,pc,#R
          (w #xE1A00000)                                             ; NOP (skipped)
          (arm32-mrs buf +arm-r0+) (arm32-orr-imm buf +arm-r0+ +arm-r0+ 0 #xC0)
          (arm32-msr-c buf +arm-r0+)                                 ; interrupts off
          (w #xEE110F10)                     ; MRC p15,0,r0,c1,c0,0
          (w #xE3C00005)                     ; BIC r0,r0,#5           M, C off
          (w #xEE010F10)                     ; MCR p15,0,r0,c1,c0,0
          (w #xEE120F10) (w #xE1A00000) (w #xE24FF004)   ; CPWAIT
          (arm32-mov-imm buf +arm-r0+ 0 0)
          (w #xEE070F16)                     ; MCR p15,0,r0,c7,c6,0   the data cache emptied
          (w #xEE080F17)                     ; MCR p15,0,r0,c8,c7,0   the TLBs
          (here gone)                        ; (:PALM-SLEEP comes here, the MMU off)
          (imm +arm-r1+ (+ R +arm32-cl-vars-va+)) (arm32-ldr buf +arm-r1+ +arm-r1+ 0)   ; RAM end,
          (let ((top (or (arm32-cl-board :ram-top-reserve) 0)))           ; and the screen's MB
            (unless (zerop top) (imm +arm-r3+ top) (arm32-add buf +arm-r1+ +arm-r1+ +arm-r3+)))
          (arm32-emit-pcrel-addr buf +arm-r2+ ret)
          (arm32-dp-reg buf +arm-dp-mov+ +arm-r2+ 0 +arm-r2+ :shift-type +arm-shift-lsr+ :shift-amt 12)
          (arm32-dp-reg buf +arm-dp-mov+ +arm-r2+ 0 +arm-r2+ :shift-type +arm-shift-lsl+ :shift-amt 12)
          (imm +arm-r0+ R)
          (loop for r from 4 to 11 do (arm32-mov-imm buf r 0 0))
          (here top)
          (arm32-cmp buf +arm-r0+ +arm-r2+)
          (bc +arm-cc-ne+ next)
          (arm32-add-imm buf +arm-r0+ +arm-r0+ 10 2)                 ; + #x2000: its pages (it may straddle two)
          (here next)
          (w #xE8A00FF0)                     ; STMIA r0!,{r4-r11}
          (arm32-cmp buf +arm-r0+ +arm-r1+)
          (bc +arm-cc-cc+ top)
          (imm +arm-r3+ #x40A00000)
          (arm32-ldr buf +arm-r4+ +arm-r3+ #x10)                     ; OSCR
          (arm32-add-imm buf +arm-r4+ +arm-r4+ 8 1)                  ; + #x10000
          (arm32-str buf +arm-r4+ +arm-r3+ #x0C)                     ; OSMR3
          (arm32-mov-imm buf +arm-r4+ 0 1)
          (arm32-str buf +arm-r4+ +arm-r3+ #x18)                     ; OWER: WME
          (let ((wait (lbl))) (here wait) (arm32-b buf wait))
          (here skip)
          ;; ---- :PALM-SLEEP: the PXA's sleep mode, and back ------------------
          ;; The core and every peripheral off, the SDRAM refreshing itself: what the Palm itself
          ;; does when it is "off", days on a charge, where idle mode with the screen dark is hours.
          ;; A Lisp subroutine (VA at the variables +232): (JUMP-TO-ADDRESS (MEM-REF #x10E8 :U32))
          ;; returns when a button has woken the Palm, with the peripherals' registers lost -- the
          ;; caller's to save and set again (vessel kernel/palm/palm-sleep.lisp).
          ;;
          ;; THE WAY BACK is the ROM's (at PA 0, where every reset starts; read from an E2's own):
          ;; RCSR says sleep, PEDR does not say the reset button (GPIO 1), PSPR is not 0: it turns
          ;; the MMU on with the table at R + #x4000 -- Palm OS's place for it -- and jumps to the
          ;; word PSPR points at.  Of that table it writes entries 0 and #x8C0, runs through #x200
          ;; (itself) and reads PSPR through #x90F; it writes the words at R (a test of how much
          ;; RAM there is) and R + #x50.  So those words are kept here and put back, and entry #xA00
          ;; is SDRAM, for the word PSPR points at and this code.
          ;;
          ;; The ROM also zeroes its screens, 800 KB at R + #x30000, before it looks at why it
          ;; started.  After a sleep the SDRAM's banks are still disabled there and the stores go
          ;; nowhere; after any other reset they count.  A sum over them, taken before and after,
          ;; is the check: a different one means that RAM is not ours any more, and the way on is
          ;; :PALM-RETURN's, a start from nothing.
          (when (arm32-cl-board :palm-sleep)
            (destructuring-bind (clears bytes) (arm32-cl-board :palm-sleep)
              (let ((slp (lbl)) (skip (lbl)) (area (lbl)) (cell (lbl)) (resume (lbl)) (sum (lbl))
                    (same (lbl)) (words '(#x0 #x50 #x4000 #x4800 #x6300 #x643C #x6800))
                    (enc (arm32-encode-imm R)))
                (labels ((ld (rd off) (arm32-ldr buf rd +arm-r11+ off))        ; AREA's words
                         (st (rd off) (arm32-str buf rd +arm-r11+ off))
                         (cpwait () (w #xEE12CF10) (w #xE1A00000) (w #xE24FF004))  ; clobbers r12
                         (kept (fn)            ; FN on (base-register offset AREA-offset) of WORDS
                           (arm32-add-imm buf +arm-r6+ +arm-r5+ 10 4)          ; r5 = R; + #x4000
                           (arm32-add-imm buf +arm-r7+ +arm-r5+ 10 6)          ; + #x6000
                           (loop for o in words for k from 64 by 4
                                 do (cond ((< o #x1000) (funcall fn +arm-r5+ o k))
                                          ((< o #x5000) (funcall fn +arm-r6+ (- o #x4000) k))
                                          (t (funcall fn +arm-r7+ (- o #x6000) k)))))
                         (entry (off value)    ; the ROM's table: the entry at R + OFF
                           (imm +arm-r0+ value)
                           (arm32-str buf +arm-r0+ (if (< off #x5000) +arm-r6+ +arm-r7+)
                                      (- off (if (< off #x5000) #x4000 #x6000)))))
                  (arm32-emit-pcrel-addr buf +arm-r0+ slp)
                  (imm +arm-r1+ R) (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r1+)
                  (arm32-str buf +arm-r0+ +arm-r8+ 232)
                  (arm32-b buf skip)
                  ;; -- at our VA --
                  (here slp)
                  (w #xE92D5FFF)                                   ; PUSH {r0-r12,lr}
                  (arm32-mrs buf +arm-r9+)
                  (arm32-orr-imm buf +arm-r0+ +arm-r9+ 0 #xC0) (arm32-msr-c buf +arm-r0+)
                  ;; the data cache written back: 64 KB of lines read that it does not hold (twice its
                  ;; size, round robin), through R's identity megabyte
                  (imm +arm-r0+ R) (arm32-add-imm buf +arm-r1+ +arm-r0+ 8 1)       ; + #x10000
                  (let ((top (lbl)))
                    (here top)
                    (w #xE4902020)                                 ; LDR r2,[r0],#32
                    (arm32-cmp buf +arm-r0+ +arm-r1+) (bc +arm-cc-cc+ top))
                  (w #xEE070F9A) (cpwait)                          ; the write buffer drained
                  (w (logior #xE28FF000 (ash (car enc) 8) (cdr enc))) (w #xE1A00000)  ; ADD pc,pc,#R
                  ;; -- at our PA, the same code: the MMU and the data cache off --
                  (w #xEE11AF10)                                   ; MRC p15,0,r10,c1,c0,0
                  (w #xE3CA0005) (w #xEE010F10) (cpwait)           ; BIC r0,r10,#5
                  (w #xEE070F17) (w #xEE080F17) (cpwait)           ; caches, TLBs emptied
                  (arm32-emit-pcrel-addr buf +arm-r11+ area)
                  (st +arm-sp+ 0) (st +arm-r9+ 4) (st +arm-r10+ 8)
                  (w #xEE130F10) (st +arm-r0+ 12)                  ; DACR
                  (w #xEE120F10) (st +arm-r0+ 16)                  ; TTBR
                  (w #xEE110F30) (st +arm-r0+ 20)                  ; c1,c0,1: the auxiliary control
                  (w #xEE1F0F11) (st +arm-r0+ 24)                  ; c15,c1,0: the coprocessors' access
                  (imm +arm-r0+ #xD7) (arm32-msr-c buf +arm-r0+)   ; abort mode's stack (the pager's)
                  (arm32-dp-reg buf +arm-dp-mov+ +arm-r1+ 0 +arm-sp+)
                  (arm32-orr-imm buf +arm-r0+ +arm-r9+ 0 #xC0) (arm32-msr-c buf +arm-r0+)
                  (st +arm-r1+ 28)
                  (imm +arm-r5+ R)
                  (kept (lambda (base o k) (arm32-ldr buf +arm-r0+ base o) (st +arm-r0+ k)))
                  (entry #x4800 (arm32-cl-section 0 0 nil))              ; VA #x200: the ROM
                  (entry #x643C (arm32-cl-section 0 #x40F00000 nil))     ; VA #x90F: the power manager
                  (entry #x6800 (arm32-cl-section 0 R nil))              ; VA #xA00: here
                  (arm32-bl buf sum) (st +arm-r2+ 32)
                  (imm +arm-r4+ #x40F00000)                              ; ---- the power manager
                  (arm32-emit-pcrel-addr buf +arm-r0+ resume)
                  (st +arm-r0+ 48)
                  (arm32-add-imm buf +arm-r0+ +arm-r11+ 0 48) (arm32-str buf +arm-r0+ +arm-r4+ 8)  ; PSPR
                  ;; (what wakes it -- PWER, PRER, PFER -- and the pins meanwhile -- PGSR0-2 -- are the caller's)
                  (imm +arm-r0+ #xFFFF) (arm32-str buf +arm-r0+ +arm-r4+ #x18)       ; PEDR cleared
                  (imm +arm-r0+ 15) (arm32-str buf +arm-r0+ +arm-r4+ #x30)           ; RCSR cleared
                  (imm +arm-r0+ 7) (arm32-str buf +arm-r0+ +arm-r4+ 4)               ; PSSR cleared
                  (imm +arm-r0+ 0)
                  (imm +arm-r1+ #x40D00000) (arm32-str buf +arm-r0+ +arm-r1+ 4)      ; ICMR
                  (imm +arm-r1+ #x40A00000) (arm32-str buf +arm-r0+ +arm-r1+ #x1C)   ; OIER
                  (arm32-ldr buf +arm-r2+ +arm-r1+ #x10) (st +arm-r2+ 40)            ; OSCR
                  (imm +arm-r1+ #x40900000) (arm32-ldr buf +arm-r2+ +arm-r1+ 0) (st +arm-r2+ 36) ; RCNR
                  (imm +arm-r1+ #x41300000) (arm32-str buf +arm-r0+ +arm-r1+ 4)      ; CKEN
                  ;; the MMU on again, the data cache not: the last instructions are then a cached line,
                  ;; as nothing may be fetched from the SDRAM once it refreshes itself
                  (w #xE3CA0004) (w #xEE010F10) (cpwait)           ; BIC r0,r10,#4
                  (imm +arm-r2+ 3)
                  (w #xE5953000) (cpwait)                          ; LDR r3,[r5]: the bus idle
                  (let ((line (lbl)))
                    (arm32-b buf line)
                    (loop until (zerop (mod (+ +arm32-cl-load-va+ (* 4 (arm32-current-index buf))) 32))
                          do (w #xE1A00000))
                    (here line)
                    (w #xEE072E10)                                 ; MCR p14,0,r2,c7,c0,0  PWRMODE = 3
                    (arm32-b buf line)
                    (dotimes (i 6) (w #xE1A00000)))
                  ;; AREA: +0 SP, CPSR, SCTLR, DACR, TTBR, auxiliary control, coprocessor access,
                  ;; +28 abort's SP, +32 the sum, +36 RCNR, +40 OSCR, +48 CELL, +64 the kept words
                  (here area)
                  (dotimes (i 24) (when (= i 12) (here cell)) (w 0))
                  ;; -- r2 = a sum of what the ROM clears; clobbers r0 r1 r3 r4 r6 r7 --
                  (here sum)
                  (imm +arm-r0+ clears) (arm32-add buf +arm-r0+ +arm-r0+ +arm-r5+)
                  (imm +arm-r1+ bytes) (arm32-add buf +arm-r1+ +arm-r1+ +arm-r0+)
                  (imm +arm-r2+ 0)
                  (let ((top (lbl)))
                    (here top)
                    (w #xE8B000D8)                                 ; LDMIA r0!,{r3,r4,r6,r7}
                    (dolist (rr '(3 4 6 7)) (w (logior #xE0802FE2 (ash rr 16))))  ; ADD r2,rr,r2,ROR #31
                    (arm32-cmp buf +arm-r0+ +arm-r1+) (bc +arm-cc-cc+ top))
                  (arm32-bx buf +arm-lr+)
                  ;; -- woken: from the ROM, at our PA, its MMU and caches on --
                  (here resume)
                  (imm +arm-r0+ #xD3) (arm32-msr-c buf +arm-r0+)
                  (w #xEE070F9A)
                  (w #xEE110F10) (w #xE3C00005) (w #xEE010F10) (cpwait)
                  (w #xEE070F17) (w #xEE080F17) (cpwait)
                  (arm32-emit-pcrel-addr buf +arm-r11+ area)
                  (imm +arm-r5+ R)
                  (arm32-bl buf sum)
                  (ld +arm-r0+ 32) (arm32-cmp buf +arm-r0+ +arm-r2+)
                  (bc +arm-cc-eq+ same)
                  (arm32-emit-pcrel-addr buf +arm-r0+ gone) (arm32-bx buf +arm-r0+)
                  (here same)
                  (kept (lambda (base o k) (ld +arm-r0+ k) (arm32-str buf +arm-r0+ base o)))
                  ;; the clock's counter (the :OSCR clock) goes on from where it would be, to a second:
                  ;; its high word is worked out from the RTC, which has gone on
                  (imm +arm-r1+ #x40900000) (arm32-ldr buf +arm-r0+ +arm-r1+ 0)
                  (ld +arm-r1+ 36) (arm32-sub buf +arm-r0+ +arm-r0+ +arm-r1+)
                  (imm +arm-r2+ 3686400) (w #xE0010290)            ; MUL r1,r0,r2
                  (ld +arm-r0+ 40) (arm32-add buf +arm-r0+ +arm-r0+ +arm-r1+)
                  (imm +arm-r1+ #x40A00000) (arm32-str buf +arm-r0+ +arm-r1+ #x10)
                  (ld +arm-r0+ 24) (w #xEE0F0F11) (cpwait)
                  (ld +arm-r0+ 20) (w #xEE010F30) (cpwait)
                  (ld +arm-r0+ 12) (w #xEE030F10)
                  (ld +arm-r0+ 16) (w #xEE020F10) (w #xEE070F9A) (w #xEE080F17) (cpwait)
                  (ld +arm-r9+ 4) (ld +arm-r8+ 0) (ld +arm-r7+ 28) (ld +arm-r10+ 8)
                  (w #xEE01AF10) (cpwait)                          ; the MMU and the caches as they were
                  (w (logior #xE24FF000 (ash (car enc) 8) (cdr enc))) (w #xE1A00000)  ; SUB pc,pc,#R
                  ;; -- at our VA --
                  (imm +arm-r0+ #xD7) (arm32-msr-c buf +arm-r0+)
                  (arm32-dp-reg buf +arm-dp-mov+ +arm-sp+ 0 +arm-r7+)
                  (arm32-orr-imm buf +arm-r0+ +arm-r9+ 0 #xC0) (arm32-msr-c buf +arm-r0+)
                  (arm32-dp-reg buf +arm-dp-mov+ +arm-sp+ 0 +arm-r8+)
                  (arm32-msr-c buf +arm-r9+)
                  (w #xE8BD9FFF)                                   ; POP {r0-r12,pc}
                  (here skip)
                  (when (> (+ +arm32-cl-load-va+ (* 4 (arm32-current-index buf))) clears)
                    (error "arm32 board ~A: the sleep routine is in what the ROM clears"
                           *arm32-cl-board*))))))))
      ;; ---- 6. MMU on, then into VA space ----------------------------------
      (boot-mark 2 #xC8C4BA :pa)                                     ; tables made
      (arm32-ldr buf +arm-r0+ +arm-r8+ 8)
      (w #xEE020F10)                     ; MCR p15,0,r0,c2,c0,0   TTBR0
      (arm32-mov-imm buf +arm-r1+ 0 0)
      (when v7 (w #xEE021F50))           ; MCR p15,0,r1,c2,c0,2   TTBCR = 0 (v7)
      (w #xEE081F17)                     ; MCR p15,0,r1,c8,c7,0   TLBIALL
      (w #xE3E01000)                     ; MVN r1,#0
      (when paged
        (arm32-ldr buf +arm-r2+ +arm-r8+ 84)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (w #x13E01008))                  ; MVNNE r1,#8: domain 1 CLIENT (#xFFFFFFF7)
      (w #xEE031F10)                     ; MCR p15,0,r1,c3,c0,0   DACR: all MANAGER
      (if v7
          (progn (w #xF57FF04F)          ; DSB
                 (w #xF57FF06F))         ; ISB
          (progn (arm32-mov-imm buf +arm-r1+ 0 0)
                 (w #xEE071F9A)          ; MCR p15,0,r1,c7,c10,4  drain the write buffer (v5)
                 ;; the caches and TLBs emptied before they are on: what was started before
                 ;; us may leave lines behind (Cocoboot turns the Palm's data cache off without
                 ;; cleaning it), stale over RAM written since with the caches off -- the
                 ;; image itself, read in by the second stage.  QEMU keeps no cache to notice.
                 (w #xEE071F17)          ; MCR p15,0,r1,c7,c7,0   invalidate I, D, BTB
                 (w #xEE081F17)))        ; MCR p15,0,r1,c8,c7,0   invalidate I and D TLBs
      (w #xEE111F10)                     ; MRC p15,0,r1,c1,c0,0   SCTLR
      (w #xE3811001)                     ; ORR r1,r1,#1           M
      (w #xE3811004)                     ; ORR r1,r1,#4           C
      (w #xE3811A01)                     ; ORR r1,r1,#0x1000      I
      (w #xE3C11002)                     ; BIC r1,r1,#2           A (unaligned OK)
      (when paged
        (arm32-ldr buf +arm-r2+ +arm-r8+ 84)
        (arm32-cmp-imm buf +arm-r2+ 0 0)
        (w #x13811A02)                   ; ORRNE r1,r1,#0x2000    V: the vectors at #xFFFF0000
        (w #x13811C01))                  ; ORRNE r1,r1,#0x100     S: AP 00 is read-only
      (unless (= (arm32-cl-identity-pa R) R)
        ;; THE TRAMPOLINE (R on the hosted layout: ARM32-CL-IDENTITY-PA): three words at PA X, which
        ;; is identity-mapped instead of R -- enable the MMU, ISB, jump to the high VA of CONT -- with
        ;; the I-cache invalidated after they are written (MMU and caches still off here).
        (unless v7 (error "arm32 board ~A: the MMU trampoline is ARMv7 code" *arm32-cl-board*))
        (let ((cont (lbl)) (x (arm32-cl-identity-pa R)) (enc (arm32-encode-imm R)))
          (unless enc (error "arm32 board ~A: RAM base #x~X is not an ARM immediate" *arm32-cl-board* R))
          (arm32-emit-pcrel-addr buf +arm-r3+ cont)                   ; CONT's PA
          (w (logior #xE2433000 (ash (car enc) 8) (cdr enc)))          ; SUB r3,r3,#R: its VA
          (imm +arm-r4+ x)
          (imm +arm-r0+ #xEE011F10) (arm32-str buf +arm-r0+ +arm-r4+ 0)  ; MCR p15,0,r1,c1,c0,0
          (imm +arm-r0+ #xF57FF06F) (arm32-str buf +arm-r0+ +arm-r4+ 4)  ; ISB
          (imm +arm-r0+ #xE1A0F003) (arm32-str buf +arm-r0+ +arm-r4+ 8)  ; MOV pc,r3
          (w #xF57FF04F)                                              ; DSB
          (arm32-mov-imm buf +arm-r0+ 0 0)
          (w #xEE070F15)                                              ; MCR p15,0,r0,c7,c5,0 ICIALLU
          (w #xF57FF06F)                                              ; ISB
          (w #xE1A0F004)                                              ; MOV pc,r4: to the trampoline
          (here cont)))
      (when (= (arm32-cl-identity-pa R) R)
      (w #xEE011F10)                     ; MCR p15,0,r1,c1,c0,0
      (if v7
          (w #xF57FF06F)                 ; ISB
          (progn (w #xE1A00000)          ; NOP x2: the ARM926's pipeline
                 (w #xE1A00000)))
      ;; still at PA R+..., identity-mapped; PC reads as here+8, so this
      ;; continues at the instruction after the NOP, R lower = its VA.
      ;; With RAM at 0 (versatilepb) PA = VA already.
      ;; (A board whose R lands on the hosted layout switched in its trampoline, before this:
      ;; ARM32-CL-IDENTITY-PA.  Its code never reaches here.)
      (if (zerop R)
          (progn (w #xE1A00000) (w #xE1A00000))
          (let ((enc (arm32-encode-imm R)))
            (unless enc (error "arm32 board ~A: RAM base #x~X is not an ARM immediate" *arm32-cl-board* R))
            (w (logior #xE24FF000 (ash (car enc) 8) (cdr enc)))   ; SUB pc,pc,#R
            (w #xE1A00000))))                                      ; NOP (skipped)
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
      (boot-mark 3 #xC8C4BA :stack)                                  ; the MMU on
      ;; PAGED: the vector table (LDR pc, [pc, #24] x 8, then the handlers' VAs), the frames'
      ;; owners (none: -1), and abort mode's stack at the vector page's top
      (when paged
        (let ((no (lbl)))
          (arm32-ldr buf +arm-r0+ +arm-r8+ 84)
          (arm32-cmp-imm buf +arm-r0+ 0 0)
          (bc +arm-cc-eq+ no)
          (imm +arm-r0+ +arm32-vectors-va+)
          (imm +arm-r1+ #xE59FF018)
          (dotimes (i 8) (arm32-str buf +arm-r1+ +arm-r0+ (* 4 i)))
          (loop for l in (destructuring-bind (v0 v2 v5 v6 v7) vec-entries
                           (list v0 pager-undef v2 pager-pabt pager-dabt v5 v6 v7))
                for i from 0
                do (arm32-emit-pcrel-addr buf +arm-r1+ l)
                   (arm32-str buf +arm-r1+ +arm-r0+ (+ 32 (* 4 i))))
          (imm +arm-r0+ (+ +arm32-vectors-va+ #x400))
          (arm32-ldr buf +arm-r1+ +arm-r8+ 76)
          (imm +arm-r2+ #xFFFFFFFF)
          (let ((top (lbl)) (done (lbl)))
            (here top)
            (arm32-cmp-imm buf +arm-r1+ 0 0)
            (bc +arm-cc-eq+ done)
            (arm32-str buf +arm-r2+ +arm-r0+ 0)
            (arm32-add-imm buf +arm-r0+ +arm-r0+ 0 4)
            (arm32-sub-imm buf +arm-r1+ +arm-r1+ 0 1)
            (arm32-b buf top)
            (here done))
          (w #xE10F0000)                 ; MRS r0, CPSR
          (w #xE3C0001F)                 ; BIC r0, r0, ##x1F
          (w #xE38000D7)                 ; ORR r0, r0, ##xD7: abort mode, IRQ/FIQ off
          (w #xE121F000)                 ; MSR CPSR_c, r0
          (imm +arm-sp+ (+ +arm32-vectors-va+ #x1000))
          (w #xE3C0001F)                 ; BIC r0, r0, ##x1F
          (w #xE38000D3)                 ; ORR r0, r0, ##xD3: back to SVC
          (w #xE121F000)                 ; MSR CPSR_c, r0
          (arm32-load-imm32 buf +arm-sp+ +arm32-cl-stack-top+)
          (here no)))
      ;; the kind map, zeroed past what the core brought (all of it, cold);
      ;; a cold boot zeroes the fixed block (hosted: a fresh mmap)
      (let ((cold (lbl)) (done (lbl)))
        (arm32-ldr buf +arm-r7+ +arm-r8+ 56)
        (arm32-cmp-imm buf +arm-r7+ 0 0)
        (bc +arm-cc-eq+ cold)
        (if paged
            (arm32-ldr buf +arm-r2+ +arm-r8+ 96)                 ; static kind bytes (copied)
            (progn
              (imm +arm-r0+ R)
              (arm32-sub buf +arm-r7+ +arm-r7+ +arm-r0+)         ; the header's VA
              (arm32-ldr buf +arm-r2+ +arm-r7+ 24)))             ; static kind bytes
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
      (arm32-lsr-imm buf +arm-r1+ +arm-r12+ (if (boundp '*arm32-gc-margin-shift*)
                                                 (symbol-value '*arm32-gc-margin-shift*) 2))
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
        (if paged
            (imm +arm-r4+ (+ +arm32-cl-vars-va+ 100))            ; the count (copied)
            (progn (imm +arm-r5+ R)
                   (arm32-sub buf +arm-r4+ +arm-r4+ +arm-r5+)))
        (arm32-ldr buf +arm-r3+ +arm-r4+ (if paged 0 4))         ; the core's count
        (here cold))
      (arm32-str buf +arm-r3+ +arm-r2+ 32)                       ; [0x60] gc_count
      (arm32-load-imm32 buf +arm-r8+ +nil-value+)
      (arm32-mov-imm buf +arm-r11+ 0 0)                          ; base frame
      (boot-mark 4 #xC8C4BA :stack)                                  ; into the Lisp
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
