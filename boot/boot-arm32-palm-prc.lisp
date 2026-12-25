;;;; boot-arm32-palm-prc.lisp -- MODUS.PRC: the Palm OS application that starts Modus on a Palm
;;;; Tungsten|E2, in place of Cocoboot.
;;;;
;;;; One small 68K PilotMain and one ARM resource holding a takeover stub and the second stage
;;;; (boot-arm32-palm-loader.lisp, which reads MODUS.BIN from the SD card).  So the card needs only
;;;; MODUS.BIN (and MODUS.DAT); the application is installed in the Palm by a HotSync.
;;;;
;;;; WHEN IT STARTS.  Tapped in the Launcher (sysAppLaunchCmdNormalLaunch), it starts Modus.  With
;;;; *PALM-PRC-AUTOSTART* (MODUS_PALM_AUTOSTART=1), at each reset (sysAppLaunchCmdSystemReset) it
;;;; registers for the end-of-reset notification (sysNotifyResetFinishedEvent, 'rstf'), and when
;;;; that comes -- unless a hardware button is held (KeyCurrentState), which leaves Palm OS up -- it
;;;; broadcasts its own notification ('Mdus'), deferred: Palm OS delivers that from the running
;;;; application's event loop, the reset done, and then it asks for itself as the next application
;;;; (SysUIAppSwitch), launched as if tapped.  (A first try took over inside the end-of-reset
;;;; notification itself: the device froze at the Palm logo, and a warm reset then left the
;;;; Launcher without its database until a soft reset with the app deleted.  A switch asked for
;;;; inside it did nothing: Palm OS launches its default application after that broadcast.)  A warm reset (the reset button with
;;;; the scroll-up button held) sends no reset launch codes, so it always leaves Palm OS up too: the
;;;; way back from any trouble, and the way to delete the application.
;;;;
;;;; (On the device a front button held through the reset was NOT seen by KeyCurrentState, 2026-12-24:
;;;; the warm reset is the way that works.)
;;;; Leaving Modus by its own "Back to Palm OS" needs no button: Modus leaves an empty file on the card
;;;; (+PALM-PRC-MARK+) before the reset; found and deleted here, it keeps Palm OS up that once.
;;;;
;;;; WHICH PALMS.  It starts only on a model it was tested on (*PALM-PRC-TESTED*), by the code Palm OS
;;;; gives for it (FtrGet of sysFtrNumOEMDeviceID); on any other an alert says so, with the code, and
;;;; Palm OS stays, nothing touched.  To try another model is another build: MODUS_PALM_TRY=D050 makes
;;;; a launcher for that model alone, "ModusTest" -- its own creator, so it can be beside the other,
;;;; and never one that starts by itself.  Below that the ARM part looks at the processor itself.
;;;;
;;;; THE 68K PART is PilotMain and nothing else -- no globals, so no 'data' resource ('code' 0 says
;;;; so); the launch code from SysAppStartup -- hand-assembled below: the screen's bits
;;;; (BmpGetBits of the display window's bitmap), DmGetResource('armc', 1), MemHandleLock,
;;;; PceNativeCall with the screen's bits as its user data.  Palm OS's 68K calling convention: arguments pushed right to left, 16-bit
;;;; integers as words; TRAP #15 and the trap's number; results in D0, pointers in A0.  Numbers from
;;;; the Palm OS 5 SDK (CoreTraps.h, SystemMgr.h, NotifyMgr.h).
;;;;
;;;; THE ARM PART is entered as a PceNativeCall native function, privileged, the MMU on; Palm OS on
;;;; the E2 maps RAM from virtual 0 (physical #xA0000000 at virtual 0, its page tables too: Cocoboot
;;;; relies on the same).  As Cocoboot's arm/boot.c, with the data cache cleaned as well: every
;;;; domain to manager (the page table is written); the page table walked for the physical address
;;;; of each 4 KB of the resource (sections, coarse tables' large, small and XScale extended small
;;;; pages), which must be contiguous; the resource's data cache lines cleaned and the write buffer
;;;; drained (Palm OS may have just copied it from flash: write-back lines not yet in RAM would not
;;;; be seen with the cache off); interrupts off; its physical megabyte mapped at the same virtual
;;;; address and checked; a jump there; the MMU and data cache off; the interrupt controller, GPIO
;;;; edge detection and USB quieted as Cocoboot's setup_xscale_cpu (but not its clocks: below); the ATAGs written at
;;;; RAM + #x100 (16 MB at #xA0000000); and the second stage started at its physical address, r1 =
;;;; 844 (Linux's Tungsten|E2), r2 = the ATAGs.  Anything wrong before the point of no return undoes
;;;; what it did and returns a code to PceNativeCall -- PilotMain sounds the error beep and returns
;;;; it, and Palm OS carries on:
;;;;   #xC0DE0001  the resource's start has no physical page
;;;;   #xC0DE0002  its pages are not physically contiguous (or one has none)
;;;;   #xC0DE0003  the identity mapping did not read back the code
;;;;   #xC0DE0004  not a PXA25x
;;;; PROGRESS.  The stub paints a piece of the screen's top row at each stage (40 pixels, 48 apart),
;;;; hardly seen in the moment it is up, so a hang shows where: 0 red, entered; 1 orange, the resource's
;;;; pages contiguous; 2 yellow, its cache lines cleaned; 3 green, the identity mapping checked,
;;;; jumping to it; 4 cyan, the MMU off; 5 blue, quieted, then the second stage, which paints its
;;;; own.
;;;;
;;;; THE TEST.  PALMTE2-PRC-HARNESS-BYTES is the ARM resource with a few hundred bytes in front that
;;;; set up what Palm OS leaves -- RAM at virtual 0 by cacheable sections, client domains, the MMU and
;;;; both caches on -- and call it as PceNativeCall would.  The build writes it as OUT.prc-test:
;;;; vessel's tools/palm/desk-run.py --loader OUT.prc-test boots the desk through it in QEMU.

(in-package :modus.mvm)

(defconstant +palm-prc-mach+ 844 "Linux's machine number for the Palm Tungsten|E2.")
(defconstant +palm-prc-creator+ "Mdus" "The application's creator code.")
(defvar *palm-prc-autostart* (equal (sb-ext:posix-getenv "MODUS_PALM_AUTOSTART") "1")
  "True (MODUS_PALM_AUTOSTART=1): MODUS.PRC starts Modus after each reset too (see the file header).")

(defparameter *palm-prc-models*
  '(("Zir4" "Tungsten|E2") ("Cct1" "Tungsten|E") ("Frg1" "Tungsten|T") ("Frg2" "Tungsten|T2")
    ("Arz1" "Tungsten|T3") ("TnT5" "Tungsten|T5") ("MT64" "Tungsten|C") ("atlc" "Tungsten|W") ("D050" "T|X")
    ("D051" "Z22") ("Cubs" "Zire") ("Zi21" "Zire 21") ("Zi22" "Zire 31") ("Zpth" "Zire 71") ("Zi72" "Zire 72")
    ("TunX" "LifeDrive") ("H101" "Treo 600") ("H102" "Treo 650") ("D053" "Treo 680"))
  "Device codes and names: palmOne's SDK (palmOneResources.h), and Cocoboot's m68k/mach.c for the E2 and
   the Treo 680.")
(defparameter *palm-prc-tested* '("Zir4") "The models Modus was run on, on the device itself.")

(defvar *palm-prc-try*
  (let ((v (sb-ext:posix-getenv "MODUS_PALM_TRY"))) (and v (plusp (length v)) v))
  "MODUS_PALM_TRY=CODE: a launcher to try that one model with.")
(defun palm-prc-codes ()
  (when *palm-prc-try*
    (unless (assoc *palm-prc-try* *palm-prc-models* :test #'string=)
      (error "MODUS_PALM_TRY=~A: no such model (~{~A~^ ~})" *palm-prc-try* (mapcar #'first *palm-prc-models*)))
    (when *palm-prc-autostart* (error "MODUS_PALM_TRY: a launcher for a trial does not start by itself")))
  (if *palm-prc-try* (list *palm-prc-try*) *palm-prc-tested*))
(defun palm-prc-alert ()
  "What an untested model's owner reads: ^1 is the code."
  (format nil "~A~%~%This Palm's code is \"^1\".~%~%Nothing was changed. See github.com/modus-lisp/vessel"
          (if *palm-prc-try*
              (format nil "This test version is only for the ~A (~A)."
                      (second (assoc *palm-prc-try* *palm-prc-models* :test #'string=)) *palm-prc-try*)
              (format nil "Modus has not been tested on this Palm, so it did not start. It runs on: ~{~A~^, ~}."
                      (mapcar (lambda (c) (second (assoc c *palm-prc-models* :test #'string=))) *palm-prc-tested*)))))
(defun palm-prc-name () (if *palm-prc-try* "ModusTest" "Modus"))

(defun %palm-cp15 (read crn rd crm opc2)
  "MCR/MRC p15, 0, RD, cCRN, cCRM, OPC2 (READ: MRC) as a word."
  (logior #xEE000F10 (if read (ash 1 20) 0) (ash crn 16) (ash rd 12) (ash opc2 5) crm))

(defun palmte2-prc-arm-bytes (&optional (payload (palmte2-sd-loader-bytes)))
  "The ARM resource: the takeover stub (see the file header), then PAYLOAD (the second stage)."
  (let* ((buf (make-arm32-buffer))
         (R (arm32-cl-board :ram-pa))
         (r0 +arm-r0+) (r1 +arm-r1+) (r2 +arm-r2+) (r3 +arm-r3+) (r4 +arm-r4+) (r5 +arm-r5+)
         (r6 +arm-r6+) (r7 +arm-r7+) (r8 +arm-r8+) (r9 +arm-r9+) (r10 +arm-r10+) (r11 +arm-r11+)
         (r12 +arm-r12+) (lr +arm-lr+)
         (entry (mvm-make-label)) (walk (mvm-make-label)) (phys (mvm-make-label))
         (payload-l (mvm-make-label)) (last-l (mvm-make-label)) (out (mvm-make-label))
         (paint (mvm-make-label)))
    (labels ((w (insn) (arm32-emit buf insn))
             (lbl () (mvm-make-label))
             (here (l) (arm32-emit-label buf l))
             (imm (r v) (arm32-load-imm32 buf r v))
             (bc (cc l) (arm32-b-cond buf cc l))
             (dpi (op rd rn v &key (s 0))
               (let ((e (or (arm32-encode-imm v) (error "palm prc: #x~X is no ARM immediate" v))))
                 (arm32-dp-imm buf op rd rn (car e) (cdr e) :s s)))
             (shift (rd rm type amt)
               (arm32-dp-reg buf +arm-dp-mov+ rd 0 rm :shift-type type :shift-amt amt))
             (cmpi (rn v) (dpi +arm-dp-cmp+ 0 rn v :s 1))
             (mcr (crn rd crm opc2) (w (%palm-cp15 nil crn rd crm opc2)))
             (mrc (crn rd crm opc2) (w (%palm-cp15 t crn rd crm opc2)))
             (cpwait ()                       ; XScale: the CP15 change has taken effect
               (mrc 2 r12 0 0) (arm32-mov buf r12 r12) (w #xE24FF004))   ; sub pc, pc, #4
             (fail (code) (imm r0 code) (arm32-b buf out))
             (clear-low (rd rn bits)          ; rd = rn with its low BITS bits cleared
               (shift rd rn +arm-shift-lsr+ bits) (shift rd rd +arm-shift-lsl+ bits))
             (keep-low (rd rn bits)           ; rd = rn's low BITS bits
               (shift rd rn +arm-shift-lsl+ (- 32 bits)) (shift rd rd +arm-shift-lsr+ (- 32 bits)))
             (out32 (addr value) (imm r1 addr) (imm r0 value) (arm32-str buf r0 r1 0))
             (band (n colour physical)        ; band N in COLOUR; the screen from the stack, or r8
               (imm r0 colour) (imm r1 n)
               (if physical (arm32-mov buf r2 r8) (arm32-ldr buf r2 +arm-sp+ 4))
               (arm32-bl buf paint)))
      ;; ---- entry: a NativeFuncType (r0 emulState, r1 user data, r2 call68KFunc) ----
      (here entry)
      (arm32-push buf (logior #x0FF0 (ash 1 lr)))                     ; r4-r11, lr
      (mrc 3 r0 0 0) (arm32-push buf (ash 1 r0))                      ; Palm OS's domains
      (arm32-push buf (ash 1 r1))                                     ; [sp+4]: the screen, virtual
      (imm r0 #xFFFFFFFF) (mcr 3 r0 0 0) (cpwait)                     ; DACR: every domain manager
      (mrc 2 r4 0 0) (clear-low r4 r4 14)                             ; the page table, physical
      (imm r5 R) (arm32-sub buf r5 r4 r5)                             ; ... and virtual (RAM at 0)
      (let ((none (lbl)) (have (lbl)))                                ; [sp]: the screen, physical
        (arm32-ldr buf r0 +arm-sp+ 0) (cmpi r0 0) (bc +arm-cc-eq+ none)
        (arm32-bl buf walk) (cmpi r0 0) (bc +arm-cc-eq+ none)
        (arm32-mov buf r9 r0)                                         ; the bands' last word too,
        (arm32-ldr buf r0 +arm-sp+ 0) (imm r1 (- (* 6 3840) 4)) (arm32-add buf r0 r0 r1)
        (arm32-bl buf walk) (arm32-sub buf r0 r0 r9) (imm r1 (- (* 6 3840) 4))
        (arm32-cmp buf r0 r1) (arm32-mov buf r0 r9) (bc +arm-cc-eq+ have)   ; ... contiguous
        (imm r0 0)
        (here none) (imm r1 0) (arm32-str buf r1 +arm-sp+ 0)          ; no screen: no bands
        (here have) (arm32-push buf (ash 1 r0)))
      (band 0 #xF800 nil)
      ;; the processor: a PXA25x (the PXA255 is #x69052D06), as Linux tells it
      (let ((ok (lbl)))
        (mrc 0 r0 0 0)
        (dpi +arm-dp-bic+ r0 r0 #x0F) (dpi +arm-dp-bic+ r0 r0 #xC00)
        (imm r1 #x69052100) (arm32-cmp buf r0 r1) (bc +arm-cc-eq+ ok) (fail #xC0DE0004) (here ok))
      (arm32-emit-pcrel-addr buf r6 entry)                            ; r6: the resource, virtual
      (arm32-emit-pcrel-addr buf r7 last-l)                           ; r7: its last word
      (arm32-mov buf r0 r6) (arm32-bl buf walk)
      (cmpi r0 0) (let ((ok (lbl))) (bc +arm-cc-ne+ ok) (fail #xC0DE0001) (here ok))
      (arm32-mov buf r8 r0)                                           ; r8: the resource, physical
      ;; every 4 KB of it (and its last word) at the same distance from the start, physical
      (let ((top (lbl)) (bad (lbl)) (done (lbl)))
        (clear-low r9 r6 12)
        (here top)
        (imm r0 #x1000) (arm32-add buf r9 r9 r0)
        (arm32-cmp buf r9 r7) (let ((in (lbl))) (bc +arm-cc-cc+ in) (arm32-mov buf r9 r7) (here in))
        (arm32-mov buf r0 r9) (arm32-bl buf walk)
        (cmpi r0 0) (bc +arm-cc-eq+ bad)
        (arm32-sub buf r0 r0 r8) (arm32-sub buf r1 r9 r6) (arm32-cmp buf r0 r1) (bc +arm-cc-ne+ bad)
        (arm32-cmp buf r9 r7) (bc +arm-cc-cc+ top)
        (arm32-b buf done)
        (here bad) (fail #xC0DE0002)
        (here done))
      (band 1 #xFC00 nil)
      ;; its data cache lines cleaned, the write buffer drained
      (let ((top (lbl)))
        (clear-low r0 r6 5)
        (here top)
        (mcr 7 r0 10 1) (dpi +arm-dp-add+ r0 r0 32)
        (arm32-cmp buf r0 r7) (bc +arm-cc-ls+ top))
      (imm r0 0) (mcr 7 r0 10 4)
      (band 2 #xFFE0 nil)
      ;; interrupts off
      (arm32-mrs buf r0) (dpi +arm-dp-orr+ r0 r0 #xC0) (arm32-msr-c buf r0)
      ;; r10: PHYS, physical; r9: the payload, physical
      (arm32-emit-pcrel-addr buf r0 phys) (arm32-sub buf r0 r0 r6) (arm32-add buf r10 r8 r0)
      (arm32-emit-pcrel-addr buf r0 payload-l) (arm32-sub buf r0 r0 r6) (arm32-add buf r9 r8 r0)
      ;; PHYS's megabyte mapped at its own address: a section, cacheable off, AP 11, domain 0
      (shift r1 r10 +arm-shift-lsr+ 20)
      (arm32-dp-reg buf +arm-dp-add+ r11 r5 r1 :shift-type +arm-shift-lsl+ :shift-amt 2)
      (arm32-ldr buf r4 r11 0)                                        ; r4: the entry it replaces
      (clear-low r0 r10 20) (dpi +arm-dp-orr+ r0 r0 #xC00) (dpi +arm-dp-orr+ r0 r0 #x12)
      (arm32-str buf r0 r11 0)
      (mcr 7 r11 10 1) (imm r0 0) (mcr 7 r0 10 4) (mcr 8 r0 7 0) (cpwait)
      ;; the same code there?
      (let ((same (lbl)))
        (arm32-emit-pcrel-addr buf r0 phys) (arm32-ldr buf r1 r0 0) (arm32-ldr buf r2 r10 0)
        (arm32-cmp buf r1 r2) (bc +arm-cc-eq+ same)
        (arm32-str buf r4 r11 0)                                      ; no: put it back
        (mcr 7 r11 10 1) (imm r0 0) (mcr 7 r0 10 4) (mcr 8 r0 7 0) (cpwait)
        (arm32-mrs buf r0) (dpi +arm-dp-bic+ r0 r0 #xC0) (arm32-msr-c buf r0)
        (fail #xC0DE0003)
        (here same))
      (band 3 #x07E0 nil)
      (arm32-ldr buf r8 +arm-sp+ 0)                                   ; r8: the screen, physical
      (arm32-ldr buf r7 +arm-sp+ 4)                                   ; r7: what PilotMain's :AUTO saw
      (let ((none (lbl)))
        (cmpi r7 0) (bc +arm-cc-eq+ none) (arm32-ldr buf r7 r7 80) (here none))
      (arm32-bx buf r10)
      ;; ---- the error return ----
      (here out)
      (dpi +arm-dp-add+ +arm-sp+ +arm-sp+ 8)                          ; the screen's two words
      (arm32-pop buf (ash 1 r1)) (mcr 3 r1 0 0) (cpwait)              ; Palm OS's domains back
      (arm32-pop buf (logior #x0FF0 (ash 1 15)))                      ; r4-r11, pc
      ;; ---- WALK: r0 a virtual address -> r0 its physical one, or 0.  r1-r3 ----
      (here walk)
      (let ((section (lbl)) (coarse (lbl)) (small (lbl)) (large (lbl)) (none (lbl)))
        (shift r1 r0 +arm-shift-lsr+ 20)
        (arm32-dp-reg buf +arm-dp-add+ r1 r5 r1 :shift-type +arm-shift-lsl+ :shift-amt 2)
        (arm32-ldr buf r2 r1 0)
        (dpi +arm-dp-and+ r3 r2 3)
        (cmpi r3 2) (bc +arm-cc-eq+ section)
        (cmpi r3 1) (bc +arm-cc-eq+ coarse)
        (here none) (imm r0 0) (arm32-bx buf lr)
        (here section)
        (clear-low r2 r2 20) (keep-low r1 r0 20) (arm32-orr buf r0 r2 r1) (arm32-bx buf lr)
        (here coarse)                                                 ; a 1 KB table of 256 pages
        (dpi +arm-dp-bic+ r2 r2 #xFF) (dpi +arm-dp-bic+ r2 r2 #x300)
        (shift r1 r0 +arm-shift-lsr+ 12) (dpi +arm-dp-and+ r1 r1 #xFF)
        (arm32-dp-reg buf +arm-dp-add+ r2 r2 r1 :shift-type +arm-shift-lsl+ :shift-amt 2)
        (imm r1 R) (arm32-sub buf r2 r2 r1)                           ; the table, virtual
        (arm32-ldr buf r2 r2 0)
        (dpi +arm-dp-and+ r3 r2 3)
        (cmpi r3 1) (bc +arm-cc-eq+ large)
        (cmpi r3 0) (bc +arm-cc-eq+ none)
        (here small)                                                  ; 2: small, 3: XScale extended
        (clear-low r2 r2 12) (keep-low r1 r0 12) (arm32-orr buf r0 r2 r1) (arm32-bx buf lr)
        (here large)
        (clear-low r2 r2 16) (keep-low r1 r0 16) (arm32-orr buf r0 r2 r1) (arm32-bx buf lr))
      ;; ---- PAINT: r0 a colour, r1 a band, r2 the screen (0: none).  r0-r3, r12 ----
      (here paint)
      (cmpi r2 0) (w #x012FFF1E)                                      ; bxeq lr
      (arm32-dp-reg buf +arm-dp-orr+ r0 r0 r0 :shift-type +arm-shift-lsl+ :shift-amt 16)
      (shift r12 r1 +arm-shift-lsl+ 5) (shift r3 r1 +arm-shift-lsl+ 6) (arm32-add buf r12 r12 r3)
      (arm32-add buf r2 r2 r12)                                       ; + piece x 48 pixels
      (imm r3 80) (arm32-add buf r3 r2 r3)                            ; 40 of them, one row
      (let ((top (lbl)))
        (here top)
        (arm32-str buf r0 r2 0) (mcr 7 r2 10 1)                       ; through the data cache
        (dpi +arm-dp-add+ r2 r2 4) (arm32-cmp buf r2 r3) (bc +arm-cc-cc+ top))
      (imm r12 0) (mcr 7 r12 10 4)
      (arm32-bx buf lr)
      ;; ---- PHYS: running at the physical address, the MMU about to go ----
      (here phys)
      (mrc 1 r0 0 0)
      (dpi +arm-dp-bic+ r0 r0 #x2300) (dpi +arm-dp-bic+ r0 r0 #x87)   ; V R S, B C A M off
      (dpi +arm-dp-orr+ r0 r0 #x1000)                                 ; the instruction cache on
      (mcr 1 r0 0 0) (cpwait)
      (imm r0 0) (mcr 7 r0 5 0) (mcr 8 r0 7 0)                        ; I-cache, BTB, TLBs
      (mcr 7 r0 6 0)          ; the data caches emptied: Palm OS's dirty lines must not come back
      (band 4 #x07FF t)
      ;; quiet, as Cocoboot's setup_xscale_cpu
      (imm r1 #x4050000C) (arm32-ldr buf r0 r1 0)                     ; GCR: the AC97 link off,
      (dpi +arm-dp-orr+ r0 r0 8) (dpi +arm-dp-bic+ r0 r0 #x100) (arm32-str buf r0 r1 0)  ; no PRIRDY
      (out32 #x40D00004 0) (out32 #x40D00008 0)                       ; ICMR, ICLR
      (dolist (a '(#x40E00030 #x40E00034 #x40E00038 #x40E0003C #x40E00040 #x40E00044))
        (out32 a 0))                                                  ; GPIO edge detection
      (dolist (a '(#x40E00048 #x40E0004C #x40E00050))
        (imm r1 a) (arm32-ldr buf r0 r1 0) (arm32-str buf r0 r1 0))   ; ... and what it saw
      (out32 #x40600000 0)                                            ; UDCCR: USB off
      (imm r1 #x40F00008) (arm32-str buf r7 r1 0)                     ; PSPR: kept for Modus to read
      (band 5 #x001F t)
      ;; CKEN is left alone.  Cocoboot's later source masks it with #x580200 (PXA27x bits): on the
      ;; PXA255 that stops the LCD's clock and the backlight's PWM, and the device went dark with no
      ;; backlight here.  Cocoboot 0.3, which started the second stage on the device, does not.
      ;; the ATAGs: CORE, MEM (16 MB at RAM), NONE
      (imm r1 (+ R #x100))
      (loop for v in (list 5 #x54410001 1 4096 0 4 #x54410002 #x1000000 R 0 0)
            for o from 0 by 4
            do (imm r0 v) (arm32-str buf r0 r1 o))
      (imm r0 0) (imm r1 +palm-prc-mach+) (imm r2 (+ R #x100))
      (arm32-bx buf r9)
      ;; ---- the payload ----
      (here payload-l)
      (let ((bytes (coerce payload 'list)))
        (loop while bytes
              do (let ((word 0))
                   (dotimes (k 4) (setq word (logior word (ash (or (pop bytes) 0) (* 8 k)))))
                   (w word))))
      (here last-l) (w 0)
      (arm32-resolve-fixups buf)
      (arm32-buffer-to-bytes buf))))

;;; ---- the 68K PilotMain -------------------------------------------------------------------------

(defparameter +palm-prc-mark+ "/MODUS.PLM"
  "The empty file on the card that says Modus was left for Palm OS (vessel kernel/palm PD-PALM-OS).")

(defun palmte2-prc-m68k-code (&key (autostart *palm-prc-autostart*))
  "PilotMain (see the file header) as 68K code bytes, entered at its first byte.  The launch code and
its parameter block come from SysAppStartup, as prc-tools' and CodeWarrior's startup code get them."
  (let ((words '()) (labels '()) (fixups '()))
    (labels ((w (&rest ws) (dolist (x ws) (push (logand x #xFFFF) words)))
             (l32 (x) (w (ash x -16) x))
             (pos () (* 2 (length words)))
             (here (name) (push (cons name (pos)) labels))
             (branch (op name) (w op) (push (cons (pos) name) fixups) (w 0))   ; Bcc.W
             (trap (n) (w #x4E4F n))
             (code4 (s) (reduce (lambda (a c) (logior (ash a 8) (char-code c))) s :initial-value 0)))
      ;; the frame: appInfoP -4, prevGlobals -8, globals -12, dbID -16, cardNo -18, result -24,
      ;; the screen's bits -28, the resource's handle -32, a SysNotifyParamType -52 (18 bytes),
      ;; a volume iterator -56, a volume's reference -58, an EventType -84 (24 bytes), the ticks at
      ;; :AUTO -88, the last VFS error -90, a volume seen -92, what :AUTO saw -96, the model's code as
      ;; a string -104 (its end -100)
      (w #x4E56 #xFF98)                       ; link a6,#-104
      (w #x42AE #xFFA0)                       ; clr.l -96(a6)
      (w #x42AE #xFFE8)                       ; clr.l -24(a6)
      (w #x42AE #xFFE4)                       ; clr.l -28(a6)
      (w #x486E #xFFF4 #x486E #xFFF8 #x486E #xFFFC)   ; pea globals, prevGlobals, appInfoP
      (trap #xA08F)                           ; SysAppStartup
      (w #x4FEF 12)                           ; lea 12(sp),sp
      (w #x4A40)                              ; tst.w d0
      (branch #x6600 :ret)                    ; failed: its error
      (w #x206E #xFFFC)                       ; movea.l -4(a6),a0: SysAppInfoType
      (w #x3010)                              ; move.w (a0),d0: cmd
      (branch #x6700 :takeover)               ; sysAppLaunchCmdNormalLaunch (0)
      (when autostart
        (w #x0C40 5) (branch #x6700 :reset)   ; sysAppLaunchCmdSystemReset
        (w #x0C40 51) (branch #x6700 :notify)  ; sysAppLaunchCmdNotify
        (w #x0C40 #x8001) (branch #x6700 :auto)) ; our own (sysAppLaunchCmdCustomBase + 1), from :SWITCH
      (branch #x6000 :exit)
      ;; at a reset: register for the end of it
      (here :reset)
      (branch #x6100 :model)                  ; bsr
      (w #x4A40)                              ; tst.w d0
      (branch #x6700 :exit)                   ; not a model for this: never by itself
      (w #x486E #xFFF0 #x486E #xFFEE)         ; pea dbID; pea cardNo
      (trap #xA0AC)                           ; SysCurAppDatabase(&cardNo, &dbID)
      (w #x508F)                              ; addq.l #8,sp
      (w #x42A7)                              ; clr.l -(sp): userDataP
      (w #x4267)                              ; clr.w -(sp): priority (sysNotifyNormalPriority)
      (w #x42A7)                              ; clr.l -(sp): callbackP (a launch code instead)
      (w #x2F3C) (l32 (code4 "rstf"))         ; move.l #sysNotifyResetFinishedEvent,-(sp)
      (w #x2F2E #xFFF0)                       ; move.l dbID,-(sp)
      (w #x3F2E #xFFEE)                       ; move.w cardNo,-(sp)
      (trap #xA353)                           ; SysNotifyRegister
      (w #x4FEF 20)                           ; lea 20(sp),sp
      (w #x42A7 #x4267 #x42A7)                ; userDataP, priority, callbackP: as above
      (w #x2F3C) (l32 (code4 +palm-prc-creator+))   ; move.l #'Mdus',-(sp): our own, below
      (w #x2F2E #xFFF0)                       ; move.l dbID,-(sp)
      (w #x3F2E #xFFEE)                       ; move.w cardNo,-(sp)
      (trap #xA353)                           ; SysNotifyRegister
      (w #x4FEF 20)                           ; lea 20(sp),sp
      (branch #x6000 :exit)
      ;; a notification: the reset's end (then, no button held, our own, deferred), or our own
      (here :notify)
      (w #x206E #xFFFC)                       ; movea.l -4(a6),a0
      (w #x2068 2)                            ; movea.l 2(a0),a0: cmdPBP, a SysNotifyParamType
      (w #x0C90) (l32 (code4 +palm-prc-creator+))   ; cmpi.l #'Mdus',(a0): notifyType
      (branch #x6700 :switch)
      (w #x0C90) (l32 (code4 "rstf"))         ; cmpi.l #'rstf',(a0)
      (branch #x6600 :exit)
      (trap #xA2A2)                           ; KeyCurrentState
      (w #x4A80)                              ; tst.l d0
      (branch #x6600 :exit)                   ; a button held: Palm OS stays
      ;; not taken over here, inside the reset's broadcast (that froze the device at the Palm logo,
      ;; and cost the Launcher its database), nor switched to (Palm OS launches its default
      ;; application after the broadcast, over a switch asked for in it): our own notification,
      ;; deferred -- Palm OS delivers it from the running application's event loop, the reset done
      (w #x2D7C) (l32 (code4 +palm-prc-creator+)) (w #xFFCC)   ; move.l #'Mdus',-52(a6): notifyType
      (w #x2D7C) (l32 (code4 +palm-prc-creator+)) (w #xFFD0)   ; move.l #'Mdus',-48(a6): broadcaster
      (w #x42AE #xFFD4 #x42AE #xFFD8)         ; clr.l notifyDetailsP; clr.l userDataP
      (w #x426E #xFFDC)                       ; clr.w handled, reserved2
      (w #x4267)                              ; clr.w -(sp): paramSize 0
      (w #x486E #xFFCC)                       ; pea -52(a6)
      (trap #xA356)                           ; SysNotifyBroadcastDeferred
      (w #x5C8F)                              ; addq.l #6,sp
      (branch #x6000 :exit)
      ;; our own, from the event loop: this application asked for as the next one, by its own launch
      ;; code, :AUTO
      (here :switch)
      (w #x486E #xFFF0 #x486E #xFFEE)         ; pea dbID; pea cardNo
      (trap #xA0AC)                           ; SysCurAppDatabase(&cardNo, &dbID)
      (w #x508F)                              ; addq.l #8,sp
      (w #x42A7)                              ; clr.l -(sp): cmdPBP
      (w #x3F3C #x8001)                       ; move.w #$8001,-(sp): :AUTO
      (w #x2F2E #xFFF0)                       ; move.l dbID,-(sp)
      (w #x3F2E #xFFEE)                       ; move.w cardNo,-(sp)
      (trap #xA0A7)                           ; SysUIAppSwitch
      (w #x4FEF 12)                           ; lea 12(sp),sp
      (branch #x6000 :exit)
      ;; started by itself after a reset: did Modus leave its mark ("Back to Palm OS")?  Then Palm OS
      ;; stays, this once.  The card is mounted from the running application's event loop, after the
      ;; reset's end (looked for in the notification, the mark was not seen, on the device): so
      ;; events are handled here until there is a volume, 3 s at most
      (when autostart
        (here :auto)
        (trap #xA0F7) (w #x2D40 #xFFA8)       ; TimGetTicks -> -88(a6)
        (here :poll)
        (branch #x6100 :marked)               ; bsr
        (w #x4A40)                            ; tst.w d0
        (branch #x6B00 :go)                   ; bmi: a volume, no mark
        (branch #x6600 :exit)                 ; the mark: Palm OS stays
        (trap #xA0F7) (w #x90AE #xFFA8)       ; TimGetTicks; sub.l -88(a6),d0
        (w #x0C80 0 300)                      ; cmpi.l #300,d0
        (branch #x6400 :go)                   ; bcc: no card
        (w #x2F3C 0 10 #x486E #xFFAC)         ; move.l #10,-(sp); pea -84(a6)
        (trap #xA11D) (w #x508F)              ; EvtGetEvent(&event, 10 ticks); addq.l #8,sp
        (w #x0C6E 22 #xFFAC)                  ; cmpi.w #appStopEvent,-84(a6)
        (branch #x6700 :exit)                 ; another application is wanted
        (w #x486E #xFFAC)                     ; pea -84(a6)
        (trap #xA0A9) (w #x588F)              ; SysHandleEvent(&event); addq.l #4,sp
        (branch #x6000 :poll)
        ;; what was seen, for Modus to read in PSPR (its bytes the other way round): $8000 + the
        ;; ticks waited, the last VFS error
        (here :go)
        (trap #xA0F7) (w #x90AE #xFFA8)       ; TimGetTicks; sub.l -88(a6),d0
        (w #x0040 #x8000 #x4840)              ; ori.w #$8000,d0; swap d0
        (w #x302E #xFFA6 #x2D40 #xFFA0))      ; move.w -90(a6),d0; move.l d0,-96(a6)
      ;; take over: a click, the screen's bits, the ARM resource, locked, called
      (here :takeover)
      (branch #x6100 :model)                  ; bsr
      (w #x4A40)                              ; tst.w d0
      (branch #x6600 :tested)
      (branch #x487A :empty)                  ; pea :empty(pc): ^3
      (branch #x487A :empty)                  ; ^2
      (w #x486E #xFF98)                       ; pea -104(a6): ^1, the code
      (w #x3F3C 1000)                         ; move.w #1000,-(sp)
      (trap #xA194)                           ; FrmCustomAlert
      (w #x4FEF 14)                           ; lea 14(sp),sp
      (branch #x6000 :exit)
      (here :tested)
      (w #x3F3C 6)                            ; move.w #sndConfirmation,-(sp)
      (trap #xA234)                           ; SndPlaySystemSound
      (w #x548F)                              ; addq.l #2,sp
      (trap #xA200)                           ; WinGetDisplayWindow
      (w #x2008)                              ; move.l a0,d0
      (branch #x6700 :noscreen)
      (w #x2F08) (trap #xA3A2) (w #x588F)     ; WinGetBitmap(it)
      (w #x2008) (branch #x6700 :noscreen)
      (w #x2F08) (trap #xA376) (w #x588F)     ; BmpGetBits(that)
      (w #x2D48 #xFFE4)                       ; move.l a0,-28(a6)
      (w #x216E #xFFA0 80)                    ; move.l -96(a6),80(a0): between the stub's pieces
      (here :noscreen)
      (w #x3F3C 1)                            ; move.w #1,-(sp)
      (w #x2F3C) (l32 (code4 "armc"))         ; move.l #'armc',-(sp)
      (trap #xA05F)                           ; DmGetResource
      (w #x5C8F)                              ; addq.l #6,sp
      (w #x2008)                              ; move.l a0,d0
      (branch #x6700 :exit)                   ; no resource
      (w #x2D48 #xFFE0)                       ; move.l a0,-32(a6): its handle
      (w #x2F08)                              ; move.l a0,-(sp)
      (trap #xA021)                           ; MemHandleLock
      (w #x588F)                              ; addq.l #4,sp
      (w #x2F2E #xFFE4)                       ; move.l -28(a6),-(sp): userDataP, the screen
      (w #x2F08)                              ; move.l a0,-(sp): the native function
      (trap #xA45A)                           ; PceNativeCall: back only if the stub could not
      (w #x508F)                              ; addq.l #8,sp
      (w #x2D40 #xFFE8)                       ; move.l d0,-24(a6): its code
      (w #x2F2E #xFFE0) (trap #xA022) (w #x588F)   ; MemHandleUnlock(the handle): it came back,
      (w #x2F2E #xFFE0) (trap #xA061) (w #x588F)   ; DmReleaseResource(it)      so let it go
      (w #x4AAE #xFFE8)                       ; tst.l -24(a6)
      (branch #x6700 :exit)
      (w #x3F3C 3)                            ; move.w #sndError,-(sp)
      (trap #xA234)                           ; SndPlaySystemSound: it could not
      (w #x548F)                              ; addq.l #2,sp
      (here :exit)
      (w #x2F2E #xFFF4 #x2F2E #xFFF8 #x2F2E #xFFFC)   ; globals, prevGlobals, appInfoP
      (trap #xA090)                           ; SysAppExit
      (w #x4FEF 12)                           ; lea 12(sp),sp
      (w #x202E #xFFE8)                       ; move.l -24(a6),d0
      (here :ret)
      (w #x4E5E #x4E75)                       ; unlk a6; rts
      ;; :MODEL -- the device's code at -104(a6) ("????": Palm OS did not say), d0 = 1 if it is ours
      (here :model)
      (w #x42AE #xFF9C)                       ; clr.l -100(a6)
      (w #x2D7C) (l32 (code4 "????")) (w #xFF98)   ; move.l #'????',-104(a6)
      (w #x486E #xFF98)                       ; pea -104(a6)
      (w #x3F3C 21)                           ; move.w #sysFtrNumOEMDeviceID,-(sp)
      (w #x2F3C) (l32 (code4 "psys"))         ; move.l #sysFtrCreator,-(sp)
      (trap #xA27B)                           ; FtrGet
      (w #x4FEF 10)                           ; lea 10(sp),sp
      (dolist (c (palm-prc-codes))
        (w #x0CAE) (l32 (code4 c)) (w #xFF98) ; cmpi.l #code,-104(a6)
        (branch #x6700 :ours))
      (w #x7000 #x4E75)                       ; moveq #0,d0; rts
      (here :ours)
      (w #x7001 #x4E75)                       ; moveq #1,d0; rts
      (here :empty) (w 0)
      ;; :MARKED -- the mark file deleted from each volume in turn: d0 = 1 once one had it, -1 if none
      ;; did (or it could not be deleted: a locked card), 0 if there is no volume
      (when autostart
        (here :marked)
        (w #x42AE #xFFC8 #x426E #xFFA4)       ; clr.l -56(a6): vfsIteratorStart; clr.w -92(a6)
        (here :volume)
        (w #x0CAE #xFFFF #xFFFF #xFFC8)       ; cmpi.l #vfsIteratorStop,-56(a6)
        (branch #x6700 :unmarked)
        (w #x486E #xFFC8 #x486E #xFFC6)       ; pea -56(a6); pea -58(a6)
        (w #x741B) (trap #xA348)              ; moveq #27,d2: VFSVolumeEnumerate(&volume, &iterator)
        (w #x508F #x3D40 #xFFA6)              ; addq.l #8,sp; move.w d0,-90(a6)
        (branch #x6600 :unmarked)             ; no (more) volumes
        (w #x3D7C 1 #xFFA4)                   ; move.w #1,-92(a6)
        (branch #x487A :mark-path)            ; pea :mark-path(pc)
        (w #x3F2E #xFFC6)                     ; move.w -58(a6),-(sp)
        (w #x7408) (trap #xA348)              ; moveq #8,d2: VFSFileDelete(volume, path)
        (w #x5C8F #x3D40 #xFFA6)              ; addq.l #6,sp; move.w d0,-90(a6)
        (branch #x6600 :volume)               ; not there: the next
        (w #x7001 #x4E75)                     ; moveq #1,d0; rts
        (here :unmarked)
        (w #x302E #xFFA4 #x4440 #x4E75)       ; move.w -92(a6),d0; neg.w d0; rts
        (here :mark-path)
        (loop for (a b) on (append (map 'list #'char-code +palm-prc-mark+) '(0 0)) by #'cddr
              while b do (w (logior (ash a 8) b)))))
    (let ((v (coerce (reverse words) 'vector)))
      (dolist (f fixups)
        (let ((target (cdr (assoc (cdr f) labels))))
          ;; the displacement counts from the extension word's own address
          (setf (aref v (floor (car f) 2)) (logand (- target (car f)) #xFFFF))))
      (let ((out (make-array (* 2 (length v)) :element-type '(unsigned-byte 8))))
        (loop for x across v for i from 0
              do (setf (aref out (* 2 i)) (ash x -8) (aref out (1+ (* 2 i))) (logand x #xFF)))
        out))))

;;; ---- the icon ----------------------------------------------------------------------------------

(defparameter +palm-prc-icon+
  '("................................"
    "........XXXXXXXXXXXXXXXX........"
    ".......XXXXXXXXXXXXXXXXXX......."
    ".......XXXXXXXXXXXXXXXXXX......."
    ".......XXXXX..XXXX..XXXXX......."
    ".......XXXX..XXXXXX..XXXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXX..XXXXXXXX..XXX......."
    ".......XXXX..XXXXXX..XXXX......."
    ".......XXXXX..XXXX..XXXXX......."
    ".......XXXXXXXXXXXXXXXXXX......."
    ".......XXXXXXXXXXXXXXXXXX......."
    "........XXXXXXXXXXXXXXXX........"
    "................................"
    "................................"
    "................................")
  "The Launcher's icon, 32 x 22, one bit: the desk's Lisp icon, () on a block.")

(defun %palm-prc-bitmap (rows)
  "ROWS (strings of . and X) as a Palm OS BitmapType, version 1, one bit a pixel."
  (let* ((h (length rows)) (wd (length (first rows))) (rb (* 2 (ceiling wd 16)))
         (out (list (ash wd -8) (logand wd #xFF) (ash h -8) (logand h #xFF) (ash rb -8) (logand rb #xFF)
                    0 0 1 1 0 0 0 0 0 0)))       ; flags, pixelSize 1, version 1, the rest 0
    (dolist (row rows)
      (dotimes (b rb)
        (let ((byte 0))
          (dotimes (k 8)
            (let ((x (+ (* 8 b) k)))
              (when (and (< x wd) (char= (char row x) #\X)) (setq byte (logior byte (ash #x80 (- k)))))))
          (setq out (append out (list byte))))))
    out))

;;; ---- the PRC -----------------------------------------------------------------------------------

(defun palmte2-prc-bytes (&optional (arm (palmte2-prc-arm-bytes)))
  "MODUS.PRC: a Palm OS resource database, type 'appl', creator +PALM-PRC-CREATOR+."
  (labels ((u16 (v) (list (ldb (byte 8 8) v) (ldb (byte 8 0) v)))
           (u32 (v) (list (ldb (byte 8 24) v) (ldb (byte 8 16) v) (ldb (byte 8 8) v) (ldb (byte 8 0) v)))
           (str (s n) (let ((l (map 'list #'char-code s))) (append l (make-list (- n (length l)) :initial-element 0))))
           (cstr (s) (append (map 'list #'char-code s) (list 0))))
    (let* ((now (- (encode-universal-time 0 0 0 9 12 2026 0) (* 1460 86400)))   ; from 1904: fixed,
                                                                                 ; the same bytes each build
           (resources
             (list (list "code" 0 (append (u32 #x28) (u32 0) (u32 8) (u32 #x20)  ; no globals
                                          (u16 0) (u16 #x3F3C) (u16 1) (u16 #xA9F0)))
                   (list "code" 1 (coerce (palmte2-prc-m68k-code) 'list))
                   (list "armc" 1 (coerce arm 'list))
                   (list "pref" 0 (append (u16 30) (u32 #x1000) (u32 #x1000)))
                   (list "tAIB" 1000 (%palm-prc-bitmap +palm-prc-icon+))
                   (list "tAIN" 1000 (cstr (palm-prc-name)))
                   (list "Talt" 1000 (append (u16 0) (u16 0) (u16 1) (u16 0) (cstr "Modus") (cstr (palm-prc-alert)) (cstr "OK")))
                   (list "tver" 1 (cstr "1.0"))))
           (n (length resources))
           (offset (+ 78 (* 10 n) 2))
           (out (append (str (palm-prc-name) 32) (u16 1) (u16 1) (u32 now) (u32 now) (u32 0) (u32 0)
                        (u32 0) (u32 0) (str "appl" 4) (str (if *palm-prc-try* "MdsT" +palm-prc-creator+) 4)
                        (u32 0) (u32 0) (u16 n))))
      (dolist (r resources)
        (setq out (append out (str (first r) 4) (u16 (second r)) (u32 offset)))
        (incf offset (length (third r))))
      (setq out (append out (list 0 0)))
      (dolist (r resources) (setq out (append out (third r))))
      (coerce out '(vector (unsigned-byte 8))))))

;;; ---- the QEMU test: Palm OS's state, then the ARM resource -------------------------------------

(defun palmte2-prc-harness-bytes (&optional (arm (palmte2-prc-arm-bytes)))
  "A raw image for QEMU's palmte2 machine (started at RAM + #xE00000, the MMU off): the ARM
resource copied to RAM + #xC00000, a page table at RAM + #xD00000 as Palm OS's -- RAM's 16 MB at
virtual 0 by cacheable sections, the peripherals and this code at their own addresses -- client
domains, the MMU and both caches on, a stack at virtual #xB00000, and the resource called at virtual
#xC00000 as PceNativeCall calls a native function.  Back from it (it could not take over), its code
on FFUART: PRC! and eight hex digits."
  (let* ((buf (make-arm32-buffer))
         (R (arm32-cl-board :ram-pa))
         (dest (+ R #xC00000)) (tt (+ R #xD00000))
         (r0 +arm-r0+) (r1 +arm-r1+) (r2 +arm-r2+) (r3 +arm-r3+) (r4 +arm-r4+) (sp +arm-sp+)
         (resource (mvm-make-label)))
    (labels ((w (insn) (arm32-emit buf insn))
             (lbl () (mvm-make-label))
             (here (l) (arm32-emit-label buf l))
             (imm (r v) (arm32-load-imm32 buf r v))
             (bc (cc l) (arm32-b-cond buf cc l))
             (dpi (op rd rn v &key (s 0))
               (let ((e (or (arm32-encode-imm v) (error "palm prc: #x~X is no ARM immediate" v))))
                 (arm32-dp-imm buf op rd rn (car e) (cdr e) :s s)))
             (mcr (crn rd crm opc2) (w (%palm-cp15 nil crn rd crm opc2)))
             (mrc (crn rd crm opc2) (w (%palm-cp15 t crn rd crm opc2)))
             (copy-loop (dst src n)          ; r0 dst, r1 src, r2 count (words); r3
               (imm r0 dst) (arm32-mov buf r1 src) (imm r2 n)
               (let ((top (lbl)))
                 (here top)
                 (arm32-ldr buf r3 r1 0) (arm32-str buf r3 r0 0)
                 (dpi +arm-dp-add+ r0 r0 4) (dpi +arm-dp-add+ r1 r1 4)
                 (dpi +arm-dp-sub+ r2 r2 1) (dpi +arm-dp-cmp+ 0 r2 0 :s 1) (bc +arm-cc-ne+ top)))
             (section (va pa attrs) (imm r1 (+ tt (* 4 (ash va -20)))) (imm r0 (logior pa attrs))
               (arm32-str buf r0 r1 0)))
      ;; the resource to RAM + #xC00000
      (arm32-emit-pcrel-addr buf r4 resource)
      (copy-loop dest r4 (ceiling (length arm) 4))
      ;; the page table: zeroed, then RAM at 0, the peripherals and this code at their own places
      (imm r0 0) (imm r1 tt) (imm r2 4096)
      (let ((top (lbl)))
        (here top) (arm32-str buf r0 r1 0) (dpi +arm-dp-add+ r1 r1 4)
        (dpi +arm-dp-sub+ r2 r2 1) (dpi +arm-dp-cmp+ 0 r2 0 :s 1) (bc +arm-cc-ne+ top))
      (dotimes (i 16) (section (* i #x100000) (+ R (* i #x100000)) #xC1E))     ; cacheable
      (loop for mb from #x400 below #x420 do (section (ash mb 20) (ash mb 20) #xC12))
      (section #x44000000 #x44000000 #xC12)
      (section (+ R #xE00000) (+ R #xE00000) #xC1E)
      ;; client domains, the table, the MMU and the caches on
      (imm r0 #x55555555) (mcr 3 r0 0 0)
      (imm r0 tt) (mcr 2 r0 0 0)
      (imm r0 0) (mcr 8 r0 7 0)
      (mrc 1 r0 0 0) (dpi +arm-dp-orr+ r0 r0 #x1000) (dpi +arm-dp-orr+ r0 r0 5) (mcr 1 r0 0 0)
      (mrc 2 r0 0 0) (arm32-mov buf r0 r0) (w #xE24FF004)
      ;; called as a native function
      (imm sp #xB00000)
      (imm r0 0) (imm r1 #xA00000) (imm r2 0)                       ; user data: a "screen" in RAM
      (imm r3 #xC00000) (arm32-mov buf +arm-lr+ +arm-pc+) (arm32-bx buf r3)
      ;; back: its code on the console
      (arm32-mov buf r4 r0)
      (imm r1 #x40100000)
      (imm r0 3) (arm32-str buf r0 r1 #x0C) (imm r0 #x40) (arm32-str buf r0 r1 #x04)   ; FFUART on, 8N1
      (dolist (c (coerce (format nil "~%PRC! ") 'list)) (imm r0 (char-code c)) (arm32-str buf r0 r1 0))
      (imm r2 28)
      (let ((top (lbl)) (digit (lbl)))
        (here top)
        (arm32-dp-reg-shift buf +arm-dp-mov+ r0 0 r4 +arm-shift-lsr+ r2)
        (dpi +arm-dp-and+ r0 r0 #xF)
        (dpi +arm-dp-cmp+ 0 r0 10 :s 1) (bc +arm-cc-cc+ digit)
        (dpi +arm-dp-add+ r0 r0 7)
        (here digit) (dpi +arm-dp-add+ r0 r0 48) (arm32-str buf r0 r1 0)
        (dpi +arm-dp-sub+ r2 r2 4) (dpi +arm-dp-cmp+ 0 r2 0 :s 1) (bc +arm-cc-ge+ top))
      (imm r0 10) (arm32-str buf r0 r1 0)
      (let ((top (lbl))) (here top) (arm32-b buf top))
      (here resource)
      (let ((bytes (coerce arm 'list)))
        (loop while bytes
              do (let ((word 0))
                   (dotimes (k 4) (setq word (logior word (ash (or (pop bytes) 0) (* 8 k)))))
                   (w word))))
      (arm32-resolve-fixups buf)
      (arm32-buffer-to-bytes buf))))
