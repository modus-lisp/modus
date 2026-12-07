;;;; ppcmac-wifi.lisp -- the AirPort Extreme (Broadcom BCM4306, PCI 14E4:4320): its
;;;; Sonics Silicon Backplane, so far -- power, the core list, the SPROM.
;;;;
;;;; From Linux 5.15's drivers/ssb (pci.c, scan.c).  The order matters more than
;;;; anything here: Open Firmware leaves the card's crystal and PLL OFF, and a
;;;; BAR0 access in that state hung a PowerBook6,4 outright (2026-12-07).  They
;;;; come up through PCI CONFIG space -- GPIO registers #xB0 in, #xB4 out, #xB8
;;;; out-enable; XTAL #x40, PLL #x80 (power-DOWN, active high) -- and nothing
;;;; touches BAR0 until GPIO_IN says the crystal runs (WIFI-POWER-UP).
;;;;
;;;; PCI config cycles go through Uni-N (Linux powermac/pci.c): the address word
;;;; (CFA0 on the bridge's own bus: 1<<slot | func<<8 | offset&#xFC) written to
;;;; bridge+#x800000 and read back until it sticks, the data at bridge+#xC00000 +
;;;; (offset & 7).  Both little-endian; reached with %PPCMAC-PHYS, as every BAT
;;;; is taken.  BAR0's 8 KB: +#x000 the core the window (config #x80 =
;;;; #x18000000 + index*#x1000) selects, +#x1000 the SPROM (16-bit reads only).
;;;;
;;;; Not yet: core reset, firmware, the PHY, DMA -- see bcm4306-wifi-spec.md in
;;;; the work notes.  QEMU's model: -device bcm4306 (the same backplane, the
;;;; crystal gate -- a cold access kills it -- and a SPROM).

(in-package :cl-user)

(defvar *wifi* nil "The card once WIFI-FIND found it: a plist.")
(defvar *wifi-log* nil)

(defun wifi-log (fmt &rest args)
  (push (apply #'format nil fmt args) *wifi-log*)
  (when (> (length *wifi-log*) 60) (setq *wifi-log* (subseq *wifi-log* 0 60))))

(defun %bswap32 (v)
  (logior (ash (logand v #xFF) 24) (ash (logand (ash v -8) #xFF) 16)
          (ash (logand (ash v -16) #xFF) 8) (logand (ash v -24) #xFF)))

;;; ---- PCI config space through Uni-N -------------------------------------------------

(defun %cfg-addr (bridge bus first-bus devfn off)
  (declare (ignore bridge))
  (if (= bus first-bus)
      (logior (ash 1 (ash devfn -3)) (ash (logand devfn 7) 8) (logand off #xFC))
      (logior (ash bus 16) (ash devfn 8) (logand off #xFC) 1)))

(defun %cfg-select (w off)
  "Point the bridge at register OFF of the card; the data's PA."
  (let* ((bridge (getf w :bridge))
         (ca (%cfg-addr bridge (getf w :bus) (getf w :first-bus) (getf w :devfn) off))
         (addr-pa (+ bridge #x800000)))
    (dotimes (i 50 (error "Uni-N config address did not stick"))
      (modus-int::ppcmac-phys-out32 addr-pa (%bswap32 ca))
      (when (= (%bswap32 (modus-int::ppcmac-phys-in32 addr-pa)) ca) (return)))
    (+ bridge #xC00000 (logand off 4))))

(defun wifi-cfg (off &optional (w *wifi*))
  "The card's 32-bit config register OFF (4-aligned)."
  (%bswap32 (modus-int::ppcmac-phys-in32 (%cfg-select w off))))

(defun wifi-cfg! (off v &optional (w *wifi*))
  (modus-int::ppcmac-phys-out32 (%cfg-select w off) (%bswap32 v))
  v)

;;; ---- finding it -------------------------------------------------------------------

(defun wifi-find ()
  "The BCM43xx's device-tree node, its bridge and slot: a plist, or NIL.  Reads
   only the device tree."
  (dolist (n (dt-all))
    (when (and (eql (first (dt-words n "vendor-id")) #x14E4)
               (member (first (dt-words n "device-id")) '(#x4320 #x4318 #x4306)))
      (let* ((reg (first (dt-words n "reg")))
             (parent (dtn-parent n))
             (bridge (and parent (first (dt-words parent "reg"))))
             (range (and parent (dt-words parent "bus-range")))
             (aa (dt-words n "assigned-addresses")) (bar0 nil))
        (loop while (>= (length aa) 5)
              do (when (= (mod (first aa) 256) #x10) (setq bar0 (third aa)))
                 (setq aa (nthcdr 5 aa)))
        (return
          (setq *wifi*
                (list :node (dt-path n) :bridge bridge
                      :bus (ldb (byte 8 16) reg) :first-bus (or (first range) 0)
                      :devfn (ldb (byte 8 8) reg)
                      :device (first (dt-words n "device-id"))
                      :bar0 bar0 :va (and bar0 (mac-pa->va bar0))
                      :powered nil)))))))

;;; ---- power ------------------------------------------------------------------------

(defconstant +ssb-xtal+ #x40)
(defconstant +ssb-pll+ #x80)

(defun wifi-power-up ()
  "Linux's ssb_pci_xtal(XTAL|PLL, on): only config cycles.  T when GPIO_IN
   then shows the crystal running."
  (let* ((in (wifi-cfg #xB0)) (out (wifi-cfg #xB4))
         (outen (logior (wifi-cfg #xB8) +ssb-xtal+ +ssb-pll+)))
    (when (zerop (logand in +ssb-xtal+))
      (setq out (logior out +ssb-xtal+ +ssb-pll+))   ; crystal on, PLL still down
      (wifi-cfg! #xB4 out)
      (wifi-cfg! #xB8 outen)
      (usb-ms 1)
      (setq out (logand out (lognot +ssb-pll+)))      ; PLL on
      (wifi-cfg! #xB4 out)
      (usb-ms 5)
      ;; PCI_STATUS: written back without SIG_TARGET_ABORT, as Linux does
      ;; (its other latched bits are write-1-to-clear, so they clear)
      (let ((cs (wifi-cfg #x04)))
        (wifi-cfg! #x04 (logand cs (lognot (ash #x0800 16))))))
    (setf (getf *wifi* :powered) (logtest (wifi-cfg #xB0) +ssb-xtal+))))

(defun %wifi-guard ()
  "The guard every MMIO goes through: none before the power up."
  (unless (and *wifi* (getf *wifi* :powered))
    (error "AirPort: BAR0 before WIFI-POWER-UP (this hangs a PowerBook)")))

;;; BAR0 through boot-ppcmac's device window when it lies there (a PowerBook6,4:
;;; #x80084000), else word by word through %PPCMAC-PHYS (QEMU's OpenBIOS puts it
;;; past the window).  The trap is 32-bit only, so a 16-bit read there takes the
;;; word around it -- fine on QEMU's model; real hardware has the window.
(defun wifi-rd (off)
  (%wifi-guard)
  (let ((va (getf *wifi* :va)))
    (if va
        (le (+ va off))
        (%bswap32 (modus-int::ppcmac-phys-in32 (+ (getf *wifi* :bar0) off))))))

(defun wifi-wr (off v)
  (%wifi-guard)
  (let ((va (getf *wifi* :va)))
    (if va
        (le! (+ va off) v)
        (modus-int::ppcmac-phys-out32 (+ (getf *wifi* :bar0) off) (%bswap32 v)))))

(defun wifi-rd16 (off)
  (%wifi-guard)
  (let ((va (getf *wifi* :va)))
    (if va
        (let ((v (mem-ref (+ va off) :u16)))
          (logior (ash (logand v #xFF) 8) (ash v -8)))
        (ldb (byte 16 (* 8 (logand off 2))) (wifi-rd (logand off (lognot 3)))))))

;;; ---- the backplane ----------------------------------------------------------------

(defun wifi-switch-core (i)
  "Point BAR0's window at core I (Linux ssb_pci_switch_coreidx)."
  (let ((want (+ #x18000000 (* i #x1000))))
    (dotimes (k 50 (error "AirPort: window did not switch to core ~D" i))
      (wifi-cfg! #x80 want)
      (when (= (wifi-cfg #x80) want) (return i)))))

(defun %idhigh-core (x) (ash (logand x #x8FF0) -4))
(defun %idhigh-rev (x) (logior (logand x #xF) (ash (logand x #x7000) -8)))

(defun wifi-scan ()
  "The cores: a list (INDEX CORE-ID REV) each, and the chip ID (Linux
   ssb_bus_scan).  Needs the power up."
  (wifi-switch-core 0)
  (let* ((id0 (wifi-rd #xFFC)) (chip nil) (n 0))
    (if (= (%idhigh-core id0) #x800)
        (let ((cid (wifi-rd 0)))
          (setq chip (logand cid #xFFFF))
          (when (>= (%idhigh-rev id0) 4) (setq n (ldb (byte 4 24) cid))))
        (setq chip #x4309))
    (when (zerop n)
      (setq n (case chip (#x4306 6) (#x4309 6) (t 6))))
    (let ((cores (loop for i below n
                       collect (progn (wifi-switch-core i)
                                      (let ((x (wifi-rd #xFFC)))
                                        (list i (%idhigh-core x) (%idhigh-rev x)))))))
      (setf (getf *wifi* :chip) chip (getf *wifi* :cores) cores)
      (values cores chip))))

;;; ---- SPROM ------------------------------------------------------------------------

(defun %crc8-byte (crc b)
  (setq crc (logxor crc b))
  (dotimes (i 8 crc)
    (setq crc (if (logtest crc 1) (logxor (ash crc -1) #xAB) (ash crc -1)))))

(defun wifi-sprom ()
  "The SPROM's 64 words, its CRC checked (Linux ssb/pci.c): (values WORDS OK)."
  (let ((w (make-array 64)) (crc #xFF))
    (dotimes (i 64) (setf (svref w i) (wifi-rd16 (+ #x1000 (* 2 i)))))
    (dotimes (i 63)
      (setq crc (%crc8-byte (%crc8-byte crc (logand (svref w i) #xFF)) (ash (svref w i) -8))))
    (setq crc (logxor (%crc8-byte crc (logand (svref w 63) #xFF)) #xFF))
    (values w (= crc (ash (svref w 63) -8)))))

(defun wifi-mac ()
  "The card's 802.11 address (SPROM il0mac, byte offset #x48) as a string."
  (multiple-value-bind (w ok) (wifi-sprom)
    (setf (getf *wifi* :sprom-ok) ok)
    (format nil "~{~2,'0X~^:~}"
            (loop for k from 0 below 3
                  for v = (svref w (+ (/ #x48 2) k))
                  append (list (ash v -8) (logand v #xFF))))))

(defun wifi-init ()
  "Find, power, scan; a short summary, or NIL when there is no card."
  (when (wifi-find)
    (wifi-power-up)
    (if (not (getf *wifi* :powered))
        (list :no-crystal)
        (multiple-value-bind (cores chip) (wifi-scan)
          (list :chip chip :cores cores :mac (wifi-mac) :sprom-ok (getf *wifi* :sprom-ok))))))

;;; BAR0 where 16-bit accesses reach it.  On a PowerBook6,4 Open Firmware put it
;;; inside boot-ppcmac's device window (#x80084000); QEMU's OpenBIOS puts it past
;;; the window, so it is moved to a free 8 KB in there -- checked against every
;;; BAR the device tree assigns.  Config cycles only: safe with the crystal off.
(defun %pa-taken-p (lo hi)
  (dolist (n (dt-all) nil)
    (let ((a (dt-words n "assigned-addresses")))
      (loop while (>= (length a) 5)
            do (let ((b (third a)) (sz (fifth a)))
                 (when (and (< lo (+ b sz)) (< b hi)
                            (not (eql b (getf *wifi* :bar0))))
                   (return-from %pa-taken-p t)))
               (setq a (nthcdr 5 a))))))

(defun wifi-place-bar0 ()
  (unless (getf *wifi* :va)
    (let ((pa (loop for pa from #x80090000 below #x81000000 by #x2000
                    when (and (mac-pa->va pa) (mac-pa->va (+ pa #x1FFF))
                              (not (%pa-taken-p pa (+ pa #x2000))))
                      return pa)))
      (when pa
        (let ((cmd (wifi-cfg #x04)))
          (wifi-cfg! #x04 (logand cmd (lognot 2)))           ; memory decode off
          (wifi-cfg! #x10 pa)
          (wifi-cfg! #x04 (logior (logand cmd #xFFFF) 6))     ; memory + bus master
          (when (= (logand (wifi-cfg #x10) #xFFFFFFF0) pa)
            (wifi-log "BAR0 moved to #x~X" pa)
            (setf (getf *wifi* :bar0) pa (getf *wifi* :va) (mac-pa->va pa)))))))
  ;; bus master for DMA, whoever placed it
  (wifi-cfg! #x04 (logior (logand (wifi-cfg #x04) #xFFFF) 6))
  (getf *wifi* :va))

;;;; ===================================================================================
;;;; The 802.11 core: reset, firmware, MAC, DMA -- to received beacons and a sent frame.
;;;; From Linux 5.15's b43 (main.c, dma.c, xmit.c, phy_g.c) via bcm4306-wifi-spec.md;
;;;; section numbers below are the spec's.  Not yet: the G-PHY's full init and its
;;;; calibrations (b43_phy_initg, radio_init2050, LO) -- the radio is only switched on
;;;; and tuned, which QEMU's model takes; a real card will want the rest.
;;;; ===================================================================================

(defun wifi-wr16 (off v)
  "A 16-bit register write: only through the device window (the PowerBook's
   case, and QEMU's once WIFI-PLACE-BAR0 moved BAR0 there)."
  (%wifi-guard)
  (let ((va (or (getf *wifi* :va) (error "AirPort: no 16-bit path to BAR0 outside the window"))))
    (setf (mem-ref (+ va off) :u16) (logior (ash (logand v #xFF) 8) (logand (ash v -8) #xFF)))
    v))

(defun %us (n)
  (let ((end (+ (get-internal-real-time) (max 1 (ceiling (* n internal-time-units-per-second) 1000000)))))
    (loop until (>= (get-internal-real-time) end))))

(defun wifi-core (i)
  "Window on core I (only switched when it is not there already)."
  (unless (eql (getf *wifi* :cur) i)
    (wifi-switch-core i)
    (setf (getf *wifi* :cur) i))
  i)

(defun %core-index (id)
  (first (find id (getf *wifi* :cores) :key #'second)))

(defun %core-rev (id)
  (third (find id (getf *wifi* :cores) :key #'second)))

;;; ---- SSB core enable / disable (4.1, 4.2) -----------------------------------------

(defconstant +tms-reset+ 1)
(defconstant +tms-clock+ #x10000)
(defconstant +tms-fgc+ #x20000)

(defun %tmslow! (v) (wifi-wr #xF98 v) (wifi-rd #xF98) (%us 1) v)

(defun %wait-bits (off mask set &optional (tries 1000))
  (dotimes (i tries nil)
    (when (eq (logtest (wifi-rd off) mask) set) (return t))
    (%us 10)))

(defun ssb-disable (flags)
  (let* ((idlow (wifi-rd #xFF8))
         (reject (if (= (logand idlow #xF0000000) #x10000000) 4 2))
         (initiator (logtest idlow #x80)))
    (unless (logtest (wifi-rd #xF98) +tms-reset+)
      (when (logtest (wifi-rd #xF98) +tms-clock+)
        (wifi-wr #xF98 (logior reject +tms-clock+))
        (%wait-bits #xF98 reject t)
        (%wait-bits #xF9C 4 nil)                          ; TMSHIGH BUSY
        (when initiator
          (wifi-wr #xF90 (logior (wifi-rd #xF90) #x02000000))
          (%wait-bits #xF90 #x01800000 nil))
        (%tmslow! (logior +tms-fgc+ +tms-clock+ reject +tms-reset+ flags))
        (when initiator
          (wifi-wr #xF90 (logand (wifi-rd #xF90) (lognot #x02000000)))))
      (%tmslow! (logior reject +tms-reset+ flags)))))

(defun ssb-enable (flags)
  (ssb-disable flags)
  (%tmslow! (logior +tms-reset+ +tms-clock+ +tms-fgc+ flags))
  (when (logtest (wifi-rd #xF9C) 1) (wifi-wr #xF9C 0))         ; SERR
  (let ((im (wifi-rd #xF90)))
    (when (logtest im #x60000) (wifi-wr #xF90 (logand im (lognot #x60000)))))
  (%tmslow! (logior +tms-clock+ +tms-fgc+ flags))
  (%tmslow! (logior +tms-clock+ flags)))

;;; ---- the 802.11 core: reset, identity (4.3, 5.1) ---------------------------------

(defconstant +macctl+ #x120)
(defconstant +reason+ #x128)
(defconstant +gmode+ #x80000000)

(defun wifi-core-reset ()
  "b43_wireless_core_reset(gmode): the core on with the PHY's clock and reset
   lines, the PHY let out of reset, MACCTL to GMODE | IHR_ENABLED."
  (wifi-core (%core-index #x812))
  (ssb-enable (logior #x20000000 #x40000 #x80000))   ; TMSLOW GMODE, PHYCLKEN, PHYRESET
  (usb-ms 2)
  (%tmslow! (logior (logand (wifi-rd #xF98) (lognot (logior #x80000 #x40000))) +tms-fgc+))
  (usb-ms 1)
  (%tmslow! (logior (logand (wifi-rd #xF98) (lognot +tms-fgc+)) #x40000))
  (usb-ms 1)
  (when (getf *wifi* :phy) (wifi-wr16 #x3E6 0))       ; analog on
  (wifi-wr +macctl+ (logior (logand (wifi-rd +macctl+) (lognot +gmode+)) +gmode+ #x400)))

(defun wifi-phy-version ()
  "(TYPE REV ANALOG) of the PHY and (MANUF ID REV) of the radio."
  (let ((v (wifi-rd16 #x3E0)))
    (wifi-wr16 #x3F6 1)
    (let ((lo (wifi-rd16 #x3FA)))
      (wifi-wr16 #x3F6 1)
      (let* ((hi (wifi-rd16 #x3F8)) (r (logior (ash hi 16) lo)))
        (values (list (ldb (byte 4 8) v) (ldb (byte 8 0) v) (ldb (byte 4 12) v))
                (list (logand r #xFFF) (ldb (byte 16 12) r) (ldb (byte 4 28) r)))))))

;;; ---- shared memory (5.3) ----------------------------------------------------------

(defconstant +shm-ucode+ 0)
(defconstant +shm-shared+ 1)
(defconstant +shm-scratch+ 2)

(defun %shm-ctl (routing off) (wifi-wr #x160 (logior (ash routing 16) off)))

(defun shm16 (routing off)
  (if (= routing +shm-shared+)
      (progn (%shm-ctl routing (ash off -2))
             (wifi-rd16 (if (logtest off 3) #x166 #x164)))
      (progn (%shm-ctl routing off) (wifi-rd16 #x164))))

(defun shm16! (routing off v)
  (if (= routing +shm-shared+)
      (progn (%shm-ctl routing (ash off -2))
             (wifi-wr16 (if (logtest off 3) #x166 #x164) v))
      (progn (%shm-ctl routing off) (wifi-wr16 #x164 v))))

(defun shm32 (routing off)
  (%shm-ctl routing (if (= routing +shm-shared+) (ash off -2) off))
  (wifi-rd #x164))

(defun shm32! (routing off v)
  (%shm-ctl routing (if (= routing +shm-shared+) (ash off -2) off))
  (wifi-wr #x164 v))

(defun wifi-validate ()
  "b43_validate_chipaccess: SHM word 0 both ways, the TSF_CFP_START shadow, and
   MACCTL exactly GMODE | IHR_ENABLED.  NIL and why, or T."
  (let ((save (shm32 +shm-shared+ 0)))
    (prog1
        (cond ((progn (shm32! +shm-shared+ 0 #x55AAAA55) (/= (shm32 +shm-shared+ 0) #x55AAAA55))
               (list nil :shm-55))
              ((progn (shm32! +shm-shared+ 0 #xAA5555AA) (/= (shm32 +shm-shared+ 0) #xAA5555AA))
               (list nil :shm-aa))
              ((progn (wifi-wr16 #x18C #xAAAA) (wifi-wr #x18C #xCCCCBBBB)
                      (not (and (= (wifi-rd16 #x604) #xBBBB) (= (wifi-rd16 #x606) #xCCCC))))
               (list nil :tsf-shadow (wifi-rd16 #x604) (wifi-rd16 #x606)))
              ((progn (wifi-wr #x18C 0)
                      (/= (logior (wifi-rd +macctl+) +gmode+) (logior +gmode+ #x400)))
               (list nil :macctl (wifi-rd +macctl+)))
              (t t))
      (shm32! +shm-shared+ 0 save))))

;;; ---- firmware (5.2, 5.4) -------------------------------------------------------------
;;;
;;; The files are b43's: a header (type #\u ucode, #\p pcm, #\i initvals; version 1;
;;; a big-endian size) and big-endian words.  For this core (rev 5): ucode5, pcm5,
;;; b0g0initvals5, b0g0bsinitvals5.  Not shipped: Broadcom's come out of its driver
;;; with b43-fwcutter; an open firmware is the other way.  Given here as octet vectors.

(defun %be32 (v i) (logior (ash (aref v i) 24) (ash (aref v (+ i 1)) 16) (ash (aref v (+ i 2)) 8) (aref v (+ i 3))))
(defun %be16 (v i) (logior (ash (aref v i) 8) (aref v (+ i 1))))

(defun %fw-check (v type)
  (unless (and (>= (length v) 8) (= (aref v 0) (char-code type)) (= (aref v 1) 1))
    (error "AirPort firmware: not a version-1 ~A file" type))
  (%be32 v 4))

(defun wifi-upload-microcode (ucode &optional pcm)
  "b43_upload_microcode: the PSM stopped at 0, SHM cleared, the ucode (and the
   PCM) written, the PSM run; T once it answers MAC_SUSPENDED, with the
   firmware's revision noted."
  (let ((n (%fw-check ucode #\u)))
    (unless (= n (- (length ucode) 8)) (error "ucode size ~D in a ~D-byte file" n (length ucode)))
    (wifi-wr +macctl+ (logior (logand (wifi-rd +macctl+) (lognot 2)) 4))     ; PSM_JMP0
    (dotimes (i 64) (shm16! +shm-scratch+ i 0))
    (loop for off from 0 below 4096 by 2 do (shm16! +shm-shared+ off 0))
    (wifi-wr #x160 #x01000000)                                           ; UCODE, AUTOINC_W
    (loop for i from 8 below (length ucode) by 4 do (wifi-wr #x164 (%be32 ucode i)) (%us 10))
    (when pcm
      (%fw-check pcm #\p)
      (wifi-wr #x160 #x000301EA) (wifi-wr #x164 #x4000) (wifi-wr #x160 #x000301EB)
      (loop for i from 8 below (length pcm) by 4 do (wifi-wr #x164 (%be32 pcm i)) (%us 10)))
    (wifi-wr +reason+ #xFFFFFFFF)
    (wifi-wr +macctl+ (logior (logand (wifi-rd +macctl+) (lognot 4)) 2))     ; PSM_RUN
    (let ((ok (dotimes (i 20 nil)
                (when (= (wifi-rd +reason+) 1) (return t))
                (usb-ms 50))))
      (wifi-rd +reason+)
      (unless ok
        (wifi-wr +macctl+ (logior (logand (wifi-rd +macctl+) (lognot 2)) 4))
        (return-from wifi-upload-microcode (list nil :ucode-not-responding)))
      (let ((rev (shm16 +shm-shared+ 0)) (patch (shm16 +shm-shared+ 2))
            (date (shm16 +shm-shared+ 4)) (time (shm16 +shm-shared+ 6)))
        (when (<= rev #x128) (return-from wifi-upload-microcode (list nil :ucode-too-old rev)))
        (setf (getf *wifi* :fw) (list rev patch date time)
              (getf *wifi* :fw-open) (= date #xFFFF)
              (getf *wifi* :hdr-format) (cond ((>= rev 598) 598) ((>= rev 410) 410) (t 351)))
        t))))

(defun wifi-write-initvals (iv)
  "b43_write_initvals: (offset|32-bit flag, value) pairs, plain MMIO writes."
  (let ((count (%fw-check iv #\i)) (i 8))
    (dotimes (k count t)
      (let* ((os (%be16 iv i)) (off (logand os #x7FFF)))
        (when (>= off #x1000) (error "initvals offset #x~X" off))
        (if (logtest os #x8000)
            (progn (wifi-wr off (%be32 iv (+ i 2))) (incf i 6))
            (progn (wifi-wr16 off (%be16 iv (+ i 2))) (incf i 4)))))))

;;; ---- PHY and radio, the little that is here (5.5) ------------------------------------

(defun phy! (reg v) (wifi-wr16 #x3FC reg) (wifi-wr16 #x3FE v))
(defun phy (reg) (wifi-wr16 #x3FC reg) (wifi-rd16 #x3FE))
(defun radio! (reg v) (wifi-wr16 #x3F6 reg) (wifi-wr16 #x3FA v))
(defun radio (reg) (wifi-wr16 #x3F6 (logior reg #x80)) (wifi-rd16 #x3FA))

(defun wifi-set-channel (ch)
  "Tune to 2.4 GHz channel CH (1..14): SHM's channel word, the synthesizer code
   (MHz - 2400), the channel-14 bit; then 8 ms to settle.  The MAC is
   suspended around it when it runs."
  (let ((on (logtest (wifi-rd +macctl+) 1)))
    (when on (wifi-mac-suspend))
    (shm16! +shm-shared+ #xA0 ch)
    (wifi-wr16 #x3F0 (if (= ch 14) 84 (+ 7 (* 5 ch))))
    (wifi-wr16 #x3F4 (if (= ch 14) (logior (wifi-rd16 #x3F4) #x800) (logand (wifi-rd16 #x3F4) #xF7BF)))
    (usb-ms 8)
    (setf (getf *wifi* :channel) ch)
    (when on (wifi-mac-enable))
    ;; what came in before the retune was heard on the old channel: drop it
    (when (getf *wifi* :fo) (wifi-rx))
    ch))

(defun wifi-radio-on ()
  "b43_software_rfkill(false) for a G-PHY, without the channel dance."
  (phy! #x15 #x8000) (phy! #x15 #xCC00) (phy! #x15 #x00C0))

;;; ---- the MAC (5.4, 5.6, 5.7) -------------------------------------------------------------

(defun wifi-mac-suspend ()
  (wifi-wr +macctl+ (logand (wifi-rd +macctl+) (lognot 1)))
  (wifi-rd +macctl+)
  (or (dotimes (i 35 nil) (when (logtest (wifi-rd +reason+) 1) (return t)) (%us 10))
      (dotimes (i 40 nil) (when (logtest (wifi-rd +reason+) 1) (return t)) (usb-ms 1))))

(defun wifi-mac-enable ()
  (wifi-wr +macctl+ (logior (wifi-rd +macctl+) 1))
  (wifi-wr +reason+ 1)
  (wifi-rd +macctl+) (wifi-rd +reason+)
  (wifi-wr +macctl+ (logior (logand (wifi-rd +macctl+) (lognot #x02000000)) #x04000000))
  (wifi-rd +macctl+)
  (dotimes (i 100) (unless (= (shm16 +shm-shared+ #x40) 4) (return)) (%us 10))
  t)

(defun wifi-gpio-init ()
  (let ((pactrl (getf *wifi* :pactrl)) (mask #x1F) (set #xF))
    (wifi-wr +macctl+ (logand (wifi-rd +macctl+) (lognot #xC000)))
    (wifi-wr16 #x49E (logior (wifi-rd16 #x49E) #xF))
    (when pactrl
      (wifi-wr16 #x49E (logior (wifi-rd16 #x49E) #x200))
      (setq mask (logior mask #x200) set (logior set #x200)))
    (let ((wl (getf *wifi* :cur)))
      (wifi-core (or (%core-index #x800) (%core-index #x804)))
      (wifi-wr #x6C (logior (logand (wifi-rd #x6C) (lognot mask)) set))
      (wifi-core wl))))

(defun %hostflags! (v)
  (shm16! +shm-shared+ #x5E (ldb (byte 16 0) v))
  (shm16! +shm-shared+ #x60 (ldb (byte 16 16) v))
  (shm16! +shm-shared+ #x62 (ldb (byte 16 32) v)))

(defun %ram-write (off v) (wifi-wr #x130 off) (wifi-wr #x134 v))

(defun %mac-bytes (s)
  (loop for k below 6 collect (parse-integer s :start (* 3 k) :end (+ 2 (* 3 k)) :radix 16)))

(defun wifi-set-mac-filter (idx bytes)
  (wifi-wr16 #x420 (logior idx #x20))
  (dotimes (i 3) (wifi-wr16 #x422 (logior (nth (* 2 i) bytes) (ash (nth (1+ (* 2 i)) bytes) 8)))))

;;; ---- DMA (6) -------------------------------------------------------------------------------
;;;
;;; Identity-mapped, snooped DRAM between the net stack's and NIL's (see
;;; net/arch-ppcmac-cl.lisp's map): RX ring #x07500000, TX ring #x07501000, TX
;;; buffers #x07510000 (2 KB a slot), RX buffers #x07600000 (2.5 KB a slot).
;;; Descriptors are 8 little-endian bytes; the device sees PA | #x40000000.

(defconstant +rx-ring+ #x07500000)
(defconstant +tx-ring+ #x07501000)
(defconstant +tx-bufs+ #x07510000)
(defconstant +rx-bufs+ #x07600000)
(defconstant +rx-buf-size+ #xA00)
(defconstant +nslots+ 256)

(defun %dev-addr (pa) (logior (logand pa #x3FFFFFFF) #x40000000))
(defun %addrext (pa) (ash (ldb (byte 2 30) pa) 16))
(defun %desc! (ring slot ctl pa)
  (le! (+ ring (* 8 slot)) (logior ctl (%addrext pa)))
  (le! (+ ring (* 8 slot) 4) (%dev-addr pa)))

(defun %ram-u16le (a) (logior (mem-ref a :u8) (ash (mem-ref (1+ a) :u8) 8)))
(defun %ram-u32le (a) (logior (%ram-u16le a) (ash (%ram-u16le (+ a 2)) 16)))

(defun wifi-dma-init ()
  "Probe 30- or 32-bit, the RX ring on controller 0 and the TX ring on
   controller 1 (AC_BE: the queue without QoS)."
  (wifi-wr #x200 #x30000)
  (setf (getf *wifi* :dma-bits) (if (= (logand (wifi-rd #x200) #x30000) #x30000) 32 30))
  (wifi-wr #x200 0)
  (let* ((fo (if (eql (getf *wifi* :hdr-format) 598) 38 30)))
    (setf (getf *wifi* :fo) fo
          (getf *wifi* :txhdr) (case (getf *wifi* :hdr-format) (598 118) (410 110) (t 106))
          (getf *wifi* :rx-slot) 0 (getf *wifi* :tx-slot) 0)
    ;; RX: every slot a buffer of FO + 2352, the last marked
    (dotimes (s +nslots+)
      (let ((buf (+ +rx-bufs+ (* s +rx-buf-size+))))
        (setf (mem-ref buf :u16) 0)
        (%desc! +rx-ring+ s (logior (+ fo 2352) (if (= s (1- +nslots+)) #x10000000 0)) buf)))
    (dotimes (s +nslots+) (le! (+ +tx-ring+ (* 8 s)) 0) (le! (+ +tx-ring+ (* 8 s) 4) 0))
    (modus-int::ppcmac-sync)
    (wifi-wr #x220 (logior 1 (%addrext +tx-ring+)))
    (wifi-wr #x224 (%dev-addr +tx-ring+))
    (wifi-wr #x210 (logior (ash fo 1) 1 (%addrext +rx-ring+)))
    (wifi-wr #x214 (%dev-addr +rx-ring+))
    (wifi-wr #x218 (* 8 +nslots+))
    (getf *wifi* :dma-bits)))

;;; ---- receiving (6.7) -----------------------------------------------------------------------

(defun wifi-rx ()
  "Frames the card has put in the RX ring since last time, oldest first: each
   (FRAME-OCTETS MAC-STATUS PHY-STATUS0 CHANNEL-WORD), the frame without PLCP,
   with its FCS.  The slots go back to the card."
  (let* ((fo (getf *wifi* :fo)) (fmt (getf *wifi* :hdr-format))
         (cur (floor (logand (wifi-rd #x21C) #xFFF) 8))
         (out nil))
    (loop for s = (getf *wifi* :rx-slot) then (mod (1+ s) +nslots+)
          until (= s cur)
          do (let* ((buf (+ +rx-bufs+ (* s +rx-buf-size+)))
                    (len (%ram-u16le buf))
                    (macstat (%ram-u32le (+ buf (if (eql fmt 598) 16 12))))
                    (chan (%ram-u16le (+ buf (if (eql fmt 598) 22 18))))
                    (pad (if (logtest macstat 4) 2 0))
                    (n (- len pad 6)))
               (when (plusp n)
                 (let ((v (make-array n :element-type '(unsigned-byte 8)))
                       (from (+ buf fo pad 6)))
                   (dotimes (i n) (setf (aref v i) (mem-ref (+ from i) :u8)))
                   (push (list v macstat (%ram-u16le (+ buf 4)) chan) out)))
               (setf (mem-ref buf :u16) 0)))
    (setf (getf *wifi* :rx-slot) cur)
    (wifi-wr #x218 (* 8 cur))
    (wifi-wr #x20 (wifi-rd #x20))                    ; DMA0 reasons acked
    (wifi-wr +reason+ (logand (wifi-rd +reason+) #x8000))
    (nreverse out)))

(defun %ies (frame start)
  "The information elements of FRAME from START: ((ID . OCTETS) ...)."
  (loop with i = start
        while (< (+ i 1) (- (length frame) 4))           ; the FCS is not an IE
        collect (let ((id (aref frame i)) (n (aref frame (1+ i))))
                  (prog1 (cons id (subseq frame (+ i 2) (min (length frame) (+ i 2 n))))
                    (incf i (+ 2 n))))))

(defun wifi-beacon-info (frame)
  "For a beacon or probe response: (BSSID SSID CHANNEL CAPABILITY), else NIL."
  (when (and (> (length frame) 36) (member (aref frame 0) '(#x80 #x50)))
    (let ((ies (%ies frame 36)))
      (list (format nil "~{~2,'0X~^:~}" (coerce (subseq frame 16 22) 'list))
            (let ((s (cdr (assoc 0 ies)))) (and s (map 'string #'code-char s)))
            (let ((d (cdr (assoc 3 ies)))) (and d (plusp (length d)) (aref d 0)))
            (logior (aref frame 34) (ash (aref frame 35) 8))))))

;;; ---- sending (6.4, 6.5, 6.6) --------------------------------------------------------------

(defun %plcp-cck-1m (octets)
  "The 6-byte PLCP for OCTETS (frame + FCS) at 1 Mb/s CCK."
  (let ((us (* 8 octets)))
    (list #x0A #x04 (logand us #xFF) (ash us -8) 0 0)))

(defun wifi-tx (frame)
  "Send FRAME (a list of octets, an 802.11 frame without FCS) at 1 Mb/s CCK
   on TX controller 1.  The cookie it will report back."
  (let* ((fmt (getf *wifi* :hdr-format)) (hsize (getf *wifi* :txhdr))
         (s (getf *wifi* :tx-slot)) (s2 (mod (1+ s) +nslots+))
         (hbuf (+ +tx-bufs+ (* s #x800))) (fbuf (+ +tx-bufs+ (* s2 #x800)))
         (cookie (logior (ash 2 12) s))
         (n (length frame))
         (plcp (%plcp-cck-1m (+ n 4)))
         (broadcast (logtest (nth 4 frame) 1))     ; addr1's group bit: no ACK
         (h (make-array hsize :initial-element 0)))
    (flet ((u16 (i v) (setf (aref h i) (logand v #xFF) (aref h (1+ i)) (ldb (byte 8 8) v)))
           (u32 (i v) (dotimes (k 4) (setf (aref h (+ i k)) (ldb (byte 8 (* 8 k)) v)))))
      (u32 0 (logior #x10 #x8 #x2 (if broadcast 0 1)))       ; HWSEQ, STMSDU, LONGFRAME, ACK
      (u16 4 (logior (first frame) (ash (second frame) 8)))   ; the frame control
      (u16 8 #xC0)                                           ; CCK, antenna auto
      (setf (aref h 18) #x0A (aref h 19) #x0A)                ; 1 Mb/s
      (setf (aref h 21) (getf *wifi* :channel))
      (dotimes (k 6) (setf (aref h (+ 38 k)) (nth (+ 4 k) frame)))
      (loop for b in plcp for k from 0 do (setf (aref h (+ 54 k)) b))   ; fallback PLCP
      (u16 (if (eql fmt 351) 72 76) cookie)
      (loop for b in plcp for k from 0
            do (setf (aref h (+ (case fmt (598 112) (410 104) (t 100)) k)) b)))
    (dotimes (i hsize) (setf (mem-ref (+ hbuf i) :u8) (aref h i)))
    (loop for b in frame for i from 0 do (setf (mem-ref (+ fbuf i) :u8) b))
    (%desc! +tx-ring+ s (logior hsize #x80000000 (if (= s (1- +nslots+)) #x10000000 0)) hbuf)
    (%desc! +tx-ring+ s2 (logior n #x40000000 #x20000000 (if (= s2 (1- +nslots+)) #x10000000 0)) fbuf)
    (modus-int::ppcmac-sync)
    (setf (getf *wifi* :tx-slot) (mod (1+ s2) +nslots+))
    (wifi-wr #x228 (* 8 (getf *wifi* :tx-slot)))
    cookie))

(defun wifi-tx-status ()
  "TX statuses waiting: ((COOKIE ACKED-P FRAME-COUNT) ...)."
  (loop for v0 = (wifi-rd #x170)
        while (logtest v0 1)
        collect (progn (wifi-rd #x174)
                       (list (ash v0 -16) (logtest v0 2) (ldb (byte 4 12) v0)))))

(defun wifi-probe-request (&optional ssid)
  "A probe request from us to everyone (for SSID, or any)."
  (let ((mac (getf *wifi* :mac-bytes)) (s (map 'list #'char-code (or ssid ""))))
    (append (list #x40 0 0 0) (make-list 6 :initial-element #xFF) mac (make-list 6 :initial-element #xFF)
            (list 0 0)
            (list 0 (length s)) s
            (list 1 4 #x82 #x84 #x8B #x96))))

;;; ---- bring-up (9) -------------------------------------------------------------------------

(defun wifi-up (ucode initvals bsinitvals &key pcm (channel 6) (monitor t))
  "The card from cold to receiving on CHANNEL: power, scan, SPROM, core reset,
   self test, firmware, initvals, radio, MAC, DMA.  Firmware as octet vectors.
   A plist of what happened; :error names the step that failed."
  (macrolet ((must (name form) `(let ((r ,form)) (unless r (return-from wifi-up (list :error ,name))) r)))
    (must :find (wifi-find))
    (wifi-place-bar0)
    (must :power (wifi-power-up))
    (multiple-value-bind (cores chip) (wifi-scan)
      (declare (ignore cores))
      (setf (getf *wifi* :chip) chip))
    (must :802.11-core (%core-index #x812))
    (multiple-value-bind (w ok) (wifi-sprom)
      (setf (getf *wifi* :sprom-ok) ok
            (getf *wifi* :mac-bytes) (loop for k below 3 for v = (svref w (+ 36 k))
                                           append (list (ash v -8) (logand v #xFF)))
            (getf *wifi* :pactrl) (or (logtest (svref w 57) 2)
                                      (and (= (wifi-cfg #x2C) #x004E106B) (> (logand (svref w 46) #xFF) #x40)))))
    (setf (getf *wifi* :cur) nil)
    (wifi-core-reset)
    (multiple-value-bind (phy radio) (wifi-phy-version)
      (setf (getf *wifi* :phy) phy (getf *wifi* :radio) radio)
      (unless (and (= (first phy) 2) (= (second radio) #x2050))
        (return-from wifi-up (list :error :not-a-g-phy-2050 :phy phy :radio radio))))
    (let ((v (wifi-validate))) (unless (eq v t) (return-from wifi-up (list :error :validate v))))
    ;; chip init (5.4)
    (wifi-wr +macctl+ (logior #x400 #x100 +gmode+ #x20000))
    (let ((u (wifi-upload-microcode ucode pcm)))
      (unless (eq u t) (return-from wifi-up (list :error :microcode u))))
    (wifi-gpio-init)
    (must :initvals (wifi-write-initvals initvals))
    (must :bsinitvals (wifi-write-initvals bsinitvals))
    (wifi-wr16 #x3E6 0)                                     ; analog on
    (wifi-radio-on)
    (wifi-wr #x100 #x01000000)
    (wifi-wr +macctl+ (logand (wifi-rd +macctl+) (lognot #x20000)))
    (wifi-wr +macctl+ (logior (wifi-rd +macctl+) #x20000))
    (shm16! +shm-shared+ #x74 0)
    ;; opmode: station; a 4306 rev 3's pre-TBTT
    (wifi-wr +macctl+ (logior (logand (wifi-rd +macctl+)
                                      (lognot (logior #x40000 #x400000 #x200000 #x800000 #x1000000 #x100000)))
                              #x20000))
    (wifi-wr16 #x612 (if (= (getf *wifi* :chip) #x4306) 100 50))
    (wifi-wr +macctl+ (logior (wifi-rd +macctl+) #x40000000))           ; DISCPMQ
    (wifi-wr #x188 #x80000000) (wifi-wr #x18C #x02000000)
    (wifi-wr +reason+ #x4000)
    (wifi-wr #x24 #x1FC00)
    (dolist (r '(#x2C #x34 #x44 #x4C)) (wifi-wr r #xDC00))
    (wifi-wr #x3C #x1DC00)
    (%tmslow! (logior (wifi-rd #xF98) #x100000))                        ; MACPHYCLKEN
    (wifi-wr16 #x6A8 0)
    ;; the rest of core init (5.6)
    (shm16! +shm-shared+ #x16 (%core-rev #x812))
    (%hostflags! (logior 2 (if (getf *wifi* :pactrl) #x40 0)
                         (if (< (third (getf *wifi* :radio)) 6) #x40000 0)
                         (if (<= (or (%core-rev #x804) 0) 10) #x80000 0)))
    (shm16! +shm-scratch+ 6 7) (shm16! +shm-scratch+ 7 4)
    (shm16! +shm-shared+ #x44 3) (shm16! +shm-shared+ #x46 2) (shm16! +shm-shared+ #x74 1)
    (shm16! +shm-scratch+ 3 #xF) (shm16! +shm-scratch+ 4 #x3FF)
    (shm16! +shm-shared+ #x52 (first (getf *wifi* :phy)))
    (shm16! +shm-shared+ #x50 (second (getf *wifi* :phy)))
    (wifi-dma-init)
    (wifi-set-mac-filter 0 (getf *wifi* :mac-bytes))
    (wifi-set-mac-filter 3 (make-list 6 :initial-element 0))
    (let ((m (getf *wifi* :mac-bytes)))
      (%ram-write #x20 (logior (first m) (ash (second m) 8) (ash (third m) 16) (ash (fourth m) 24)))
      (%ram-write #x24 (logior (fifth m) (ash (sixth m) 8)))
      (%ram-write #x28 0))
    (wifi-set-channel channel)
    (when monitor
      (wifi-wr +macctl+ (logior (wifi-rd +macctl+) #x100000 #x1000000)))   ; BEACPROMISC, PROMISC
    (wifi-mac-enable)
    (wifi-wr #x12C (logior #x8000 #x20000000))
    (list :ok t :fw (getf *wifi* :fw) :dma (getf *wifi* :dma-bits) :phy (getf *wifi* :phy)
          :radio (getf *wifi* :radio) :mac (getf *wifi* :mac-bytes) :channel channel)))

(defun wifi-listen (ms)
  "Beacons and probe responses heard in MS milliseconds: (BSSID SSID CHANNEL CAP) each, once."
  (let ((end (+ (get-internal-real-time) (* ms (floor internal-time-units-per-second 1000))))
        (seen nil))
    (loop until (> (get-internal-real-time) end)
          do (dolist (f (wifi-rx))
               (let ((b (wifi-beacon-info (first f))))
                 (when (and b (not (member (first b) seen :key #'first :test #'string=)))
                   (push b seen))))
             (usb-ms 5))
    (nreverse seen)))
