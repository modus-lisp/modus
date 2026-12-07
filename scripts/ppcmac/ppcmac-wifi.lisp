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
