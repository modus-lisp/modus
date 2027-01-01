;;;; ppcmac-ata.lisp -- a Mac's internal ATA disk, READ ONLY, by programmed I/O.
;;;;
;;;; Two controllers, one register block (Linux drivers/ata/pata_macio.c; QEMU hw/ide/macio.c):
;;;; the taskfile, a register every 16 bytes -- 0 data (16 bits), 1 error, 2 sector count,
;;;; 3-5 LBA, 6 device, 7 status/command -- and device control / alternate status at #x160.
;;;;   mac-io's ata-3/ata-4 (keylargo-ata; QEMU's)   the block is at the node's reg
;;;;   ata-6 (kauai-ata, the 2003+ G4s, on PCI)      it is at BAR 0 + #x2000
;;;; Data arrives in memory order through a halfword load, so a big-endian read is
;;;; (first byte)*256 + second.  IDENTIFY's words are little-endian: byte pairs swapped.
;;;;
;;;; Open Firmware leaves Kauai's memory decoding OFF (PCI command #x0004 on a PowerBook6,4): a
;;;; touch of its registers then is a bus error.  KAUAI-ENABLE turns it on first, as Linux's
;;;; core99_ata100_enable does with the Uni-N clock, and sets PIO mode 0 timing.
;;;;
;;;; The only commands here are IDENTIFY DEVICE (#xEC), READ SECTORS (#x20) and READ SECTORS EXT
;;;; (#x24): %ATA-COMMAND refuses any other.  Interrupts stay off at the device (nIEN); every
;;;; wait has a deadline and signals an error past it.

(in-package :cl-user)

(defstruct ata name va unit model sectors lba48)

(defun %ata-pa->va (pa)
  "PA in mac-io's window, or in DBAT7's (the internal PCI bus: Ethernet and Kauai), or NIL."
  (or (mac-pa->va pa)
      (let ((base (mac-boot-info 64)) (size (mac-boot-info 68)))
        (and pa (plusp size) (<= base pa) (< pa (+ base size)) (+ #x0A000000 (- pa base))))))

(defun %ata-swap32 (v)
  (logior (ash (logand v #xFF) 24) (ash (logand (ash v -8) #xFF) 16)
          (ash (logand (ash v -16) #xFF) 8) (logand (ash v -24) #xFF)))

(defun %kauai-cfg (n off)
  "The PA of config register OFF of node N, a device on its Uni-N bridge's own bus, selected."
  (let* ((bridge (first (dt-words (dtn-parent n) "reg")))
         (slot (mod (floor (first (dt-words n "reg")) 2048) 32))
         (ca (logior (ash 1 slot) off)))
    (dotimes (i 50 (error "ata: Uni-N config address did not stick"))
      (modus-int::ppcmac-phys-out32 (+ bridge #x800000) (%ata-swap32 ca))
      (when (= (%ata-swap32 (modus-int::ppcmac-phys-in32 (+ bridge #x800000))) ca)
        (return (+ bridge #xC00000 (logand off 4)))))))

(defun kauai-enable (n)
  "Make node N's registers safe to touch; its register block's VA, or NIL."
  (let ((va (%ata-pa->va (dt-pci-mem n))))
    (when (and va (logtest (modus-int::ppcmac-phys-in32 #xF8000020) #x10))   ; Uni-N's ATA-100 clock
      (let ((cmd (mod (%ata-swap32 (modus-int::ppcmac-phys-in32 (%kauai-cfg n 4))) 65536)))
        (unless (logtest cmd 2)
          (modus-int::ppcmac-phys-out32 (%kauai-cfg n 4) (%ata-swap32 (logior cmd 2)))
          (setq cmd (%ata-swap32 (modus-int::ppcmac-phys-in32 (%kauai-cfg n 4)))))
        ;; the cell enabled and out of reset (its FCR's low bits), as the firmware leaves it
        (when (and (logtest cmd 2) (= (logand (modus-int::ppcmac-in32le va) 3) 3))
          (modus-int::ppcmac-out32le (+ va #x2200) #x08000A92)                 ; PIO mode 0
          (modus-int::ppcmac-sync)
          va)))))

(defun ata-controllers ()
  "((NAME . TASKFILE-VA) ...) from the firmware's device tree."
  (let ((out nil))
    (dolist (n (dt-all) (nreverse out))
      (let* ((kind (dt-string n "compatible"))
             (pa (cond ((equal kind "kauai-ata")
                        (and (kauai-enable n) (+ (dt-pci-mem n) #x2000)))
                       ((and kind (search "ata" kind) (dtn-parent n) (dt-pci-mem (dtn-parent n)))
                        (let ((r (dt-words n "reg")))
                          (and r (+ (dt-pci-mem (dtn-parent n)) (first r)))))))
             (va (and pa (%ata-pa->va pa))))
        (when va (push (cons (dt-path n) va) out))))))

;;; A command is a dozen register writes and then its data, and a thread's time slice can end
;;; anywhere in it: another thread's command in the middle would leave a mix of two sector
;;; numbers in the drive.  So one command at a time, whoever asks (recursive: a caller that
;;; needs several to be one step holds it around them).
(defvar *ata-lock* (sb-thread:make-mutex :name "ata"))

(defun %ata-rd (va reg) (mem-ref (+ va (* 16 reg)) :u8))
(defun %ata-wr (va reg v)
  (setf (mem-ref (+ va (* 16 reg)) :u8) v)
  (modus-int::ppcmac-sync))
(defun %ata-alt (va) (mem-ref (+ va #x160) :u8))

(defun %ata-wait (va mask want ms what)
  "Until (STATUS and MASK) = WANT, at most MS; the status.  An error status ends it."
  (let ((end (+ (get-internal-real-time) (* ms (floor internal-time-units-per-second 1000)))))
    (loop
      (let ((s (%ata-alt va)))
        (when (= s #xFF) (error "ata: no controller answers (~A)" what))
        (when (and (zerop (logand s #x80)) (= (logand s mask) want)) (return (%ata-rd va 7)))
        (when (and (zerop (logand s #x80)) (logtest s #x21))
          (error "ata: ~A failed, status ~X error ~X" what s (%ata-rd va 1)))
        (when (> (get-internal-real-time) end)
          (error "ata: ~A timed out, status ~X" what s))))))

(defun %ata-command (va cmd what)
  (unless (member cmd '(#xEC #x20 #x24)) (error "ata: ~X is not a read command" cmd))
  (%ata-wr va 7 cmd)
  (dotimes (i 4) (%ata-alt va))                       ; 400 ns before the status means anything
  (%ata-wait va #x88 #x08 5000 what))

(defun %ata-data-in (va out at)
  "One 512-byte block from the data register into OUT at AT."
  (declare (type (simple-array (unsigned-byte 8) (*)) out) (type fixnum va at))
  (dotimes (i 256 out)
    (let ((h (mem-ref va :u16)))
      (declare (type fixnum h))
      (setf (aref out at) (ash h -8)
            (aref out (+ at 1)) (logand h 255))
      (incf at 2))))

;;; A disk that is starting holds BSY, and is ready soon after it lets go.  An optical drive, or
;;; nothing at all, has neither BSY nor ready, for ever: how long to believe in a disk there is the
;;; caller's to say.
(defvar *ata-ready-ms* 10000 "How long a selected drive that is not busy may take to be ready.")

(defun %ata-select (va unit head)
  (%ata-wait va #x80 0 10000 "waiting for the bus")   ; a drive may be spinning up
  (%ata-wr va 6 (+ #xE0 (* 16 unit) head))
  (dotimes (i 4) (%ata-alt va))
  (%ata-wait va #xC0 #x40 *ata-ready-ms* "selecting the drive"))

(defun %ata-id-word (v i) (+ (aref v (* 2 i)) (* 256 (aref v (+ 1 (* 2 i))))))

(defun ata-open (name va &optional (unit 0))
  "The disk at UNIT of the controller at VA."
  (let ((v (make-array 512 :element-type '(unsigned-byte 8))))
    (sb-thread:with-recursive-lock (*ata-lock*)
      (setf (mem-ref (+ va #x160) :u8) 2)             ; nIEN: no interrupts
      (modus-int::ppcmac-sync)
      (%ata-select va unit 0)
      (%ata-command va #xEC "IDENTIFY")
      (%ata-data-in va v 0))
    (let* ((big (logtest (%ata-id-word v 83) #x400))
           (n28 (+ (%ata-id-word v 60) (* 65536 (%ata-id-word v 61))))
           (n48 (if big (+ (%ata-id-word v 100) (* 65536 (%ata-id-word v 101))
                           (* 4294967296 (%ata-id-word v 102))) 0)))
      (make-ata :name name :va va :unit unit :lba48 big :sectors (max n28 n48)
                :model (string-trim " " (let ((s (make-string 40)))
                                          (dotimes (i 20 s)
                                            (setf (char s (* 2 i)) (code-char (aref v (+ 55 (* 2 i))))
                                                  (char s (+ 1 (* 2 i))) (code-char (aref v (+ 54 (* 2 i))))))))))))

(defun ata-read-sectors (a lba count &optional (out (make-array (* 512 count) :element-type '(unsigned-byte 8))) (at 0))
  "COUNT sectors at LBA into OUT at AT."
  (unless (and (>= lba 0) (<= (+ lba count) (ata-sectors a)))
    (error "ata: sectors ~D+~D are past the disk's ~D" lba count (ata-sectors a)))
  (let ((va (ata-va a)))
    (loop while (plusp count)
          do (let ((n (min count 128)) (ext (>= (+ lba 128) #x10000000)))
               (sb-thread:with-recursive-lock (*ata-lock*)
                 (flet ((b (k) (mod (floor lba (expt 2 k)) 256)))
                   (%ata-select va (ata-unit a) (if ext 0 (floor lba #x1000000)))
                   (when ext (%ata-wr va 2 0) (%ata-wr va 3 (b 24)) (%ata-wr va 4 (b 32)) (%ata-wr va 5 (b 40)))
                   (%ata-wr va 2 n) (%ata-wr va 3 (b 0)) (%ata-wr va 4 (b 8)) (%ata-wr va 5 (b 16)))
                 (%ata-command va (if ext #x24 #x20) "READ")
                 (dotimes (i n)
                   (when (plusp i) (%ata-alt va) (%ata-wait va #x88 #x08 5000 "READ"))
                   (%ata-data-in va out at)
                   (incf at 512)))
               (incf lba n) (decf count n))))
  out)

(defun ata-disks ()
  "(values DISKS PROBLEMS): each controller's first drive, and why the others gave none."
  (let ((out nil) (bad nil))
    (dolist (c (ata-controllers) (values (nreverse out) (nreverse bad)))
      (handler-case (push (ata-open (car c) (cdr c)) out)
        (error (e) (push (cons (car c) (princ-to-string e)) bad))))))
