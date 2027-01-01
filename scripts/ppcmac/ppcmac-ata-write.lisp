;;;; ppcmac-ata-write.lisp -- writing to a disk ppcmac-ata.lisp opened, by programmed I/O.
;;;;
;;;; A disk starts with no window: ATA-WRITE-SECTORS refuses every sector outside the ones
;;;; ATA-ALLOW-WRITES named, whole request first, so a slip in a caller's arithmetic cannot
;;;; reach another partition.  Only WRITE SECTORS (#x30), its EXT (#x34) and FLUSH CACHE
;;;; (#xE7, EXT #xEA) are ever sent.  A write is on the platters only after ATA-FLUSH: the
;;;; drive keeps written sectors in its cache and orders them as it likes.

(in-package :cl-user)

(defvar *ata-windows* nil "((ATA FIRST . END) ...): the sectors writes may touch.")

(defun ata-allow-writes (a first end)
  "Let writes to disk A touch sectors [FIRST, END), and no others; END = FIRST: none."
  (unless (<= 0 first end (ata-sectors a)) (error "ata: no such window ~D to ~D" first end))
  (setq *ata-windows* (remove a *ata-windows* :key #'car))
  (when (< first end) (push (list* a first end) *ata-windows*))
  a)

(defun %ata-check-window (a lba count)
  (let ((w (cdr (assoc a *ata-windows*))))
    (unless (and w (plusp count) (<= (car w) lba) (<= (+ lba count) (cdr w)))
      (error "ata: sectors ~D+~D are not open for writing" lba count))))

(defun %ata-data-out (va v at)
  "One 512-byte block of V from AT to the data register."
  (declare (type (simple-array (unsigned-byte 8) (*)) v) (type fixnum va at))
  (dotimes (i 256)
    (setf (mem-ref va :u16) (+ (* 256 (aref v at)) (aref v (+ at 1))))
    (incf at 2)))

;;; %ATA-WAIT answers as soon as the bits are as wanted, before it looks at the error bits: enough
;;; for a read, whose data phase an error never reaches, but not for the end of a write.
(defun %ata-done (va ms what)
  "The command over, and without an error."
  (let ((s (%ata-wait va #x88 #x00 ms what)))
    (when (logtest s #x21) (error "ata: ~A failed, status ~X error ~X" what s (%ata-rd va 1)))
    t))

(defun %ata-address (a lba n ext)
  "The drive selected and the taskfile loaded: N sectors at LBA."
  (let ((va (ata-va a)))
    (flet ((b (k) (mod (floor lba (expt 2 k)) 256)))
      (%ata-select va (ata-unit a) (if ext 0 (floor lba #x1000000)))
      (when ext (%ata-wr va 2 0) (%ata-wr va 3 (b 24)) (%ata-wr va 4 (b 32)) (%ata-wr va 5 (b 40)))
      (%ata-wr va 2 n) (%ata-wr va 3 (b 0)) (%ata-wr va 4 (b 8)) (%ata-wr va 5 (b 16)))))

(defun ata-write-sectors (a lba count v &optional (at 0))
  "COUNT sectors of the octets V, from AT, written at LBA."
  (%ata-check-window a lba count)
  (unless (<= (+ at (* 512 count)) (length v)) (error "ata: ~D sectors asked of ~D octets" count (- (length v) at)))
  (let ((va (ata-va a)))
    (loop while (plusp count)
          do (let ((n (min count 128)) (ext (>= (+ lba 128) #x10000000)))
               (sb-thread:with-recursive-lock (*ata-lock*)
                 (%ata-address a lba n ext)
                 (%ata-wr va 7 (if ext #x34 #x30))
                 (dotimes (i 4) (%ata-alt va))
                 (dotimes (i n)
                   (%ata-alt va)
                   (%ata-wait va #x88 #x08 30000 "WRITE")
                   (%ata-data-out va v at)
                   (modus-int::ppcmac-sync)
                   (incf at 512))
                 (dotimes (i 4) (%ata-alt va))
                 (%ata-done va 30000 "WRITE"))             ; the last sector taken
               (incf lba n) (decf count n))))
  t)

(defun ata-flush (a)
  "Everything written is on the disk when this returns."
  (let ((va (ata-va a)))
    (sb-thread:with-recursive-lock (*ata-lock*)
      (%ata-select va (ata-unit a) 0)
      (%ata-wr va 7 (if (ata-lba48 a) #xEA #xE7))
      (dotimes (i 4) (%ata-alt va))
      (%ata-done va 60000 "FLUSH CACHE"))))
