;;;; ppcmac-slots.lisp -- the Mac's own boot partition: two versions of this system, one that starts.
;;;;
;;;; An Apple_HFS partition named Modus (scripts/ppcmac-disk.lisp --slots) holds the first stage and two
;;;; images, :modus.elf (version 1) and :modus2.elf (version 2), each in one run of blocks longer than it needs
;;;; to be, and the CHRP boot script :System Folder:bootinfo.txt, one sector long.  Nothing here knows HFS:
;;;; the partition's first sector, a boot block no Mac looks at, is a table of where those files lie --
;;;;   "MSLT", 1, then as 32-bit words: the script's sector; version 1's sector and sectors; version 2's;
;;;;   the good version; the one being tried, or 0; how often anything was tried.
;;;; An update writes sectors of the version that does not start, then the script's one: never the file system.
;;;;
;;;; A VERSION IS TRIED ONCE.  The script gives the first stage "A|TAG|B" (boot/boot-ppcmac.lisp): it keeps TAG in the
;;;; firmware's settings before it starts A, and a start that finds it there takes B.  So a version that hangs is gone
;;;; after the next power cycle, and one that runs for a minute is made the good one (%PCU-KEEP).
;;;;
;;;; A Mac started from the network has both versions idle; the good one is then left alone as if it ran.
;;;;
;;;; The names are vessel's (src/pc-update.lisp, a PC's two versions), for its pc-live-system.lisp, which brings
;;;; a release into the version not running.  Only ranges of this partition are ever opened for writing, one
;;;; at a time, by a disk of this file's own.

(in-package :cl-user)

(defvar *pcu* nil "(ATA FIRST TABLE), or NIL: no such partition.")
(defvar *pcu-writer* nil "Who writes the version not running, if anybody.")
(defvar *pcu-kept* nil)

;;; What pc-live.lisp and pc-live-system.lisp find on a PC's desk.
(defvar *lvs-parts* '(:core))
(defvar *lv-trial-at* nil)
(defvar *lvs-trial* nil)

(defun %slot-u32 (v i) (%apm-u32 v (* 4 i)))

(defun pc-slots-find ()
  "*PCU* from the partition's first sector."
  (setq *pcu* nil)
  (let ((p (mac-find-partition "Modus" "Apple_HFS")))
    (when p
      (destructuring-bind (a first n) p
        (let ((v (ata-read-sectors a first 1)))
          (when (and (= (%slot-u32 v 0) #x4D534C54) (= (%slot-u32 v 1) 1)
                     (loop for (at len) in (list (list (%slot-u32 v 2) 1) (list (%slot-u32 v 3) (%slot-u32 v 4)) (list (%slot-u32 v 5) (%slot-u32 v 6)))
                           always (and (> at 2) (plusp len) (<= (+ at len) n)))
                     (<= 1 (%slot-u32 v 7) 2) (<= 0 (%slot-u32 v 8) 2))
            (setq *pcu* (list a first v)))))))
  *pcu*)

(defun %slot-word (i)
  (unless (or *pcu* (pc-slots-find)) (error "this Mac's disk has no boot partition with two versions"))
  (%slot-u32 (third *pcu*) i))
(defun mac-slot-good () (%slot-word 7))

(defun mac-started-from ()
  "The path the first stage read this system from."
  (with-output-to-string (s)
    (dotimes (i 255) (let ((b (mem-ref (+ #x07A09000 i) :u8))) (if (zerop b) (return) (write-char (code-char b) s))))))

(defun pc-slot-running ()
  "The version the first stage started, 1 or 2 (second value: it was a try); NIL: it came from the network."
  (let* ((p (mac-started-from)) (n (length p)))
    (flet ((ends (e) (let ((k (length e))) (and (> n k) (string-equal (subseq p (- n k)) e)))))
      (when (or *pcu* (pc-slots-find))
        (let ((slot (cond ((ends ",\\modus2.elf") 2) ((ends ",\\modus.elf") 1))))
          (and slot (not (eql 0 (search "enet" p))) (values slot (= slot (%slot-word 8)))))))))

(defun mac-slot-idle ()
  "The version that may be written over."
  (- 3 (or (pc-slot-running) (mac-slot-good))))

(defun %pcu-file (what &optional (slot (mac-slot-idle)))
  "Version SLOT's image: (WHAT FIRST-SECTOR SECTORS)."
  (unless (eq what :core) (error "a Mac's version is one file, not ~A" what))
  (list what (+ (second *pcu*) (%slot-word (if (= slot 1) 3 5))) (%slot-word (if (= slot 1) 4 6))))

(defun %slot-put (lba v)
  "The whole sectors V at LBA, read back."
  (let* ((a (first *pcu*)) (n (floor (length v) 512)))
    (ata-allow-writes a lba (+ lba n))
    (unwind-protect (ata-write-sectors a lba n v)
      (ata-allow-writes a 0 0))
    (when (mismatch v (ata-read-sectors a lba n)) (error "sector ~D does not read back as written" lba))
    t))

(defun %pcu-write (file offset v end)
  "Octets 0..END of V at byte OFFSET (a sector's start) of FILE, a last part of a sector filled with 0."
  (when (> (+ (floor offset 512) (ceiling end 512)) (third file)) (error "longer than its place on the disk"))
  (let ((w (make-array 65536 :element-type '(unsigned-byte 8))) (lba (+ (second file) (floor offset 512))))
    (loop for at from 0 below end by 65536
          do (let* ((n (min 65536 (- end at))) (sectors (ceiling n 512)))
               (when (< n 65536) (setq w (make-array (* 512 sectors) :element-type '(unsigned-byte 8) :initial-element 0)))
               (replace w v :start2 at :end2 (+ at n))
               (%slot-put lba w)
               (incf lba sectors)))
    t))

(defun %pcu-read (file offset v start end)
  "FILE's octets from byte OFFSET (a sector's start) into V, START to END."
  (let ((w (ata-read-sectors (first *pcu*) (+ (second file) (floor offset 512)) (ceiling (- end start) 512))))
    (replace v w :start1 start :end1 end)
    v))

;;; An image says its own length, and every write was read back.
(defun %pcu-size (file bytes) (when (> bytes (* 512 (third file))) (error "longer than its place on the disk")) t)
(defun %pcu-check-start () t)
(defun %pcu-check-step () 0)

(defun mac-bootinfo (good try tag)
  "The boot script, 512 characters: version GOOD, or TRY once if it is not 0."
  (let* ((dev "&device;:&partition;,\\") (file (lambda (n) (concatenate 'string dev (if (= n 1) "modus.elf" "modus2.elf"))))
         (cr (string #\Return))
         (s (concatenate 'string "<CHRP-BOOT>" cr "<COMPATIBLE>" cr "MacRISC MacRISC3 MacRISC4" cr "</COMPATIBLE>" cr
                         "<DESCRIPTION>" cr "Modus" cr "</DESCRIPTION>" cr "<BOOT-SCRIPT>" cr
                         "boot " dev "modus-boot.elf "
                         (if (zerop try) "" (concatenate 'string (funcall file try) "|" tag "|"))
                         (funcall file good) cr "</BOOT-SCRIPT>" cr "</CHRP-BOOT>" cr)))
    (concatenate 'string s (make-string (- 512 (length s)) :initial-element #\Return))))

(defun %pcu-slot-write (good try)
  "GOOD starts from now on, but TRY, if it is not 0, once before."
  (let* ((v (copy-seq (progn (%slot-word 0) (third *pcu*)))) (tries (+ (%slot-word 9) (if (zerop try) 0 1))))
    (flet ((put (i x) (dotimes (k 4) (setf (aref v (+ (* 4 i) k)) (ldb (byte 8 (- 24 (* 8 k))) x)))))
      (put 7 good) (put 8 try) (put 9 tries))
    (%slot-put (+ (second *pcu*) (%slot-word 2))
               (map '(simple-array (unsigned-byte 8) (*)) #'char-code
                    (mac-bootinfo good try (format nil "modus~D" tries))))
    (%slot-put (second *pcu*) v)
    (ata-flush (first *pcu*))
    (setf (third *pcu*) v)
    t))

(defun pc-slot-try ()
  "Have the version not running tried at the next start."
  (let ((new (mac-slot-idle))) (%pcu-slot-write (- 3 new) new)))

(defun %pcu-keep ()
  "A minute after the start: a version that was a try is the good one from now on."
  (setq *pcu-kept* t)
  (multiple-value-bind (slot try) (pc-slot-running)
    (when (and slot try)
      (%pcu-slot-write slot 0)
      (t4-log "update: version ~D runs: it is the one that starts from now on" slot))))

(defun pc-disk-sync ()
  (when *mac-volume-disk* (ata-flush (first *mac-volume-disk*)))
  t)

(defun %pcu-try-over ()
  "A version on trial that restarts has failed: it is not to be tried again, whatever the firmware remembers of it
   (the first stage's note is in the NVRAM)."
  (multiple-value-bind (slot try) (pc-slot-running)
    (when (and slot try (not *pcu-kept*)) (%pcu-slot-write (- 3 slot) 0))))

(defun %mac-ending (what f)
  "Everything on the disk, then F, with no sector half written."
  (t4-log "~A" what)
  (when (fboundp 'pc-session-save) (ignore-errors (funcall 'pc-session-save)))
  (ignore-errors (%pcu-try-over))
  (ignore-errors (when (t4-data-mounted-p) (%t4fs-alone #'%t4fs-flush-all)))   ; files written and not closed long ago
  (ignore-errors (pc-disk-sync))
  (sb-thread:with-recursive-lock (*ata-lock*) (funcall f)))
(defun pc-restart () (%mac-ending "restarting" #'reboot))
(defun pc-shut-down () (%mac-ending "shutting down" #'power-off) nil)

;;; A trial is of the desk, and what times it (PC-LIVE-TICK) runs on another thread here: seconds the desk
;;; stands still are not of its minute, and sixty of them on end are a failure.
(defvar *mac-turns-seen* 0)
(defvar *mac-stall* 0)
(defvar *mac-turns-kept* 0)
(defun mac-live-watch ()
  "An idle hook, twice a second."
  (cond ((null *lv-trial-at*))
        ((/= *desk-turns* *mac-turns-seen*) (setq *mac-turns-seen* *desk-turns* *mac-stall* 0))
        (t (incf *lv-trial-at* (floor internal-time-units-per-second 2))
           (when (> (incf *mac-stall*) 120) (incf *kiln-loop-errors* 100)))))
(pushnew 'mac-live-watch *t4-idle-hooks*)
(defun %pcu-well-p ()
  "Whether the version that runs can be kept a minute after its start: the desk turns, and no release is on trial,
   which has a judge of its own (pc-live-system.lisp)."
  (and (null *lvs-trial*) (null *lv-trial-at*) (/= *desk-turns* (shiftf *mac-turns-kept* *desk-turns*))))

(defun mac-desk-died (why)
  "The desk's loop ended with the error WHY: a version on trial gives the machine back to the one before it."
  (when (ignore-errors (nth-value 1 (pc-slot-running)))
    (when *lvs-trial* (ignore-errors (%lv-bad why)))
    (pc-restart)))
