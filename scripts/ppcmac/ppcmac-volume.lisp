;;;; ppcmac-volume.lisp -- the Mac's data volume: the partition named MODUS on its internal disk.
;;;;
;;;; A FAT32 partition of an Apple partition map, named MODUS, type DOS_FAT_32: Mac OS X mounts it
;;;; on its desktop, so CONFIG.TXT can be written there as on a PC's card.  It becomes vessel's
;;;; data volume (t420-data.lisp *T4-DATA*) and the desk's "/": settings.lisp, glass's stores and
;;;; the box's identity are kept on it.  ONLY its sectors are opened for writing
;;;; (ppcmac-ata-write.lisp ATA-ALLOW-WRITES); the rest of the disk stays read only.  A Mac with
;;;; no such partition gets a volume in memory, until the restart.

(in-package :cl-user)

(defparameter *mac-volume-name* "MODUS")
(defvar *mac-volume-disk* nil "(ATA FIRST-SECTOR SECTORS) once found.")

(defun %apm-string (b at)
  (with-output-to-string (s)
    (dotimes (i 32) (let ((c (aref b (+ at i)))) (if (zerop c) (return) (write-char (code-char c) s))))))
(defun %apm-u32 (b at) (+ (* 16777216 (aref b at)) (* 65536 (aref b (+ at 1))) (* 256 (aref b (+ at 2))) (aref b (+ at 3))))

;;; The optical drive's controller comes before the disk's in the device tree, and it alone took the
;;; ten seconds.  So a quick look at all of them first, and the patient one only if that found no disk.
(defun mac-find-partition (name type)
  "(ATA FIRST SECTORS) of the first partition of that name and type, or (values NIL why)."
  (multiple-value-bind (p why disks) (let ((*ata-ready-ms* 200)) (%mac-find-partition name type))
    (if (or p disks) (values p why) (%mac-find-partition name type))))

(defun %mac-find-partition (name type)
  (multiple-value-bind (disks bad) (ata-disks)
    (dolist (a disks)
      (let ((b (ata-read-sectors a 1 1)))
        (when (and (= (aref b 0) #x50) (= (aref b 1) #x4D))
          (dotimes (i (min 63 (%apm-u32 b 4)))
            (let ((e (if (zerop i) b (ata-read-sectors a (+ i 1) 1))))
              (when (and (= (aref e 0) #x50) (= (aref e 1) #x4D)
                         (string= (%apm-string e 16) name) (string= (%apm-string e 48) type))
                (let ((first (%apm-u32 e 8)) (n (%apm-u32 e 12)))
                  (when (and (> first 1) (plusp n) (<= (+ first n) (ata-sectors a)))
                    (return-from %mac-find-partition (list a first n))))))))))
    (values nil (format nil "no ~A partition~:[ (no disk)~;~]~{; ~A~}" name disks (mapcar #'cdr bad))
            disks)))

(defun %mac-volume-read (a first off n)
  "N bytes at byte OFF of the partition at sector FIRST."
  (multiple-value-bind (s skip) (floor off 512)
    (let ((v (ata-read-sectors a (+ first s) (ceiling (+ skip n) 512))))
      (if (and (zerop skip) (= (length v) n)) v (subseq v skip (+ skip n))))))

(defun %mac-volume-write (a first off bytes)
  "BYTES at byte OFF, within one sector (fs-fat's promise)."
  (multiple-value-bind (s skip) (floor off 512)
    (let ((n (length bytes)))
      (when (> (+ skip n) 512) (error "data volume: a write across sectors at byte ~D" off))
      (let ((v (if (= n 512) (make-array 512 :element-type '(unsigned-byte 8))
                   (ata-read-sectors a (+ first s) 1))))
        (replace v bytes :start1 skip)
        (ata-write-sectors a (+ first s) 1 v))
      n)))

(defun mac-data-open ()
  "The MODUS partition as *T4-DATA*, or NIL and why in *T4-DATA-WHY*."
  (setq *t4-data* nil *t4-data-why* nil *mac-volume-disk* nil)
  (handler-case
      (multiple-value-bind (p why) (mac-find-partition *mac-volume-name* "DOS_FAT_32")
        (if (null p)
            (progn (setq *t4-data-why* why) nil)
            (destructuring-bind (a first n) p
              (ata-allow-writes a first (+ first n))
              (let* ((dev (%t4fs-fs "MAKE-FAT32-BLOCK-DEVICE" (* n 512)
                                    (lambda (off k) (%mac-volume-read a first off k))
                                    (lambda (off b) (%mac-volume-write a first off b))
                                    (lambda () (ata-flush a) t)))
                     (vol (%t4fs-fs "FAT-OPEN" (%t4fs-fs "DEVICE-READ" dev 0 512) dev)))
                (setq *mac-volume-disk* p
                      *t4-data* (list :volume vol :device dev :offset (* first 512) :sectors n
                                      :type (%t4fs-fs "FAT-TYPE" vol) :label *mac-volume-name*))))))
    (error (e) (setq *t4-data* nil *t4-data-why* (princ-to-string e)) nil)))

;;; A thread's time slice can end in the middle of an operation, with the FAT half changed or the
;;; drive in the middle of a command, and the desk or another thread can want the disk then.
(defvar *mac-volume-lock* (sb-thread:make-mutex :name "data volume"))
(defun %mac-volume-alone (f)
  (sb-thread:with-recursive-lock (*mac-volume-lock*) (funcall f)))

(defvar *mac-data-booted* nil)
(defun mac-data-boot ()
  "Find and mount the data volume, or one in memory, and take CONFIG.TXT; which version this is, and whether it is
   on trial (pc-live.lisp).  Once: the desk's start does it, for the windows it keeps there."
  (unless *mac-data-booted*
    (setq *mac-data-booted* t)
    (%mac-data-boot)
    (when (fboundp 'pc-live-boot) (funcall 'pc-live-boot))))

(defun %mac-data-boot ()
  (setq *t4fs-any-thread* #'%mac-volume-alone)
  (unless (mac-data-open) (t4-data-open-ram))
  (t4-data-mount)
  (let ((text (ignore-errors (t4-data-read-string "/CONFIG.TXT"))))
    (when text (pc-config-take text)))
  (t4-log "data volume: ~A" (t4-data-status)))

;;; PEAS: libraries and apps (modus lib/pea.lisp) in the volume's /PEAS, installed at the desk's
;;; start as a PC's card's are (vessel pc-files.lisp PC-INSTALL-PEAS) and trusted as they are:
;;; whoever can write one there could write anything there.  One a turn's end on the desk's own
;;; thread, where whatever a file does as it loads finds the desk between frames.
(defun mac-pea-files ()
  "/PEAS's peas, each (NAME . THUNK giving its octets)."
  (loop for (name dirp) in (ignore-errors (t4-data-list "/PEAS"))
        for n = (length name)
        when (and (not dirp) (> n 4) (string-equal (subseq name (- n 4)) ".pea"))
          collect (let ((path (concatenate 'string "/PEAS/" name)))
                    (cons (subseq path 1) (lambda () (t4-data-read path))))))

(defun mac-peas-boot ()
  "Install what /PEAS holds, unless CONFIG.TXT says peas = no."
  (unless (and (pc-config "peas") (string-equal (pc-config "peas") "no"))
    (let ((files (mac-pea-files)))
      (when files (pc-install-peas files)))))
