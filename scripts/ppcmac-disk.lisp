;;;; ppcmac-disk.lisp -- a disk a PowerPC Macintosh boots Modus from, through
;;;; Open Firmware, with no Mac OS.
;;;;
;;;;   sbcl --script scripts/ppcmac-disk.lisp IMAGE.elf OUT [--size MB]
;;;;
;;;; OUT is a raw disk: block 0 the driver descriptor, the Apple Partition Map in
;;;; blocks 1-2, and one Apple_HFS partition from block 64 holding an HFS volume
;;;; "Modus" with
;;;;   :modus.elf                    the image
;;;;   :modus-boot.elf               the first stage (IMAGE.boot from the build,
;;;;                                 or --loader): Open Firmware boots it, and it
;;;;                                 reads modus.elf into place -- a real Mac's
;;;;                                 firmware cannot load a 37 MB ELF itself
;;;;                                 (boot-ppcmac.lisp, THE FIRST STAGE)
;;;;   :System Folder:bootinfo.txt   a CHRP boot script, file type 'tbxi', that
;;;;                                 boots it: what a New World Mac's Open
;;;;                                 Firmware looks for in the blessed folder
;;;; and the System Folder blessed (the volume header's finder info word 0), so a
;;;; real Mac finds it by itself.  Under QEMU (OpenBIOS) give the path:
;;;;   -prom-env 'boot-device=hd:,\modus.elf'
;;;;
;;;; --payload LIST adds a second segment to the ELF, loaded at #x04800000: the
;;;; boot payload the image reads before its REPL (build-cl-repl-common.lisp,
;;;; %PPCMAC-BOOT-PAYLOAD).  LIST has a line per entry, NAME<tab>PATH, in order;
;;;; a .lisp entry is evaluated at boot, any other kept as bytes by NAME.
;;;;
;;;; --slots MB makes room for two versions of the image, MB each, :modus.elf and :modus2.elf, both IMAGE to
;;;; begin with, and says in the partition's first sector where they lie: a running desk then writes a new
;;;; version over the one that does not run, and has it tried (scripts/ppcmac/ppcmac-slots.lisp).
;;;; --volume-out FILE writes the HFS volume alone, for a partition that exists.
;;;;
;;;; --elf-out FILE also writes that ELF alone, for a network boot (TFTP).
;;;; --compress makes it (on the disk and in --elf-out) an MDZ1 container of
;;;; LZMA streams, which the first stage decodes (MDZ-CONTAINER).
;;;;
;;;; --fasl-record makes a disk whose boot records the payload's fasls and sends
;;;; them on the serial port; --fasls DIR puts DIR's KEY.mfasl files in the
;;;; payload, ahead of the sources, so a boot replays them instead of compiling
;;;; (scripts/ppcmac/fasl-record.py does both, around one QEMU boot).
;;;;
;;;; The disk layout is fs-apple's (the partition map, lib/apm.lisp; the volume,
;;;; lib/hfs.lisp); scripts/mac68k-tools.lisp finds fs-apple.

(load (merge-pathnames "mac68k-tools.lisp" *load-truename*))
(unless (fboundp (find-symbol "HFS-WRITE" "FS-APPLE"))
  (dolist (f '("macroman" "appledouble" "diskcopy" "hfs"))
    (load (merge-pathnames (format nil "lib/~A.lisp" f)
                           (mac68k-tools::sibling-dir "fs-apple" "FS_APPLE")))))
(defpackage #:ppcmac-disk (:use #:cl #:mac68k-tools))
(in-package #:ppcmac-disk)

(defparameter *base* 64 "The volume's first block.")

(defun bootinfo (elf-name &optional loader)
  "The CHRP boot script: Open Firmware runs <BOOT-SCRIPT>.  &device; is the
   device it was loaded from, &partition; its partition.  With LOADER, the
   firmware boots it and passes the image's path as its argument."
  (if loader
      (format nil "<CHRP-BOOT>~C<COMPATIBLE>~CMacRISC MacRISC3 MacRISC4~C</COMPATIBLE>~C<DESCRIPTION>~CModus~C</DESCRIPTION>~C<BOOT-SCRIPT>~Cboot &device;:&partition;,\\~A &device;:&partition;,\\~A~C</BOOT-SCRIPT>~C</CHRP-BOOT>~C"
              #\Return #\Return #\Return #\Return #\Return #\Return #\Return #\Return
              loader elf-name #\Return #\Return #\Return)
  (format nil "<CHRP-BOOT>~C<COMPATIBLE>~CMacRISC MacRISC3 MacRISC4~C</COMPATIBLE>~C<DESCRIPTION>~CModus~C</DESCRIPTION>~C<BOOT-SCRIPT>~Cboot &device;:&partition;,\\~A~C</BOOT-SCRIPT>~C</CHRP-BOOT>~C"
          #\Return #\Return #\Return #\Return #\Return #\Return #\Return #\Return
          elf-name #\Return #\Return #\Return)))

(defconstant +payload-addr+ #x04800000)
(defconstant +payload-max+ #x02000000
  "32 MB, to #x06800000: the main stack keeps the 8 MB below #x07000000 (boot/boot-ppcmac.lisp's
   map).  24 MB was outgrown by the WebRTC gateway's libraries (28 MB of fasls and sources).")

(defun be32 (v n) (dotimes (i 4) (vector-push-extend (ldb (byte 8 (- 24 (* 8 i))) n) v)))

(defun payload-bytes (list-file &key fasl-record fasls)
  "The payload container: MDPL, a count, then per entry its name and data."
  (let ((entries (append
                  (when fasl-record (list (cons "fasl-record" nil)))
                  (when fasls
                    (loop for f in (directory (merge-pathnames "*.mfasl" (concatenate 'string (string-right-trim "/" fasls) "/")))
                          collect (cons (concatenate 'string "fasl:" (pathname-name f)) (namestring f))))
                  (with-open-file (in list-file)
                    (loop for l = (read-line in nil) while l
                          for tab = (position #\Tab l)
                          when tab collect (cons (subseq l 0 tab) (subseq l (1+ tab)))))))
        (v (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (loop for c across "MDPL" do (vector-push-extend (char-code c) v))
    (be32 v (length entries))
    (flet ((blob (bytes)
             (be32 v (length bytes))
             (loop for b across bytes do (vector-push-extend b v))
             (loop until (zerop (mod (length v) 4)) do (vector-push-extend 0 v))))
      (dolist (e entries)
        (blob (ascii-bytes (car e)))
        (blob (if (cdr e) (read-bytes (cdr e)) #()))))
    ;; it ends below the stack (#x06800000; boot/boot-ppcmac.lisp's map)
    (assert (<= (length v) +payload-max+) () "the payload (~D bytes) is over 32 MB" (length v))
    (format t "ppcmac-disk: payload: ~D entries, ~D bytes at #x~X~%" (length entries) (length v) +payload-addr+)
    (coerce v '(simple-array (unsigned-byte 8) (*)))))

(defun elf-with-payload (elf payload)
  "ELF (one PT_LOAD at offset 0, big-endian ELF32) with PAYLOAD as a second
   PT_LOAD at +PAYLOAD-ADDR+.  The original file moves to offset #x1000 and maps
   where it did, so its entry point and layout are unchanged."
  (flet ((u32 (b o) (logior (ash (aref b o) 24) (ash (aref b (+ o 1)) 16) (ash (aref b (+ o 2)) 8) (aref b (+ o 3))))
         (put32 (b o n) (dotimes (i 4) (setf (aref b (+ o i)) (ldb (byte 8 (- 24 (* 8 i))) n))))
         (put16 (b o n) (setf (aref b o) (ldb (byte 8 8) n) (aref b (+ o 1)) (ldb (byte 8 0) n))))
    (let* ((phoff (u32 elf 28))
           (vaddr (u32 elf (+ phoff 8))) (filesz (u32 elf (+ phoff 16))) (memsz (u32 elf (+ phoff 20)))
           (off1 #x1000)
           (off2 (* #x1000 (ceiling (+ off1 (length elf)) #x1000)))
           (out (make-array (+ off2 (length payload)) :element-type '(unsigned-byte 8) :initial-element 0)))
      (replace out elf :end2 52)                       ; the ELF header ...
      (put32 out 28 52) (put16 out 42 32) (put16 out 44 2)   ; ... two program headers at 52
      (flet ((phdr (at off va fsz msz flags)
               (put32 out at 1) (put32 out (+ at 4) off) (put32 out (+ at 8) va) (put32 out (+ at 12) va)
               (put32 out (+ at 16) fsz) (put32 out (+ at 20) msz) (put32 out (+ at 24) flags)
               (put32 out (+ at 28) #x1000)))
        (phdr 52 off1 vaddr filesz memsz 7)
        (phdr 84 off2 +payload-addr+ (length payload) (length payload) 6))
      (replace out elf :start1 off1)
      (replace out payload :start1 off2)
      out)))

;;; --compress: the image as an MDZ1 container of LZMA streams, which the first
;;; stage decodes (boot/boot-ppcmac.lisp, PPCMAC-EMIT-LZMA): "MDZ1", the entry,
;;; the segment count, per segment (address, compressed size, size, memory
;;; size), then the streams -- cram's LZMA-COMPRESS (lc 3 lp 0 pb 2, no end
;;; marker), each checked by cram's LZMA-DECOMPRESS before it is written.  A
;;; network boot's TFTP stops at 32 MB (Apple's client does not roll the block
;;; number over); the whole image is ~4x smaller, and so ~4x quicker to load.
(defun mdz-container (elf)
  (load-cram)
  (flet ((u32 (o) (logior (ash (aref elf o) 24) (ash (aref elf (+ o 1)) 16) (ash (aref elf (+ o 2)) 8) (aref elf (+ o 3))))
         (u16 (o) (logior (ash (aref elf o) 8) (aref elf (+ o 1)))))
    (let* ((entry (u32 24)) (phoff (u32 28)) (phnum (u16 44))
           (segs (loop for i below phnum
                       for at = (+ phoff (* 32 i))
                       when (= (u32 at) 1)
                         collect (let* ((off (u32 (+ at 4))) (va (u32 (+ at 8)))
                                        (fsz (u32 (+ at 16))) (msz (u32 (+ at 20)))
                                        (data (subseq elf off (+ off fsz)))
                                        (z (funcall (find-symbol "LZMA-COMPRESS" "CRAM") data
                                                    :lc 3 :lp 0 :pb 2 :end-marker nil)))
                                   (assert (equalp (funcall (find-symbol "LZMA-DECOMPRESS" "CRAM") z
                                                            :lc 3 :lp 0 :pb 2 :size fsz)
                                                   data)
                                           () "mdz: segment at #x~X does not round-trip" va)
                                   (format t "ppcmac-disk: mdz: #x~X: ~D -> ~D bytes~%" va fsz (length z))
                                   (list va z fsz msz))))
           (out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
      (loop for c across "MDZ1" do (vector-push-extend (char-code c) out))
      (be32 out entry) (be32 out (length segs))
      (dolist (sg segs)
        (be32 out (first sg)) (be32 out (length (second sg))) (be32 out (third sg)) (be32 out (fourth sg)))
      (dolist (sg segs) (loop for b across (second sg) do (vector-push-extend b out)))
      (coerce out '(simple-array (unsigned-byte 8) (*))))))

(defun ascii-bytes (s)
  (map '(vector (unsigned-byte 8)) #'char-code s))

(let ((form (with-open-file (in (merge-pathnames "ppcmac/ppcmac-slots.lisp" *load-truename*))
              (loop for l = (read-line in) until (eql 0 (search "(defun mac-bootinfo" l))
                    finally (return (read-from-string
                                     (format nil "~A~%~{~A~%~}" l (loop for m = (read-line in nil) while (and m (plusp (length m))) collect m))))))))
  ;; the boot script as the desk writes it
  (eval form))

(defun slot-table (vol slots script)
  "The first sector of VOL (ppcmac-slots.lisp): where the octets SCRIPT and the files of SLOTS lie in it."
  (flet ((find-it (v from)
           (loop for at from from to (- (length vol) (length v)) by 512
                 when (and (= (aref vol at) (aref v 0)) (not (mismatch v vol :start2 at :end2 (+ at (length v))))) return (floor at 512)
                 finally (error "a file is not in one run of blocks"))))
    (let* ((s1 (find-it (first slots) 1024)) (n (floor (length (first slots)) 512))
           (s2 (find-it (second slots) (* 512 (+ s1 n)))) (out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
      (loop for c across "MSLT" do (vector-push-extend (char-code c) out))
      (dolist (x (list 1 (find-it script 1024) s1 n s2 n 1 0 0)) (be32 out x))
      (replace vol out)
      (format t "ppcmac-disk: version 1 at sector ~D, version 2 at ~D, ~D sectors each~%" s1 s2 n))))

(defun main (image out &key (size-mb nil) payload loader fasl-record fasls elf-out compress slots volume-out)
  (let* ((loader (or loader (let ((b (concatenate 'string image ".boot"))) (and (probe-file b) b))))
         (boot (and loader (read-bytes loader)))
         (elf (if payload (elf-with-payload (read-bytes image) (payload-bytes payload :fasl-record fasl-record :fasls fasls)) (read-bytes image)))
         (elf (if compress (mdz-container elf) elf))
         (slot (when slots
                 (unless boot (error "--slots needs the first stage"))
                 (when (> (length elf) (* slots 1048576)) (error "the image is ~D bytes, more than ~D MB" (length elf) slots))
                 (replace (make-array (* slots 1048576) :element-type '(unsigned-byte 8) :initial-element 0) elf)))
         (script (if slot (ascii-bytes (mac-bootinfo 1 0 "")) (ascii-bytes (bootinfo "modus.elf" (and boot "modus-boot.elf")))))
         (vol-bytes (* 512 (ceiling (max (* 4 1024 1024)
                                         (+ (* 2 (length (or slot elf))) (* (if slot 4 1) 1024 1024)))
                                    512)))
         (vol-bytes (if size-mb (* size-mb 1024 1024) vol-bytes))
         (files (list (cons "modus.elf" (fs-apple:make-hfs-file :type "BINA" :creator "MDUS" :data (or slot elf)))))
         (files (if slot (append files (list (cons "modus2.elf" (fs-apple:make-hfs-file :type "BINA" :creator "MDUS" :data slot)))) files))
         (files (if boot
                    (append files (list (cons "modus-boot.elf"
                                              (fs-apple:make-hfs-file :type "BINA" :creator "MDUS" :data boot))))
                    files))
         (volume (fs-apple:make-hfs-folder
                  :name "Modus"
                  :entries
                  ;; the System Folder FIRST: hfs-write numbers the root's
                  ;; entries from 16 in order, so its CNID is 16 whatever follows
                  (cons (cons "System Folder"
                              (fs-apple:make-hfs-folder
                               :name "System Folder"
                               :entries (list (cons "bootinfo.txt"
                                                    (fs-apple:make-hfs-file
                                                     :type "tbxi" :creator "chrp"
                                                     :data script)))))
                        files)))
         (vol (fs-apple:hfs-write volume :size vol-bytes :desktopdb nil))
         (volblocks (floor (length vol) 512))
         (total (+ *base* volblocks))
         (disk (make-array (* total 512) :element-type '(unsigned-byte 8) :initial-element 0)))
    (bless-system-folder vol)
    (when slot (slot-table vol (list slot slot) script))
    (when volume-out (write-bytes volume-out vol))
    ;; --elf-out FILE: the image as the disk holds it (payload and fasls in), for
    ;; a network boot: Open Firmware's TFTP serves it, modus-boot.elf loads it
    (when elf-out
      (write-bytes elf-out elf)
      (format t "ppcmac-disk: ~A: the image alone (~D bytes)~%" elf-out (length elf)))
    (fs-apple:apm-write-ddm disk total nil)
    (fs-apple:apm-write-map
     disk (list (list :start 1 :count 2 :name "Apple" :type "Apple_partition_map")
                (list :start *base* :count volblocks :name "Modus" :type "Apple_HFS")))
    (replace disk vol :start1 (* *base* 512))
    (write-bytes out disk)
    (format t "ppcmac-disk: ~A: ~A (~D bytes)~:[~; and its first stage~] on an HFS volume of ~D blocks at block ~D~%"
            out image (length elf) boot volblocks *base*)))

(defun bless-system-folder (vol)
  "Bless the folder named System Folder: its catalog node id into the volume
   header's drFndrInfo[0] (offset 1024 + 92), which is what Open Firmware
   reads to find the folder it searches for a 'tbxi' file."
  (let ((cnid (system-folder-cnid vol)))
    (when cnid
      (fs-apple:set-u32 vol (+ 1024 92) cnid))))

(defun system-folder-cnid (vol)
  "The CNID hfs-write gave the System Folder: the root is 2, then the
   entries in order from 16.  Found by reading the volume back."
  (declare (ignore vol))
  ;; hfs-write numbers the root's entries from 16 in the order given, and
  ;; MAIN puts the System Folder first.
  16)

(let ((args (argv)))
  (let ((size (let ((p (position "--size" args :test #'string=)))
                (and p (parse-integer (nth (1+ p) args)))))
        (payload (let ((p (position "--payload" args :test #'string=)))
                   (and p (nth (1+ p) args))))
        (loader (let ((p (position "--loader" args :test #'string=)))
                  (and p (nth (1+ p) args))))
        (fasls (let ((p (position "--fasls" args :test #'string=)))
                 (and p (nth (1+ p) args))))
        (elf-out (let ((p (position "--elf-out" args :test #'string=)))
                   (and p (nth (1+ p) args)))))
    (main (first args) (second args) :size-mb size :payload payload :loader loader
          :fasl-record (and (member "--fasl-record" args :test #'string=) t) :fasls fasls
          :elf-out elf-out
          :slots (let ((p (position "--slots" args :test #'string=))) (and p (parse-integer (nth (1+ p) args))))
          :volume-out (let ((p (position "--volume-out" args :test #'string=))) (and p (nth (1+ p) args)))
          :compress (and (member "--compress" args :test #'string=) t))))
