;;;; mac68k-floppy.lisp -- compressed Mac boot disks.
;;;;
;;;;   sbcl --script scripts/mac68k-floppy.lisp IMAGE DISK [--hd] [--load HEX]
;;;;   sbcl --script scripts/mac68k-floppy.lisp CORE-DISK DISK --core [--one]
;;;;
;;;; IMAGE is a flat bare-Mac image (built for :mac68k, linked at #x00100000), or
;;;; with --load HEX one that goes at HEX -- a saved core (mac68k-core.lisp's
;;;; MAC68K_CORE_RAW: the image, its static heap and low block, from the map's :LOAD).
;;;; It is compressed as a raw LZMA1 stream (cram's LZMA-COMPRESS, lc 2 lp 1 pb 2)
;;;; behind a loader, scripts/mac68k-unlzma.s: 68020 assembly, under 1 KB, its
;;;; decoder scripts/mac68k-lzma.inc (vessel's kernel/scripts/, like every .s these
;;;; scripts assemble: MAC68K-TOOLS:KERNEL-SOURCE; vessel's test/mac68k-unlzma checks it).
;;;; The boot blocks (scripts/mac68k-disk.lisp) read the blob to #x01200000; the
;;;; loader unpacks IMAGE to #x00100000 (or --load) and jumps to it.
;;;;
;;;; THE CORE FLOPPIES (--core; boot-mac68k :FLOPPY): a 68020+ Mac with 8 MB, the
;;;; REPL from a boot floppy and a FAT12 floppy (or one disk, --one) -- ~60 s on a 68040 (MAME's Quadra 950), ~131 s
;;;; on a 16 MHz 68030 (the SE/30).  The image is all native code, 3.9 MB of it
;;;; resident and 5.6 MB COLD (read at a function's first call); the floppy holds
;;;; the core disk's boot read as one LZMA stream and its tail as blocks a driver
;;;; unpacks on demand (MAIN-CORE below; scripts/mac68k-lzdisk.s).  Build:
;;;;   MODUS_MAC68K_MACHINE=floppy MODUS_68K_COLD_KEEP=mvm/68k-keep-quadra.txt
;;;;     MODUS_HOT_ORDER=mvm/68k-hotorder-floppy.txt (a session's cold code in the
;;;;     order it loads, so it shares few blocks) FS_FAT=fs-fat
;;;;     MODUS_68K_THREADED=0 MODUS_68K_PAGED=0 (and mac68k-snap-build.sh's other
;;;;     quadra knobs) sbcl ... mvm/build-mac68k-cl-repl.lisp
;;;;   MODUS_MAC68K_MACHINE=floppy scripts/mac68k-core.lisp IMAGE CORE-DISK
;;;;   MODUS_MAC68K_MACHINE=floppy sbcl --script scripts/mac68k-floppy.lisp CORE-DISK DISK --core
;;;; which writes DISK-1, the boot floppy, and DISK-2, a FAT12 floppy with the cold
;;;; code as MODUS/COLD.BIN and ~600 KB free for the user's code and files (--one:
;;;; both on one floppy, DISK, no swap and nothing free).
;;;; Needs cram with preset dictionaries (LZMA-PREPARE-DICT).  Less RAM than the
;;;; map needs stops in the boot blocks with _SysError 25 (a Sad Mac, 0000000F
;;;; 00000019 on an SE/30).
;;;;
;;;; --load HEX (a saved core as MAC68K_CORE_RAW writes it, everything resident)
;;;; is the 32 MB floppy this replaced: ~105 s on the Quadra 950.
;;;;
;;;; Disks: one 800 KB floppy, DISK, if the blob fits; else, with --hd, one 1.44 MB
;;;; floppy; else TWO 800 KB floppies, DISK-1 and DISK-2.  A two-disk set boots
;;;; from DISK-1, whose boot blocks enter stage 2 (scripts/mac68k-disk2.s) instead
;;;; of the loader: it finds DISK-2 in any drive -- or ejects DISK-1 and asks for
;;;; it on screen -- and reads its share of the stream in after DISK-1's.
;;;; DISK-2's block 0 is a label: "MODUS-D2", the set's id, the data length.
;;;;
;;;; It replaced mac68k-floppy.py (2026-11-20): the same layout byte for byte but
;;;; the LZMA stream, which is cram's encoder's (any LZMA1 decoder reads it; xz's
;;;; -9e parse packs ~12% smaller).

(defvar cl-user::*mac68k-disk-library* t)
(load (merge-pathnames "mac68k-disk.lisp" *load-truename*))
(defpackage #:mac68k-floppy (:use #:cl #:mac68k-tools))
(in-package #:mac68k-floppy)
(load-cram)

(defun lzma (bytes &rest keys)
  "CRAM:LZMA-COMPRESS with KEYS, by its optimal parse where cram has one (7%
   smaller on the cold code than the fast parse, ~10x the time);
   MODUS_MAC68K_FAST_LZMA=1 takes the fast one, for a quick build."
  (apply #'cram:lzma-compress bytes
         (if (and (find-symbol "LZMA-PARSE-OPTIMAL" "CRAM")
                  (not (equal (env "MODUS_MAC68K_FAST_LZMA" "") "1")))
             (list* :parse :optimal keys)
             keys)))

(defparameter *root* (merge-pathnames "../" *scripts*))
(defconstant +loader-addr+ #x01200000 "Where the boot blocks put the blob")
(defconstant +pay-off+ #x4000 "mac68k-unlzma.s PAY")
(defconstant +out+ #x00100000 "mac68k-unlzma.s OUT")
(defconstant +state+ #x01A00000 "mac68k-unlzma.s STATE: the blob must end below it")
(defconstant +floppy+ 819200)
(defconstant +hd+ 1474560)
(defparameter *message* "INSERT MODUS DISK 2")

(defun jumper (out)
  "At +PAY+ + 8: MOVEQ #1,D0; _HWPriv (FlushInstructionCache, which on a 68040
   pushes the data cache too -- the image was written as data); MOVEA.L
   #OUT,A0; JMP (A0).  (It was CPUSHA BC, a 68040 instruction: on a 68020 or
   68030 an F-line trap.)"
  (let ((v (make-array 12 :element-type '(unsigned-byte 8))))
    (fs-apple:set-u16 v 0 #x7001) (fs-apple:set-u16 v 2 #xA198)
    (fs-apple:set-u16 v 4 #x207C) (fs-apple:set-u32 v 6 out)
    (fs-apple:set-u16 v 10 #x4ED0)
    v))

(defun font ()
  "The 8x8 font the consoles draw in: boot/boot-uefi-x64.lisp, 95 glyphs, each 8
   bytes -- the first 95 parenthesised groups of eight #xNN after the defvar."
  (let* ((s (with-open-file (in (merge-pathnames "boot/boot-uefi-x64.lisp" *root*))
              (let ((str (make-string (file-length in))))
                (subseq str 0 (read-sequence str in)))))
         (i (or (search "(defvar *font-8x8-qwords*" s) (error "mac68k-floppy: no font")))
         (glyphs nil))
    (loop while (< (length glyphs) 95)
          do (let ((open (or (position #\( s :start (1+ i)) (error "mac68k-floppy: the font ends early"))))
               (setq i open)
               (let ((k (1+ open)) (row nil))
                 (loop repeat 8
                       do (loop while (member (char s k) '(#\Space #\Tab #\Newline #\Return)) do (incf k))
                          (if (and (char-equal (char s k) #\#) (char-equal (char s (1+ k)) #\x)
                                   (digit-char-p (char s (+ k 2)) 16) (digit-char-p (char s (+ k 3)) 16))
                              (progn (push (parse-integer s :start (+ k 2) :end (+ k 4) :radix 16) row)
                                     (incf k 4))
                              (return)))
                 (loop while (member (char s k) '(#\Space #\Tab #\Newline #\Return)) do (incf k))
                 (when (and (= (length row) 8) (char= (char s k) #\)))
                   (push (nreverse row) glyphs)))))
    (coerce (nreverse glyphs) 'vector)))

(defun octets (&rest parts)
  "PARTS (byte sequences) concatenated."
  (let ((v (make-array (reduce #'+ parts :key #'length) :element-type '(unsigned-byte 8))) (at 0))
    (dolist (p parts v) (replace v p :start1 at) (incf at (length p)))))

(defun zeros (n) (make-array (max n 0) :element-type '(unsigned-byte 8) :initial-element 0))
(defun pad512 (n) (* 512 (ceiling n 512)))

(defun main (image disk &key hd (out +out+))
  (multiple-value-bind (lo lsyms) (assemble "mac68k-unlzma.s" :cpu "68020")
   (fs-apple:set-u32 lo (gethash "outaddr" lsyms) out)
   (fs-apple:set-u32 lo (gethash "stateaddr" lsyms) +state+)
   (let ((img (read-bytes image)))
    (when (> (length lo) +pay-off+)
      (error "mac68k-floppy: the loader is ~D bytes, over ~D" (length lo) +pay-off+))
    (when (> (+ out (length img)) +loader-addr+)
      (error "mac68k-floppy: the image runs into the loader"))
    (let* ((stream (lzma img :lc 2 :lp 1 :pb 2 :dict-size (ash 1 23)))
           (sp (mac68k-disk::splash))      ; write-disk puts the splash after the data
           (room (- +floppy+ (if sp (pad512 (length sp)) 0)))
           (cap1 (- room 1024))
           (jumper (jumper out)))
      (flet ((blob (code)
               (let* ((head (make-array 8 :element-type '(unsigned-byte 8) :initial-element 0))
                      (b nil))
                 (fs-apple:set-u16 head 0 (ash (length img) -16))
                 (fs-apple:set-u16 head 2 (logand (length img) #xFFFF))
                 (fs-apple:set-u16 head 6 (+ 8 (length jumper) (length code)))
                 (setq b (octets lo (zeros (- +pay-off+ (length lo))) head jumper code stream))
                 (when (> (+ +loader-addr+ (length b)) +state+)
                   (error "mac68k-floppy: loader + payload run into the coder state"))
                 b)))
        (let ((single (blob (zeros 0))))
          (if (or (<= (+ 1024 (length single)) room) hd)
              (let* ((fits (<= (+ 1024 (length single)) room))
                     (n (mac68k-disk:write-disk single disk :load-addr +loader-addr+
                                                            :min-size (if fits +floppy+ +hd+))))
                (when (> n +hd+)
                  (error "mac68k-floppy: ~D bytes do not fit a 1.44 MB floppy" n))
                (format t "mac68k-floppy: ~A, ~D bytes -> ~D LZMA + ~D loader -> ~A, ~D bytes (~A)~%"
                        image (length img) (length stream) (length lo) disk n
                        (if (= n +floppy+) "800K floppy" "1.44 MB floppy")))
              (multiple-value-bind (code syms) (assemble "mac68k-disk2.s")
                (let* ((b (blob code))
                       (part2 (subseq b cap1))
                       (len2 (pad512 (length part2))))
                  (when (> (+ 512 len2) +floppy+)
                    (error "mac68k-floppy: ~D bytes do not fit two 800 KB floppies" (+ 1024 (length b))))
                  (let ((setid (let ((c (cram:crc32 stream))) (if (zerop c) 1 c)))
                        (glyphs (font)))
                    (flet ((patch (name v) (fs-apple:set-u32 code (gethash name syms) v)))
                      (patch "loader" +loader-addr+)
                      (patch "dest" (+ +loader-addr+ cap1))
                      (patch "len" len2)
                      (patch "setid" setid))
                    (fs-apple:set-u16 code (gethash "msgn" syms) (length *message*))
                    (loop for ch across *message* for at from (gethash "msgbuf" syms) by 8
                          do (replace code (aref glyphs (- (char-code ch) 32)) :start1 at))
                    (let* ((b (blob code))            ; the same length, now patched
                           (part1 (subseq b 0 cap1)) (part2 (subseq b cap1))
                           (s2 (+ +loader-addr+ +pay-off+ 8 (length jumper)))
                           (d1 (concatenate 'string disk "-1")) (d2 (concatenate 'string disk "-2"))
                           (label (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0)))
                      (mac68k-disk:write-disk part1 d1 :load-addr +loader-addr+ :min-size +floppy+ :entry s2)
                      (replace label (map 'vector #'char-code "MODUS-D2"))
                      (fs-apple:set-u32 label 8 setid)
                      (fs-apple:set-u32 label 12 (length part2))
                      (write-bytes d2 (pad-to (octets label part2) 1 +floppy+))
                      (format t "mac68k-floppy: ~A, ~D bytes -> ~D LZMA + ~D loader -> ~A (~D bytes) + ~A (~D bytes), two 800K floppies, ~D bytes to spare on the second~%"
                              image (length img) (length stream) (length lo) d1 (length part1) d2
                              (length part2) (- +floppy+ 512 len2)))))))))))))
;;; ---- THE CORE FLOPPIES (--core): 8 MB, cold code packed on a second floppy ------
;;;
;;; IMAGE is a core disk (mac68k-core.lisp's c.dsk) of a map whose cold native code
;;; stays on the disk (boot-mac68k :FLOPPY, MODUS_68K_COLD_KEEP).  Two floppies:
;;;   DISK-1, the boot floppy: the boot blocks, reading the BLOB to :BLOB --
;;;     the loader (mac68k-unlzma.s) | the payload: header, jumper, the DRIVER
;;;     (mac68k-lzdisk.s), the core disk's boot read as one LZMA stream
;;;   DISK-2, a FAT12 floppy (fs-fat) whose file MODUS/COLD.BIN is a label
;;;     sector ("MODUS-D2", the set's id) then the core disk's TAIL (from the boot
;;;     read's end: cold code, cold names) as blocks (64 or 128 KB), each an LZMA stream
;;;     against the resident code (the boot read's [LOAD, the resident functions'
;;;     end)); the rest of the disk is free, for code and files the user adds.
;;; The loader has the driver FIND the label in any drive (asking for DISK-2 on a
;;; Mac with one drive) before it unpacks; the image then reads its disk through
;;; the driver, which unpacks the block a read needs.  --one puts the label and
;;; the blocks on the boot floppy after the blob instead: one disk, no swap, the
;;; free space gone.
(defparameter *core-maps*
  '((:floppy :blob #x00580000 :driver #x007B0000 :state #x007E0000 :memneed #x007E8000
     :ncache 2)
    (:floppy4 :blob #x00200000 :driver #x003B0000 :state #x003E0000 :memneed #x003E8000
     :ncache 1 :block-shift 17
     :drop ("INIT-" "TOPLEVEL-" "%INIT-SFT-AUTO" "%INIT-SYM-NAME-AUTO")
     :drop-callers ("KERNEL-MAIN" "%RUN-NIL-DEFVAR-INITS"))
    ;; the threaded floppy (boot-mac68k :FLOPPY-T): the 4 MB threaded map, its
    ;; 1.5 MB code cache at 4 MB, on an 8 MB Mac.  Every compressed block is in RAM
    ;; above the cache (:RAMTAIL), 64 KB each, 6 of them unpacked.  :DICT-REGION:
    ;; the dictionary is the image's code before that region of the build's
    ;; regions.txt (DICT-LEN) -- measured, nothing writes it in a session
    (:floppyt :blob #x00580000 :driver #x00778000 :state #x007E0000 :memneed #x007E8000
     :ncache 6 :block-shift 16 :dict-region "gc-collector" :ramtail t)
    ;; the same at 4 MB (boot-mac68k :FLOPPY-T4).  :RAMPART: the blocks that fit in the
    ;; blob under the driver stay in RAM, the first (the hottest: the tail is in load
    ;; order); the rest are on disk 2.  They start above :RAMPART-LO, the code cache's end
    (:floppyt4 :blob #x00320000 :driver #x003B9000 :state #x003E0000 :memneed #x003E8000
     :ncache 2 :block-shift 16 :dict-region "gc-collector" :rampart-lo #x00360000))
  "Per map: where the boot blocks put the blob; the driver's address (its
   buffers follow it); the loader's state; the RAM the map needs (MemTop),
   past the driver's buffers; and how many unpacked blocks the driver keeps
   (mac68k-lzdisk.s NCACHE) and their size, 2^:BLOCK-SHIFT (BLOCKSHIFT, 16 =
   64 KB; a bigger block compresses better against the same dictionary: floppy4's
   tail is 7% smaller in 128 KB blocks); and :DROP, the cold bodies the floppy
   leaves out (DROP-COLD-BODIES).  boot-mac68k.lisp's :FLOPPY says why.")

(defun cold-floppy (cold)
  "A FAT12 1.44 MB floppy holding COLD as MODUS/COLD.BIN, contiguous: (values
   its bytes, COLD's first byte on it)."
  (load-fs-fat)
  (flet ((f (name) (find-symbol name "FS-FAT")))
    (let* ((dev (funcall (f "MAKE-FAT32-DEVICE") (make-array +hd+ :initial-element 0)))
           (v (funcall (f "FAT-FORMAT-FLOPPY") dev :label "MODUS")))
      (funcall (f "FAT32-MKDIR") v "/MODUS")
      (funcall (f "FAT32-WRITE-FILE") v "/MODUS/COLD.BIN" cold)
      (let* ((first (fourth (funcall (f "FAT32-LOOKUP") v "/MODUS/COLD.BIN")))
             (chain (funcall (f "%FAT-CHAIN") v first)))
        ;; the driver reads it by byte offset: one run of clusters
        (loop for (a b) on chain while b
              unless (= b (1+ a)) do (error "mac68k-floppy: MODUS/COLD.BIN is not contiguous"))
        (values (coerce (funcall (f "DEVICE-READ") dev 0 +hd+) '(simple-array (unsigned-byte 8) (*)))
                (funcall (f "%FAT-CLUSTER-OFFSET") v first))))))

;;; DROPPED BODIES.  A map's :DROP names prefixes of cold functions a booted core
;;; never runs: the variable initializers (INIT-*), the toplevel forms (TOPLEVEL-*)
;;; and the generated boot-table fillers -- the core run (mac68k-core.lisp) ran them
;;; once, from the core disk, which keeps them.  On the floppy each such body becomes
;;; a JMP to %SIGNAL-UNDEFINED-FUNCTION and zeros, with no relocations, so a stray
;;; call is a Lisp error, and the bytes pack to almost nothing.  Needs the build's
;;; symbol map (MAC68K_SYMMAP: MODUS_SYMMAP's file); without it nothing is dropped.
;;; A JSR or JMP to a dropped stub from any kept code but :DROP-CALLERS (the cold
;;; boot's) fails the build.
(defun drop-cold-bodies (m d core load vbase tail cld)
  (let ((prefixes (getf m :drop)) (map (env "MAC68K_SYMMAP" "")))
    (when (or (null prefixes) (equal map ""))
      (return-from drop-cold-bodies (values 0 0)))
    (let ((bias (fs-apple:u32-ref core (+ cld 8))) (stubs nil) (others nil) (sig nil))
      (with-open-file (in map)
        (loop for l = (read-line in nil) while l
              unless (or (zerop (length l)) (char= (char l 0) #\#))
                do (let* ((t1 (position #\Tab l)) (t2 (position #\Tab l :start (1+ t1)))
                          (t3 (position #\Tab l :start (1+ t2)))
                          (a (parse-integer l :end t1 :radix 16))
                          (size (parse-integer l :start (1+ t1) :end t2))
                          (name (subseq l (1+ t3))) (p (- a load)))
                     (if (and (= size 16) (< -1 p (- (length core) 16))
                              (= (aref core p) #x4E) (member (aref core (1+ p)) '(#xB9 #xF9)))
                         (push (list a (fs-apple:u32-ref core (+ p 6)) (fs-apple:u32-ref core (+ p 10)) name) stubs)
                         (push (list a size name) others))
                     (when (string= name "%SIGNAL-UNDEFINED-FUNCTION") (setq sig a)))))
      (unless sig (error "mac68k-floppy --core: no %SIGNAL-UNDEFINED-FUNCTION in ~A" map))
      (flet ((dropped-p (name)
               (some (lambda (x) (and (>= (length name) (length x)) (string= x name :end2 (length x)))) prefixes))
             (tail-off (home) (- (ldb (byte 32 0) (- home bias)) vbase)))
        (let ((drop (make-hash-table)) (callers (getf m :drop-callers)) (n 0) (bytes 0))
          (dolist (s stubs) (when (dropped-p (fourth s)) (setf (gethash (first s) drop) (fourth s))))
          ;; nothing kept may call one
          (flet ((scan (name bytes start end)
                   (unless (or (dropped-p name) (member name callers :test #'string=))
                     (loop for i from start below (- end 5) by 2
                           when (and (= (aref bytes i) #x4E) (member (aref bytes (1+ i)) '(#xB9 #xF9))
                                     (gethash (fs-apple:u32-ref bytes (+ i 2)) drop))
                             do (error "mac68k-floppy --core: ~A calls ~A, which :DROP leaves off the floppy"
                                       name (gethash (fs-apple:u32-ref bytes (+ i 2)) drop))))))
            (dolist (s stubs)
              (destructuring-bind (a home size name) s
                (declare (ignore a))
                (let ((o (tail-off home))) (scan name tail o (+ o size)))))
            (dolist (o others)
              (destructuring-bind (a size name) o
                (let ((p (- a load)))
                  (when (and (<= 0 p) (<= (+ p size) (length core))) (scan name core p (+ p size)))))))
          (dolist (s stubs)
            (destructuring-bind (a home size name) s
              (declare (ignore a))
              (when (dropped-p name)
                (let ((o (tail-off home)))
                  (unless (and (<= 0 o) (<= (+ o size) (length tail)) (= (aref tail o) #x4E) (= (aref tail (1+ o)) #x56))
                    (error "mac68k-floppy --core: ~A's body is not at tail byte ~D" name o))
                  (fill tail 0 :start o :end (+ o size))     ; the trailer's count too: no relocations
                  (fs-apple:set-u16 tail o #x4EF9)
                  (fs-apple:set-u32 tail (+ o 2) sig)
                  (incf n) (incf bytes size)))))
          (values n bytes))))))

;;; RAMTAIL (a map's :RAMTAIL): every compressed block is held in RAM.  The boot
;;; floppy carries as many as it has room for after the blob, read with it; disk
;;; 2's MODUS/COLD.BIN holds the label and the rest, which the driver's FIND reads
;;; to R2ADDR, just past the blob.  The driver's TABLE then holds RAM addresses.
(defun dict-len (image region)
  "REGION's offset in the image, from the build's regions file (MODUS_68K_REGIONS:
   MAC68K_REGIONS, else regions.txt beside IMAGE): name and offset a line."
  (let ((f (env "MAC68K_REGIONS" (namestring (merge-pathnames "regions.txt" image)))))
    (with-open-file (in f :if-does-not-exist nil)
      (unless in (error "mac68k-floppy --core: no regions file ~A (MAC68K_REGIONS)" f))
      (loop for l = (read-line in nil) while l
            do (let ((sp (position #\Space l)))
                 (when (and sp (string= region l :end2 sp))
                   (return-from dict-len (parse-integer l :start (1+ sp)))))))
    (error "mac68k-floppy --core: ~A has no ~A" f region)))

(defun ramtail-split (blocks base-len &optional limit)
  "How many of BLOCKS (from the first) ride in the blob after BASE-LEN bytes and
   still leave the boot floppy room for the boot blocks, the splash and 2 KB,
   the blob no longer than LIMIT."
  (let* ((sp (mac68k-disk::splash))
         (room (- +hd+ 1024 (if sp (pad512 (length sp)) 0) 2048 512 base-len)))
    (when limit (setq room (min room (- limit base-len))))
    (loop for b in blocks for k from 0
          while (<= (length b) room)
          do (decf room (length b))
          finally (return k))))

(defun ramtail-addresses (blocks k blob base-len r2addr)
  "The RAM address of each block and the end: the first K in the blob after
   BASE-LEN, the rest from R2ADDR."
  (let ((at (+ blob base-len)) (out nil))
    (loop for b in blocks for i from 0
          do (when (= i k) (setq at r2addr))
             (push at out) (incf at (length b))
          finally (push at out))
    (nreverse out)))

(defun main-core (image disk &key one)
  (let* ((m (or (cdr (assoc (intern (string-upcase (env "MODUS_MAC68K_MACHINE" "floppy")) "KEYWORD")
                            *core-maps*))
                (error "mac68k-floppy --core: no core map for MODUS_MAC68K_MACHINE")))
         (d (read-bytes image))
         ;; the boot blocks' record (mac68k-bootblocks.s): "modusCHN", then DEST
         ;; ENTRY LEN OFF ... -- by its marker, not by the symbols of boot blocks
         ;; assembled now, which may not be the ones the disk was written with
         (chn (or (search (map 'vector #'char-code "modusCHN") d :end2 1024)
                  (error "mac68k-floppy --core: ~A has no modusCHN record" image)))
         (load (fs-apple:u32-ref d (+ chn 8)))
         (len (fs-apple:u32-ref d (+ chn 16)))
         (off (fs-apple:u32-ref d (+ chn 20)))
         (core (subseq d off (+ off len)))
         (vbase (+ off len))
         (end (let ((e (length d))) (loop while (and (> e vbase) (zerop (aref d (1- e)))) do (decf e)) e))
         (block (ash 1 (getf m :block-shift 16)))
         (nblk (ceiling (- end vbase) block))
         (tail (let ((v (zeros (* nblk block)))) (replace v d :start2 vbase :end2 end) v))
         (cld (search (map 'vector #'char-code "modusCLD") core))
         ;; the descriptor (translate-68k M68K-EMIT-COLD-NATIVE-RESIDENT): BIAS,
         ;; the section, the count, the index, the first stub, then the resident
         ;; FUNCTIONS' end -- the shared routines after them keep state inline
         ;; (measured: the console's, 13 bytes in a session), so the dictionary,
         ;; which must never change, stops there.  A threaded image has no
         ;; descriptor: its map's :DICT-LEN says how much of the image never changes
         (dictend (cond (cld (fs-apple:u32-ref core (+ cld 8 20)))
                        ((getf m :dict-region) (+ load (dict-len image (getf m :dict-region))))
                        (t (error "mac68k-floppy --core: no cold code descriptor (modusCLD) in ~A, and the map has no :DICT-REGION" image))))
         (dict (subseq core 0 (- dictend load)))
         (prep (cram:lzma-prepare-dict dict))
         (ndrop (multiple-value-bind (n bytes) (if cld (drop-cold-bodies m d core load vbase tail cld) (values 0 0))
                  (when (plusp n)
                    (format t "mac68k-floppy: ~D cold bodies (~D bytes) dropped: ~{~A~^ ~}~%" n bytes (getf m :drop)))
                  n))
         (blocks (loop for i below nblk
                       collect (lzma (subseq tail (* i block) (* (1+ i) block))
                                                   :dict prep :lc 2 :lp 1 :pb 2 :end-marker nil
                                                   :dict-size (ash 1 23))))
         (stream (lzma core :lc 2 :lp 1 :pb 2 :end-marker nil :dict-size (ash 1 23)))
         (setid (let ((c (cram:crc32 stream))) (if (zerop c) 1 c)))
         (label (let ((l (zeros 512)))
                  (replace l (map 'vector #'char-code "MODUS-D2"))
                  (fs-apple:set-u32 l 8 setid)
                  (fs-apple:set-u32 l 12 nblk)
                  l))
         (ram (getf m :ramtail))
         (part (getf m :rampart-lo))
         (jumper (jumper load)))
    (declare (ignorable ndrop))
    (format t "mac68k-floppy: the boot read ~D -> ~D LZMA; the tail ~D blocks -> ~D LZMA (dictionary ~D)~%"
            len (length stream) nblk (reduce #'+ blocks :key #'length) (length dict))
    (when (> nblk 256) (error "mac68k-floppy --core: ~D blocks, over the driver's 256" nblk))
    ;; CBUF holds one block's sectors as read: its bytes, plus up to 511 before
    ;; them in its first sector and 511 after in its last
    ;; (RAMTAIL: no CBUF, the blocks are read from RAM)
    (let ((cbuf (if ram 0 (+ 1024 (* 512 (ceiling (reduce #'max blocks :key #'length) 512))))))
    (multiple-value-bind (dv dsyms) (assemble "mac68k-lzdisk.s" :cpu "68020"
                                              :defsyms (append
                                                        (list (cons "NCACHE" (getf m :ncache 1))
                                                              (cons "BLOCKSHIFT" (getf m :block-shift 16))
                                                              (cons "CBUFSIZE" cbuf))
                                                        (and part (list (cons "RAMPART" 1)))
                                                        (and ram (list (cons "RAMTAIL" 1)))))
      (when (and part (not (gethash "kram" dsyms)))
        (error "mac68k-floppy --core: vessel's mac68k-lzdisk.s has no RAMPART"))
      (when (and ram (not (gethash "r2addr" dsyms)))
        (error "mac68k-floppy --core: vessel's mac68k-lzdisk.s has no RAMTAIL"))
      ;; a driver older than BLOCKSHIFT / CBUFSIZE takes the defsyms and ignores them
      (unless (eql (gethash "CACHE_OFF" dsyms) (+ 32 16384 cbuf))
        (error "mac68k-floppy --core: vessel's mac68k-lzdisk.s has no BLOCKSHIFT/CBUFSIZE (CACHE_OFF ~S)"
               (gethash "CACHE_OFF" dsyms)))
      (multiple-value-bind (lo lsyms) (assemble "mac68k-unlzma.s" :cpu "68020")
        (let* ((dv (pad-to dv 4))
               (bufs-end (+ (getf m :driver) (gethash "bufs" dsyms) 32 16384 cbuf
                           (* (getf m :ncache 1) block)))
               (head (zeros 8))
               (drvsrc (+ 8 (length jumper)))
               (base-len (+ +pay-off+ drvsrc (length dv) (length stream)))
               (k (cond (ram (ramtail-split blocks base-len))
                        (part (ramtail-split blocks base-len (- (getf m :driver) (getf m :blob))))
                        (t 0)))
               (blob-len (+ base-len (reduce #'+ (subseq blocks 0 k) :key #'length)))
               (r2addr (+ (getf m :blob) (pad512 blob-len)))
               ;; whole sectors: a floppy driver reads no byte count (paramErr)
               (r2len (pad512 (reduce #'+ (nthcdr k blocks) :key #'length)))
               (cold (apply #'octets label (nthcdr k blocks)))
               (disk2 nil)
               (labeloff (if one
                             (+ 1024 (pad512 blob-len))
                             (multiple-value-bind (bytes at) (cold-floppy cold)
                               (setq disk2 bytes)
                               at)))
               (table (gethash "table" dsyms))
               (glyphs (font)))
          (when (> (length lo) +pay-off+) (error "mac68k-floppy: the loader is over ~D bytes" +pay-off+))
          (when (> (+ load len) (getf m :blob)) (error "mac68k-floppy --core: the core runs into the blob"))
          (when (> (if ram (+ r2addr r2len) (+ (getf m :blob) blob-len)) (getf m :driver))
            (error "mac68k-floppy --core: the blob~:[~; and disk 2's blocks~] run into the driver" ram))
          (when (and part (< (+ (getf m :blob) base-len) part))
            (error "mac68k-floppy --core: the blocks in RAM start at #x~X, in the code cache (:RAMPART-LO #x~X)"
                   (+ (getf m :blob) base-len) part))
          (when (> bufs-end (getf m :memneed)) (error "mac68k-floppy --core: the driver's buffers end past MEMNEED"))
          (flet ((dset (name v) (fs-apple:set-u32 dv (gethash name dsyms) v))
                 (lset (name v) (fs-apple:set-u32 lo (gethash name lsyms) v)))
            (dset "vbase" vbase) (dset "nblk" nblk) (dset "dictend" dictend)
            (dset "labeloff" labeloff) (dset "setid" setid)
            (if ram
                (progn
                  (dset "r2addr" r2addr) (dset "r2len" r2len)
                  (loop for a in (ramtail-addresses blocks k (getf m :blob) base-len r2addr) for i from 0
                        do (fs-apple:set-u32 dv (+ table (* 4 i)) a)))
                (let ((at (+ labeloff 512)))
                  (when part
                    (dset "kram" k)
                    (loop for a in (ramtail-addresses blocks k (getf m :blob) base-len 0) for i below k
                          do (fs-apple:set-u32 dv (+ table (* 4 i)) a)))
                  (loop for b in (nthcdr k blocks) for i from k
                        do (fs-apple:set-u32 dv (+ table (* 4 i)) at) (incf at (length b))
                        finally (fs-apple:set-u32 dv (+ table (* 4 nblk)) at))))
            (fs-apple:set-u16 dv (gethash "msgn" dsyms) (length *message*))
            (loop for ch across *message* for at from (gethash "msgbuf" dsyms) by 8
                  do (replace dv (aref glyphs (- (char-code ch) 32)) :start1 at))
            (lset "outaddr" load) (lset "stateaddr" (getf m :state)) (lset "memneed" (getf m :memneed))
            (lset "drvsrc" drvsrc) (lset "drvlen" (length dv)) (lset "drvaddr" (getf m :driver)))
          (fs-apple:set-u16 head 0 (ash len -16))
          (fs-apple:set-u16 head 2 (logand len #xFFFF))
          (fs-apple:set-u16 head 6 (+ drvsrc (length dv)))
          (when ram
            (format t "mac68k-floppy: RAMTAIL: ~D blocks (~D bytes) on the boot floppy, ~D (~D bytes) on disk 2, read to #x~X~%"
                    k (- blob-len base-len) (- nblk k) r2len r2addr))
          (when part
            (format t "mac68k-floppy: RAMPART: the first ~D blocks (~D bytes) in RAM from #x~X, ~D on disk 2~%"
                    k (- blob-len base-len) (+ (getf m :blob) base-len) (- nblk k)))
          (let* ((blob (apply #'octets lo (zeros (- +pay-off+ (length lo))) head jumper dv stream
                              (subseq blocks 0 k)))
                 (packed (if one (octets blob (zeros (- (pad512 blob-len) blob-len)) cold) blob))
                 (d1 (if one disk (concatenate 'string disk "-1")))
                 (n (mac68k-disk:write-disk packed d1 :load-addr (getf m :blob) :read-len (length blob)
                                                      :min-size +hd+ :memtop (getf m :memneed)))
                 (sp (mac68k-disk::splash)))
            (assert (= (length blob) blob-len))
            (when (> n +hd+)
              (error "mac68k-floppy --core: ~D bytes, over a 1.44 MB floppy by ~D" n (- n +hd+)))
            (when disk2 (write-bytes (concatenate 'string disk "-2") disk2))
            (format t "mac68k-floppy: ~A: the boot read ~D bytes -> ~D LZMA; the tail ~D bytes -> ~D blocks, ~D LZMA against ~D bytes of resident code~%"
                    image len (length stream) (- end vbase) nblk (reduce #'+ blocks :key #'length) (length dict))
            (if one
                (format t "mac68k-floppy: ~A, one 1.44 MB floppy, ~D bytes free~%"
                        disk (- +hd+ 1024 (length packed) (if sp (pad512 (length sp)) 0)))
                (format t "mac68k-floppy: ~A-1 (boot, ~D bytes) and ~A-2 (FAT12, MODUS/COLD.BIN ~D bytes at ~D; ~D KB free)~%"
                        disk (+ 1024 (length blob)) disk (length cold) labeloff
                        (floor (- (- +hd+ 16896) (* 512 (ceiling (length cold) 512)) 512) 1024))))))))))

(let* ((args (argv)) (hd (member "--hd" args :test #'string=))
       (k (position "--load" args :test #'string=))
       (out (if k (parse-integer (nth (1+ k) args) :radix 16) +out+)))
  (when k (setq args (append (subseq args 0 k) (subseq args (+ k 2)))))
  (setq args (remove "--hd" args :test #'string=))
  (if (member "--core" args :test #'string=)
      (let ((args (remove "--one" (remove "--core" args :test #'string=) :test #'string=)))
        (main-core (first args) (second args) :one (and (member "--one" (argv) :test #'string=) t)))
      (main (first args) (second args) :hd (and hd t) :out out)))
