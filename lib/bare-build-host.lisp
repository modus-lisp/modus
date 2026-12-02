;;;; lib/bare-build-host.lisp -- what a build needs of its host, on bare metal, and what an
;;;; ATTESTED build needs on top: a manifest, an SNP report bound to it, and a way out.
;;;;
;;;; Baked into the attested builder image (mvm/build-uefi-builder.lisp, through
;;;; MODUS_EXTRA_SOURCE, with %AB-BAKED-FILES appended: natrium's SHA-256 / SHA-512 sources
;;;; as strings, so the code that hashes the inputs is part of the measured image and not of
;;;; the inputs).  A build script (mvm/build-generic-cli.lisp and friends) reads its sources
;;;; with OPEN and writes its output with OPEN, and a bare image has no file system: here is
;;;; one, in RAM, behind cl-fileio's *CAB-CALL* seam.
;;;;
;;;; THE ROUND (%AB-AUTORUN, called by the kernel epilogue before the REPL):
;;;;   1. the firmware's memory map (the UEFI stub's copy at #x70000) is printed and checked
;;;;      against the builder's fixed 1 GB layout (%AB-CHECK-MEMMAP);
;;;;   2. the baked files are mounted at /image/ and natrium is LOADed from them;
;;;;   3. the input archive the stub read (\modus\inputs.tar, from whichever file system had
;;;;      it) is HASHED -- SHA-256 over exactly the bytes the build will use -- and then
;;;;      mounted at /.  Archive files stay in the archive's memory (outside the heap) and
;;;;      are copied out only while read;
;;;;   4. /build/build.conf -- DATA, read with *READ-EVAL* NIL -- says what to build:
;;;;        (:script "mvm/build-generic-cli.lisp" :root "/modus/"
;;;;         :env (("MODUS_SOURCE_COMMIT" . "...") ...)
;;;;         :outputs ("/out/modus-linux-x64")
;;;;         :net (:ip "a.b.c.d" :gw "a.b.c.d" :port 80)    ; or (:dhcp t :port 80)
;;;;         :test-vmpck "64 hex")                          ; tests only, see below
;;;;      and the image sets the environment and LOADs the script;
;;;;   5. each output's size and SHA-256 go into the MANIFEST (format below);
;;;;   6. report_data = SHA-512(manifest bytes) goes to the PSP (net/snp-attest.lisp
;;;;      SNP-ATTESTATION-REPORT) when this is an SNP guest;
;;;;   7. the network comes up (virtio-net or E1000, static address or DHCP) and a read-only
;;;;      HTTP/1.0 server (%AB-SERVE) hands out /attest/... and /out/... until power-off.
;;;;
;;;; THE MANIFEST (/attest/manifest.txt) is ASCII, one record per LF-terminated line, fields
;;;; separated by one space, in this order; a path, a script or an env pair is written as it
;;;; is given (they contain no LF):
;;;;     modus-attested-build 1
;;;;     builder measured-by-launch <source commit the image was built from>[+dirty] | unknown
;;;;     inputs <size> sha256:<hex>                    the archive bytes the build used
;;;;     script <path relative to :root>
;;;;     env <NAME>=<VALUE>                             one per :env entry, in the given order
;;;;     output <path> <size> sha256:<hex>              one per :outputs entry, given order
;;;;     output-missing <path>                          (instead, when the build made none)
;;;;     result ok | result failed <one-line condition text>
;;;;     end
;;;; Nothing in it depends on time or on the machine, so the same inputs give the same
;;;; manifest and a verifier can write the expected one itself.  The builder image cannot
;;;; hash itself as it was measured (the stub copies it, and it writes its own data as it
;;;; runs); the launch measurement in the report is its identity.
;;;;
;;;; THE REPORT: /attest/report.bin (1184 bytes, the PSP's ATTESTATION_REPORT) when there is
;;;; one, and /attest/report-status.txt always: "ok", or why not ("no-snp" on a machine that
;;;; is not an SNP guest, "no-snp-build" for an image built without SNP support, or the
;;;; status net/snp-attest.lisp gave).  TEST PSP: with :test-vmpck in build.conf and no PSP,
;;;; the image builds the encrypted MSG_REPORT_REQ with that key (crypto/snp-guest.lisp,
;;;; exactly the real path's bytes) as /attest/psp-request.bin and waits for a POST of the
;;;; response to /attest/psp-response.bin -- test/snp/fake-psp.py answers it -- then opens
;;;; it as it would the PSP's.  Its report-status says "test-psp".
;;;;
;;;; WHAT IS SERVED: GET / (an index: name size sha256 per file), GET /attest/<file>,
;;;; GET /out/<file>; POST /attest/psp-response.bin in test-PSP mode only.  Nothing else, and
;;;; nothing is written but that one file.  One connection at a time, HTTP/1.0, Connection:
;;;; close.  The TCP sender is this file's own (go-back-N with a timer): the shared net/ip.lisp
;;;; sends without retransmitting, which a 34 MB transfer over the Internet cannot survive.

(defvar *ab-files* nil)   ; path -> (DATA . LENGTH); DATA a byte vector or the address of the
                          ; file's bytes in the input archive (copied out only while read)
(defvar *ab-dirs* nil)    ; path -> list of child names (strings), newest first
(defvar *ab-log* nil)     ; what this round said, served as /attest/log.txt
(defvar *ab-log-text* "")

;;; ---------------------------------------------------------------- saying things

(defun %ab-say (control &rest args)
  "FORMAT a line to the console and to the round's log."
  (let ((s (apply (function format) nil control args)))
    (write-string s *standard-output*) (terpri *standard-output*) (finish-output *standard-output*)
    (when *ab-log* (write-string s *ab-log*) (write-char (code-char 10) *ab-log*))
    s))

(defun %ab-log-so-far ()
  "The log so far, without losing it."
  (setq *ab-log-text* (concatenate 'string *ab-log-text* (get-output-stream-string *ab-log*)))
  *ab-log-text*)

(defun %ab-hex (v)
  (let ((out (make-string (* 2 (length v)))) (digits "0123456789abcdef"))
    (dotimes (i (length v) out)
      (let ((b (aref v i)))
        (setf (char out (* 2 i)) (char digits (ash b -4))
              (char out (+ 1 (* 2 i))) (char digits (logand b 15)))))))

(defun %ab-ascii (s)
  "S as bytes, UTF-8 (the manifest and the log are ASCII; a stray character survives)."
  (let ((out (make-array (* 4 (length s)) :element-type '(unsigned-byte 8))) (n 0))
    (dotimes (i (length s))
      (let ((c (char-code (char s i))))
        (cond ((< c #x80) (setf (aref out n) c) (setq n (+ n 1)))
              ((< c #x800)
               (setf (aref out n) (logior #xC0 (ash c -6))
                     (aref out (+ n 1)) (logior #x80 (logand c 63)))
               (setq n (+ n 2)))
              ((< c #x10000)
               (setf (aref out n) (logior #xE0 (ash c -12))
                     (aref out (+ n 1)) (logior #x80 (logand (ash c -6) 63))
                     (aref out (+ n 2)) (logior #x80 (logand c 63)))
               (setq n (+ n 3)))
              (t
               (setf (aref out n) (logior #xF0 (ash c -18))
                     (aref out (+ n 1)) (logior #x80 (logand (ash c -12) 63))
                     (aref out (+ n 2)) (logior #x80 (logand (ash c -6) 63))
                     (aref out (+ n 3)) (logior #x80 (logand c 63)))
               (setq n (+ n 4))))))
    (let ((v (make-array n :element-type '(unsigned-byte 8))))
      (replace v out :end2 n)
      v)))

(defun %ab-one-line (s)
  (let ((s (copy-seq s)))
    (dotimes (i (length s) s)
      (when (< (char-code (char s i)) 32) (setf (char s i) #\Space)))))

;;; ---------------------------------------------------------------- paths

(defun %ab-split-path (p)
  "The non-empty components of path string P, with . dropped and .. applied."
  (let ((out nil) (n (length p)) (i 0) (start 0))
    (loop
      (when (> i n) (return))
      (when (or (= i n) (char= (char p i) #\/))
        (when (> i start)
          (let ((c (subseq p start i)))
            (cond ((string= c ".") nil)
                  ((string= c "..") (when out (setq out (cdr out))))
                  (t (setq out (cons c out))))))
        (setq start (+ i 1)))
      (setq i (+ i 1)))
    (nreverse out)))

(defun %ab-join (parts)
  (if (null parts)
      "/"
      (let ((out (make-string-output-stream)))
        (dolist (c parts) (write-char #\/ out) (write-string c out))
        (get-output-stream-string out))))

(defun %ab-norm (p)
  "P (a namestring or pathname) as the table's key: absolute, no trailing /."
  (let ((s (if (stringp p) p (namestring p))))
    (%ab-join (%ab-split-path s))))

(defun %ab-note-dirs (key)
  "Register KEY's ancestors as directories, each child once."
  (let ((parts (%ab-split-path key)) (acc nil))
    (loop
      (when (null parts) (return))
      (let* ((dir (%ab-join (reverse acc)))
             (name (car parts))
             (kids (gethash dir *ab-dirs*)))
        (unless (member name kids :test #'string=)
          (setf (gethash dir *ab-dirs*) (cons name kids)))
        (setq acc (cons name acc))
        (setq parts (cdr parts))))))

;;; ---------------------------------------------------------------- files

(defun %ab-entry (key) (gethash key *ab-files*))

(defun %ab-ensure (key)
  (or (gethash key *ab-files*)
      (progn
        (%ab-note-dirs key)
        (setf (gethash key *ab-files*)
              (cons (make-array 0 :element-type '(unsigned-byte 8)) 0)))))

(defun %ab-mem-bytes (addr len)
  (let ((v (make-array len :element-type '(unsigned-byte 8))) (i 0))
    (loop (when (>= i len) (return v))
          (setf (aref v i) (mem-ref (+ addr i) :u8))
          (setq i (+ i 1)))))

(defun %ab-materialize (e)
  "An archive-backed entry E made a heap vector (it is about to be written)."
  (when (integerp (car e))
    (setf (car e) (%ab-mem-bytes (car e) (cdr e))))
  e)

(defun %ab-room (e need)
  "Grow entry E's vector to hold NEED bytes."
  (%ab-materialize e)
  (let ((v (car e)))
    (when (< (length v) need)
      (let ((nv (make-array (max need (* 2 (length v)) 4096)
                            :element-type '(unsigned-byte 8)))
            (len (cdr e)))
        (replace nv v :end2 len)
        (setf (car e) nv)))
    e))

(defun %ab-bytes (key)
  "The file's contents as a vector exactly its length.  An archive file is copied out of
   the archive's memory each time (and is garbage when the reader is done with it)."
  (let ((e (%ab-entry key)))
    (cond ((null e) (make-array 0 :element-type '(unsigned-byte 8)))
          ((integerp (car e)) (%ab-mem-bytes (car e) (cdr e)))
          (t (let ((v (car e)) (len (cdr e)))
               (if (= (length v) len)
                   v
                   (let ((nv (make-array len :element-type '(unsigned-byte 8))))
                     (replace nv v :end2 len)
                     (setf (car e) nv)
                     nv)))))))

(defun %ab-put (path bytes)
  "Make PATH hold BYTES (a byte vector, kept as it is)."
  (let ((key (%ab-norm path)))
    (%ab-note-dirs key)
    (setf (gethash key *ab-files*) (cons bytes (length bytes)))
    bytes))

(defun %ab-rfs-call (op &rest args)
  (let ((key (if args (%ab-norm (car args)) "/")))
    (cond
      ((eq op :exists) (if (or (%ab-entry key) (gethash key *ab-dirs*)) t nil))
      ((eq op :dir-p) (if (gethash key *ab-dirs*) t nil))
      ((eq op :create)
       (let ((e (%ab-ensure key)))
         (when (integerp (car e)) (setf (car e) (make-array 0 :element-type '(unsigned-byte 8))))
         (setf (cdr e) 0) t))
      ((eq op :read) (%ab-bytes key))
      ((eq op :size) (let ((e (%ab-entry key))) (if e (cdr e) 0)))
      ((eq op :mtime) 0)
      ((eq op :write-byte)
       (let* ((pos (nth 1 args)) (code (nth 2 args))
              (e (%ab-room (%ab-ensure key) (+ pos 1))))
         (setf (aref (car e) pos) code)
         (when (> (+ pos 1) (cdr e)) (setf (cdr e) (+ pos 1)))
         t))
      ((eq op :write-bytes)
       (let* ((pos (nth 1 args)) (seq (nth 2 args))
              (start (nth 3 args)) (end (nth 4 args))
              (n (- end start))
              (e (%ab-room (%ab-ensure key) (+ pos n))))
         (if (stringp seq)
             (let ((i 0))
               (loop (when (>= i n) (return))
                     (setf (aref (car e) (+ pos i)) (char-code (char seq (+ start i))))
                     (setq i (+ i 1))))
             (replace (car e) seq :start1 pos :start2 start :end2 end))
         (when (> (+ pos n) (cdr e)) (setf (cdr e) (+ pos n)))
         t))
      ((eq op :readdir)
       (let ((kids (gethash key *ab-dirs*)))
         (if kids (reverse kids) (error "not a directory: ~A" key))))
      ((eq op :mkdir) (%ab-note-dirs (concatenate 'string key "/.")) t)
      ((eq op :unlink) (remhash key *ab-files*) t)
      ((eq op :rename)
       (let ((e (%ab-entry key)) (to (%ab-norm (cadr args))))
         (when e
           (remhash key *ab-files*)
           (%ab-note-dirs to)
           (setf (gethash to *ab-files*) e))
         t))
      (t (error "ramfs: unsupported operation ~S" op)))))

(defun %ab-init-fs ()
  (setq *ab-files* (make-hash-table :test 'equal))
  (setq *ab-dirs* (make-hash-table :test 'equal))
  (setf (gethash "/" *ab-dirs*) nil)
  (setq modus.runtime::*cab-call* (function %ab-rfs-call)))

;;; ---------------------------------------------------------------- the memory map

;;; The 1 GB layout (build-cl-repl-common *X64-BUILDER-HEAP-P*): [lo, hi) and what it holds.
;;; The heap's end and the metadata above it come from the image's own GC words.
(defun %ab-layout ()
  (let* ((meta (%gc-read64 #x10000E18))                       ; the start bitmap
         (kind (+ meta (%gc-read64 #x10000F98)))              ; the cons-kind bitmap
         (data (- (%gc-read64 #x10000E38) #x10001000))
         (top (+ kind (ash data -7))))
    (list (list #x00100000 #x03000000 "image")
          (list #x03000000 #x03200000 "static region")
          (list #x03200000 #x05C00000 "input archive")
          (list #x05C00000 #x09C00000 "JIT arena")
          (list #x09C00000 #x0C000000 "stack")
          (list #x0C000000 #x0C600000 "NIC / SNP shared")
          (list #x0FD00000 #x10000000 "handler frames, I/O pages")
          (list #x10000000 top "heap and GC metadata"))))

(defun %ab-memmap-type-name (ty)
  (let ((names '("Reserved" "LoaderCode" "LoaderData" "BSCode" "BSData" "RTCode" "RTData"
                 "Conventional" "Unusable" "ACPIReclaim" "ACPINVS" "MMIO" "MMIOPort" "PalCode"
                 "Persistent" "Unaccepted")))
    (if (< ty (length names)) (nth ty names) (format nil "type~D" ty))))

(defun %ab-memmap ()
  "The firmware's map as the stub left it: a list of (TYPE START END), or NIL."
  (let* ((at #x70000) (bytes (%gc-read64 at)) (dsz (%gc-read64 (+ at 8))) (out nil))
    (when (and (> dsz 0) (<= dsz 256) (> bytes 0) (<= bytes 65536))
      (let ((i 0))
        (loop
          (when (> (+ i dsz) bytes) (return))
          (let* ((d (+ at #x20 i))
                 (ty (mem-ref d :u32))
                 (start (%gc-read64 (+ d 8)))
                 (pages (%gc-read64 (+ d 24))))
            (setq out (cons (list ty start (+ start (* pages 4096))) out)))
          (setq i (+ i dsz)))))
    (sort out (function <) :key (function second))))

(defun %ab-free-type-p (ty)
  "Memory that is the machine's to use after ExitBootServices."
  (member ty '(1 2 3 4 7)))

(defun %ab-check-memmap ()
  "Print the map and check every range of the layout is RAM the firmware gave up.  The
   firmware's own window [0x800000, 0x1600000) (OVMF's MEMFD: the SNP secrets and CPUID
   pages, ACPI NVS) lies under the image, as in every UEFI image since 2026-09; the stub
   moves the secrets page out of the way first.  -> T when the layout fits."
  (let ((map (%ab-memmap)) (ok t) (conv 0) (top 0) (lines nil))
    (%ab-say "AB-MEMMAP status=~D entries=~D (ExitBootServices tries ~D, last GetMemoryMap status ~D)"
             (%gc-read64 #x70018) (length map) (%gc-read64 #x1B0C0) (%gc-read64 #x1B0C8))
    (dolist (e map)
      (when (%ab-free-type-p (first e)) (setq conv (+ conv (- (third e) (second e)))))
      (when (> (third e) top) (setq top (third e)))
      (setq lines (cons (format nil "~12,'0X-~12,'0X ~A" (second e) (third e)
                                (%ab-memmap-type-name (first e)))
                        lines)))
    ;; adjacent entries of one kind printed as one
    (let ((runs nil))
      (dolist (e map)
        (let ((free (if (%ab-free-type-p (first e)) "free" (%ab-memmap-type-name (first e)))))
          (if (and runs (string= (third (car runs)) free) (= (second (car runs)) (second e)))
              (setf (second (car runs)) (third e))
              (setq runs (cons (list (second e) (third e) free) runs)))))
      (dolist (r (reverse runs))
        (%ab-say "AB-MEMMAP ~12,'0X-~12,'0X ~A" (first r) (second r) (third r))))
    (%ab-put "/attest/memmap.txt"
             (%ab-ascii (format nil "~{~A~%~}" (reverse lines))))
    (%ab-say "AB-MEMMAP usable ~D MB, top ~X" (ash conv -20) top)
    (if (null map)
        (progn (%ab-say "AB-MEMMAP none (the stub kept no map)") (setq ok nil))
        (dolist (r (%ab-layout))
          (let ((lo (first r)) (hi (second r)) (covered 0))
            (dolist (e map)
              (let ((a (max lo (second e))) (b (min hi (third e))))
                (when (< a b)
                  (setq covered (+ covered (- b a)))
                  (unless (or (%ab-free-type-p (first e))
                              (and (>= a #x800000) (<= b #x1600000)))
                    (setq ok nil)
                    (%ab-say "AB-MEMMAP CONFLICT ~A [~X,~X) holds firmware ~A [~X,~X)"
                             (third r) lo hi (%ab-memmap-type-name (first e)) (second e) (third e))))))
            (when (< covered (- hi lo))
              (setq ok nil)
              (%ab-say "AB-MEMMAP MISSING ~A [~X,~X): only ~D of ~D bytes are in the map"
                       (third r) lo hi covered (- hi lo))))))
    (%ab-say "AB-MEMMAP ~A" (if ok "layout fits" "LAYOUT DOES NOT FIT"))
    ok))

;;; ---------------------------------------------------------------- hashing

(defun %ab-nat (name) (find-symbol name "NATRIUM"))

(defun %ab-load-natrium ()
  (dolist (f '("gossamer" "packages" "util" "sha256" "sha512"))
    (load (concatenate 'string "/image/natrium/src/" f ".lisp"))))

(defun %ab-sha256 (v) (funcall (%ab-nat "SHA256") v))
(defun %ab-sha512 (v) (funcall (%ab-nat "SHA512") v))

(defun %ab-sha256-mem (addr size)
  "SHA-256 of SIZE bytes at ADDR, read 1 MB at a time."
  (let ((ctx (funcall (%ab-nat "MAKE-SHA256-STATE")))
        (chunk (make-array #x100000 :element-type '(unsigned-byte 8)))
        (off 0))
    (loop
      (when (>= off size) (return))
      (let ((n (min #x100000 (- size off))) (i 0))
        (loop (when (>= i n) (return))
              (setf (aref chunk i) (mem-ref (+ addr off i) :u8))
              (setq i (+ i 1)))
        (funcall (%ab-nat "SHA256-UPDATE") ctx chunk :end n)
        (%ab-maybe-pump)
        (setq off (+ off n))))
    (funcall (%ab-nat "SHA256-FINAL-INTO") ctx (make-array 32 :element-type '(unsigned-byte 8)))))

;;; ---------------------------------------------------------------- the archive

(defconstant +ab-archive-cap+ #x02A00000)   ; 0x03200000..0x05C00000

(defun %ab-input-range ()
  "(values ADDRESS BYTES WHY-NOT): the input archive the UEFI stub read.  The stub's loader
   record: #x1B0E0 the last step it reached (10 = the file read and closed), #x1B0E8 that
   step's EFI status, #x1B0F0 the file's size, #x1B0E4 the file systems seen, #x1B0EC the
   pass and the index of the one that had it."
  (let ((step (mem-ref #x1B0E0 :u32)) (size (mem-ref #x1B0F0 :u32)) (addr (%core-addr)))
    (%ab-say "AB-INPUTS loader step=~D status=~D size=~D file-systems=~D found=#~D pass ~D"
             step (mem-ref #x1B0E8 :u32) size (mem-ref #x1B0E4 :u32)
             (ash (mem-ref #x1B0EC :u32) -8) (logand (mem-ref #x1B0EC :u32) 255))
    (cond ((/= step 10) (values nil 0 "no \\modus\\inputs.tar was read"))
          ((> size +ab-archive-cap+) (values nil 0 "the archive is larger than its 42 MB slot"))
          ((not (and (> size 512)
                     (= (mem-ref (+ addr 257) :u8) 117)       ; "ustar"
                     (= (mem-ref (+ addr 258) :u8) 115)
                     (= (mem-ref (+ addr 259) :u8) 116)))
           (values nil 0 "not a ustar archive"))
          (t (values addr size nil)))))

(defun %ab-mem-string (addr len)
  "The NUL-terminated (or LEN-bounded) ASCII at ADDR."
  (let ((n 0))
    (loop (when (or (>= n len) (= (mem-ref (+ addr n) :u8) 0)) (return)) (setq n (+ n 1)))
    (let ((s (make-string n)) (i 0))
      (loop (when (>= i n) (return))
            (setf (char s i) (code-char (mem-ref (+ addr i) :u8)))
            (setq i (+ i 1)))
      s)))

(defun %ab-mem-octal (addr len)
  (let ((v 0) (i 0))
    (loop (when (>= i len) (return))
          (let ((b (mem-ref (+ addr i) :u8)))
            (when (and (>= b 48) (<= b 55)) (setq v (+ (* v 8) (- b 48)))))
          (setq i (+ i 1)))
    v))

(defun %ab-mount-tar (addr size root)
  "Enter the regular files of the ustar archive at ADDR (SIZE bytes) into the table, each
   under ROOT, as references to the archive's memory.  Returns (values FILES BYTES)."
  (let ((off 0) (files 0) (bytes 0))
    (loop
      (when (> (+ off 512) size) (return))
      (when (= (mem-ref (+ addr off) :u8) 0) (return))     ; the end blocks
      (let* ((h (+ addr off))
             (name (%ab-mem-string h 100))
             (prefix (%ab-mem-string (+ h 345) 155))
             (len (%ab-mem-octal (+ h 124) 12))
             (type (mem-ref (+ h 156) :u8))
             (path (concatenate 'string root "/"
                                (if (> (length prefix) 0) (concatenate 'string prefix "/") "")
                                name)))
        (when (> (+ off 512 len) size) (return))           ; a truncated member: stop
        (cond ((or (= type 48) (= type 0))                  ; "0" or NUL: a file
               (let ((key (%ab-norm path)))
                 (%ab-note-dirs key)
                 (setf (gethash key *ab-files*) (cons (+ h 512) len)))
               (setq files (+ files 1) bytes (+ bytes len)))
              ((= type 53)                                  ; "5": a directory
               (%ab-note-dirs (concatenate 'string (%ab-norm path) "/."))))
        (setq off (+ off 512 (* 512 (floor (+ len 511) 512))))))
    (values files bytes)))

(defun %ab-mount-baked ()
  "The files baked into the image (%AB-BAKED-FILES: (path . text) pairs) at their paths."
  (dolist (f (%ab-baked-files))
    (%ab-put (car f) (%ab-ascii (cdr f)))))

;;; ---------------------------------------------------------------- output

(defun ab-file-bytes (path)
  "PATH's contents in the RAM file system (a vector), or NIL."
  (let ((key (%ab-norm path)))
    (and (%ab-entry key) (%ab-bytes key))))

(defun ab-expose (bytes addr)
  "Copy BYTES to physical ADDR (for a debugger or QMP to read back); prints and
   returns the range.  Nothing else in the image uses that memory."
  (let ((n (length bytes)) (i 0))
    (loop (when (>= i n) (return))
          (setf (mem-ref (+ addr i) :u8) (aref bytes i))
          (setq i (+ i 1)))
    (write-string-serial "AB-EXPOSED addr=") (print-dec addr)
    (write-string-serial " len=") (print-dec n) (write-char-serial 10)
    n))

;;; ---------------------------------------------------------------- the build

(defvar *ab-inputs-size* 0)
(defvar *ab-inputs-sha256* nil)
(defvar *ab-conf* nil)
(defvar *ab-manifest* nil)
(defvar *ab-test-vmpck* nil)
(defvar *ab-test-seqno* 1)

(defun %ab-conf (key &optional default)
  (let ((tail (member key *ab-conf*)))
    (if tail (cadr tail) default)))

(defun %ab-read-conf ()
  (with-open-file (s "/build/build.conf")
    (let ((*read-eval* nil) (*package* (find-package "COMMON-LISP-USER")))
      (read s))))

(defun %ab-source-commit ()
  (handler-case
      (let* ((plist (funcall (find-symbol "IMAGE-CONFIGURATION" "MODUS") :data t))
             (build (getf plist :build))
             (c (getf build :commit)))
        (if (stringp c)
            (if (getf build :uncommitted-changes) (concatenate 'string c "+dirty") c)
            "unknown"))
    (t (c) c "unknown")))

;; mvm/gc.lisp's census finds the cons-kind bitmap through this (the hosted CLI bakes it):
;; on bare x64 the stub stores the delta at #x10000F98.
(defun %core-kindbitmap-delta () (%gc-read64 #x10000F98))

(defun %ab-census (tag)
  "build.conf :census T: collect, then say how much of region 0 is live and in what."
  (handler-case
      (progn
        (%gc-collect-here)
        (let ((c (%heap-census)))
          (if (null c)
              (%ab-say "AB-CENSUS ~A: no census" tag)
              (let ((rows nil))
                (dotimes (i 257)
                  (when (> (svref (second c) i) 0)
                    (setq rows (cons (list (svref (second c) i) (svref (first c) i) i) rows))))
                (setq rows (sort rows (function >) :key (function first)))
                (%ab-say "AB-CENSUS ~A: live ~D MB of a ~D MB semispace" tag (ash (third c) -20)
                         (ash (%gc-read64 #x10000050) -20))
                (let ((k 0))
                  (dolist (r rows)
                    (when (< k 6)
                      (%ab-say "AB-CENSUS   ~D MB ~D x #x~X ~A" (ash (first r) -20) (second r) (third r)
                               (or (%subtag-name (third r)) ""))
                      (setq k (+ k 1)))))))))
    (t (c) (%ab-say "AB-CENSUS ~A failed: ~A" tag c))))

(defun %ab-census-wrap (pkg name)
  (let ((s (find-symbol name pkg)))
    (when (and s (fboundp s))
      (let ((old (fdefinition s)))
        (setf (fdefinition s)
              (lambda (&rest args)
                (%ab-census (concatenate 'string "before " name))
                (multiple-value-prog1 (apply old args)
                  (%ab-census (concatenate 'string "after " name)))))))))

(defun %ab-run-build ()
  "Set the environment, LOAD the script.  -> NIL, or the condition's text."
  (let ((script (%ab-conf :script)) (root (%ab-conf :root "/modus/")))
    (dolist (e (%ab-conf :env))
      (funcall (find-symbol "SETENV" "SB-POSIX") (car e) (cdr e) 1))
    ;; the build script, as a host records it in the image's configuration
    ;; (lib/image-config.lisp %IMAGE-BUILD-SCRIPT: no command line here)
    (eval (list 'defvar (intern "*IMAGE-BUILD-SCRIPT*" "COMMON-LISP-USER") script))
    (setf (symbol-value (intern "*IMAGE-BUILD-SCRIPT*" "COMMON-LISP-USER")) script)
    ;; the script's own functions native at definition: its text scanners are single long
    ;; calls, which the hot-function JIT never promotes (9x faster natively; same bytes)
    (setq *jit-hot-only* nil)
    (when (%ab-conf :census)
      (%ab-census "before the build")
      (dolist (n '("COMPILE-SOURCE-TO-MODULE" "MVM-COMPILE-ALL" "ASSEMBLE-KERNEL-IMAGE"))
        (%ab-census-wrap "MODUS.MVM" n)))
    (%ab-say "AB: building ~A" script)
    (let ((t0 (get-internal-real-time)))
      (prog1
          (handler-case (progn (load (concatenate 'string root script)) nil)
            (t (c) (%ab-one-line (handler-case (format nil "~A" c) (t (c2) c2 "<unprintable>")))))
        (%ab-say "AB: build done in ~D ms; JIT arena used ~D KB" (round (- (get-internal-real-time) t0) 1000)
                 (ash (- (%gc-read64 #x10000FB8) #x05C00000) -10))))))

(defun %ab-manifest-text (failure)
  (with-output-to-string (s)
    (flet ((line (&rest parts)
             (let ((first t))
               (dolist (p parts)
                 (unless first (write-char #\Space s))
                 (setq first nil)
                 (write-string p s)))
             (write-char (code-char 10) s)))
      (line "modus-attested-build" "1")
      (line "builder" "measured-by-launch" (%ab-source-commit))
      (line "inputs" (format nil "~D" *ab-inputs-size*)
            (concatenate 'string "sha256:" (%ab-hex *ab-inputs-sha256*)))
      (line "script" (or (%ab-conf :script) "none"))
      (dolist (e (%ab-conf :env))
        (line "env" (concatenate 'string (car e) "=" (cdr e))))
      (dolist (o (%ab-conf :outputs))
        (let ((v (ab-file-bytes o)))
          (if (and v (> (length v) 0))
              (let ((t0 (get-internal-real-time)) (h (%ab-sha256 v)))
                (%ab-say "AB-OUTPUT ~A ~D bytes sha256 ~A (~D ms)" o (length v) (%ab-hex h)
                         (round (- (get-internal-real-time) t0) 1000))
                (line "output" o (format nil "~D" (length v)) (concatenate 'string "sha256:" (%ab-hex h))))
              (line "output-missing" o))))
      (if failure (line "result" "failed" failure) (line "result" "ok"))
      (line "end"))))

;;; ---------------------------------------------------------------- the report

(defun %ab-kfn (name) (let ((s (find-symbol name "MODUS-INT"))) (and s (fboundp s) s)))

(defun %ab-set-status (st)
  (%ab-say "AB-REPORT-STATUS ~A" st)
  (%ab-put "/attest/report-status.txt" (%ab-ascii (format nil "~A~%" st)))
  st)

(defun %ab-attest ()
  "Ask for the report binding SHA-512(manifest).  Writes /attest/report-status.txt and, when
   there is one, /attest/report.bin.  In test-PSP mode, writes the request and returns; the
   response arrives by POST (%AB-TEST-PSP-RESPONSE)."
  (let ((rd (%ab-sha512 *ab-manifest*)))
    (%ab-say "AB-REPORT-DATA ~A" (%ab-hex rd))
    (cond
      ((not (%ab-kfn "SNP-ATTESTATION-REPORT")) (%ab-set-status "no-snp-build"))
      ((funcall (%ab-kfn "SNP-ACTIVE-P"))
       (let* ((t0 (get-internal-real-time))
              (r (funcall (%ab-kfn "SNP-ATTESTATION-REPORT") rd)))
         (%ab-say "AB-REPORT asked the PSP in ~D ms" (round (- (get-internal-real-time) t0) 1000))
         (if r
             (progn (%ab-put "/attest/report.bin" r)
                    (%ab-say "AB-REPORT ~D bytes, measurement ~A" (length r)
                             (%ab-hex (funcall (%ab-kfn "SNP-REPORT-MEASUREMENT") r)))
                    (%ab-set-status "ok"))
             (%ab-set-status (%ab-one-line (format nil "failed ~S"
                                                   (symbol-value (find-symbol "*SNP-LAST-STATUS*" "MODUS-INT"))))))))
      (*ab-test-vmpck*
       (%ab-put "/attest/psp-request.bin"
                (funcall (%ab-kfn "SNP-REPORT-REQUEST-PAGE") *ab-test-seqno* rd *ab-test-vmpck* 0))
       (%ab-set-status "test-psp-waiting"))
      (t (%ab-set-status "no-snp")))))

(defun %ab-test-psp-response (page)
  "The test PSP's answer to /attest/psp-request.bin: open it as the real path would."
  (multiple-value-bind (report status why)
      (funcall (%ab-kfn "SNP-REPORT-OPEN") page *ab-test-seqno* *ab-test-vmpck*)
    (when report (%ab-put "/attest/report.bin" report))
    (%ab-set-status (if report "test-psp" (%ab-one-line (format nil "test-psp-failed ~S ~S" status why))))))

(defun %ab-hex-bytes (s)
  (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v)
      (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

;;; ---------------------------------------------------------------- the network

(defvar *ab-port* 80)
(defvar *ab-frame* nil)       ; the outgoing frame, reused
(defvar *ab-my-mac* nil)
(defvar *ab-my-ip* nil)       ; 4 bytes, wire order
;; the connection: 0 none, 1 SYN received, 2 established, 3 the peer sent FIN
(defvar *ab-c-state* 0)
(defvar *ab-c-since* 0)       ; when it began (ms)
(defvar *ab-c-mac* nil)
(defvar *ab-c-ip* nil)
(defvar *ab-c-port* 0)
(defvar *ab-c-iss* 0)         ; our initial sequence number
(defvar *ab-c-rcv* 0)         ; the next byte we expect from the peer (absolute seq)
(defvar *ab-c-una* 0)         ; bytes of our stream the peer has acknowledged (FIN = len+1)
(defvar *ab-c-wnd* 0)         ; the peer's window
(defvar *ab-c-req* nil)       ; the request so far
(defvar *ab-c-req-len* 0)
(defvar *ab-c-reset* nil)

(defun %ab-now-ms () (floor (get-internal-real-time) 1000))

(defun %ab-ip-octets (dotted)
  (let ((out (make-array 4 :element-type '(unsigned-byte 8))) (k 0) (v 0))
    (dotimes (i (length dotted))
      (let ((c (char dotted i)))
        (if (char= c #\.)
            (progn (setf (aref out k) v) (setq k (+ k 1) v 0))
            (setq v (+ (* v 10) (- (char-code c) 48))))))
    (setf (aref out k) v)
    out))

(defvar *ab-net-state* nil)   ; NIL not tried, :up, :failed
(defvar *ab-net-from* nil)    ; the :net plist the address came from

(defun %ab-net-up (&optional (net (%ab-conf :net)))
  "The network, once: the first call brings it up, later calls answer how that went --
   unless they name a different :net.  An image built with a fallback address comes up on
   it before it has read its inputs; the inputs' :net, once read, is the one the results
   are served on (the NIC is probed once, the address and port are taken again)."
  (cond ((null *ab-net-state*)
         (setq *ab-net-from* net
               *ab-net-state* (if (%ab-net-up-1 net) :up :failed)))
        ((and net (not (equal net *ab-net-from*)))
         (setq *ab-net-from* net
               *ab-net-state* (if (if (eq *ab-net-state* :up) (%ab-net-address net) (%ab-net-up-1 net))
                                  :up :failed))))
  (eq *ab-net-state* :up))

(defun %ab-net-up-1 (net)
  "The NIC, and our address: static (:ip / :gw) or DHCP.  -> T when there is an address."
  (let* ((st (e1000-state-base)))
    (dotimes (i 1024) (setf (mem-ref (+ st (* i 8)) :u64) 0))
    (handler-case (pci-assign-bars) (t (c) c nil))
    (when (zerop (handler-case (modus.net:nic-probe) (t (c) c 0)))
      (%ab-say "AB-NET no NIC")
      (return-from %ab-net-up-1 nil))
    (%ab-net-address net)))

(defun %ab-net-address (net)
  "Our address and port from NET: static (:ip / :gw) or DHCP.  -> T when there is an address.
   Drops any connection in progress (it was to the old address)."
  (let ((st (e1000-state-base)))
    (setq *ab-port* (or (getf net :port) 80)
          *ab-c-state* 0)
    (dotimes (i 4) (setf (mem-ref (+ st #x18 i) :u8) 0))
    (if (getf net :ip)
        (let ((ip (%ab-ip-octets (getf net :ip))) (gw (%ab-ip-octets (or (getf net :gw) "0.0.0.0"))))
          (dotimes (i 4) (setf (mem-ref (+ st #x18 i) :u8) (aref ip i)))
          (setf (mem-ref (+ st #x1C) :u32)
                (+ (ash (aref gw 0) 24) (ash (aref gw 1) 16) (ash (aref gw 2) 8) (aref gw 3))))
        (dotimes (attempt 8)
          (when (zerop (mem-ref (+ st #x18) :u8))
            (handler-case (dhcp-client) (t (c) c nil)))))
    (setq *ab-my-mac* (%ab-mem-bytes (+ st 8) 6))
    (setq *ab-my-ip* (%ab-mem-bytes (+ st #x18) 4))
    (setq *ab-frame* (make-array 1514 :element-type '(unsigned-byte 8)))
    (setq *ab-c-req* (make-array 4096 :element-type '(unsigned-byte 8)))
    (%ab-say "AB-NET mac ~A ip ~D.~D.~D.~D port ~D" (%ab-hex *ab-my-mac*)
             (aref *ab-my-ip* 0) (aref *ab-my-ip* 1) (aref *ab-my-ip* 2) (aref *ab-my-ip* 3) *ab-port*)
    (not (zerop (aref *ab-my-ip* 0)))))

(defun %ab-csum-add (sum v start end)
  "One's-complement sum of V[START,END) as big-endian 16-bit words, added to SUM."
  (let ((i start))
    (loop
      (when (>= (+ i 1) end) (return))
      (setq sum (+ sum (ash (aref v i) 8) (aref v (+ i 1))))
      (setq i (+ i 2)))
    (when (< i end) (setq sum (+ sum (ash (aref v i) 8))))
    sum))

(defun %ab-csum-fold (sum)
  (loop (when (< sum #x10000) (return)) (setq sum (+ (logand sum #xFFFF) (ash sum -16))))
  (logxor sum #xFFFF))

(defun %ab-put16 (v off x) (setf (aref v off) (logand (ash x -8) 255) (aref v (+ off 1)) (logand x 255)))
(defun %ab-put32 (v off x)
  (setf (aref v off) (logand (ash x -24) 255) (aref v (+ off 1)) (logand (ash x -16) 255)
        (aref v (+ off 2)) (logand (ash x -8) 255) (aref v (+ off 3)) (logand x 255)))

(defun %ab-send-tcp (flags seq data start n)
  "One segment to the connection's peer: FLAGS, sequence SEQ, DATA[START, START+N).  A SYN
   carries MSS 1460."
  (let* ((f *ab-frame*) (syn (not (zerop (logand flags 2))))
         (thl (if syn 24 20)) (tl (+ thl n)) (total (+ 20 tl)))
    (replace f *ab-c-mac* :start1 0)
    (replace f *ab-my-mac* :start1 6)
    (setf (aref f 12) 8 (aref f 13) 0)
    ;; IPv4
    (setf (aref f 14) #x45 (aref f 15) 0)
    (%ab-put16 f 16 total)
    (setf (aref f 18) 0 (aref f 19) 0 (aref f 20) #x40 (aref f 21) 0 (aref f 22) 64 (aref f 23) 6
          (aref f 24) 0 (aref f 25) 0)
    (replace f *ab-my-ip* :start1 26)
    (replace f *ab-c-ip* :start1 30)
    (%ab-put16 f 24 (%ab-csum-fold (%ab-csum-add 0 f 14 34)))
    ;; TCP
    (%ab-put16 f 34 *ab-port*)
    (%ab-put16 f 36 *ab-c-port*)
    (%ab-put32 f 38 (logand seq #xFFFFFFFF))
    (%ab-put32 f 42 (logand *ab-c-rcv* #xFFFFFFFF))
    (setf (aref f 46) (if syn #x60 #x50) (aref f 47) flags)
    (%ab-put16 f 48 65535)
    (setf (aref f 50) 0 (aref f 51) 0 (aref f 52) 0 (aref f 53) 0)
    (when syn (setf (aref f 54) 2 (aref f 55) 4 (aref f 56) 5 (aref f 57) #xB4))
    (when (> n 0) (replace f data :start1 (+ 34 thl) :start2 start :end2 (+ start n)))
    (let ((sum (+ (%ab-csum-add 0 f 26 34) 6 tl)))
      (%ab-put16 f 50 (%ab-csum-fold (%ab-csum-add sum f 34 (+ 34 tl)))))
    (modus.net:nic-send f (+ 14 total))))

(defun %ab-seq (off) (logand (+ *ab-c-iss* 1 off) #xFFFFFFFF))

(defun %ab-arp (buf)
  "Answer an ARP request for OUR address (only ours: net/ip.lisp's ARP-REPLY answers any)."
  (when (and (= (mem-ref (+ buf 20) :u8) 0) (= (mem-ref (+ buf 21) :u8) 1)
             (= (mem-ref (+ buf 38) :u8) (aref *ab-my-ip* 0))
             (= (mem-ref (+ buf 39) :u8) (aref *ab-my-ip* 1))
             (= (mem-ref (+ buf 40) :u8) (aref *ab-my-ip* 2))
             (= (mem-ref (+ buf 41) :u8) (aref *ab-my-ip* 3)))
    (let ((f *ab-frame*))
      (dotimes (i 6) (setf (aref f i) (mem-ref (+ buf 22 i) :u8)))
      (replace f *ab-my-mac* :start1 6)
      (setf (aref f 12) 8 (aref f 13) 6 (aref f 14) 0 (aref f 15) 1 (aref f 16) 8 (aref f 17) 0
            (aref f 18) 6 (aref f 19) 4 (aref f 20) 0 (aref f 21) 2)
      (replace f *ab-my-mac* :start1 22)
      (replace f *ab-my-ip* :start1 28)
      (dotimes (i 10) (setf (aref f (+ 32 i)) (mem-ref (+ buf 22 i) :u8)))
      (modus.net:nic-send f 42))))

(defun %ab-req-append (addr n)
  (when (> (+ *ab-c-req-len* n) (length *ab-c-req*))
    (let ((nv (make-array (max (* 2 (length *ab-c-req*)) (+ *ab-c-req-len* n))
                          :element-type '(unsigned-byte 8))))
      (replace nv *ab-c-req* :end2 *ab-c-req-len*)
      (setq *ab-c-req* nv)))
  (dotimes (i n) (setf (aref *ab-c-req* (+ *ab-c-req-len* i)) (mem-ref (+ addr i) :u8)))
  (setq *ab-c-req-len* (+ *ab-c-req-len* n)))

(defun %ab-frame-in (buf len)
  "One received frame.  ARP for us, ICMP echo, and TCP to our port; the rest is dropped."
  (when (< len 34) (return-from %ab-frame-in nil))
  (let ((et-hi (mem-ref (+ buf 12) :u8)) (et-lo (mem-ref (+ buf 13) :u8)))
    (when (/= et-hi 8) (return-from %ab-frame-in nil))
    (when (= et-lo 6) (%ab-arp buf) (return-from %ab-frame-in nil))
    (when (/= et-lo 0) (return-from %ab-frame-in nil))
    (let ((proto (mem-ref (+ buf 23) :u8)) (ihl (* 4 (logand (mem-ref (+ buf 14) :u8) 15))))
      (dotimes (i 4)                                        ; for us?
        (unless (= (mem-ref (+ buf 30 i) :u8) (aref *ab-my-ip* i)) (return-from %ab-frame-in nil)))
      (when (= proto 1) (handler-case (icmp-handle buf 14) (t (c) c nil)) (return-from %ab-frame-in nil))
      (when (/= proto 6) (return-from %ab-frame-in nil))
      (let* ((tcp (+ buf 14 ihl))
             (iptotal (buf-read-u16-mem buf 16))
             (dport (buf-read-u16-mem tcp 2))
             (sport (buf-read-u16-mem tcp 0))
             (seq (buf-read-u32-mem tcp 4))
             (ack (buf-read-u32-mem tcp 8))
             (doff (* 4 (ash (mem-ref (+ tcp 12) :u8) -4)))
             (flags (mem-ref (+ tcp 13) :u8))
             (wnd (buf-read-u16-mem tcp 14))
             (dlen (- iptotal ihl doff))
             (same (and (/= *ab-c-state* 0) (= sport *ab-c-port*)
                        (= (mem-ref (+ buf 26) :u8) (aref *ab-c-ip* 0))
                        (= (mem-ref (+ buf 27) :u8) (aref *ab-c-ip* 1))
                        (= (mem-ref (+ buf 28) :u8) (aref *ab-c-ip* 2))
                        (= (mem-ref (+ buf 29) :u8) (aref *ab-c-ip* 3)))))
        (when (/= dport *ab-port*) (return-from %ab-frame-in nil))
        (cond
          ;; a SYN: a new connection when we have none, or the one we have never got going
          ;; within 30 s; a retransmitted SYN of ours is answered again
          ((= (logand flags #x12) 2)
           (when (or (= *ab-c-state* 0)
                     (and (not same) (> (- (%ab-now-ms) *ab-c-since*) 30000))
                     (and same (= *ab-c-state* 1)))
             (unless (and same (= *ab-c-state* 1))
               (setq *ab-c-mac* (%ab-mem-bytes (+ buf 6) 6)
                     *ab-c-ip* (%ab-mem-bytes (+ buf 26) 4)
                     *ab-c-port* sport
                     *ab-c-iss* (logand (* (+ (get-internal-real-time) sport) 2654435761) #xFFFFFFFF)
                     *ab-c-rcv* (logand (+ seq 1) #xFFFFFFFF)
                     *ab-c-una* 0 *ab-c-wnd* wnd *ab-c-req-len* 0 *ab-c-reset* nil
                     *ab-c-since* (%ab-now-ms) *ab-c-state* 1))
             (%ab-send-tcp #x12 *ab-c-iss* nil 0 0)))
          ((not same) nil)
          ((not (zerop (logand flags 4)))                    ; RST
           (setq *ab-c-reset* t *ab-c-state* 0))
          (t
           (when (not (zerop (logand flags #x10)))           ; ACK
             (let ((off (logand (- ack *ab-c-iss* 1) #xFFFFFFFF)))
               (when (= *ab-c-state* 1) (setq *ab-c-state* 2))
               (when (and (> off *ab-c-una*) (< off #x80000000)) (setq *ab-c-una* off))
               (setq *ab-c-wnd* wnd)))
           (when (> dlen 0)
             (when (= seq *ab-c-rcv*)
               (%ab-req-append (+ tcp doff) dlen)
               (setq *ab-c-rcv* (logand (+ seq dlen) #xFFFFFFFF)))
             (%ab-send-tcp #x10 (%ab-seq *ab-c-una*) nil 0 0))
           (when (and (not (zerop (logand flags 1)))         ; FIN
                      (= (logand (+ seq dlen) #xFFFFFFFF) *ab-c-rcv*))
             (setq *ab-c-rcv* (logand (+ *ab-c-rcv* 1) #xFFFFFFFF) *ab-c-state* 3)
             (%ab-send-tcp #x10 (%ab-seq *ab-c-una*) nil 0 0))))))))

(defun %ab-poll ()
  "Take the frames that are waiting.  -> T when there was one."
  (let ((any nil))
    (loop
      (let ((n (modus.net:nic-receive)))
        (when (zerop n) (return any))
        (setq any t)
        (handler-case (%ab-frame-in (modus.net:nic-rx-buf) n) (t (c) c nil))))))

(defun %ab-send-stream (data)
  "Send DATA on the connection, then FIN: go-back-N within the peer's window (and 64 KB),
   retransmitting from the first unacknowledged byte when 300 ms (doubling, up to 4 s) pass
   without progress.  -> T when the peer acknowledged everything."
  (let* ((len (length data)) (nxt 0) (rto 300) (tries 0)
         (last-una -1) (since (%ab-now-ms)) (fin-sent nil))
    (loop
      (when (or *ab-c-reset* (> tries 12)) (return nil))
      (when (> *ab-c-una* len) (return t))                         ; the FIN acknowledged
      (when (< nxt *ab-c-una*) (setq nxt (min *ab-c-una* len)))
      (let ((limit (+ *ab-c-una* (min 65536 (max *ab-c-wnd* 1)))))
        (loop
          (when (or (>= nxt len) (>= nxt limit)) (return))
          (let ((n (min 1400 (- len nxt) (- limit nxt))))
            (%ab-send-tcp #x18 (%ab-seq nxt) data nxt n)
            (setq nxt (+ nxt n)))))
      (when (and (>= nxt len) (>= *ab-c-una* len) (not fin-sent))
        (%ab-send-tcp #x11 (%ab-seq len) nil 0 0)
        (setq fin-sent t since (%ab-now-ms)))
      (%ab-poll)
      (cond ((/= *ab-c-una* last-una)
             (setq last-una *ab-c-una* since (%ab-now-ms) rto 300 tries 0))
            ((> (- (%ab-now-ms) since) rto)
             (setq tries (+ tries 1) rto (min 4000 (* rto 2)) since (%ab-now-ms))
             (if (>= *ab-c-una* len)
                 (%ab-send-tcp #x11 (%ab-seq len) nil 0 0)      ; the FIN again
                 (setq nxt *ab-c-una*)))))))

(defun %ab-find-crlfcrlf (v len)
  (let ((i 0))
    (loop
      (when (> (+ i 4) len) (return nil))
      (when (and (= (aref v i) 13) (= (aref v (+ i 1)) 10) (= (aref v (+ i 2)) 13) (= (aref v (+ i 3)) 10))
        (return i))
      (setq i (+ i 1)))))

(defun %ab-request-complete ()
  "-> (values METHOD PATH BODY) once the request (and a POST's body) is in, else NIL."
  (let ((he (%ab-find-crlfcrlf *ab-c-req* *ab-c-req-len*)))
    (when he
      (let* ((head (map 'string (function code-char) (subseq *ab-c-req* 0 he)))
             (sp1 (position #\Space head))
             (eol (or (position (code-char 13) head) (length head)))
             (sp2 (and sp1 (position #\Space head :start (+ sp1 1) :end eol)))
             (method (if sp1 (subseq head 0 sp1) ""))
             (path (if sp1 (subseq head (+ sp1 1) (or sp2 eol)) "/"))
             (cl (search "content-length:" (string-downcase head)))
             (blen (if cl (or (parse-integer head :start (+ cl 15) :junk-allowed t) 0) 0)))
        (when (>= *ab-c-req-len* (+ he 4 blen))
          (values method path (subseq *ab-c-req* (+ he 4) (+ he 4 blen))))))))

(defun %ab-servable-p (key)
  (and (> (length key) 1)
       (or (eql 0 (search "/attest/" key)) (eql 0 (search "/out/" key)))
       (%ab-entry key)))

(defun %ab-index ()
  (let ((names nil))
    (maphash (lambda (k v) v (when (%ab-servable-p k) (setq names (cons k names)))) *ab-files*)
    (with-output-to-string (s)
      (dolist (k (sort names (function string<)))
        (let ((b (%ab-bytes k)))
          (format s "~A ~D ~A~%" k (length b) (%ab-hex (%ab-sha256 b))))))))

(defun %ab-response (code reason body ctype)
  (let* ((crlf (format nil "~C~C" (code-char 13) (code-char 10)))
         (head (%ab-ascii (format nil "HTTP/1.0 ~D ~A~AContent-Type: ~A~AContent-Length: ~D~AConnection: close~A~A"
                                  code reason crlf ctype crlf (length body) crlf crlf crlf)))
         (out (make-array (+ (length head) (length body)) :element-type '(unsigned-byte 8))))
    (replace out head)
    (replace out body :start1 (length head))
    out))

(defun %ab-handle (method path body)
  (let ((key (%ab-norm (let ((q (position #\? path))) (if q (subseq path 0 q) path)))))
    (cond
      ((and (string= method "POST") (string= key "/attest/psp-response.bin") *ab-test-vmpck*)
       (%ab-response 200 "OK" (%ab-ascii (format nil "~A~%" (%ab-test-psp-response body))) "text/plain"))
      ((not (string= method "GET"))
       (%ab-response 405 "Method Not Allowed" (%ab-ascii (format nil "GET only~%")) "text/plain"))
      ((string= key "/")
       (%ab-response 200 "OK" (%ab-ascii (%ab-index)) "text/plain"))
      ((string= key "/attest/log.txt")
       (%ab-response 200 "OK" (%ab-ascii (%ab-log-so-far)) "text/plain"))
      ((string= key "/attest/console.txt")
       (%ab-response 200 "OK" (%ab-tee-bytes) "text/plain"))
      ((string= key "/attest/status.txt")
       (%ab-response 200 "OK" (%ab-ascii (%ab-status-line)) "text/plain"))
      ((string= key "/go")
       (setq *ab-go* t)
       (%ab-response 200 "OK" (%ab-ascii (format nil "go~%")) "text/plain"))
      ((%ab-servable-p key)
       (%ab-response 200 "OK" (%ab-bytes key) "application/octet-stream"))
      (t (%ab-response 404 "Not Found" (%ab-ascii (format nil "no ~A~%" key)) "text/plain")))))

(defvar *ab-served* 0)
(defvar *ab-go* nil)

(defun %ab-serve-step ()
  "Take what has arrived and answer a request that is whole: one step of the server, which
   %AB-SERVE loops on and a live build (:live) takes between its own steps (%AB-MAYBE-PUMP)."
  (%ab-poll)
  (when (and (>= *ab-c-state* 2) (> *ab-c-req-len* 0))
    (multiple-value-bind (method path body) (%ab-request-complete)
      (when method
        (let* ((t0 (%ab-now-ms))
               (resp (handler-case (%ab-handle method path body)
                       (t (c) (%ab-response 500 "Internal Server Error"
                                            (%ab-ascii (%ab-one-line (format nil "~A~%" c))) "text/plain"))))
               (ok (%ab-send-stream resp)))
          (setq *ab-served* (+ *ab-served* 1))
          (%ab-note "AB-HTTP ~A ~A ~D bytes ~A in ~D ms (#~D)" method path (length resp)
                    (if ok "sent" "NOT ACKNOWLEDGED") (- (%ab-now-ms) t0) *ab-served*))
        (setq *ab-c-state* 0 *ab-c-req-len* 0))))
  ;; the peer closed before its request was whole
  (when (and (= *ab-c-state* 3) (null (%ab-request-complete)))
    (setq *ab-c-state* 0 *ab-c-req-len* 0)))

(defun %ab-serve ()
  "Serve until power-off, one connection at a time."
  (%ab-say "AB-SERVING http on port ~D" *ab-port*)
  (setq *ab-pump-on* nil)
  (loop (%ab-serve-step)))

(defun %ab-hold (secs)
  "Before the build (:hold-s): serve for up to SECS seconds, or until GET /go."
  (%ab-say "AB-HOLD serving for up to ~D s before the build (GET /go to start)" secs)
  (let ((t0 (%ab-now-ms)) (n 0))
    (loop
      (%ab-serve-step)
      (setq n (+ n 1))
      (when *ab-go* (%ab-say "AB-HOLD go after ~D ms" (- (%ab-now-ms) t0)) (return))
      (when (if (> (%ab-now-ms) 0)
                (> (- (%ab-now-ms) t0) (* secs 1000))
                (> n (* secs 20000)))
        (%ab-say "AB-HOLD timed out; building") (return)))))

;;; ---------------------------------------------------------------- the console, live

;;; :live T: everything the console says is kept (/attest/console.txt), and the server takes
;;; a step at most every 250 ms -- after a line of console output, and in the build's busiest
;;; functions (%AB-HEARTBEAT-WRAP) -- so a round that never finishes can still be read while
;;; it runs.  Nothing here writes to *STANDARD-OUTPUT* (the build may have bound it to a file):
;;; the pump's own lines go to the log and the serial port only (%AB-NOTE).

(defvar *ab-tee* nil)
(defvar *ab-tee-n* 0)
(defvar *ab-serial-fn* nil)   ; the console's own %WRITE-CODE-SERIAL
(defvar *ab-pump-on* nil)
(defvar *ab-in-pump* nil)
(defvar *ab-pump-last* 0)
(defvar *ab-pump-count* 0)
(defvar *ab-hb-last* 0)
(defvar *ab-hb-calls* 0)
(defvar *ab-phase* "boot")

(defun %ab-tee-code (code)
  (let ((tee *ab-tee*))
    (when tee
      (when (>= *ab-tee-n* (length tee))
        ;; full: keep the first 256 KB and the last 1 MB
        (replace tee tee :start1 #x40000 :start2 (- (length tee) #x100000))
        (setq *ab-tee-n* (+ #x40000 #x100000)))
      (setf (aref tee *ab-tee-n*) (logand code 255))
      (setq *ab-tee-n* (+ *ab-tee-n* 1)))))

(defun %ab-tee-bytes ()
  (let ((v (make-array *ab-tee-n* :element-type '(unsigned-byte 8))))
    (when *ab-tee* (replace v *ab-tee* :end2 *ab-tee-n*))
    v))

(defun %ab-install-tee ()
  (let ((s (or (find-symbol "%WRITE-CODE-SERIAL" "MODUS.RUNTIME")
               (find-symbol "%WRITE-CODE-SERIAL" "MODUS-INT"))))
    (when (and s (fboundp s) (null *ab-serial-fn*))
      (let ((old (fdefinition s)))
        (setq *ab-serial-fn* old
              *ab-tee* (make-array #x200000 :element-type '(unsigned-byte 8))
              *ab-tee-n* 0)
        (setf (fdefinition s)
              (lambda (code)
                (prog1 (funcall old code)
                  (%ab-tee-code code)
                  (when (eql code 10) (%ab-maybe-pump)))))
        t))))

(defun %ab-uptime-ms ()
  (let ((hz (%pc-tsc-hz))) (if (> hz 0) (floor (* (rdtsc) 1000) hz) 0)))

(defun %ab-status-line ()
  (format nil "phase ~A uptime-ms ~D gc ~D heartbeat-calls ~D pumps ~D served ~D console ~D~%"
          *ab-phase* (%ab-uptime-ms) (%gc-read64 (+ (%gc-region) #x20)) *ab-hb-calls*
          *ab-pump-count* *ab-served* *ab-tee-n*))

(defun %ab-note (control &rest args)
  "A line to the log and the serial port, never to *STANDARD-OUTPUT*."
  (let ((s (apply (function format) nil control args)))
    (when *ab-log* (write-string s *ab-log*) (write-char (code-char 10) *ab-log*))
    (let ((fn *ab-serial-fn*))
      (if fn
          (progn (dotimes (i (length s)) (funcall fn (char-code (char s i))))
                 (funcall fn 10)
                 (dotimes (i (length s)) (%ab-tee-code (char-code (char s i))))
                 (%ab-tee-code 10))
          (progn (write-string s *standard-output*) (terpri *standard-output*))))
    s))

(defun %ab-maybe-pump ()
  (when (and *ab-pump-on* (not *ab-in-pump*))
    (let ((now (%ab-now-ms)))
      (when (if (> now 0)
                (> (- now *ab-pump-last*) 250)
                (zerop (mod (setq *ab-pump-count* (+ *ab-pump-count* 1)) 64)))
        (setq *ab-in-pump* t *ab-pump-last* now)
        (let ((*print-base* 10) (*print-radix* nil))
          (handler-case
              (progn
                (setq *ab-pump-count* (+ *ab-pump-count* 1))
                (when (> (- now *ab-hb-last*) 30000)
                  (setq *ab-hb-last* now)
                  (%ab-note "AB-HB ~A" (%ab-one-line (%ab-status-line))))
                (%ab-serve-step))
            (t (c) c nil)))
        (setq *ab-in-pump* nil)))))

(defun %ab-heartbeat-wrap (pkg name)
  "Take a pump step (at most every 250 ms) on each call of PKG::NAME, a function the build
   calls often during long silent stretches."
  (let ((s (and (find-package pkg) (find-symbol name pkg))))
    (when (and s (fboundp s))
      (let ((old (fdefinition s)))
        (setf (fdefinition s)
              (lambda (&rest args)
                (setq *ab-hb-calls* (+ *ab-hb-calls* 1))
                (%ab-maybe-pump)
                (apply old args)))
        t))))

(defun %ab-go-live (net)
  "The network now, before the build, and the pump on."
  (cond ((handler-case (%ab-net-up net) (t (c) (%ab-say "AB-NET failed: ~A" c) nil))
         (%ab-say "AB-LIVE serving on port ~D during the build" *ab-port*)
         (setq *ab-pump-on* t)
         (unless (zerop *ab-hb-calls*) (return-from %ab-go-live t))
         (setq *ab-hb-calls* 1)
         (dolist (w '(("MODUS.MVM" "MVM-COMPILE-TOPLEVEL") ("MODUS.MVM.X64" "TRANSLATE-FUNCTION")
                      ("MODUS.MVM" "TRANSLATE-FUNCTION")))
           (%ab-say "AB-LIVE heartbeat in ~A::~A: ~A" (first w) (second w)
                    (if (%ab-heartbeat-wrap (first w) (second w)) "yes" "absent")))
         t)
        (t (%ab-say "AB-NET no address; not live") nil)))

;;; ---------------------------------------------------------------- the round

(declaim (overridable %ab-fallback-net))
(defun %ab-fallback-net ()
  "The network to serve the log on when the inputs name none (an image built with
   MODUS_AB_FALLBACK_NET: mvm/build-uefi-builder.lisp redefines this).  NIL: none."
  nil)

(defun %ab-autorun ()
  "Called before the REPL: the whole attested round (see the head of this file)."
  (setq *ab-log* (make-string-output-stream))
  (setq *ab-log-text* "")
  (%ab-init-fs)
  (%ab-install-tee)
  (%ab-say "AB-CLOCK tsc-hz ~D uptime ~D ms" (%pc-tsc-hz) (%ab-uptime-ms))
  ;; an image that knows its address (MODUS_AB_FALLBACK_NET) is reachable from the start
  (when (%ab-fallback-net)
    (setq *ab-phase* "early")
    (%ab-go-live (%ab-fallback-net)))
  (setq *ab-phase* "memmap")
  (let ((fits (handler-case (%ab-check-memmap)
                (t (c) (%ab-say "AB-MEMMAP check failed: ~A" c) nil)))
        (failure nil))
    (%ab-mount-baked)
    (setq *ab-phase* "natrium")
    (let ((t0 (%ab-uptime-ms)))
      (handler-case (%ab-load-natrium)
        (t (c) (%ab-say "AB: natrium did not load: ~A" c)))
      (%ab-say "AB: natrium loaded in ~D ms" (- (%ab-uptime-ms) t0)))
    (setq *ab-phase* "inputs")
    (multiple-value-bind (addr size why) (%ab-input-range)
      (cond
        ((null addr)
         (%ab-say "AB-INPUTS none: ~A" why)
         (setq failure (concatenate 'string "no inputs: " why))
         ;; nothing names an address: serve the log on the image's fallback (if it has one)
         (when (%ab-fallback-net)
           (setq *ab-phase* "no-inputs")
           (when (%ab-go-live (%ab-fallback-net)) (%ab-say "AB-END") (%ab-serve))))
        (t
         (let ((t0 (get-internal-real-time)))
           (setq *ab-inputs-size* size
                 *ab-inputs-sha256* (%ab-sha256-mem addr size))
           (%ab-say "AB-INPUTS ~D bytes sha256 ~A (~D ms)" size (%ab-hex *ab-inputs-sha256*)
                    (round (- (get-internal-real-time) t0) 1000)))
         (multiple-value-bind (files bytes) (%ab-mount-tar addr size "")
           (%ab-say "AB: mounted ~D files, ~D bytes from the input archive (uptime ~D ms)" files bytes (%ab-uptime-ms)))
         (setq *ab-conf* (handler-case (%ab-read-conf)
                           (t (c) (%ab-say "AB: /build/build.conf: ~A" c) nil)))
         (when (%ab-conf :test-vmpck)
           (setq *ab-test-vmpck* (%ab-hex-bytes (%ab-conf :test-vmpck))))
         (when (and *ab-conf* (%ab-conf :live) (%ab-conf :net))
           (setq *ab-phase* "live")
           (when (and (%ab-go-live (%ab-conf :net)) (%ab-conf :hold-s))
             (setq *ab-phase* "hold")
             (%ab-hold (%ab-conf :hold-s))))
         (setq *ab-phase* "build")
         (cond ((null *ab-conf*) (setq failure "no /build/build.conf"))
               ((not fits) (setq failure "the memory map does not fit the builder layout"))
               (t (setq failure (%ab-run-build)))))))
    (setq *ab-phase* "manifest")
    (when failure (%ab-say "AB-FAILED: ~A" failure))
    (when *ab-inputs-sha256*
      (setq *ab-manifest* (%ab-ascii (%ab-manifest-text failure)))
      (%ab-put "/attest/manifest.txt" *ab-manifest*)
      (%ab-say "AB-MANIFEST ~D bytes sha256 ~A" (length *ab-manifest*) (%ab-hex (%ab-sha256 *ab-manifest*)))
      (setq *ab-phase* "attest")
      (handler-case (%ab-attest)
        (t (c) (%ab-set-status (%ab-one-line (format nil "error ~A" c))))))
    (setq *ab-phase* "served")
    (%ab-say "AB-END")
    (when (and *ab-conf* (%ab-conf :net))
      (if (handler-case (%ab-net-up) (t (c) (%ab-say "AB-NET failed: ~A" c) nil))
          (%ab-serve)
          (%ab-say "AB-NET no address; not serving")))))
