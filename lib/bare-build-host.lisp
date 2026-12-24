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
;;;; ONE BUILDER, MANY RELEASES.  Nothing here, and nothing in the image, names a release: the
;;;; launch measurement covers stage 0, the entry shim and this kernel, and is the same for every
;;;; build.  WHICH source was built is the report's HOST_DATA: 32 bytes the host sets at
;;;; SNP_LAUNCH_START, which the guest cannot change and every report carries.  The host sets it
;;;; to the SHA-256 of the input archive; this image asks the PSP what it was set to and builds
;;;; from no other archive (docs/attested-release.md).
;;;;
;;;; THE ROUND (%AB-AUTORUN, which the kernel runs INSTEAD of a REPL):
;;;;   1. the memory map (the stage-0 entry shim's, at #x70000, in the UEFI stub's shape) is
;;;;      printed and checked against the builder's fixed layout (%AB-CHECK-MEMMAP);
;;;;   2. the baked files are mounted at /image/ and natrium is LOADed from them;
;;;;   3. HOST_DATA, from a report of this guest's own (its REPORT_DATA is a fixed text no
;;;;      verifier accepts, and it is never shown to the host).  All zero: refused;
;;;;   4. the input archive, fw_cfg file opt/modus/inputs, is HOSTILE until step 5: its size is
;;;;      checked against the slot before a byte is read, it is copied through shared memory to
;;;;      the slot, which is private, and only the private copy is used from then on;
;;;;   5. the SHA-256 of the private copy must be HOST_DATA.  Not one byte of the archive is
;;;;      parsed before that.  Then it is mounted at /.  Archive files stay in the archive's
;;;;      memory (outside the heap) and are copied out only while read;
;;;;   6. /build/recipe.sexp -- DATA, read with *READ-EVAL* NIL -- says how each target is built:
;;;;        (:modus-release-recipe 1
;;;;         :repos (("modus" "<commit>") ...)
;;;;         :targets
;;;;         (("linux-x64" :script "mvm/build-generic-cli.lisp" :root "/modus/"
;;;;           :env (("MODUS_SOURCE_COMMIT" . "...") ...)
;;;;           :outputs ("/out/modus-linux-x64"))
;;;;          ...))
;;;;      and fw_cfg file opt/modus/target, which the unmeasured host writes, says which one to
;;;;      build.  It can only pick an entry of the measured recipe; the manifest records it, and
;;;;      a name the recipe does not have is refused.  The image sets that target's environment
;;;;      and LOADs its script.  One guest builds one target: nothing sees another's leftovers;
;;;;   7. each output's size and SHA-256 go into the MANIFEST (format below);
;;;;   8. report_data = SHA-512(manifest bytes) goes to the PSP (%AB-PSP-REPORT: the second and
;;;;      last request of the boot) when this is an SNP guest; then every copy of the PSP keys is
;;;;      erased and RAM is scanned to show none is left (%AB-ERASE-KEYS).  If one is, no result
;;;;      leaves.  From here on no code in this guest can ask the PSP for anything;
;;;;   9. only then do the manifest, the report, its status, the log and the outputs go to the
;;;;      RESULTS REGION, memory shared with the host (%AB-PUBLISH, its layout below), a done
;;;;      marker last, and the CPU halts for good.  The host reads them out of the guest's memory
;;;;      (scripts/ab-results.py).  There is no NIC driver and no network in this image.
;;;; REFUSED (%AB-REFUSE) and every other way out (%AB-STOP) end the same way: the PSP keys are
;;;; erased and the CPU halts for good.  There is no REPL: the serial port is the host's, and
;;;; through 257d1314 a host that gave the guest no NIC got one, with the PSP behind it.  Nothing
;;;; reads the serial port at all (%CONSOLE-READ-CHAR, the one reader, stops the machine).
;;;;
;;;; EXCEPTIONS.  The hypervisor can inject any exception or interrupt at any instruction.  So none
;;;; is ever handled: all 256 vectors stop the guest for good (the entry shim's RESIDENT BLOCK,
;;;; scripts/snp-stage0-builder.lisp), from before this kernel starts to its last HLT, the build
;;;; included.  The fault recovery other bare images have (a HANDLER-CASE catching a wild memory
;;;; access) is OFF for good: with it, an injected fault would run an error branch of the build,
;;;; and the report would be over whatever came of that.  HANDLER-CASE still catches the errors
;;;; Lisp itself signals.  In return the image must cause no #VC: port I/O is a call of the block
;;;; (%AB-IO), CPUID a look in the launch's CPUID page (%CPUID-WORD), the clock the bare TSC at a nominal
;;;; rate; no MSR, no MMIO.
;;;;
;;;; WHAT THE HOST CAN SAY, after the launch: fw_cfg's directory and two files -- the archive
;;;; (taken only if its SHA-256 is HOST_DATA) and the target's name (taken only if the recipe has
;;;; it, and recorded).  The clock is the host's too; it only times the log and the JIT.
;;;;
;;;; ON A MACHINE THAT IS NOT AN SNP GUEST (stage 0 on plain KVM; the tests) there is no PSP,
;;;; so there is no HOST_DATA to check and no report: the build runs, the manifest says
;;;; "host-data none" and the report status "no-snp".  Only a TEST ROM gets this image that far (its
;;;; own bytes, its own measurement): the release ROM halts unless SEV_STATUS says SEV-SNP.
;;;;
;;;; THE MANIFEST (/attest/manifest.txt) is ASCII, one record per LF-terminated line, fields
;;;; separated by one space, in this order; a path, a script or an env pair is written as it
;;;; is given (they contain no LF):
;;;;     modus-attested-build 2
;;;;     builder measured-by-launch <source commit the image was built from>[+dirty] | unknown
;;;;     inputs <size> sha256:<hex>                    the archive bytes the build used
;;;;     host-data <hex>                               the HOST_DATA they were checked against
;;;;                                                     ("none": not an SNP guest)
;;;;     target <name>                                 the recipe entry the host asked for
;;;;     script <path relative to :root>
;;;;     env <NAME>=<VALUE>                             one per :env entry, in the given order
;;;;     output <path> <size> sha256:<hex>              one per :outputs entry, given order
;;;;     output-missing <path>                          (instead, when the build made none;
;;;;                                                     the result is then "failed")
;;;;     result ok | result failed <one-line condition text>
;;;;     end
;;;; Nothing in it depends on time or on the machine, so the same inputs give the same
;;;; manifest and a verifier can write the expected one itself.  The builder image cannot
;;;; hash itself as it was measured (the stub copies it, and it writes its own data as it
;;;; runs); the launch measurement in the report is its identity.
;;;;
;;;; THE REPORT: /attest/report.bin (1184 bytes, the PSP's ATTESTATION_REPORT) when there is
;;;; one, and /attest/report-status.txt always: "ok", or why not ("no-snp" on a machine that
;;;; is not an SNP guest, or "failed: " and why).
;;;;
;;;; THE RESULTS REGION (112 MB at #xA8000000, the end of RAM; all integers little-endian):
;;;;     +0    "MODUSOUT"
;;;;     +8    u32 version, 1          +12  u32 count, 1 to 31
;;;;     +16   the done marker: 8 zero bytes until everything else is in place, then "AB-DONE!"
;;;;     +128  COUNT entries of 128 bytes: the name (64 bytes, NUL-padded ASCII: /attest/manifest.txt,
;;;;           /out/...), u64 offset from +0 (a multiple of 4096), u64 size, the SHA-256 (32 bytes),
;;;;           16 zero bytes
;;;; The guest only writes there, from private copies it has hashed, after the keys are gone.
;;;; Everything in it is the host's to change; what it is worth is the report over the manifest
;;;; and the manifest's output hashes, which the verifiers check.

(defvar *ab-files* nil)   ; path -> (DATA . LENGTH); DATA a byte vector or the address of the
                          ; file's bytes in the input archive (copied out only while read)
(defvar *ab-dirs* nil)    ; path -> list of child names (strings), newest first
(defvar *ab-log* nil)     ; what this round said: /attest/log.txt
(defvar *ab-log-text* "")

;;; ---------------------------------------------------------------- the hypervisor, asked explicitly

;;; The words the entry shim left at #x1A000 (boot/snp-x64.lisp): +#x48 its port-I/O routine and
;;; +#x50 its wipe, as function words; +#x58 / +#x60 the results region; +#x68 the CPUID page.

(defun %ab-io (info value)
  "One port access: INFO = port * 65536 + bytes * 16 (+ 1 to read), as SW_EXITINFO1 spells it.
   Under SNP a GHCB request, on a plain machine the instruction.  -> what a read gave."
  (funcall (mem-ref #x1A048 :u64) info value))

(defun %console-write-char (code)
  "Every WRITE-CHAR-SERIAL of this image (*WRITE-CHAR-SERIAL-HOOK*): a byte to COM1."
  (%ab-io #x3F80010 (logand code 255))
  code)

(defun %ab-wipe ()
  "Zero XMM0-15, the scratch registers and the stack below this call: whatever a key left there."
  (funcall (mem-ref #x1A050 :u64)))

(defun %cpuid-word (leaf reg)
  "Register REG (0 EAX, 1 EBX, 2 ECX, 3 EDX) of CPUID leaf LEAF (#x10000 + N: #x80000000 + N) out of
   the launch's CPUID page: the host's, but the PSP checked the entries in it against the CPU.  It did
   not check that a leaf is there; 0 for one that is not.  Never the CPUID instruction: a #VC."
  (let* ((page (%gc-read64 #x1A068))
         (leaf (if (>= leaf #x10000) (+ #x80000000 (- leaf #x10000)) leaf))
         (n (if (zerop page) 0 (min 64 (mem-ref page :u32)))))
    (dotimes (i n 0)
      (let ((e (+ page 16 (* 48 i))))
        (when (and (= (mem-ref e :u32) leaf) (zerop (mem-ref (+ e 4) :u32)))
          (return (mem-ref (+ e 24 (* 4 reg)) :u32)))))))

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

;;; The builder's layout (build-cl-repl-common *X64-BUILDER-HEAP-P*): [lo, hi) and what it holds.
;;; The heap's end and the metadata above it come from the image's own GC words.
(defun %ab-layout ()
  (let* ((meta (%gc-read64 #x10000E18))                       ; the start bitmap
         (kind (+ meta (%gc-read64 #x10000F98)))              ; the cons-kind bitmap
         (data (- (%gc-read64 #x10000E38) #x10001000))
         (top (+ kind (ash data -7))))
    (list (list #x00100000 #x03000000 "image")
          (list #x03000000 #x03200000 "static region")
          (list #x05C00000 #x09C00000 "JIT arena")
          (list #x09C00000 #x0C000000 "stack")
          (list #x0FD00000 #x10000000 "handler frames, I/O pages")
          (list #x10000000 top "heap and GC metadata")
          (list (%core-addr) (+ (%core-addr) +ab-archive-cap+) "input archive"))))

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
   map is the one the stage-0 entry shim writes (the RAM it validated, in the UEFI stub's
   shape); the secrets page is already copied out of the image's way.  -> T when the layout
   fits."
  (let ((map (%ab-memmap)) (ok t) (conv 0) (top 0))
    (dolist (e map)
      (when (%ab-free-type-p (first e)) (setq conv (+ conv (- (third e) (second e)))))
      (when (> (third e) top) (setq top (third e))))
    ;; adjacent entries of one kind printed as one
    (let ((runs nil))
      (dolist (e map)
        (let ((free (if (%ab-free-type-p (first e)) "free" (%ab-memmap-type-name (first e)))))
          (if (and runs (string= (third (car runs)) free) (= (second (car runs)) (second e)))
              (setf (second (car runs)) (third e))
              (setq runs (cons (list (second e) (third e) free) runs)))))
      (dolist (r (reverse runs))
        (%ab-say "AB-MEMMAP ~12,'0X-~12,'0X ~A" (first r) (second r) (third r))))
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
        (setq off (+ off n))))
    (funcall (%ab-nat "SHA256-FINAL-INTO") ctx (make-array 32 :element-type '(unsigned-byte 8)))))

;;; ---------------------------------------------------------------- the archive

(defun %ab-stop ()
  "The end of the image: the PSP keys are erased and the CPU halts, for good.  Never a REPL."
  (handler-case (%ab-erase-keys) (t (c) c (%ab-zero-secrets)))
  (write-string-serial "AB-STOP") (write-char-serial 10)
  (loop (halt)))

;;; THE PSP, AT MOST TWICE.  A report is asked for through SNP_GUEST_REQUEST, encrypted with a
;;; VMPCK from the secrets page; with no VMPCK anywhere in the guest's memory, no request can be
;;; made by any code at all, ours or not.  So the image asks exactly twice -- HOST_DATA at the
;;; start (%AB-LEARN-HOST-DATA), the manifest at the end (%AB-ATTEST) -- and then erases every
;;; copy of the keys (%AB-ERASE-KEYS).  A third request is refused.
;;;
;;; NO KEY IS EVER A LISP OBJECT.  The message is put together in a fixed private page, and the entry
;;; shim's crypto block (scripts/snp-stage0-builder.lisp, snp-gcm-forms.lisp) seals and opens it there
;;; under VMPCK0: AES-NI and PCLMULQDQ, no table look-up or branch that depends on the key, the key
;;; schedule and the GHASH subkey H zeroed before it returns.  The registers and the dead stack are
;;; zeroed after that (%AB-WIPE).
;;;
;;; THE SCAN then looks through [4 KB, 640 KB) and [1 MB, the end of the archive's slot) -- all the
;;; guest's private RAM but the first 4 KB, which nothing writes but the GDT and the TSS, and the
;;; page the patterns are in, which is zeroed when it is done -- for both 16-byte halves of every
;;; VMPCK and for its H, as AES gives it and byte-reversed as GHASH holds it.  (The results region,
;;; above the slot, is written after this.)  No result leaves unless none is left.  An exception at
;;; any point of this stops the guest, so the host cannot have a request made, or a key kept, by
;;; cutting a step out.
;;;
;;; What runs BETWEEN the two requests is the build: code from the input archive, whose SHA-256 is
;;; HOST_DATA.  It runs with the guest's full privileges (there is one VMPL here), so a report says
;;; "the builder with this measurement ran THIS archive's recipe"; it is worth exactly the
;;; archive's audit, which the verifier names by H.

(defvar *ab-psp-asks* 0)
(defvar *ab-keys-erased* nil)

(defun %ab-zero-secrets ()
  (when (snp-active-p)
    (%snp-zero (%ab-secrets) 4096)
    (%snp-zero (%ab-msg-page) 4096))
  (setq *ab-keys-erased* t))

(defun %ab-fn (word a &optional (b 0))
  "Call the crypto block's routine whose function word is at #x1A000 + WORD."
  (funcall (mem-ref (+ #x1A000 word) :u64) a b))
(defun %ab-msg-page () (%gc-read64 #x1A088))
(defun %ab-pat-page () (%gc-read64 #x1A090))
(defun %ab-secrets () (%gc-read64 #x1A028))

(defvar *ab-psp-status* nil)  ; why the last request gave no report

(defun %ab-guest-request (req resp)
  "SNP_GUEST_REQUEST: exit code #x80000011, the two pages' addresses -> sw_exit_info_2: 0, or an error."
  (let ((g (snp-ghcb-gpa)))
    (%ghcb-begin g)
    (%ghcb-put g #x390 #x80000011)
    (%ghcb-put g #x398 req)
    (%ghcb-put g #x3A0 resp)
    (snp-vmgexit)
    (+ (mem-ref (+ g #x3A0) :u32) (ash (mem-ref (+ g #x3A4) :u32) 32))))

(defun %ab-psp-report (report-data)
  "An ATTESTATION_REPORT over the 64 bytes REPORT-DATA, or NIL (*AB-PSP-STATUS* says why): at most
   twice in a boot.  The message is crypto/snp-guest.lisp's: a 96-byte header whose last 48 are
   authenticated, MSG_REPORT_REQ and MSG_REPORT_RSP under VMPCK0, the counter where Linux keeps it."
  (cond
    ((not (snp-active-p)) (setq *ab-psp-status* "no-snp") nil)
    ((or *ab-keys-erased* (>= *ab-psp-asks* 2)) (%ab-refuse "a third request to the PSP"))
    (t
     (setq *ab-psp-asks* (+ *ab-psp-asks* 1))
     (let* ((m (%ab-msg-page)) (counter (+ (%ab-secrets) #xA0)) (seqno (+ (mem-ref counter :u32) 1))
            (req (+ (snp-shared-base) #x1FD000)) (resp (+ req 4096)) (report nil))
       (%snp-zero m 4096)
       (setf (mem-ref (+ m #x20) :u32) seqno
             (mem-ref (+ m #x30) :u8) 1             ; AES-256-GCM
             (mem-ref (+ m #x31) :u8) 1             ; header version
             (mem-ref (+ m #x32) :u8) 96            ; header size
             (mem-ref (+ m #x34) :u8) 5             ; MSG_REPORT_REQ
             (mem-ref (+ m #x35) :u8) 1             ; message version
             (mem-ref (+ m #x36) :u8) 96)           ; payload size: the data, VMPL 0, zeros
       (dotimes (i 64) (setf (mem-ref (+ m #x60 i) :u8) (if (< i (length report-data)) (aref report-data i) 0)))
       (unless (eql 1 (%ab-fn #x70 0)) (%ab-refuse "the request could not be sealed"))
       (%ab-copy-mem m req 4096)
       (%snp-zero resp 4096)
       (let ((st (%ab-guest-request req resp)))
         (%ab-copy-mem resp m 4096)                  ; the private copy is what is checked and read
         (setq *ab-psp-status*
               (cond ((/= st 0) (format nil "the hypervisor answered ~X" st))
                     ((or (/= (mem-ref (+ m #x20) :u32) (+ seqno 1)) (/= (mem-ref (+ m #x24) :u32) 0))
                      "the response's sequence number is wrong")
                     ((/= (mem-ref (+ m #x34) :u8) 6) "the response is no MSG_REPORT_RSP")
                     ((/= (+ (mem-ref (+ m #x36) :u8) (* 256 (mem-ref (+ m #x37) :u8))) (+ 32 1184))
                      "the response's size is wrong")
                     ((not (eql 1 (%ab-fn #x70 1))) "the response's tag is wrong")
                     ((/= (mem-ref (+ m #x60) :u32) 0)
                      (format nil "the PSP's status is ~X" (mem-ref (+ m #x60) :u32)))
                     ((/= (mem-ref (+ m #x64) :u32) 1184) "the report's size is wrong")
                     (t (setq report (%ab-mem-bytes (+ m #x80) 1184)) "ok")))
         (when (= st 0) (setf (mem-ref counter :u32) (+ seqno 1))))
       (%snp-zero m 4096)
       (%ab-wipe)
       report))))

(defun %ab-scan (zero-p)
  "Count the patterns in RAM (the head of this section says where) -> a vector of 16 counts."
  (let ((p (%ab-pat-page)) (counts (make-array 16)) (t0 (%ab-uptime-ms)))
    (%snp-zero (+ p #x100) #x44)
    (setf (mem-ref (+ p #x148) :u32) (if zero-p 1 0))
    (%ab-fn #x80 #x1000 p)
    (%ab-fn #x80 (+ p #x1000) #xA0000)
    (%ab-fn #x80 #x100000 (+ (%core-addr) #x08000000))
    (dotimes (i 16) (setf (svref counts i) (mem-ref (+ p #x100 (* 4 i)) :u32)))
    (dotimes (i (mem-ref (+ p #x140) :u32))
      (let ((h (+ p #x150 (* 16 i))))
        (%ab-say "AB-KEYSCAN   pattern ~D at ~X" (mem-ref (+ h 8) :u32) (%gc-read64 h))))
    (%ab-say "AB-KEYSCAN scanned [1000, A0000) and [100000, ~X) in ~D ms" (+ (%core-addr) #x08000000)
             (- (%ab-uptime-ms) t0))
    counts))

(defun %ab-erase-keys ()
  "Erase every copy of the PSP keys and show it: -> T when nothing of any VMPCK is left in RAM (or
   there never was one).  The scan before the erase is the instrument's positive control: it must find
   both halves of VMPCK0 in the secrets page and the two forms of its H, which are put in the message
   page for it to find; else the scan proves nothing and the answer is NIL."
  (if (or (not (snp-active-p)) *ab-keys-erased*)
      t
      (let ((p (%ab-pat-page)) (keys nil) (n 0))
        (%snp-zero p 4096)
        (dotimes (k 4)
          (when (eql 4 (%ab-fn #x78 k n)) (setq keys (append keys (list k)) n (+ n 4))))
        (setf (mem-ref (+ p #x144) :u32) n)
        (let ((before (if (zerop n) nil (%ab-scan nil))))
          (%ab-zero-secrets)
          (let ((after (if (zerop n) nil (%ab-scan t))) (left 0) (control (eql (car keys) 0)))
            (%snp-zero p 4096)
            (%ab-wipe)
            (flet ((show (what i)
                     (let ((b (+ (svref before i) (svref before (+ i 1)))) (a (+ (svref after i) (svref after (+ i 1)))))
                       (setq left (+ left a))
                       (when (< i 4) (when (or (zerop (svref before i)) (zerop (svref before (+ i 1)))) (setq control nil)))
                       (%ab-say "AB-KEYSCAN ~A in RAM: ~D before the erase, ~D after" what b a))))
              (dotimes (i (length keys))
                (show (format nil "VMPCK~D" (nth i keys)) (* 4 i))
                (show (format nil "H of VMPCK~D" (nth i keys)) (+ 2 (* 4 i)))))
            (and control (zerop left)))))))

(defun %ab-refuse (control &rest args)
  "What the host supplied is not what the guest was launched for: say so, build nothing, stop."
  (handler-case (%ab-say "AB-REFUSED: ~A" (%ab-one-line (apply (function format) nil control args)))
    (t (c) c (write-string-serial "AB-REFUSED") (write-char-serial 10)))
  (%ab-stop))

;;; fw_cfg, QEMU's way to hand a guest named files, by its DMA interface.  The device writes
;;; only shared memory: the first MB of the shared region is the bounce buffer and the access
;;; struct follows it.  Everything is copied to private memory before it is looked at.

(defun %ab-bounce () #x0C000000)
(defconstant +ab-bounce-size+ #x100000)

(defun %ab-put-be32 (addr v)
  (setf (mem-ref addr :u8) (logand (ash v -24) 255) (mem-ref (+ addr 1) :u8) (logand (ash v -16) 255)
        (mem-ref (+ addr 2) :u8) (logand (ash v -8) 255) (mem-ref (+ addr 3) :u8) (logand v 255)))

(defun %ab-be (v off n)
  (let ((x 0)) (dotimes (i n x) (setq x (+ (* x 256) (aref v (+ off i)))))))

(defun %ab-fwcfg-dma (key n)
  "The next N bytes (at most the bounce buffer) of the item KEY selects, or of the one already
   selected when KEY is NIL, into the bounce buffer.  -> T, or NIL when the device failed."
  (let ((a (+ (%ab-bounce) +ab-bounce-size+)))
    (%ab-put-be32 a (if key (+ (* key 65536) 10) 2))          ; READ, and SELECT with KEY
    (%ab-put-be32 (+ a 4) n)
    (%ab-put-be32 (+ a 8) 0)
    (%ab-put-be32 (+ a 12) (%ab-bounce))
    (%ab-io #x5140040 0)
    ;; the struct's address, big-endian: writing it starts the transfer
    (%ab-io #x5180040 (+ (ash (logand a 255) 24) (ash (logand (ash a -8) 255) 16)
                         (ash (logand (ash a -16) 255) 8) (logand (ash a -24) 255)))
    (let ((tries 0))
      (loop
        (let ((b3 (mem-ref (+ a 3) :u8)))
          (when (and (zerop b3) (zerop (mem-ref (+ a 2) :u8)) (zerop (mem-ref (+ a 1) :u8))
                     (zerop (mem-ref a :u8)))
            (return t))
          (when (= b3 1) (return nil))                        ; the error bit alone
          (setq tries (+ tries 1))
          (when (> tries 100000000) (return nil)))))))

(defun %ab-copy-mem (from to n)
  (let ((i 0) (words (- n 3)))
    (loop (when (>= i words) (return))
          (setf (mem-ref (+ to i) :u32) (mem-ref (+ from i) :u32))
          (setq i (+ i 4)))
    (loop (when (>= i n) (return))
          (setf (mem-ref (+ to i) :u8) (mem-ref (+ from i) :u8))
          (setq i (+ i 1)))))

(defun %ab-fwcfg-vector (key n)
  "N bytes (at most the bounce buffer) of the item KEY (NIL: go on in the selected one) as a
   private vector."
  (unless (%ab-fwcfg-dma key n) (%ab-refuse "fw_cfg: the transfer failed"))
  (%ab-mem-bytes (%ab-bounce) n))

(defvar *ab-fwcfg* nil)       ; the files the host offers: a list of (NAME KEY SIZE)

(defun %ab-fwcfg-dir ()
  "Read fw_cfg's directory (item #x19: a count, then 64-byte entries: size, key, name)."
  (let ((count (%ab-be (%ab-fwcfg-vector #x19 4) 0 4)) (out nil))
    (when (> count 1024) (%ab-refuse "fw_cfg: a directory of ~D files" count))
    (when (> count 0)
      (let ((v (%ab-fwcfg-vector nil (* count 64))))
        (dotimes (i count)
          (let* ((at (* i 64)) (n 0))
            (loop (when (or (>= n 56) (zerop (aref v (+ at 8 n)))) (return)) (setq n (+ n 1)))
            (let ((name (make-string n)))
              (dotimes (k n) (setf (char name k) (code-char (logand 127 (aref v (+ at 8 k))))))
              (setq out (cons (list name (%ab-be v (+ at 4) 2) (%ab-be v at 4)) out)))))))
    (setq *ab-fwcfg* (nreverse out))))

(defun %ab-fwcfg-file (name)
  (assoc name *ab-fwcfg* :test (function string=)))

(defun %ab-fwcfg-line (name max)
  "The one-line text file NAME, at most MAX bytes of printable ASCII, or NIL if there is none.
   Anything else is refused."
  (let ((f (%ab-fwcfg-file name)))
    (when f
      (let ((n (third f)))
        (when (or (zerop n) (> n max)) (%ab-refuse "~A is ~D bytes; 1 to ~D are allowed" name n max))
        (let* ((v (%ab-fwcfg-vector (second f) n)) (s (make-string n)))
          (dotimes (i n s)
            (unless (<= 32 (aref v i) 126) (%ab-refuse "~A is not one line of printable ASCII" name))
            (setf (char s i) (code-char (aref v i)))))))))

(defconstant +ab-archive-cap+ #x08000000)   ; the slot: build-cl-repl-common's builder layout

(defvar *ab-host-data* nil)   ; the report's HOST_DATA, or NIL when this is no SNP guest

;;; ATTESTATION_REPORT fields (SEV-SNP ABI spec).
(defun %ab-report-measurement (r) (subseq r #x90 #xC0))
(defun %ab-report-host-data (r) (subseq r #xC0 #xE0))

(defun %ab-learn-host-data ()
  "HOST_DATA, from a report of our own.  Its REPORT_DATA is this fixed text, not a SHA-512 of a
   manifest, and the report goes nowhere."
  (when (snp-active-p)
    (let ((r (%ab-psp-report (%ab-ascii "modus attested builder: asking for its own HOST_DATA"))))
      (unless r (%ab-refuse "the PSP gave no report to read HOST_DATA from: ~A" *ab-psp-status*))
      (let ((h (%ab-report-host-data r)))
        (%ab-say "AB-HOST-DATA ~A" (%ab-hex h))
        (when (every (function zerop) h)
          (%ab-refuse "HOST_DATA is zero: the host named no input archive"))
        (setq *ab-host-data* h)))))

(defun %ab-diff (a b)
  "The OR of the differences of two 32-byte vectors: 0 only when they are equal."
  (let ((d (logior (logxor (length a) 32) (logxor (length b) 32))))
    (dotimes (i 32 d) (setq d (logior d (logxor (aref a i) (aref b i)))))))

(defun %ab-inputs-diff ()
  "Hash the private copy of the archive again and compare with HOST_DATA: 0 when it is the one.
   (0 too when this is no SNP guest: there is no HOST_DATA.)"
  (if (snp-active-p)
      (if *ab-host-data*
          (%ab-diff *ab-host-data* (%ab-sha256-mem (%core-addr) *ab-inputs-size*))
          255)
      0))

(defun %ab-take-inputs ()
  "Copy the archive the host offers to the private slot, hash the copy, and require HOST_DATA.
   -> (values ADDRESS BYTES).  Nothing in it has been looked at when this returns.
   No exception can skip an instruction here (they all stop the guest); all the same the check is
   made twice, on two hashes, and the address handed on is off by any difference either found, so
   that no single comparison decides.  %AB-ATTEST makes it a third time before the report."
  (let ((f (%ab-fwcfg-file "opt/modus/inputs")) (addr (%core-addr)))
    (unless f (%ab-refuse "the host offers no opt/modus/inputs"))
    (let ((size (third f)) (key (second f)) (off 0) (t0 (get-internal-real-time)))
      (when (> size +ab-archive-cap+)
        (%ab-refuse "the input archive is ~D bytes; the slot holds ~D" size +ab-archive-cap+))
      (when (< size 1024) (%ab-refuse "the input archive is ~D bytes" size))
      (loop
        (when (>= off size) (return))
        (let ((n (min +ab-bounce-size+ (- size off))))
          (unless (%ab-fwcfg-dma (if (zerop off) key nil) n)
            (%ab-refuse "fw_cfg: the transfer failed at ~D of ~D bytes" off size))
          (%ab-copy-mem (%ab-bounce) (+ addr off) n)
          (setq off (+ off n))))
      (setq *ab-inputs-size* size
            *ab-inputs-sha256* (%ab-sha256-mem addr size))
      (%ab-say "AB-INPUTS ~D bytes sha256 ~A (~D ms)" size (%ab-hex *ab-inputs-sha256*)
               (round (- (get-internal-real-time) t0) 1000))
      (let ((d1 0) (d2 0))
        (when (snp-active-p)
          (setq d1 (if *ab-host-data* (%ab-diff *ab-inputs-sha256* *ab-host-data*) 255))
          (unless (eql d1 0) (%ab-refuse "the input archive is not the one HOST_DATA names"))
          (setq d2 (%ab-inputs-diff))
          (when (/= d2 0) (%ab-refuse "the input archive is not the one HOST_DATA names"))
          (%ab-say "AB-INPUTS match HOST_DATA"))
        (values (+ addr (* 4096 (+ d1 d2))) size)))))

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

;;; ---------------------------------------------------------------- the build

(defvar *ab-inputs-size* 0)
(defvar *ab-inputs-sha256* nil)
(defvar *ab-conf* nil)
(defvar *ab-manifest* nil)
(defvar *ab-target* nil)      ; the name the host asked for

(defun %ab-conf (key &optional default)
  (let ((tail (member key *ab-conf*)))
    (if tail (cadr tail) default)))

(defun %ab-choose-target ()
  "The recipe's entry for the target the host names becomes *AB-CONF*; anything else is refused."
  (let ((name (%ab-fwcfg-line "opt/modus/target" 64))
        (recipe (handler-case
                    (with-open-file (s "/build/recipe.sexp")
                      (let ((*read-eval* nil) (*package* (find-package "COMMON-LISP-USER")))
                        (read s)))
                  (t (c) (%ab-refuse "/build/recipe.sexp: ~A" c)))))
    (unless name (%ab-refuse "the host names no target (opt/modus/target)"))
    (unless (and (consp recipe) (eql (getf recipe :modus-release-recipe) 1))
      (%ab-refuse "/build/recipe.sexp is not a version 1 recipe"))
    (let ((entry (assoc name (getf recipe :targets) :test (function string=))))
      (unless entry (%ab-refuse "the recipe has no target ~S" name))
      (setq *ab-target* name
            *ab-conf* (cdr entry))
      (%ab-say "AB-TARGET ~A" name))))

(defun %ab-source-commit ()
  (handler-case
      (let* ((plist (funcall (find-symbol "IMAGE-CONFIGURATION" "MODUS") :data t))
             (build (getf plist :build))
             (c (getf build :commit)))
        (if (stringp c)
            (if (getf build :uncommitted-changes) (concatenate 'string c "+dirty") c)
            "unknown"))
    (t (c) c "unknown")))

;; %CORE-KINDBITMAP-DELTA (mvm/gc.lisp's census reads the cons-kind bitmap through it) comes
;; from the bare x64 image's own save-image text (build-cl-repl-common), which reads the same
;; word, #x10000F98.

(defun %ab-census (tag)
  "A target's :census T: collect, then say how much of region 0 is live and in what."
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

(defun %ab-load-strict (path)
  "LOAD PATH as `modus --script' does: the first error in a toplevel form ends the load.  LOAD's
   default here reports the form and goes on, so a build that ran out of memory \"finished\" with
   no output (linux-arm64 and macos-arm64, the first release round).  -> NIL, or why it failed."
  (setq *load-error-condition* nil)
  (setq *load-abort-on-error* t)
  (unwind-protect
      (flet ((text (c) (%ab-one-line (handler-case (format nil "~A" c) (t (c2) c2 "<unprintable>")))))
        (handler-case (progn (load path)
                             (if *load-error-condition* (text *load-error-condition*) nil))
          (t (c) (text c))))
    (setq *load-abort-on-error* nil)
    (setq *load-error-condition* nil)))

(defun %ab-missing-output ()
  "The first output the target names that the build did not write, or NIL."
  (dolist (o (%ab-conf :outputs) nil)
    (let ((v (ab-file-bytes o)))
      (unless (and v (> (length v) 0)) (return o)))))

(defun %ab-with-chmod-noop (thunk)
  "Call THUNK with SB-EXT:RUN-PROGRAM of /bin/chmod a no-op.  A build script run
   on the tree's compiler takes the generic-host path, which marks its output
   executable with (SB-EXT:RUN-PROGRAM \"/bin/chmod\" ...); there are no programs
   here and no mode bits in the RAM file system, and an error there would fail a
   build whose output is already written.  Any other program still signals."
  (let* ((s (and (find-package "SB-EXT") (intern "RUN-PROGRAM" "SB-EXT")))
         (old (and s (fboundp s) (fdefinition s))))
    (if (null s)
        (funcall thunk)
        (progn
          (setf (fdefinition s)
                (lambda (program args &rest keys)
                  (if (equal program "/bin/chmod")
                      nil
                      (if old
                          (apply old program args keys)
                          (error "RUN-PROGRAM ~A: no programs on the attested builder" program)))))
          (unwind-protect (funcall thunk)
            (if old (setf (fdefinition s) old) (fmakunbound s)))))))

(defun %ab-run-build ()
  "Set the environment, LOAD the script.  -> NIL, or why the build failed."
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
          (%ab-with-chmod-noop
           (lambda ()
             (%builder-with-tree-compiler
              (lambda () (%ab-load-strict (concatenate 'string root script))))))
        (%ab-say "AB: build done in ~D ms; JIT arena used ~D KB" (round (- (get-internal-real-time) t0) 1000)
                 (ash (- (%gc-read64 #x10000FB8) #x05C00000) -10))))))

(defun %ab-manifest-text (failure)
  ;; FAIL CLOSED: `result ok' is only for a build that wrote every output it was asked for
  (let ((missing (%ab-missing-output)))
    (when (and missing (null failure))
      (setq failure (concatenate 'string "no output " missing))
      (%ab-say "AB-FAILED: ~A" failure)))
  (with-output-to-string (s)
    (flet ((line (&rest parts)
             (let ((first t))
               (dolist (p parts)
                 (unless first (write-char #\Space s))
                 (setq first nil)
                 (write-string p s)))
             (write-char (code-char 10) s)))
      (line "modus-attested-build" "2")
      (line "builder" "measured-by-launch" (%ab-source-commit))
      (line "inputs" (format nil "~D" *ab-inputs-size*)
            (concatenate 'string "sha256:" (%ab-hex *ab-inputs-sha256*)))
      (line "host-data" (if *ab-host-data* (%ab-hex *ab-host-data*) "none"))
      (line "target" *ab-target*)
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

(defun %ab-set-status (st)
  (%ab-say "AB-REPORT-STATUS ~A" st)
  (%ab-put "/attest/report-status.txt" (%ab-ascii (format nil "~A~%" st)))
  st)

(defun %ab-attest ()
  "Ask for the report binding SHA-512(manifest).  Writes /attest/report-status.txt and, when there
   is one, /attest/report.bin."
  (unless (eql 0 (%ab-inputs-diff)) (%ab-refuse "the input archive is no longer the one HOST_DATA names"))
  (let ((rd (%ab-sha512 *ab-manifest*)))
    (%ab-say "AB-REPORT-DATA ~A" (%ab-hex rd))
    (if (not (snp-active-p))
        (%ab-set-status "no-snp")
        (let* ((t0 (get-internal-real-time))
               (r (%ab-psp-report rd)))
          (%ab-say "AB-REPORT asked the PSP in ~D ms" (round (- (get-internal-real-time) t0) 1000))
          (if r
              (progn (%ab-put "/attest/report.bin" r)
                     (%ab-say "AB-REPORT ~D bytes, measurement ~A" (length r)
                              (%ab-hex (%ab-report-measurement r)))
                     (%ab-set-status "ok"))
              (%ab-set-status (%ab-one-line (format nil "failed: ~A" *ab-psp-status*))))))))

;;; ---------------------------------------------------------------- the results region

(defun %ab-put-u64 (addr v)
  (setf (mem-ref addr :u32) (logand v #xFFFFFFFF) (mem-ref (+ addr 4) :u32) (ash v -32)))

(defun %ab-put-bytes (addr v)
  (dotimes (i (length v)) (setf (mem-ref (+ addr i) :u8) (aref v i))))

(defun %ab-publish (names)
  "Copy the files NAMES to the results region (its layout: the head of this file), the done marker
   last.  -> T, or NIL when they do not fit, with no marker."
  (let* ((base (%gc-read64 #x1A058)) (size (%gc-read64 #x1A060)) (off 4096) (n 0))
    (dotimes (i 1024) (setf (mem-ref (+ base (* 4 i)) :u32) 0))
    (%ab-put-bytes base (%ab-ascii "MODUSOUT"))
    (setf (mem-ref (+ base 8) :u32) 1)
    (dolist (name names)
      (let* ((v (ab-file-bytes name)) (len (length v)) (e (+ base 128 (* 128 n))) (key (%ab-ascii name)))
        (when (or (>= n 31) (> (length key) 63) (> (+ off len) size))
          (%ab-say "AB-RESULTS ~A (~D bytes) does not fit the results region" name len)
          (return-from %ab-publish nil))
        (%ab-put-bytes e key)
        (%ab-put-u64 (+ e 64) off)
        (%ab-put-u64 (+ e 72) len)
        (%ab-put-bytes (+ e 80) (%ab-sha256 v))
        (%ab-put-bytes (+ base off) v)
        (setq off (logand (+ off len 4095) -4096) n (+ n 1))))
    (setf (mem-ref (+ base 12) :u32) n)
    (%ab-say "AB-RESULTS ~D files, ~D bytes at ~X" n off base)
    (%ab-put-bytes (+ base 16) (%ab-ascii "AB-DONE!"))
    t))

(defun %ab-result-names ()
  "What goes out: the manifest, the report's status, the report if there is one, the log, the outputs."
  (%ab-put "/attest/log.txt" (%ab-ascii (%ab-log-so-far)))
  (remove-if-not (function ab-file-bytes)
                 (append '("/attest/manifest.txt" "/attest/report-status.txt" "/attest/report.bin"
                           "/attest/log.txt")
                         (mapcar (function %ab-norm) (%ab-conf :outputs)))))

(defun %ab-uptime-ms ()
  (let ((hz (%pc-tsc-hz))) (if (> hz 0) (floor (* (rdtsc) 1000) hz) 0)))

;;; ---------------------------------------------------------------- the round

(defun %ab-autorun ()
  "What the kernel runs instead of a REPL: the whole attested round (see the head of this file)."
  ;; nothing here reads the serial port, and nothing may: it is the host's.  Anything that tries
  ;; (a debugger, a REPL some later code starts) stops the machine instead of waiting for input.
  (setf (fdefinition '%console-read-char) (lambda () (%ab-stop)))
  ;; code compiled here (the build's) writes the console as this image does: an OUT of its own
  ;; would be a #VC, and a #VC ends the guest
  (setq *write-char-serial-hook* '%console-write-char)
  (setq *ab-log* (make-string-output-stream))
  (setq *ab-log-text* "")
  (%ab-init-fs)
  (%ab-say "AB-CLOCK tsc-hz ~D uptime ~D ms" (%pc-tsc-hz) (%ab-uptime-ms))
  (unless (handler-case (%ab-check-memmap)
            (t (c) (%ab-say "AB-MEMMAP check failed: ~A" c) nil))
    (%ab-refuse "the memory map does not fit the builder's layout"))
  (%ab-mount-baked)
  (let ((t0 (%ab-uptime-ms)))
    (handler-case (%ab-load-natrium)
      (t (c) (%ab-refuse "natrium did not load: ~A" c)))
    (%ab-say "AB: natrium loaded in ~D ms" (- (%ab-uptime-ms) t0)))
  (handler-case
      (progn
        (%ab-learn-host-data)
        (%ab-fwcfg-dir)
        (multiple-value-bind (addr size) (%ab-take-inputs)
          (multiple-value-bind (files bytes) (%ab-mount-tar addr size "")
            (%ab-say "AB: mounted ~D files, ~D bytes from the input archive (uptime ~D ms)" files bytes
                     (%ab-uptime-ms))))
        (%ab-choose-target))
    (t (c) (%ab-refuse "error ~A" c)))
  (let ((failure (%ab-run-build)))
    (when failure (%ab-say "AB-FAILED: ~A" failure))
    (setq *ab-manifest* (%ab-ascii (%ab-manifest-text failure)))
    (%ab-put "/attest/manifest.txt" *ab-manifest*)
    (%ab-say "AB-MANIFEST ~D bytes sha256 ~A" (length *ab-manifest*) (%ab-hex (%ab-sha256 *ab-manifest*))))
  (handler-case (%ab-attest)
    (t (c) (%ab-set-status (%ab-one-line (format nil "error ~A" c)))))
  ;; the keys go before any result does, and if a copy could not be shown gone, none leaves
  (unless (handler-case (%ab-erase-keys) (t (c) (%ab-say "AB-KEYSCAN failed: ~A" c) nil))
    (%ab-say "AB-KEYS NOT SHOWN ERASED; no results")
    (%ab-stop))
  (%ab-say "AB-END")
  (%ab-publish (%ab-result-names))
  (%ab-stop))
