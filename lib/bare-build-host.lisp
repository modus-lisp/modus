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
;;;;      erased and RAM is scanned to show none is left (%AB-ERASE-KEYS).  If one is, nothing is
;;;;      served.  From here on no code in this guest can ask the PSP for anything;
;;;;   9. only then does the network come up (virtio-net or E1000, the address in fw_cfg file
;;;;      opt/modus/net: "ip=A.B.C.D gw=A.B.C.D port=N" or "dhcp port=N") and a read-only
;;;;      HTTP/1.0 server (%AB-SERVE) hands out /attest/... and /out/... until power-off.
;;;;      Nothing listens, and no NIC is touched, before the report exists.
;;;; REFUSED (%AB-REFUSE) and every other way out (%AB-STOP) end the same way: the PSP keys are
;;;; erased and the CPU halts for good.  There is no REPL: the serial port is the host's, and
;;;; through 257d1314 a host that gave the guest no NIC got one, with the PSP behind it.  Nothing
;;;; reads the serial port at all (%CONSOLE-READ-CHAR, the one reader, stops the machine).
;;;;
;;;; WHAT THE HOST CAN SAY, after the launch: fw_cfg's directory and three files -- the archive
;;;; (taken only if its SHA-256 is HOST_DATA), the target's name (taken only if the recipe has
;;;; it, and recorded) and, once the keys are gone, the address to serve on; then the network,
;;;; to which the image answers only GET of its results.  Interrupts, CPUID and the clock are the
;;;; host's too; they can stop a build or slow it, and an output's hash says whether it changed.
;;;;
;;;; ON A MACHINE THAT IS NOT AN SNP GUEST (stage 0 on plain KVM; the tests) there is no PSP,
;;;; so there is no HOST_DATA to check and no report: the build runs, the manifest says
;;;; "host-data none" and the report status "no-snp".  An SNP guest cannot be told it is not
;;;; one: stage 0 and the shim read SEV_STATUS, which the hypervisor cannot intercept.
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
;;;; is not an SNP guest, "no-snp-build" for an image built without SNP support, or the
;;;; status net/snp-attest.lisp gave).
;;;;
;;;; WHAT IS SERVED: GET / (an index: name size sha256 per file), GET /attest/<file>,
;;;; GET /out/<file> (also one byte range, "Range: bytes=A-[B]", to resume with).  Nothing else, and
;;;; nothing is written.  HTTP/1.0, Connection: close, up to 16 connections
;;;; at once (one slow download does not keep a second client from connecting).  The TCP is
;;;; this file's own, because the shared net/ip.lisp sends without retransmitting, which a
;;;; 40 MB transfer over the Internet cannot survive: RFC 6298 retransmission timer, RFC 5681
;;;; slow start / congestion avoidance, SACK loss recovery (RFC 2018 / 6675; NewReno partial
;;;; ACKs, RFC 6582, for a peer without SACK), window scaling (RFC 7323) so the peer's window
;;;; is not capped at 64 KB, the peer's MSS; a connection is dropped (RST) after 120 s with no
;;;; ACK progress.
;;;; test/run-ab-lossy-fetch.sh fetches 40 MB through a lossy, delaying path (test/lossy-relay.py),
;;;; the builder started by stage 0 on a plain machine.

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
          (list #x0C000000 #x0C600000 "NIC / SNP shared")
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
;;; copy of the keys: the secrets page, the one vector the request is built with (wiped as soon
;;; as the exchange is over; crypto/gcm.lisp wipes its key schedule the same way), and it then
;;; SCANS ALL OF RAM for VMPCK0 and serves nothing unless none is left (%AB-ERASE-KEYS).  A third
;;; request is refused.  Nothing that runs after the erase -- the NIC, the HTTP server, anything a
;;; peer could make it do -- can get a report, whatever it does.
;;;
;;; What runs BETWEEN the two requests is the build: code from the input archive, whose SHA-256 is
;;; HOST_DATA.  It runs with the guest's full privileges (there is one VMPL here), so a report says
;;; "the builder with this measurement ran THIS archive's recipe"; it is worth exactly the
;;; archive's audit, which the verifier names by H.

(defvar *ab-psp-asks* 0)
(defvar *ab-keys-erased* nil)

(defun %ab-zero-secrets ()
  (when (and (snp-active-p) (not (zerop (snp-secrets-gpa))))
    (%snp-zero (snp-secrets-gpa) +snp-page-size+))
  (setq *ab-keys-erased* t))

(defun %ab-psp-report (report-data)
  "An ATTESTATION_REPORT over the 64 bytes REPORT-DATA, or NIL (*SNP-LAST-STATUS* says why).
   net/snp-attest.lisp SNP-ATTESTATION-REPORT's exchange, with the copy of VMPCK0 it is made
   with wiped as soon as it is over, and at most twice in a boot."
  (cond
    ((not (snp-active-p)) (setq *snp-last-status* (list :no-snp)) nil)
    ((or *ab-keys-erased* (>= *ab-psp-asks* 2)) (%ab-refuse "a third request to the PSP"))
    ((zerop (snp-secrets-gpa)) (setq *snp-last-status* (list :no-secrets)) nil)
    (t
     (setq *ab-psp-asks* (+ *ab-psp-asks* 1))
     ;; collect first, so no collection runs mid-exchange and leaves a copy of a key vector
     ;; behind in the space it evacuated (the request allocates a few KB of a 1 GB semispace)
     (%gc-collect-here)
     (let ((rd (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0))
           (vmpck (snp-vmpck0)))
       (dotimes (i (min 64 (length report-data))) (setf (aref rd i) (aref report-data i)))
       (unwind-protect
            (let* ((seqno (+ (snp-seqno-counter) 1))
                   (req (snp-report-request-page seqno rd vmpck 0)))
              (%snp-write-bytes (snp-req-page) req)
              (%snp-zero (snp-resp-page) +snp-page-size+)
              (let ((st (snp-guest-request (snp-req-page) (snp-resp-page))))
                (if (/= st 0)
                    (progn (setq *snp-last-status* (list :vmm st)) nil)
                    (multiple-value-bind (report status why)
                        (snp-report-open (%snp-read-bytes (snp-resp-page) +snp-page-size+) seqno vmpck)
                      (snp-set-seqno-counter (+ seqno 1))
                      (cond (report (setq *snp-last-status* (list :ok)) report)
                            (t (setq *snp-last-status* (list (if why :open :psp) (or why status)))
                               nil))))))
         (fill vmpck 0))))))

(defun %ab-key-fingerprints ()
  "For each of VMPCK0..3 that is not all zero: (N K0 K1 K2 K3), its first 16 bytes as four
   little-endian u32 (fixnums, so the list is no copy of a key).  NIL when there is no key."
  (when (and (snp-active-p) (not (zerop (snp-secrets-gpa))) (not *ab-keys-erased*))
    (let ((out nil))
      (dotimes (n 4 (nreverse out))
        (let* ((a (+ (snp-secrets-gpa) +snp-secrets-vmpck0-off+ (* 32 n)))
               (k (list (mem-ref a :u32) (mem-ref (+ a 4) :u32) (mem-ref (+ a 8) :u32) (mem-ref (+ a 12) :u32))))
          (unless (and (zerop (first k)) (zerop (second k)) (zerop (third k)) (zerop (fourth k))
                       (zerop (mem-ref (+ a 16) :u32)) (zerop (mem-ref (+ a 20) :u32))
                       (zerop (mem-ref (+ a 24) :u32)) (zerop (mem-ref (+ a 28) :u32)))
            (setq out (cons (cons n k) out))))))))

(defun %ab-scan-range (lo hi fps counts zero-p)
  "Count, into COUNTS (a vector indexed by key number), the 4-aligned places in [LO, HI) that hold
   one of FPS's 16-byte prefixes; ZERO-P: zero 32 bytes there."
  (let ((a lo) (end (- hi 16)))
    (loop
      (when (>= a end) (return counts))
      (let ((w (mem-ref a :u32)))
        (dolist (f fps)
          (when (and (= w (second f)) (= (mem-ref (+ a 4) :u32) (third f))
                     (= (mem-ref (+ a 8) :u32) (fourth f)) (= (mem-ref (+ a 12) :u32) (fifth f)))
            (setf (svref counts (first f)) (+ (svref counts (first f)) 1))
            (when (<= (svref counts (first f)) 8) (%ab-say "AB-KEYSCAN   VMPCK~D at ~X" (first f) a))
            (when zero-p (%snp-zero a 32)))))
      (setq a (+ a 4)))))

(defun %ab-key-scan (fps zero-p)
  "Copies of the VMPCKs anywhere in the guest's RAM: [4 KB, 640 KB) and [1 MB, the archive slot's
   end, which is the end of RAM: +AB-ARCHIVE-CAP+ past %CORE-ADDR, spelled out because a constant
   is folded only after its DEFCONSTANT).  -> a vector of 4 counts."
  (let ((counts (vector 0 0 0 0)) (t0 (%ab-uptime-ms)))
    (%ab-scan-range #x1000 #xA0000 fps counts zero-p)
    (%ab-scan-range #x100000 (+ (%core-addr) #x08000000) fps counts zero-p)
    (%ab-say "AB-KEYSCAN scanned ~D MB in ~D ms" (ash (+ (%core-addr) #x08000000) -20) (- (%ab-uptime-ms) t0))
    counts))

(defun %ab-erase-keys ()
  "Erase every copy of the PSP keys and prove it: -> T when no copy of any VMPCK is left in RAM (or
   there never was one).  The scan before the erase is the instrument's positive control: it must
   find VMPCK0 in the secrets page, or the scan proves nothing and the answer is NIL."
  (let ((fps (%ab-key-fingerprints)))
    (if (null fps)
        t
        (let ((before (%ab-key-scan fps nil)))
          (%ab-zero-secrets)
          (let* ((after (%ab-key-scan fps t))
                 (left (+ (svref after 0) (svref after 1) (svref after 2) (svref after 3))))
            (%ab-say "AB-KEYSCAN keys ~{VMPCK~D~^ ~}" (mapcar (function first) fps))
            (%ab-say "AB-KEYSCAN VMPCK0 in RAM: ~D before the erase, ~D after" (svref before 0) (svref after 0))
            (%ab-say "AB-KEYSCAN all VMPCKs in RAM: ~D before the erase, ~D after"
                     (+ (svref before 0) (svref before 1) (svref before 2) (svref before 3)) left)
            (and (> (svref before 0) 0) (zerop left)))))))

(defun %ab-refuse (control &rest args)
  "What the host supplied is not what the guest was launched for: say so, build nothing, stop."
  (handler-case (%ab-say "AB-REFUSED: ~A" (%ab-one-line (apply (function format) nil control args)))
    (t (c) c (write-string-serial "AB-REFUSED") (write-char-serial 10)))
  (%ab-stop))

;;; fw_cfg, QEMU's way to hand a guest named files, by its DMA interface.  The device writes
;;; only shared memory: the first MB of the shared region is the bounce buffer and the access
;;; struct follows it (the NIC's rings are there later; it is not up yet).  Everything is copied
;;; to private memory before it is looked at.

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
    (io-out-dword #x514 0)
    ;; the struct's address, big-endian: writing it starts the transfer
    (io-out-dword #x518 (+ (ash (logand a 255) 24) (ash (logand (ash a -8) 255) 16)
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

(defun %ab-learn-host-data ()
  "HOST_DATA, from a report of our own.  Its REPORT_DATA is this fixed text, not a SHA-512 of a
   manifest, and the report goes nowhere."
  (when (snp-active-p)
    (let ((r (%ab-psp-report (%ab-ascii "modus attested builder: asking for its own HOST_DATA"))))
      (unless r (%ab-refuse "the PSP gave no report to read HOST_DATA from: ~S" *snp-last-status*))
      (let ((h (snp-report-host-data r)))
        (%ab-say "AB-HOST-DATA ~A" (%ab-hex h))
        (when (every (function zerop) h)
          (%ab-refuse "HOST_DATA is zero: the host named no input archive"))
        (setq *ab-host-data* h)))))

(defun %ab-same-bytes (a b)
  (and (= (length a) (length b))
       (dotimes (i (length a) t) (unless (= (aref a i) (aref b i)) (return nil)))))

(defun %ab-take-inputs ()
  "Copy the archive the host offers to the private slot, hash the copy, and require HOST_DATA.
   -> (values ADDRESS BYTES).  Nothing in it has been looked at when this returns."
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
      (when (snp-active-p)
        (unless (and *ab-host-data* (%ab-same-bytes *ab-inputs-sha256* *ab-host-data*))
          (%ab-refuse "the input archive is not the one HOST_DATA names"))
        (%ab-say "AB-INPUTS match HOST_DATA"))
      (values addr size))))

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
  "Ask for the report binding SHA-512(manifest), then erase the key.  Writes
   /attest/report-status.txt and, when there is one, /attest/report.bin."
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
                              (%ab-hex (snp-report-measurement r)))
                     (%ab-set-status "ok"))
              (%ab-set-status (%ab-one-line (format nil "failed ~S" *snp-last-status*))))))))

;;; ---------------------------------------------------------------- the network

(defvar *ab-port* 80)
(defvar *ab-frame* nil)       ; the outgoing frame, reused
(defvar *ab-my-mac* nil)
(defvar *ab-my-ip* nil)       ; 4 bytes, wire order
(defvar *ab-conns* nil)       ; the connection slots (a simple-vector of ABC)
(defvar *ab-rst-conn* nil)    ; scratch, to reset a segment that belongs to no connection

;;; A CONNECTION.  Offsets are into our byte stream: 0 is the first response byte, LEN our
;;; FIN; sequence number = ISS + 1 + offset.  STATE: 0 free, 1 SYN received, 2 reading the
;;; request, 3 sending the response, 4 done (the peer acknowledged our FIN; kept a few seconds
;;; so its last ACKs and FIN are answered, not reset).
(defstruct (abc (:constructor %make-abc))
  (state 0) (mac nil) (ip nil) (port 0)
  (iss 0) (irs 0) (rcv 0) (peer-fin nil)
  (req nil) (req-len 0)
  (resp nil) (len 0) (what "")
  (una 0) (nxt 0) (smax 0) (fin-sent nil)
  (wnd 0) (wscale -1) (mss 536) (sack-ok nil) (sacks nil) (rtx-next 0)
  (cwnd 0) (ssthresh 0) (dupacks 0) (recover -1)
  (srtt 0) (rttvar 0) (rto 1000) (rtt-off -1) (rtt-t 0)
  (timer 0) (backoffs 0) (progress 0) (heard 0) (t0 0)
  (retx 0) (timeouts 0) (fastretx 0))

(defconstant +ab-nconn+ 16)
(defconstant +ab-min-rto+ 400)        ; ms (RFC 6298 allows below its 1 s)
(defconstant +ab-max-rto+ 30000)
(defconstant +ab-giveup-ms+ 120000)   ; no ACK progress this long: abort (RFC 1122 R2 >= 100 s)
(defconstant +ab-idle-ms+ 30000)      ; a connection that never sends a whole request (port 22 scanners)
(defconstant +ab-linger-ms+ 5000)     ; state 4

(defun %ab-conns-reset ()
  (setq *ab-conns* (make-array +ab-nconn+))
  (dotimes (i +ab-nconn+) (setf (svref *ab-conns* i) (%make-abc)))
  (setq *ab-rst-conn* (%make-abc)))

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
(defvar *ab-net-from* nil)    ; the plist the address came from

(defun %ab-net-conf ()
  "opt/modus/net as a plist: \"ip=A.B.C.D gw=A.B.C.D port=N\" or \"dhcp port=N\".  NIL without one.
   The host's word, read only when the report exists: it says where the results are served, and
   nothing in the manifest or the build has seen it."
  (let ((s (%ab-fwcfg-line "opt/modus/net" 128)) (out nil) (start 0))
    (when s
      (loop
        (let* ((end (or (position #\Space s :start start) (length s)))
               (w (subseq s start end))
               (eq (position #\= w))
               (val (if eq (subseq w (+ eq 1)) nil))
               (key (if eq (subseq w 0 eq) w)))
          (cond ((string= key "ip") (setq out (list* :ip val out)))
                ((string= key "gw") (setq out (list* :gw val out)))
                ((string= key "port") (setq out (list* :port (parse-integer val) out)))
                ((string= key "dhcp") (setq out (list* :dhcp t out))))
          (when (>= end (length s)) (return out))
          (setq start (+ end 1)))))))

(defun %ab-net-up (net)
  "The network, once, with the address the host names: the first call brings it up, later
   calls answer how that went.  Called only after the manifest and the report exist."
  (when (null *ab-net-state*)
    (setq *ab-net-from* net
          *ab-net-state* (if (%ab-net-up-1 net) :up :failed)))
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
    (setq *ab-port* (or (getf net :port) 80))
    (%ab-conns-reset)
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

(defun %ab-send-tcp (c flags seq data start n)
  "One segment to C's peer: FLAGS, absolute sequence SEQ, DATA[START, START+N), acknowledging
   C's RCV.  A SYN carries MSS 1460, and window scale 0 and SACK-permitted when the peer
   offered them."
  (let* ((f *ab-frame*) (syn (not (zerop (logand flags 2))))
         (ws (and syn (>= (abc-wscale c) 0))) (sp (and syn (abc-sack-ok c)))
         (thl (if syn (+ 24 (if ws 4 0) (if sp 4 0)) 20)) (tl (+ thl n)) (total (+ 20 tl)))
    (replace f (abc-mac c) :start1 0)
    (replace f *ab-my-mac* :start1 6)
    (setf (aref f 12) 8 (aref f 13) 0)
    ;; IPv4
    (setf (aref f 14) #x45 (aref f 15) 0)
    (%ab-put16 f 16 total)
    (setf (aref f 18) 0 (aref f 19) 0 (aref f 20) #x40 (aref f 21) 0 (aref f 22) 64 (aref f 23) 6
          (aref f 24) 0 (aref f 25) 0)
    (replace f *ab-my-ip* :start1 26)
    (replace f (abc-ip c) :start1 30)
    (%ab-put16 f 24 (%ab-csum-fold (%ab-csum-add 0 f 14 34)))
    ;; TCP
    (%ab-put16 f 34 *ab-port*)
    (%ab-put16 f 36 (abc-port c))
    (%ab-put32 f 38 (logand seq #xFFFFFFFF))
    (%ab-put32 f 42 (logand (abc-rcv c) #xFFFFFFFF))
    (setf (aref f 46) (ash (floor thl 4) 4) (aref f 47) flags)
    (%ab-put16 f 48 65535)
    (setf (aref f 50) 0 (aref f 51) 0 (aref f 52) 0 (aref f 53) 0)
    (when syn
      (setf (aref f 54) 2 (aref f 55) 4 (aref f 56) 5 (aref f 57) #xB4)
      (let ((o 58))
        (when ws (setf (aref f o) 1 (aref f (+ o 1)) 3 (aref f (+ o 2)) 3 (aref f (+ o 3)) 0) (setq o (+ o 4)))
        (when sp (setf (aref f o) 1 (aref f (+ o 1)) 1 (aref f (+ o 2)) 4 (aref f (+ o 3)) 2))))
    (when (> n 0) (replace f data :start1 (+ 34 thl) :start2 start :end2 (+ start n)))
    (let ((sum (+ (%ab-csum-add 0 f 26 34) 6 tl)))
      (%ab-put16 f 50 (%ab-csum-fold (%ab-csum-add sum f 34 (+ 34 tl)))))
    (modus.net:nic-send f (+ 14 total))))

(defun %ab-seq (c off) (logand (+ (abc-iss c) 1 off) #xFFFFFFFF))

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

(defun %ab-req-append (c addr n)
  (let ((req (abc-req c)) (len (abc-req-len c)))
    (when (null req)
      (setq req (make-array 2048 :element-type '(unsigned-byte 8)))
      (setf (abc-req c) req))
    (when (> (+ len n) (length req))
      (let ((nv (make-array (max (* 2 (length req)) (+ len n)) :element-type '(unsigned-byte 8))))
        (replace nv req :end2 len)
        (setq req nv)
        (setf (abc-req c) nv)))
    (dotimes (i n) (setf (aref req (+ len i)) (mem-ref (+ addr i) :u8)))
    (setf (abc-req-len c) (+ len n))))

(defun %ab-conn-of (buf sport)
  "The connection the frame at BUF (from port SPORT) belongs to, or NIL."
  (dotimes (i +ab-nconn+ nil)
    (let ((c (svref *ab-conns* i)))
      (when (and (/= (abc-state c) 0) (= (abc-port c) sport)
                 (= (mem-ref (+ buf 26) :u8) (aref (abc-ip c) 0))
                 (= (mem-ref (+ buf 27) :u8) (aref (abc-ip c) 1))
                 (= (mem-ref (+ buf 28) :u8) (aref (abc-ip c) 2))
                 (= (mem-ref (+ buf 29) :u8) (aref (abc-ip c) 3)))
        (return c)))))

(defun %ab-slot (now)
  "A free connection slot: an unused one, else the one heard from longest ago if that was
   more than 10 s back (finished, or its client gone), else NIL."
  (let ((best nil))
    (dotimes (i +ab-nconn+)
      (let ((c (svref *ab-conns* i)))
        (when (= (abc-state c) 0) (return-from %ab-slot c))
        (when (or (null best) (< (abc-heard c) (abc-heard best))) (setq best c))))
    (when (and best (or (= (abc-state best) 4) (> (- now (abc-heard best)) 10000)))
      (%ab-abort best "a new connection needs the slot")
      best)))

(defun %ab-log-done (c ok now)
  (setq *ab-served* (+ *ab-served* 1))
  (%ab-note "AB-HTTP ~A ~D bytes ~A in ~D ms (#~D) retx ~D fast ~D rto-expiries ~D srtt ~D"
            (abc-what c) (abc-len c) (if ok "sent" "NOT ACKNOWLEDGED") (- now (abc-t0 c)) *ab-served*
            (abc-retx c) (abc-fastretx c) (abc-timeouts c) (abc-srtt c)))

(defun %ab-abort (c why)
  "Drop C: a RST to its peer, and a log line when it was sending."
  (when (= (abc-state c) 3)
    (%ab-log-done c (> (abc-una c) (abc-len c)) (%ab-now-ms))
    (%ab-note "AB-TCP abort: ~A" why))
  (when (member (abc-state c) '(1 2 3))
    (%ab-send-tcp c #x14 (%ab-seq c (abc-nxt c)) nil 0 0))
  (setf (abc-state c) 0 (abc-resp c) nil (abc-req-len c) 0))

(defun %ab-syn-options (c tcp doff)
  "MSS, window scale and SACK-permitted from the SYN's options."
  (let ((i 20) (mss 536) (ws -1) (sp nil))
    (loop
      (when (>= i doff) (return))
      (let ((kind (mem-ref (+ tcp i) :u8)))
        (cond ((= kind 0) (return))
              ((= kind 1) (setq i (+ i 1)))
              (t (let ((l (if (< (+ i 1) doff) (mem-ref (+ tcp i 1) :u8) 0)))
                   (when (< l 2) (return))
                   (when (and (= kind 2) (= l 4)) (setq mss (buf-read-u16-mem tcp (+ i 2))))
                   (when (and (= kind 3) (= l 3)) (setq ws (min 14 (mem-ref (+ tcp i 2) :u8))))
                   (when (and (= kind 4) (= l 2)) (setq sp t))
                   (setq i (+ i l)))))))
    (setf (abc-mss c) (max 536 (min 1460 mss)) (abc-wscale c) ws (abc-sack-ok c) sp)))

(defun %ab-rst-reply (buf sport seq ack flags dlen)
  "A RST for a segment that belongs to no connection (RFC 793's reset generation), so a
   client whose connection we no longer have learns it at once instead of timing out."
  (let ((c *ab-rst-conn*))
    (setf (abc-mac c) (%ab-mem-bytes (+ buf 6) 6) (abc-ip c) (%ab-mem-bytes (+ buf 26) 4)
          (abc-port c) sport (abc-wscale c) -1)
    (if (zerop (logand flags #x10))
        (progn (setf (abc-rcv c) (logand (+ seq dlen (logand flags 1)) #xFFFFFFFF))
               (%ab-send-tcp c #x14 0 nil 0 0))
        (progn (setf (abc-rcv c) 0)
               (%ab-send-tcp c #x04 ack nil 0 0)))))


(defun %ab-rtt-sample (c r)
  "RFC 6298: SRTT, RTTVAR and RTO from one measurement R (ms)."
  (let ((r (max r 1)))
    (if (zerop (abc-srtt c))
        (setf (abc-srtt c) r (abc-rttvar c) (floor r 2))
        (setf (abc-rttvar c) (floor (+ (* 3 (abc-rttvar c)) (abs (- (abc-srtt c) r))) 4)
              (abc-srtt c) (floor (+ (* 7 (abc-srtt c)) r) 8)))
    (setf (abc-rto c) (min +ab-max-rto+ (max +ab-min-rto+ (+ (abc-srtt c) (max 10 (* 4 (abc-rttvar c)))))))))

(defun %ab-retransmit-una (c now)
  "Send again the segment at the first unacknowledged byte (or the FIN)."
  (let ((una (abc-una c)) (len (abc-len c)))
    (if (< una len)
        (%ab-send-tcp c #x18 (%ab-seq c una) (abc-resp c) una (min (abc-mss c) (- len una)))
        (%ab-send-tcp c #x11 (%ab-seq c len) nil 0 0))
    (setf (abc-retx c) (+ (abc-retx c) 1) (abc-rtt-off c) -1 (abc-timer c) (+ now (abc-rto c)))))

;;; SACK (RFC 2018 / 6675): C's scoreboard is a sorted list of disjoint (START . END) offset
;;; ranges above UNA that the peer holds.  Holes below the highest of them are taken as lost;
;;; RTX-NEXT is how far this recovery has retransmitted them.

(defun %ab-sack-add (c s e)
  (let ((out nil) (placed nil))
    (dolist (iv (abc-sacks c))
      (cond ((< (cdr iv) s) (setq out (cons iv out)))
            ((< e (car iv))
             (unless placed (setq out (cons (cons s e) out) placed t))
             (setq out (cons iv out)))
            (t (setq s (min s (car iv)) e (max e (cdr iv))))))
    (unless placed (setq out (cons (cons s e) out)))
    (setf (abc-sacks c) (sort out (function <) :key (function car)))))

(defun %ab-sack-trim (c)
  (let ((una (abc-una c)) (out nil))
    (dolist (iv (abc-sacks c))
      (when (> (cdr iv) una) (setq out (cons (cons (max una (car iv)) (cdr iv)) out))))
    (setf (abc-sacks c) (nreverse out))))

(defun %ab-sacked (c)
  (let ((n 0)) (dolist (iv (abc-sacks c) n) (setq n (+ n (- (cdr iv) (car iv)))))))

(defun %ab-next-hole (c pos)
  "The first not-SACKed range at or after POS below the highest SACKed byte: (S . E), or NIL."
  (let ((cur (abc-una c)))
    (dolist (iv (abc-sacks c) nil)
      (let ((s (max cur pos)) (e (car iv)))
        (when (< s e) (return (cons s e))))
      (setq cur (cdr iv)))))

(defun %ab-holes-from (c pos)
  "Bytes not SACKed in [POS, the highest SACKed byte)."
  (let ((cur (abc-una c)) (n 0))
    (dolist (iv (abc-sacks c) n)
      (let ((s (max cur pos)) (e (car iv)))
        (when (< s e) (setq n (+ n (- e s)))))
      (setq cur (cdr iv)))))

(defun %ab-read-sacks (c tcp doff)
  "Add the SACK blocks of an ACK's options to C's scoreboard."
  (let ((i 20))
    (loop
      (when (>= (+ i 1) doff) (return))
      (let ((kind (mem-ref (+ tcp i) :u8)))
        (cond ((= kind 0) (return))
              ((= kind 1) (setq i (+ i 1)))
              (t (let ((l (mem-ref (+ tcp i 1) :u8)))
                   (when (or (< l 2) (> (+ i l) doff)) (return))
                   (when (= kind 5)
                     (let ((k (+ i 2)))
                       (loop
                         (when (> (+ k 8) (+ i l)) (return))
                         (let ((s (logand (- (buf-read-u32-mem tcp k) (abc-iss c) 1) #xFFFFFFFF))
                               (e (logand (- (buf-read-u32-mem tcp (+ k 4)) (abc-iss c) 1) #xFFFFFFFF)))
                           (when (and (> s (abc-una c)) (< s e) (<= e (abc-smax c)))
                             (%ab-sack-add c s e)))
                         (setq k (+ k 8)))))
                   (setq i (+ i l)))))))))

;; The least congestion window: RFC 6928's initial window, 10 segments, rather than RFC
;; 5681's 1-2 after a loss.  This server sends one bulk stream to one client across the
;; Internet, where most losses are noise; collapsing to a segment per round trip at 140 ms
;; is a few KB/s, which is what a download stall looks like from the other end.
(defun %ab-floor (c) (* 10 (abc-mss c)))

(defun %ab-on-ack (c ack wnd pure tcp doff now)
  "An acknowledgment: RTT, the window, slow start / congestion avoidance (RFC 5681), loss
   recovery on the third duplicate or three segments' worth of SACKed data (RFC 6675), with
   NewReno partial ACKs (RFC 6582) for a peer without SACK.  The window is cut to 0.7 of what
   was in flight (RFC 8312's beta) rather than half: losses on the Internet path this serves
   are as often noise as congestion."
  (let ((off (logand (- ack (abc-iss c) 1) #xFFFFFFFF)) (mss (abc-mss c)))
    (when (= (abc-state c) 1) (setf (abc-state c) 2))
    (when (<= off (abc-smax c))
      (setf (abc-wnd c) (if (>= (abc-wscale c) 0) (ash wnd (abc-wscale c)) wnd))
      (when (and (= (abc-state c) 3) (abc-sack-ok c) (> doff 20)) (%ab-read-sacks c tcp doff))
      (cond
        ((> off (abc-una c))
         (let ((acked (- off (abc-una c))))
           (when (and (>= (abc-rtt-off c) 0) (>= off (abc-rtt-off c)))
             (%ab-rtt-sample c (- now (abc-rtt-t c)))
             (setf (abc-rtt-off c) -1))
           (when (and (> (abc-backoffs c) 0) (> (abc-srtt c) 0))   ; RFC 6298 5.7
             (setf (abc-rto c) (min +ab-max-rto+ (max +ab-min-rto+ (+ (abc-srtt c) (max 10 (* 4 (abc-rttvar c))))))))
           (setf (abc-una c) off (abc-dupacks c) 0 (abc-backoffs c) 0 (abc-progress c) now)
           (when (abc-sacks c) (%ab-sack-trim c))
           (when (< (abc-nxt c) off) (setf (abc-nxt c) off))
           (when (< (abc-rtx-next c) off) (setf (abc-rtx-next c) off))
           (cond ((>= (abc-recover c) 0)
                  (if (>= off (abc-recover c))
                      (setf (abc-recover c) -1 (abc-cwnd c) (abc-ssthresh c))
                      (unless (abc-sack-ok c) (%ab-retransmit-una c now))))
                 ((< (abc-cwnd c) (+ (abc-wnd c) (* 2 mss)))      ; grow only while it limits
                  (if (< (abc-cwnd c) (abc-ssthresh c))
                      (setf (abc-cwnd c) (+ (abc-cwnd c) (min acked mss)))
                      (setf (abc-cwnd c) (+ (abc-cwnd c) (max 1 (floor (* mss mss) (abc-cwnd c))))))))
           (setf (abc-timer c) (if (< off (abc-smax c)) (+ now (abc-rto c)) 0))))
        ((and pure (= (abc-state c) 3) (= off (abc-una c)) (< off (abc-smax c)))
         (setf (abc-dupacks c) (+ (abc-dupacks c) 1))))
      ;; into recovery
      (when (and (= (abc-state c) 3) (< (abc-recover c) 0) (< (abc-una c) (abc-smax c))
                 (or (>= (abc-dupacks c) 3)
                     (and (abc-sack-ok c) (>= (%ab-sacked c) (* 3 mss)))))
        (let ((th (max (floor (* 7 (- (abc-nxt c) (abc-una c))) 10) (%ab-floor c))))
          (setf (abc-ssthresh c) th (abc-cwnd c) th
                (abc-recover c) (abc-nxt c) (abc-rtx-next c) (abc-una c)
                (abc-fastretx c) (+ (abc-fastretx c) 1)))
        (unless (abc-sack-ok c) (%ab-retransmit-una c now))))))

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
             (now (%ab-now-ms))
             (c (%ab-conn-of buf sport)))
        (when (/= dport *ab-port*) (return-from %ab-frame-in nil))
        (cond
          ;; a SYN: a retransmission of the one we answered is answered again (a late duplicate
          ;; once the connection is up, ignored); otherwise a new connection (one we still
          ;; had on that port is the client's past: dropped)
          ((= (logand flags #x17) 2)
           (if (and c (= seq (abc-irs c)))
               (when (= (abc-state c) 1) (%ab-send-tcp c #x12 (abc-iss c) nil 0 0))
               (progn
                 (when c (%ab-abort c "the client opened a new connection on its port"))
                 (let ((c (%ab-slot now)))
                   (when c
                     (setf (abc-mac c) (%ab-mem-bytes (+ buf 6) 6)
                           (abc-ip c) (%ab-mem-bytes (+ buf 26) 4)
                           (abc-port c) sport
                           (abc-iss c) (logand (* (+ (get-internal-real-time) sport) 2654435761) #xFFFFFFFF)
                           (abc-irs c) seq (abc-rcv c) (logand (+ seq 1) #xFFFFFFFF)
                           (abc-peer-fin c) nil (abc-req-len c) 0 (abc-resp c) nil (abc-len c) 0
                           (abc-una c) 0 (abc-nxt c) 0 (abc-smax c) 0 (abc-fin-sent c) nil
                           (abc-wnd c) wnd (abc-dupacks c) 0 (abc-recover c) -1 (abc-sacks c) nil
                           (abc-srtt c) 0 (abc-rttvar c) 0 (abc-rto c) 1000 (abc-rtt-off c) -1
                           (abc-timer c) 0 (abc-backoffs c) 0 (abc-progress c) now (abc-heard c) now
                           (abc-t0 c) now (abc-retx c) 0 (abc-timeouts c) 0 (abc-fastretx c) 0
                           (abc-state c) 1)
                     (%ab-syn-options c tcp doff)
                     (%ab-send-tcp c #x12 (abc-iss c) nil 0 0))))))
          ((null c)
           (when (zerop (logand flags 4)) (%ab-rst-reply buf sport seq ack flags dlen)))
          ((not (zerop (logand flags 4)))                    ; RST
           (if (= (abc-state c) 3)
               (progn (%ab-log-done c (> (abc-una c) (abc-len c)) now)
                      (%ab-note "AB-TCP the client reset the connection"))
               nil)
           (setf (abc-state c) 0 (abc-resp c) nil))
          (t
           (setf (abc-heard c) now)
           (when (not (zerop (logand flags #x10)))
             (%ab-on-ack c ack wnd (and (= dlen 0) (zerop (logand flags 3))) tcp doff now))
           (when (> dlen 0)
             (when (and (= seq (abc-rcv c)) (<= (abc-state c) 2))
               (if (> (+ (abc-req-len c) dlen) 65536)
                   (progn (%ab-abort c "request over 64 KB") (return-from %ab-frame-in nil))
                   (progn (%ab-req-append c (+ tcp doff) dlen)
                          (setf (abc-rcv c) (logand (+ seq dlen) #xFFFFFFFF)))))
             (%ab-send-tcp c #x10 (%ab-seq c (abc-nxt c)) nil 0 0))
           (when (and (not (zerop (logand flags 1)))         ; FIN
                      (= (logand (+ seq dlen) #xFFFFFFFF) (abc-rcv c)))
             (setf (abc-rcv c) (logand (+ (abc-rcv c) 1) #xFFFFFFFF) (abc-peer-fin c) t)
             (%ab-send-tcp c #x10 (%ab-seq c (abc-nxt c)) nil 0 0)
             (when (= (abc-state c) 4) (setf (abc-state c) 0)))))))))

(defun %ab-poll ()
  "Take the frames that are waiting.  -> T when there was one."
  (let ((any nil))
    (loop
      (let ((n (modus.net:nic-receive)))
        (when (zerop n) (return any))
        (setq any t)
        (handler-case (%ab-frame-in (modus.net:nic-rx-buf) n) (t (c) (%ab-net-error "frame" c)))))))

(defvar *ab-net-errors* 0)
(defun %ab-net-error (where c)
  "An error in the server's own code: counted, and the first few said (they were silent)."
  (setq *ab-net-errors* (+ *ab-net-errors* 1))
  (when (<= *ab-net-errors* 8)
    (%ab-note "AB-NET-ERROR ~A: ~A" where (%ab-one-line (format nil "~A" c))))
  nil)

(defun %ab-send-new (c now)
  "Send the segment at NXT (skipping what the peer has SACKed).  -> bytes sent, 0 if none."
  (let* ((len (abc-len c)) (nxt (abc-nxt c)))
    (dolist (iv (abc-sacks c))                     ; after a timeout, NXT may walk into them
      (when (and (<= (car iv) nxt) (< nxt (cdr iv))) (setq nxt (cdr iv))))
    (setf (abc-nxt c) nxt)
    (if (>= nxt len)
        0
        (let ((n (min (abc-mss c) (- len nxt))))
          (%ab-send-tcp c #x18 (%ab-seq c nxt) (abc-resp c) nxt n)
          (if (< nxt (abc-smax c))
              (setf (abc-retx c) (+ (abc-retx c) 1))
              (when (< (abc-rtt-off c) 0) (setf (abc-rtt-off c) (+ nxt n) (abc-rtt-t c) now)))
          (setf (abc-nxt c) (+ nxt n))
          (when (> (+ nxt n) (abc-smax c)) (setf (abc-smax c) (+ nxt n)))
          n))))

(defun %ab-output (c now)
  "Send what C's windows allow (at most 32 segments, then the caller polls), retransmit on
   the timer, and finish when the peer has acknowledged our FIN.  RFC 6298 timer; on a
   timeout, slow start again from the first unacknowledged byte, skipping what the peer
   has SACKed (one without SACK keeps what arrived out of order, so its ACKs jump)."
  (let ((len (abc-len c)) (mss (abc-mss c)) (burst 0))
    (when (and (> (abc-timer c) 0) (>= now (abc-timer c)) (< (abc-una c) (abc-smax c)))
      (when (> (- now (abc-progress c)) +ab-giveup-ms+)
        (%ab-abort c "no ACK progress for 120 s")
        (return-from %ab-output nil))
      (setf (abc-ssthresh c) (max (floor (- (abc-nxt c) (abc-una c)) 2) (%ab-floor c))
            (abc-cwnd c) (%ab-floor c) (abc-recover c) -1 (abc-dupacks c) 0 (abc-rtt-off c) -1
            (abc-nxt c) (abc-una c) (abc-fin-sent c) nil
            (abc-timeouts c) (+ (abc-timeouts c) 1) (abc-backoffs c) (+ (abc-backoffs c) 1)
            (abc-rto c) (min +ab-max-rto+ (* 2 (abc-rto c))) (abc-timer c) 0))
    (if (and (>= (abc-recover c) 0) (abc-sack-ok c))
        ;; SACK recovery: keep PIPE (what is still in the network) under CWND, holes first
        (loop
          (when (>= burst 32) (return))
          (let* ((from (max (abc-rtx-next c) (abc-una c)))
                 (pipe (- (abc-nxt c) (abc-una c) (%ab-sacked c) (%ab-holes-from c from))))
            (when (>= pipe (abc-cwnd c)) (return))
            (let* ((h (%ab-next-hole c from)) (hs (car h)) (he (cdr h)))
              (cond (h
                     (let ((n (min mss (- he hs) (- len hs))))
                       (if (> n 0)
                           (%ab-send-tcp c #x18 (%ab-seq c hs) (abc-resp c) hs n)
                           (%ab-send-tcp c #x11 (%ab-seq c len) nil 0 0))
                       (setf (abc-retx c) (+ (abc-retx c) 1) (abc-rtx-next c) (+ hs (max n 1)))))
                    ((and (< (abc-nxt c) len) (< (abc-nxt c) (+ (abc-una c) (max (abc-wnd c) 1))))
                     (when (zerop (%ab-send-new c now)) (return)))
                    (t (return))))
            (setq burst (+ burst 1))))
        (let ((limit (+ (abc-una c) (min (abc-cwnd c) (max (abc-wnd c) 1)))))
          (loop
            (let ((nxt (abc-nxt c)))
              (when (or (>= nxt len) (>= nxt limit) (>= burst 32)) (return))
              ;; no silly small segments while something is in flight (RFC 1122 SWS avoidance)
              (when (and (< (- limit nxt) mss) (< (- limit nxt) (- len nxt)) (> nxt (abc-una c))) (return))
              (when (zerop (%ab-send-new c now)) (return))
              (setq burst (+ burst 1))))))
    (when (and (>= (abc-nxt c) len) (not (abc-fin-sent c)))
      (%ab-send-tcp c #x11 (%ab-seq c len) nil 0 0)
      (setf (abc-fin-sent c) t (abc-nxt c) (+ len 1))
      (when (> (+ len 1) (abc-smax c)) (setf (abc-smax c) (+ len 1))))
    (when (and (zerop (abc-timer c)) (< (abc-una c) (abc-smax c)))
      (setf (abc-timer c) (+ now (abc-rto c))))
    (when (> (abc-una c) len)
      (%ab-log-done c t now)
      (setf (abc-state c) 4 (abc-resp c) nil (abc-sacks c) nil (abc-heard c) now))))

(defun %ab-find-crlfcrlf (v len)
  (let ((i 0))
    (loop
      (when (> (+ i 4) len) (return nil))
      (when (and (= (aref v i) 13) (= (aref v (+ i 1)) 10) (= (aref v (+ i 2)) 13) (= (aref v (+ i 3)) 10))
        (return i))
      (setq i (+ i 1)))))

(defun %ab-request-complete (c)
  "-> (values METHOD PATH BODY HEAD) once C's request (and a POST's body) is in, else NIL."
  (let* ((req (abc-req c)) (len (abc-req-len c)) (he (and req (%ab-find-crlfcrlf req len))))
    (when he
      (let* ((head (map 'string (function code-char) (subseq req 0 he)))
             (sp1 (position #\Space head))
             (eol (or (position (code-char 13) head) (length head)))
             (sp2 (and sp1 (position #\Space head :start (+ sp1 1) :end eol)))
             (method (if sp1 (subseq head 0 sp1) ""))
             (path (if sp1 (subseq head (+ sp1 1) (or sp2 eol)) "/"))
             (cl (search "content-length:" (string-downcase head)))
             (blen (if cl (or (parse-integer head :start (+ cl 15) :junk-allowed t) 0) 0)))
        (when (>= len (+ he 4 blen))
          (values method path (subseq req (+ he 4) (+ he 4 blen)) head))))))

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

(defun %ab-response (code reason body ctype &optional extra)
  (let* ((crlf (format nil "~C~C" (code-char 13) (code-char 10)))
         (head (%ab-ascii (format nil "HTTP/1.0 ~D ~A~AContent-Type: ~A~AContent-Length: ~D~A~AConnection: close~A~A"
                                  code reason crlf ctype crlf (length body) crlf
                                  (if extra (format nil "~A~A" extra crlf) "") crlf crlf)))
         (out (make-array (+ (length head) (length body)) :element-type '(unsigned-byte 8))))
    (replace out head)
    (replace out body :start1 (length head))
    out))

(defun %ab-range (head total)
  "A request's single byte range (Range: bytes=A- or bytes=A-B), clipped to TOTAL bytes:
   -> (values A END), END exclusive, or NIL when there is none or it is not satisfiable."
  (let ((r (search "range: bytes=" (string-downcase head))))
    (when r
      (multiple-value-bind (a p) (parse-integer head :start (+ r 13) :junk-allowed t)
        (when (and a (< p (length head)) (char= (char head p) #\-) (< a total))
          (let ((b (parse-integer head :start (+ p 1) :junk-allowed t)))
            (if (and b (< b a)) nil (values a (if b (min total (+ b 1)) total)))))))))

(defun %ab-file-response (key head)
  "A file, whole (200) or the byte range HEAD asks for (206), so a client whose download
   broke off can resume it (curl -C -) instead of starting over."
  (let ((b (%ab-bytes key)))
    (multiple-value-bind (a end) (%ab-range head (length b))
      (if a
          (%ab-response 206 "Partial Content" (subseq b a end) "application/octet-stream"
                        (format nil "Content-Range: bytes ~D-~D/~D~C~CAccept-Ranges: bytes"
                                a (- end 1) (length b) (code-char 13) (code-char 10)))
          (%ab-response 200 "OK" b "application/octet-stream" "Accept-Ranges: bytes")))))

(defun %ab-handle (method path &optional (head ""))
  (let ((key (%ab-norm (let ((q (position #\? path))) (if q (subseq path 0 q) path)))))
    (cond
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
      ((%ab-servable-p key) (%ab-file-response key head))
      (t (%ab-response 404 "Not Found" (%ab-ascii (format nil "no ~A~%" key)) "text/plain")))))

(defvar *ab-served* 0)

(defun %ab-respond (c now)
  "C's request is whole: make the response and start sending it."
  (multiple-value-bind (method path body head) (%ab-request-complete c)
    body                                 ; GET only: a body is read and dropped
    (let ((resp (handler-case (%ab-handle method path head)
                  (t (e) (%ab-response 500 "Internal Server Error"
                                       (%ab-ascii (%ab-one-line (format nil "~A~%" e))) "text/plain"))))
          (mss (abc-mss c)))
      (setf (abc-what c) (format nil "~A ~A" method path)
            (abc-resp c) resp (abc-len c) (length resp) (abc-req c) nil (abc-req-len c) 0
            (abc-una c) 0 (abc-nxt c) 0 (abc-smax c) 0 (abc-fin-sent c) nil
            (abc-cwnd c) (* 10 mss) (abc-ssthresh c) #x40000000 (abc-dupacks c) 0 (abc-recover c) -1
            (abc-sacks c) nil (abc-rtx-next c) 0
            (abc-timer c) 0 (abc-backoffs c) 0 (abc-progress c) now (abc-t0 c) now
            (abc-state c) 3)
      (%ab-output c now))))

(defun %ab-service ()
  "One pass over the connections: answer whole requests, send, time out.  -> T while one is
   still sending."
  (let ((sending nil))
    (dotimes (i +ab-nconn+ sending)
      (let* ((c (svref *ab-conns* i)) (st (abc-state c)) (now (%ab-now-ms)))
        (cond
          ((= st 3) (%ab-output c now))
          ((and (= st 2) (> (abc-req-len c) 0) (%ab-request-complete c)) (%ab-respond c now))
          ((and (= st 2) (abc-peer-fin c)) (setf (abc-state c) 0))     ; closed before a whole request
          ((and (<= 1 st 2) (> (- now (abc-heard c)) +ab-idle-ms+)) (%ab-abort c "idle"))
          ((and (= st 4) (> (- now (abc-heard c)) +ab-linger-ms+)) (setf (abc-state c) 0)))
        (when (= (abc-state c) 3) (setq sending t))))))

(defun %ab-serve-step ()
  "Take what has arrived and answer the requests that are whole: one step of the server, which
   %AB-SERVE loops on.  A step returns once nothing is being sent, so every connection is
   served together and a response goes out whole within one step, as it did when there was
   one connection."
  (handler-case
      (progn (%ab-poll)
             (loop (unless (%ab-service) (return)) (%ab-poll)))
    (t (c) (%ab-net-error "service" c))))

(defun %ab-serve ()
  "Serve until power-off (up to +AB-NCONN+ connections at once)."
  (%ab-say "AB-SERVING http on port ~D" *ab-port*)
  (loop (%ab-serve-step)))

;;; ---------------------------------------------------------------- the console

;;; Everything the console says is kept (/attest/console.txt, served with the results once
;;; the report has been asked for).  NOTHING is served before then: the network comes up only
;;; after the manifest and the report exist (%AB-AUTORUN), so no peer can talk to the image
;;; while it reads its inputs or builds.  %AB-NOTE's lines go to the log and the serial port
;;; only, never to *STANDARD-OUTPUT* (a build may have bound it to a file).

(defvar *ab-tee* nil)
(defvar *ab-tee-n* 0)
(defvar *ab-serial-fn* nil)   ; the console's own %WRITE-CODE-SERIAL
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
                  (%ab-tee-code code))))
        t))))

(defun %ab-uptime-ms ()
  (let ((hz (%pc-tsc-hz))) (if (> hz 0) (floor (* (rdtsc) 1000) hz) 0)))

(defun %ab-status-line ()
  (format nil "phase ~A uptime-ms ~D gc ~D served ~D console ~D~%"
          *ab-phase* (%ab-uptime-ms) (%gc-read64 (+ (%gc-region) #x20)) *ab-served* *ab-tee-n*))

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

;;; ---------------------------------------------------------------- the round

(defun %ab-autorun ()
  "What the kernel runs instead of a REPL: the whole attested round (see the head of this file)."
  ;; nothing here reads the serial port, and nothing may: it is the host's.  Anything that tries
  ;; (a debugger, a REPL some later code starts) stops the machine instead of waiting for input.
  (setf (fdefinition '%console-read-char) (lambda () (%ab-stop)))
  (setq *ab-log* (make-string-output-stream))
  (setq *ab-log-text* "")
  (%ab-init-fs)
  (%ab-install-tee)
  (%ab-say "AB-CLOCK tsc-hz ~D uptime ~D ms" (%pc-tsc-hz) (%ab-uptime-ms))
  (setq *ab-phase* "memmap")
  (unless (handler-case (%ab-check-memmap)
            (t (c) (%ab-say "AB-MEMMAP check failed: ~A" c) nil))
    (%ab-refuse "the memory map does not fit the builder's layout"))
  (%ab-mount-baked)
  (setq *ab-phase* "natrium")
  (let ((t0 (%ab-uptime-ms)))
    (handler-case (%ab-load-natrium)
      (t (c) (%ab-refuse "natrium did not load: ~A" c)))
    (%ab-say "AB: natrium loaded in ~D ms" (- (%ab-uptime-ms) t0)))
  (setq *ab-phase* "inputs")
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
  (setq *ab-phase* "build")
  (let ((failure (%ab-run-build)))
    (setq *ab-phase* "manifest")
    (when failure (%ab-say "AB-FAILED: ~A" failure))
    (setq *ab-manifest* (%ab-ascii (%ab-manifest-text failure)))
    (%ab-put "/attest/manifest.txt" *ab-manifest*)
    (%ab-say "AB-MANIFEST ~D bytes sha256 ~A" (length *ab-manifest*) (%ab-hex (%ab-sha256 *ab-manifest*))))
  (setq *ab-phase* "attest")
  (handler-case (%ab-attest)
    (t (c) (%ab-set-status (%ab-one-line (format nil "error ~A" c)))))
  ;; the keys go before any NIC does, and if a copy could not be shown gone, no NIC comes up
  (setq *ab-phase* "erase")
  (unless (handler-case (%ab-erase-keys) (t (c) (%ab-say "AB-KEYSCAN failed: ~A" c) nil))
    (%ab-say "AB-KEYS NOT SHOWN ERASED; not serving")
    (%ab-stop))
  ;; only now, with the manifest written and the report asked for, does a NIC exist
  (setq *ab-phase* "served")
  (%ab-say "AB-END")
  (let ((net (handler-case (%ab-net-conf) (t (c) (%ab-say "AB-NET opt/modus/net: ~A" c) nil))))
    (if (and net (handler-case (%ab-net-up net) (t (c) (%ab-say "AB-NET failed: ~A" c) nil)))
        (%ab-serve)
        (%ab-say "AB-NET no address; not serving"))))
