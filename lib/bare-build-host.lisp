;;;; lib/bare-build-host.lisp -- what a build needs of its host, on bare metal.
;;;;
;;;; Baked into the attested builder image (mvm/build-uefi-builder.lisp, through
;;;; MODUS_EXTRA_SOURCE).  A build script (mvm/build-generic-cli.lisp and friends)
;;;; reads its sources with OPEN and writes its output with OPEN, and a bare image
;;;; has no file system: here is one, in RAM, behind cl-fileio's *CAB-CALL* seam.
;;;;
;;;; Two pieces, kept apart on purpose:
;;;;
;;;;   WHERE THE INPUTS COME FROM.  %AB-INPUT-RANGE answers (values ADDRESS BYTES)
;;;;   of one ustar archive in memory.  Today the UEFI stub reads it from the boot
;;;;   volume before ExitBootServices (boot-uefi-x64's \CORE.BIN loader, whose record
;;;;   at #x1B0E0 says how far it got and how big the file was) to %CORE-ADDR.  A
;;;;   later loader (a measured ramdisk, a manifest) only has to answer the same
;;;;   question.
;;;;
;;;;   THE FILE SYSTEM.  %AB-MOUNT-TAR copies every regular file of the archive into
;;;;   a hash table of byte vectors, keyed by absolute path, and %AB-RFS-CALL serves
;;;;   cl-fileio's seam protocol (:exists :dir-p :create :read :size :write-byte
;;;;   :write-bytes :readdir :mkdir :unlink :rename :mtime) from it.  Files written
;;;;   during the build land in the same table.
;;;;
;;;; At boot, %AB-AUTORUN (called by the kernel epilogue before the REPL) mounts the
;;;; archive if there is one and LOADs /build/main.lisp from it if that exists: the
;;;; archive says what to build, the image only how to.  No archive: the plain REPL.

(defvar *ab-files* nil)   ; path -> (bytes . length), bytes may be longer than length
(defvar *ab-dirs* nil)    ; path -> list of child names (strings), newest first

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

(defun %ab-room (e need)
  "Grow entry E's vector to hold NEED bytes."
  (let ((v (car e)))
    (when (< (length v) need)
      (let ((nv (make-array (max need (* 2 (length v)) 4096)
                            :element-type '(unsigned-byte 8)))
            (len (cdr e)))
        (replace nv v :end2 len)
        (setf (car e) nv)))
    e))

(defun %ab-bytes (key)
  "The file's contents as a vector exactly its length."
  (let ((e (%ab-entry key)))
    (if (null e)
        (make-array 0 :element-type '(unsigned-byte 8))
        (let ((v (car e)) (len (cdr e)))
          (if (= (length v) len)
              v
              (let ((nv (make-array len :element-type '(unsigned-byte 8))))
                (replace nv v :end2 len)
                (setf (car e) nv)
                nv))))))

(defun %ab-rfs-call (op &rest args)
  (let ((key (if args (%ab-norm (car args)) "/")))
    (cond
      ((eq op :exists) (if (or (%ab-entry key) (gethash key *ab-dirs*)) t nil))
      ((eq op :dir-p) (if (gethash key *ab-dirs*) t nil))
      ((eq op :create)
       (let ((e (%ab-ensure key))) (setf (cdr e) 0) t))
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

;;; ---------------------------------------------------------------- the archive

(defun %ab-input-range ()
  "(values ADDRESS BYTES) of the input archive, or NIL.  The UEFI stub's loader
   record: #x1B0E0 the last step it reached (10 = the file read and closed), #x1B0F0
   the file's size.  The bytes are at %CORE-ADDR."
  (let ((step (mem-ref #x1B0E0 :u32)) (size (mem-ref #x1B0F0 :u32)) (addr (%core-addr)))
    (if (and (= step 10) (> size 512)
             (= (mem-ref (+ addr 257) :u8) 117)       ; "ustar"
             (= (mem-ref (+ addr 258) :u8) 115)
             (= (mem-ref (+ addr 259) :u8) 116))
        (values addr size)
        nil)))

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
  "Copy the regular files of the ustar archive at ADDR (SIZE bytes) into the table,
   each under ROOT.  Returns (values FILES BYTES)."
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
        (cond ((or (= type 48) (= type 0))                  ; "0" or NUL: a file
               (let ((v (make-array len :element-type '(unsigned-byte 8)))
                     (src (+ h 512)) (i 0))
                 (loop (when (>= i len) (return))
                       (setf (aref v i) (mem-ref (+ src i) :u8))
                       (setq i (+ i 1)))
                 (let ((key (%ab-norm path)))
                   (%ab-note-dirs key)
                   (setf (gethash key *ab-files*) (cons v len)))
                 (setq files (+ files 1) bytes (+ bytes len))))
              ((= type 53)                                  ; "5": a directory
               (%ab-note-dirs (concatenate 'string (%ab-norm path) "/."))))
        (setq off (+ off 512 (* 512 (floor (+ len 511) 512))))))
    (values files bytes)))

(defun %ab-mount ()
  "Mount the input archive, if there is one, at /.  T when mounted."
  (multiple-value-bind (addr size) (%ab-input-range)
    (when addr
      (setq *ab-files* (make-hash-table :test 'equal))
      (setq *ab-dirs* (make-hash-table :test 'equal))
      (setf (gethash "/" *ab-dirs*) nil)
      (multiple-value-bind (files bytes) (%ab-mount-tar addr size "")
        (setq modus.runtime::*cab-call* (function %ab-rfs-call))
        (write-string-serial "AB: mounted ") (print-dec files)
        (write-string-serial " files, ") (print-dec bytes)
        (write-string-serial " bytes from the input archive") (write-char-serial 10)
        t))))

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

(defun %ab-autorun ()
  "Called before the REPL: mount the input archive and run /build/main.lisp from it."
  (when (handler-case (%ab-mount)
          (t (c) (write-string-serial "AB: mount failed: ")
                 (handler-case (write-object c) (t (c2) nil))
                 (write-char-serial 10)
                 nil))
    (when (%ab-entry "/build/main.lisp")
      (write-string-serial "AB: loading /build/main.lisp") (write-char-serial 10)
      (handler-case (load "/build/main.lisp")
        (t (c) (write-string-serial "AB-FAILED: ")
               (handler-case (write-object c) (t (c2) (write-string-serial "<unprintable>")))
               (write-char-serial 10)))
      (write-string-serial "AB-END") (write-char-serial 10))))
