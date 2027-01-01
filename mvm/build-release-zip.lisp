;;;; mvm/build-release-zip.lisp -- the release zip from sources alone, in one process: the three
;;;; CLIs, built here, and every modus-lisp repository's source.
;;;;
;;;; This is what an attested builder runs for the target `zip' (lib/bare-build-host.lisp: one
;;;; script, one archive, one process).  It makes the bytes scripts/make-release-zip.lisp makes
;;;; from the same three CLIs and the same source trees:
;;;;
;;;;   RELEASE_NAME=NAME RELEASE_ZIP_OUT=/out/modus-NAME.zip MODUS_FASL=0 \
;;;;     sbcl --dynamic-space-size 16384 --script mvm/build-release-zip.lisp
;;;;
;;;; THE SOURCES come compressed, as build/src.tar.lzma beside this tree (scripts/make-release-archive.py
;;;; --src): 200 MB of them as files do not fit the builder's 128 MB archive.
;;;;
;;;; THREE BUILDS IN ONE PROCESS.  Each CLI must be the bytes a process of its own makes.  The tree's
;;;; compiler is loaded once (the builder has room for about two copies of its native code), and what a
;;;; build leaves behind in it is undone before the next: every variable and function of the
;;;; compiler's packages and of CL-USER goes back to what it was just after the compiler was loaded.
;;;;
;;;; The CLIs are written to RELEASE_ZIP_OUT-clis/ on the way (RELEASE_ZIP_CLIS=DIR/: there).

(defvar *rz-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(defun rz-env (name &optional default)
  (let ((v (funcall (find-symbol "POSIX-GETENV" "SB-EXT") name)))
    (if (and v (plusp (length v))) v default)))

(defun rz-setenv (name value)
  #+sbcl (require :sb-posix)
  (funcall (find-symbol "SETENV" "SB-POSIX") name value 1))

(defun rz-say (control &rest args)
  (format t "~&build-release-zip: ~?~%" control args)
  (finish-output))

(load (merge-pathnames "lib/load-mvm.lisp" *rz-tree*))

;;; ---- undoing a build

(defun rz-package-p (p)
  (let ((n (package-name p)))
    (and n (or (string= n "COMMON-LISP-USER")
               (and (>= (length n) 5) (string= "MODUS" (subseq n 0 5)) (string/= n "MODUS-LOOP"))))))

(defun rz-ours-p (sym)
  "This script's own names stay as they are."
  (let ((n (symbol-name sym)))
    (or (and (> (length n) 3) (or (string= "RZ-" (subseq n 0 3)) (string= "*RZ" (subseq n 0 3)))))))

(defun rz-copy (v depth)
  "What to remember of V's contents: V itself is put back, and so are the contents of a table or a
   general vector, and the conses, tables and vectors in them, DEPTH levels down."
  (cond ((zerop depth) nil)
        ((hash-table-p v)
         (let ((out nil))
           (maphash (lambda (k x) (push (list k x (rz-copy x (1- depth))) out)) v)
           (cons :table out)))
        ((and (vectorp v) (not (stringp v)))
         (cons :vector (cons (and (array-has-fill-pointer-p v) (fill-pointer v)) (copy-seq v))))
        (t nil)))

(defun rz-restore (v copy)
  (case (car copy)
    (:table (clrhash v)
     (dolist (e (cdr copy)) (setf (gethash (first e) v) (second e)) (rz-restore (second e) (third e))))
    (:vector (when (cadr copy) (setf (fill-pointer v) (cadr copy))) (replace v (cddr copy)))))

(defvar *rz-state* nil "(SYMBOL BOUNDP VALUE CONTENTS FBOUNDP FUNCTION) per symbol.")

(defun rz-symbols ()
  (let ((seen (make-hash-table :test 'eq)))
    (dolist (p (list-all-packages))
      (when (rz-package-p p)
        (do-symbols (s p)
          (let ((home (symbol-package s)))
            (when (and home (rz-package-p home) (not (constantp s)) (not (rz-ours-p s)))
              (setf (gethash s seen) t))))))
    seen))

(defun rz-fn (s)
  (cond ((not (fboundp s)) nil) ((macro-function s) nil) ((special-operator-p s) nil) (t (fdefinition s))))

(defun rz-remember ()
  (let ((acc nil))
    (maphash (lambda (s x) (declare (ignore x))
               (push (list s (boundp s) (and (boundp s) (symbol-value s))
                           (and (boundp s) (rz-copy (symbol-value s) 2))
                           (fboundp s) (rz-fn s))
                     acc))
             (rz-symbols))
    (setq *rz-state* acc)
    (rz-say "~d names of the compiler remembered" (length acc))))

(defun rz-undo ()
  "Everything back to what RZ-REMEMBER saw; names made since lose their value and function."
  (let ((known (make-hash-table :test 'eq)) (vals 0) (fns 0) (new 0))
    (dolist (e *rz-state*)
      (destructuring-bind (s bound value contents fbound fn) e
        (setf (gethash s known) t)
        (cond (bound (unless (and (boundp s) (eq (symbol-value s) value)) (incf vals)
                       (setf (symbol-value s) value))
                     (rz-restore value contents))
              ((boundp s) (incf vals) (makunbound s)))
        (cond ((and fn (not (eq (rz-fn s) fn))) (incf fns) (setf (fdefinition s) fn))
              ((and (not fbound) (fboundp s)) (incf fns) (fmakunbound s)))))
    (maphash (lambda (s x) (declare (ignore x))
               (unless (gethash s known)
                 (when (boundp s) (incf new) (makunbound s))
                 (when (fboundp s) (incf new) (fmakunbound s))))
             (rz-symbols))
    (rz-say "undone: ~d values, ~d functions, ~d new names" vals fns new)))

;;; ---- the three CLIs

(defvar *rz-out* (or (rz-env "RELEASE_ZIP_OUT") (error "build-release-zip: RELEASE_ZIP_OUT is not set")))
(defvar *rz-name* (or (rz-env "RELEASE_NAME") (error "build-release-zip: RELEASE_NAME is not set")))
(defvar *rz-work* (rz-env "RELEASE_ZIP_CLIS" (concatenate 'string *rz-out* "-clis/")))

;;; THE ORDER MATTERS: a variable of the environment stays set.  Linux's build reads no MODUS_WIN64_OUT;
;;; the macOS build sets the Darwin layout's knobs, which neither of the others may see.
(defvar *rz-builds*
  '(("modus-windows-x64.exe" "MODUS_WIN64_OUT" "mvm/build-win64-cli.lisp")
    ("modus-linux-x64" "MODUS_CLI_OUT" "mvm/build-generic-cli.lisp")
    ("modus-macos-arm64" "MODUS_MACOS_OUT" "../vessel/host/build/build-macos-cli.lisp")))

(defun rz-build (name var script)
  (rz-say "building ~a" name)
  (rz-setenv var (concatenate 'string *rz-work* name))
  (progv (list (intern "*IMAGE-BUILD-SCRIPT*" "COMMON-LISP-USER")
               '*package* '*features* '*readtable* '*print-base* '*print-radix* '*read-base*)
      (list script (find-package "COMMON-LISP-USER") *features* *readtable* *print-base* *print-radix* *read-base*)
    (load (merge-pathnames script *rz-tree*))))

;;; A process of its own makes the macOS CLI with these three read BEFORE the knob recorder is loaded
;;; (vessel's build-macos-cli.lisp and build-aarch64-cli.lisp read them first), so they are not in that
;;; image's record.  Here the recorder is there from the start: they are taken out of it again.
(defvar *rz-early-reads* '("MODUS_SRC" "MODUS_F64_VECTORS" "MODUS_U32_VECTORS"))

(defun rz-forget-early-reads ()
  (let* ((finalize (find-symbol "FINALIZE-IMAGE-CONFIGURATION" "MODUS.IMAGE-CONFIG"))
         (reads (symbol-value (find-symbol "*KNOB-READS*" "MODUS.IMAGE-CONFIG")))
         (old (fdefinition finalize)))
    (setf (fdefinition finalize)
          (lambda (&rest args)
            (dolist (k *rz-early-reads*) (remhash k reads))
            (apply old args)))))

(ensure-directories-exist *rz-work*)
(rz-remember)
(dolist (b *rz-builds*)
  (unless (eq b (first *rz-builds*)) (rz-undo))
  (when (string= (first b) "modus-macos-arm64") (rz-forget-early-reads))
  (apply #'rz-build b))
(rz-undo)
(setq *rz-state* nil)

;;; ---- the zip

(dolist (f '("packages" "deflate" "inflate" "inflate-stream" "lzma" "zip"))
  (load (merge-pathnames (concatenate 'string "../cram/src/" f ".lisp") *rz-tree*)))
(load (merge-pathnames "scripts/release/zip.lisp" *rz-tree*))

(defun rz-tar-string (block at len)
  (let ((end (or (position 0 block :start at :end (+ at len)) (+ at len))))
    (map 'string #'code-char (subseq block at end))))

(defun rz-tar-octal (block at len)
  (let ((n 0))
    (loop for i from at below (+ at len)
          for b = (aref block i)
          when (<= 48 b 55) do (setq n (+ (* 8 n) (- b 48))))
    n))

(defun rz-tar-reader (fn)
  "A function of (BUF START END) that takes a ustar archive in pieces and calls FN with each regular
   file's name, octets and mode.  Anything else in it is an error.  Called with no BUF at the end."
  (let ((header (make-array 512 :element-type '(unsigned-byte 8))) (have 0)
        (name nil) (mode 0) (data nil) (fill 0) (pad 0) (ended nil))
    (lambda (buf start end)
      (unless (or buf ended) (error "build-release-zip: the source archive stops short"))
      (loop
        (when (>= start end) (return))
        (cond
          ((plusp pad)
           (let ((n (min pad (- end start)))) (decf pad n) (incf start n)))
          (data
           (let ((n (min (- (length data) fill) (- end start))))
             (replace data buf :start1 fill :start2 start :end2 (+ start n))
             (incf fill n) (incf start n)))
          (t
           (let ((n (min (- 512 have) (- end start))))
             (replace header buf :start1 have :start2 start :end2 (+ start n))
             (incf have n) (incf start n)
             (when (= have 512)
               (setq have 0)
               (cond ((zerop (aref header 0)) (setq ended t))
                     (ended (error "build-release-zip: the source archive goes on after its end"))
                     ((/= (aref header 156) 48)
                      (error "build-release-zip: ~a in the source archive is not a file" (rz-tar-string header 0 100)))
                     (t (let ((prefix (rz-tar-string header 345 155)) (base (rz-tar-string header 0 100)))
                          (setq name (if (string= prefix "") base (concatenate 'string prefix "/" base))
                                mode (rz-tar-octal header 100 8)
                                data (make-array (rz-tar-octal header 124 12) :element-type '(unsigned-byte 8))
                                fill 0))))))))
        (when (and data (= fill (length data)))
          (funcall fn name data mode)
          (setq pad (mod (- (length data)) 512) data nil))))))

(defun rz-unlzma (z)
  "What scripts/make-source-tar.lisp packed: a .lzma file, its size in the header."
  (let ((size 0))
    (unless (= (aref z 0) #x5D) (error "build-release-zip: build/src.tar.lzma has other parameters than ours"))
    (dotimes (i 8) (incf size (ash (aref z (+ 5 i)) (* 8 i))))
    (let ((v (funcall (find-symbol "LZMA-DECOMPRESS" "CRAM") z :size size :start 13)))
      (rz-say "~d bytes of source" (length v))
      v)))

(rz-say "writing ~a" *rz-out*)
(with-open-file (s *rz-out* :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
  (multiple-value-bind (size files dirs)
      (write-release-zip s *rz-name*
                         (mapcar (lambda (n) (list n (release-octets (concatenate 'string *rz-work* n))))
                                 '("modus-linux-x64" "modus-macos-arm64" "modus-windows-x64.exe"))
                         (lambda (add)
                           (let ((tar (rz-unlzma (release-octets (merge-pathnames "../build/src.tar.lzma" *rz-tree*))))
                                 (sink (rz-tar-reader add)))
                             (funcall sink tar 0 (length tar))
                             (funcall sink nil 0 0))))
    (rz-say "~a: ~d bytes, ~d files, ~d directories" *rz-out* size files dirs)))
