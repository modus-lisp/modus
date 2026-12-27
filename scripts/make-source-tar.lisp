;;;; make-source-tar.lisp -- the sources modus.com carries: what it uses, and nothing else.
;;;;
;;;;   MODUS_SRC_TREE=DIR/ MODUS_SRC_OUT=src.tar.z  modus --script scripts/make-source-tar.lisp
;;;;   (or sbcl --script; the output is the same bytes)
;;;;
;;;; MODUS_SRC_REPOS=all takes every repository in DIR instead, less MODUS_SRC_EXCLUDE
;;;; (default "dist"), so DIR must then hold the org's repositories and nothing else.
;;;;
;;;; DIR holds the modus-lisp repositories side by side, as exported (`git archive`, or the
;;;; release's source tarball unpacked): every file under it is a candidate, so it must be a
;;;; clean export, not a working checkout.  The output is a tar of DIR's repositories that
;;;;   - the systems in MODUS_SRC_SYSTEMS need (default: the window manager, cram and the disk
;;;;     writers), by ASDF's dependency closure, plus modus, natrium and vessel themselves;
;;;;   - less what nothing loads: images, video and PDFs, inspect/ (screenshots and corpora)
;;;;     and modus's test/ladder/tars/;
;;;; with entries sorted by name, owner 0, mode 644 and mtime 0, so the bytes depend only on
;;;; the files -- then zlib-compressed with cram (which loads from DIR too), or, when MODUS_SRC_OUT
;;;; ends in .lzma, a .lzma file (xz -d reads it): a quarter smaller, minutes to make.  MODUS_SRC_TAR=FILE
;;;; also writes the uncompressed tar.  MODUS_SRC_PREFIX (default "modus-lisp/") goes before every
;;;; name; MODUS_SRC_MODES=1 keeps a file's execute bits (755, else 644), as the release zip does.

#+sbcl (require :sb-posix)
;; the selection (which repositories, which of their files) is scripts/source-set.lisp's,
;; shared with scripts/make-release-zip.lisp
(load (merge-pathnames "source-set.lisp" (or *load-truename* *load-pathname*)))

(defparameter *tree* (let ((d (env "MODUS_SRC_TREE")))
                       (unless d (error "make-source-tar: set MODUS_SRC_TREE"))
                       (tree-directory d)))

;;; --- a ustar writer --------------------------------------------------------------------

(defun read-octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence b s)
      b)))

(defun put-string (h off str len)
  (dotimes (i (min len (length str))) (setf (aref h (+ off i)) (char-code (char str i)))))

(defun put-octal (h off len n)
  "N in octal, zero-padded to LEN-1 digits and a NUL."
  (put-string h off (format nil "~v,'0O" (1- len) n) (1- len)))

(defparameter *prefix* (or (funcall (find-symbol "POSIX-GETENV" "SB-EXT") "MODUS_SRC_PREFIX") "modus-lisp/"))

(defun file-mode (path)
  (if (equal (env "MODUS_SRC_MODES") "1")
      (let ((mode (funcall (find-symbol "STAT-MODE" "SB-POSIX")
                           (funcall (find-symbol "STAT" "SB-POSIX") path))))
        (if (logtest mode #o111) #o755 #o644))
      #o644))

(defun tar-header (name size mode)
  (let ((h (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0))
        (prefix "") (base name))
    (when (> (length name) 100)
      (let ((cut (position #\/ name :end (min (length name) 156) :from-end t)))
        (unless (and cut (<= (- (length name) cut 1) 100))
          (error "make-source-tar: path too long for ustar: ~A" name))
        (setq prefix (subseq name 0 cut) base (subseq name (1+ cut)))))
    (put-string h 0 base 100)
    (put-octal h 100 8 mode) (put-octal h 108 8 0) (put-octal h 116 8 0)
    (put-octal h 124 12 size) (put-octal h 136 12 0)
    (fill h 32 :start 148 :end 156)                     ; checksum: spaces while summing
    (setf (aref h 156) (char-code #\0))
    (put-string h 257 "ustar" 6) (put-string h 263 "00" 2)
    (put-string h 345 prefix 155)
    (put-string h 148 (format nil "~6,'0O" (reduce #'+ h)) 6)
    (setf (aref h 154) 0 (aref h 155) 32)
    h))

(defun write-tar (names out)
  "A tar of NAMES (paths under *TREE*) as one octet vector, written to OUT if given."
  (let ((parts nil) (total 1024))
    (dolist (n names)
      (let* ((path (concatenate 'string *tree* n)) (data (read-octets path)))
        (push (tar-header (concatenate 'string *prefix* n) (length data) (file-mode path)) parts)
        (push data parts)
        (incf total (+ 512 (* 512 (ceiling (length data) 512))))))
    (let ((tar (make-array total :element-type '(unsigned-byte 8) :initial-element 0)) (at 0))
      (dolist (p (nreverse parts))
        (replace tar p :start1 at)
        (incf at (if (= (length p) 512) 512 (* 512 (ceiling (length p) 512)))))
      (when out
        (with-open-file (s out :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
          (write-sequence tar s)))
      tar)))

;;; --- run ----------------------------------------------------------------------------

(let* ((repos (source-repos *tree* :all (string-equal (env "MODUS_SRC_REPOS" "") "all")
                                   :systems (env "MODUS_SRC_SYSTEMS" *default-systems*)
                                   :exclude (env "MODUS_SRC_EXCLUDE" "dist")))
       (names (source-files *tree* repos))
       (tar (write-tar names (env "MODUS_SRC_TAR"))))
  (format t "~&make-source-tar: ~D repositories (~{~A~^ ~}), ~D files, ~D bytes of tar~%"
          (length repos) repos (length names) (length tar))
  (asdf:load-system "cram")
  ;; modus: native before the one long ZLIB-COMPRESS call (a DEFUN goes native on its NEXT
  ;; call; there is no on-stack replacement) -- 116 minutes interpreted
  #+modus (funcall (find-symbol "JIT-EAGER" "MODUS"))
  (let* ((out (env "MODUS_SRC_OUT" "src.tar.z"))
         (lzma (let ((n (- (length out) 5))) (and (plusp n) (string= ".lzma" out :start2 n))))
         (z (if lzma
                (funcall (find-symbol "LZMA-COMPRESS" "CRAM") tar :dict-size (ash 1 23) :depth 32 :end-marker nil)
                (funcall (find-symbol "ZLIB-COMPRESS" "CRAM") tar))))
    (with-open-file (s out :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
      (when lzma                        ; the .lzma header: lc 3 lp 0 pb 2, the window, the size
        (write-byte #x5D s)
        (dotimes (i 4) (write-byte (ldb (byte 8 (* 8 i)) (ash 1 23)) s))
        (dotimes (i 8) (write-byte (ldb (byte 8 (* 8 i)) (length tar)) s)))
      (write-sequence z s))
    (format t "~&make-source-tar: ~A, ~D bytes~%" out (length z))))
