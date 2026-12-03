;;;; mvm/build-macos-cli.lisp -- the native macOS/arm64 modus CLI, with no Apple toolchain.
;;;;
;;;;   MODUS_MACOS_IMAGE=modus-darwin.elf MODUS_MACOS_OUT=modus \
;;;;     sbcl --dynamic-space-size 4096 --script mvm/build-macos-cli.lisp
;;;;   (or a modus builder CLI running this script: the same bytes)
;;;;
;;;; What host/macos/build-macos.sh IMAGE OUT cli makes with Apple clang + ld + codesign, made
;;;; here from source: host/macos/shim.lisp (the port of modus-shim.c and syscall-stub.S)
;;;; compiled by mvm/macho-cc.lisp, linked with the image into a Mach-O and signed ad hoc by
;;;; mvm/macho-writer.lisp.  The image is the Darwin-layout aarch64 ELF that build-macos.sh's
;;;; header builds:
;;;;   MODUS_DARWIN=1 MODUS_CODE_BASE=7000010000 MODUS_CONV_DELTA=7040000000 \
;;;;   MODUS_HEAP_BASE=7080000000 MODUS_JIT_ARENA_BASE=7100000000 MODUS_CLI_OUT=modus-darwin.elf \
;;;;   sbcl --dynamic-space-size 16384 --script mvm/build-aarch64-cli.lisp
;;;;
;;;; Knobs:
;;;;   MODUS_MACOS_IMAGE   the image; unset, this script builds it first (the five settings
;;;;                       above, then build-aarch64-cli.lisp, writing MODUS_MACOS_OUT-darwin.elf),
;;;;                       so  MODUS_MACOS_OUT=modus BUILDER --script mvm/build-macos-cli.lisp
;;;;                       is the whole macOS CLI from the tree
;;;;   MODUS_MACOS_OUT     the executable (default "modus"); its leaf name is the signing identifier
;;;;   MODUS_NATRIUM       natrium's checkout (SHA-256 for the code signature; the workspace's
;;;;                       canonical home).  Default: the nearest natrium/ beside an ancestor
;;;;                       of this tree.
;;;;   MODUS_MACOS_SHIM_MAP  write the host code's symbol map (name address) here
;;;;
;;;; THE BUILD CHECKS ITSELF: after writing, VERIFY-MACHO re-reads the bytes and checks the
;;;; header, every load command, segment and section placement, the image's bytes, the
;;;; CodeDirectory's fields and every page hash.  host/macos/check-macho.py is a second,
;;;; independent checker.
;;;;
;;;; It uses nothing of the modus compiler or translator, so a modus builder needs no
;;;; emission flags pinned (mvm/builder.lisp *BUILDER-HOST-JIT-FLAG-NAMES*): the bytes depend
;;;; only on the shim source, the image and this code.

(defun macos-env (name &optional default)
  (let ((v (funcall (find-symbol "POSIX-GETENV" "SB-EXT") name)))
    (if (and v (plusp (length v))) v default)))

(defparameter *macos-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(defun macos-find-natrium ()
  (let ((explicit (macos-env "MODUS_NATRIUM")))
    (if explicit
        (let ((d (if (char= (char explicit (1- (length explicit))) #\/) explicit
                     (concatenate 'string explicit "/"))))
          (unless (probe-file (concatenate 'string d "src/sha256.lisp"))
            (error "build-macos-cli: MODUS_NATRIUM=~A has no src/sha256.lisp" explicit))
          d)
        (let ((dir (truename *macos-tree*)))
          (dotimes (i 8 (error "build-macos-cli: no natrium checkout found; set MODUS_NATRIUM"))
            (let ((cand (merge-pathnames "natrium/src/sha256.lisp" dir)))
              (when (probe-file cand)
                (return (namestring (merge-pathnames "natrium/" dir)))))
            (setq dir (merge-pathnames "../" dir)))))))

;;; THE IMAGE, WHEN NONE IS GIVEN: built here first, in this process, exactly as the
;;; two-step recipe builds it (docs/building.md) -- the Darwin layout's five settings, then
;;; mvm/build-aarch64-cli.lisp, writing OUT-darwin.elf -- so one script makes the whole
;;; macOS CLI from the tree, which is what an attested builder runs (lib/bare-build-host.lisp:
;;; one script, its inputs the tree).  The image is the same bytes the recipe's first step
;;; writes: the knobs it reads are the same, and it records the script that built it
;;; (CL-USER::*IMAGE-BUILD-SCRIPT*, lib/image-config.lisp) as mvm/build-aarch64-cli.lisp.
;;; Reading MODUS_MACOS_IMAGE / MODUS_MACOS_OUT here is kept out of the image's knob record,
;;; which would otherwise hold them on a host that has already loaded the recorder.
(defvar *macos-built-image* nil)

(defun macos-setenv (name value)
  #-modus (require :sb-posix)
  (funcall (find-symbol "SETENV" "SB-POSIX") name value 1))

(let ((given (macos-env "MODUS_MACOS_IMAGE"))
      (out (macos-env "MODUS_MACOS_OUT" "modus")))
  (let* ((pkg (find-package "MODUS.IMAGE-CONFIG"))
         (reads (and pkg (find-symbol "*KNOB-READS*" pkg))))
    (when (and reads (boundp reads))
      (remhash "MODUS_MACOS_IMAGE" (symbol-value reads))
      (remhash "MODUS_MACOS_OUT" (symbol-value reads))))
  (unless given
    (let ((image (concatenate 'string out "-darwin.elf")))
      (dolist (kv '(("MODUS_DARWIN" . "1") ("MODUS_CODE_BASE" . "7000010000")
                    ("MODUS_CONV_DELTA" . "7040000000") ("MODUS_HEAP_BASE" . "7080000000")
                    ("MODUS_JIT_ARENA_BASE" . "7100000000")))
        (macos-setenv (car kv) (cdr kv)))
      (macos-setenv "MODUS_CLI_OUT" image)
      (format t "~&build-macos-cli: no MODUS_MACOS_IMAGE; building the Darwin image ~A~%" image)
      (progv (list (intern "*IMAGE-BUILD-SCRIPT*" "COMMON-LISP-USER")) (list "mvm/build-aarch64-cli.lisp")
        (load (merge-pathnames "mvm/build-aarch64-cli.lisp" *macos-tree*)))
      (setq *macos-built-image* image))))

;;; SHA-256 is natrium's (the canonical home: workspace CLAUDE.md), loaded from source --
;;; unless this host has it already (an attested builder hashes its inputs with it).
(if (find-package "NATRIUM")
    (format t "~&build-macos-cli: SHA-256 from this host's natrium~%")
    (let ((nat (macos-find-natrium)))
      (dolist (f '("src/gossamer.lisp" "src/packages.lisp" "src/util.lisp" "src/sha256.lisp"))
        (load (concatenate 'string nat f)))
      (format t "~&build-macos-cli: SHA-256 from ~A~%" nat)))

(load (merge-pathnames "mvm/macho-cc.lisp" *macos-tree*))
(load (merge-pathnames "mvm/macho-writer.lisp" *macos-tree*))

(defun macos-sha256 (octets start end)
  (let ((st (funcall (find-symbol "MAKE-SHA256-STATE" "NATRIUM"))))
    (funcall (find-symbol "SHA256-UPDATE" "NATRIUM") st octets :start start :end end)
    (funcall (find-symbol "SHA256-FINAL-INTO" "NATRIUM") st
             (make-array 32 :element-type '(unsigned-byte 8)))))

(defun macos-read (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence b s)
      b)))

;;; From here on the forms read in MODUS.MACHO and name its symbols unqualified: every build
;;; READs this file before that package exists (build-checks CHECK E), and a qualified
;;; MODUS.MACHO:NAME would fail that read and stop every build in the tree.
(in-package :modus.macho)

(let* ((image-path (or (cl-user::macos-env "MODUS_MACOS_IMAGE") cl-user::*macos-built-image*))
       (out (cl-user::macos-env "MODUS_MACOS_OUT" "modus"))
       (leaf (let ((s (position #\/ out :from-end t))) (if s (subseq out (1+ s)) out)))
       (elf (cl-user::macos-read image-path))
       (obj (compile-shim (read-shim-file (merge-pathnames "host/macos/shim.lisp" cl-user::*macos-tree*))))
       (sha #'cl-user::macos-sha256))
  #+modus (funcall (find-symbol "JIT-EAGER" "MODUS"))      ; the hashing loop: native first
  (multiple-value-bind (bytes layout)
      ;; MODUS_MACOS_PLATFORM: another Darwin the same executable runs on (7, the iOS Simulator, with
      ;; MODUS_MACOS_MINOS / MODUS_MACOS_SDK its versions as xxxx.yy.zz words, in hex)
      (let ((platform (cl-user::macos-env "MODUS_MACOS_PLATFORM")))
        (if platform
            (build-macho obj elf :ident leaf :sha256 sha :platform (parse-integer platform)
                                 :minos (parse-integer (cl-user::macos-env "MODUS_MACOS_MINOS" "120000") :radix 16)
                                 :sdk (parse-integer (cl-user::macos-env "MODUS_MACOS_SDK" "1B0200") :radix 16))
            (build-macho obj elf :ident leaf :sha256 sha)))
    (let ((nseg (verify-macho bytes sha :elf elf)))
      (with-open-file (o out :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
        (write-sequence bytes o))
      (let ((map (cl-user::macos-env "MODUS_MACOS_SHIM_MAP")))
        (when map
          (with-open-file (o map :direction :output :if-exists :supersede)
            (dolist (f (shim-object-functions obj))
              (format o "~(~16,'0X~) ~A~%" (label-vma obj layout f) (mangle f))))))
      (format t "~&build-macos-cli: ~A, ~D bytes (host code ~D bytes, ~D imports, ~D segments, ~
                 signature ~D bytes); verified~%"
              out (length bytes) (* 4 (length (shim-object-text obj)))
              (length (shim-object-imports obj)) nseg (layout-sig-size layout)))))
