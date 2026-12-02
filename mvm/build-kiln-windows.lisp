;;;; mvm/build-kiln-windows.lisp -- modus-kiln-windows-x64.exe from the tree, in one script.
;;;;
;;;;   MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1 MODUS_KILN_OUT=modus-kiln-windows-x64.exe \
;;;;     sbcl --dynamic-space-size 16384 --script mvm/build-kiln-windows.lisp
;;;;   (or a modus builder CLI running this script: the same bytes)
;;;;
;;;; The release makes it in two steps (dist RELEASE.md): the Windows builder
;;;; (MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1 mvm/build-win64-cli.lisp), then kiln's
;;;; boot/bundle.lisp appending kiln and its git (cairn and its closure) as source.  This
;;;; script does both in one process, which is what an attested builder runs
;;;; (lib/bare-build-host.lisp: one script, its inputs the tree), and writes the same bytes
;;;; as the two steps: the builder is built by mvm/build-win64-cli.lisp, recorded as that
;;;; script, and bundle.lisp is kiln's own, loaded unchanged.
;;;;
;;;; The workspace is the directory holding this modus tree: bundle.lisp reads kiln/,
;;;; cairn/, seal/, conch/, cram/, natrium/ and modus/scripts/ape-segments.lisp from it.
;;;; MODUS_BUILDER and MODUS_NARROW_STRINGS are the builder's own settings, read by the
;;;; build itself (set them as for the two-step build).
;;;;
;;;; Knobs:
;;;;   MODUS_KILN_OUT      the bundled executable (default modus-kiln-windows-x64.exe)
;;;;   MODUS_KILN_BUILDER  the Windows builder to bundle; unset, it is built first, written to
;;;;                       MODUS_KILN_OUT-builder.exe
;;;;   MODUS_KILN_DIR      kiln's checkout (default: kiln/ beside this tree)

(defun kiln-win-env (name &optional default)
  (let ((v (funcall (find-symbol "POSIX-GETENV" "SB-EXT") name)))
    (if (and v (plusp (length v))) v default)))

(defun kiln-win-setenv (name value)
  #-modus (require :sb-posix)
  (funcall (find-symbol "SETENV" "SB-POSIX") name value 1))

(defparameter *kiln-win-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

;;; This script's own knobs stay out of the image's knob record (as build-macos-cli's do):
;;; a host that has already loaded the recorder would otherwise write them into the builder.
(let ((given (kiln-win-env "MODUS_KILN_BUILDER"))
      (out (kiln-win-env "MODUS_KILN_OUT" "modus-kiln-windows-x64.exe"))
      (kdir (kiln-win-env "MODUS_KILN_DIR")))
  (flet ((forget ()
           (let* ((pkg (find-package "MODUS.IMAGE-CONFIG"))
                  (reads (and pkg (find-symbol "*KNOB-READS*" pkg))))
             (when (and reads (boundp reads))
               (dolist (k '("MODUS_KILN_BUILDER" "MODUS_KILN_OUT" "MODUS_KILN_DIR"))
                 (remhash k (symbol-value reads)))))))
    (forget)
    (let ((builder given))
      (unless builder
        (setq builder (concatenate 'string out "-builder.exe"))
        (kiln-win-setenv "MODUS_WIN64_OUT" builder)
        (format t "~&build-kiln-windows: building the Windows builder ~A~%" builder)
        (progv (list (intern "*IMAGE-BUILD-SCRIPT*" "COMMON-LISP-USER"))
            (list "mvm/build-win64-cli.lisp")
          (load (merge-pathnames "mvm/build-win64-cli.lisp" *kiln-win-tree*)))
        (forget))
      (let ((bundle (if kdir
                        (concatenate 'string (string-right-trim "/" kdir) "/boot/bundle.lisp")
                        (namestring (merge-pathnames "../kiln/boot/bundle.lisp" *kiln-win-tree*))))
            (argv (find-symbol "*POSIX-ARGV*" "SB-EXT")))
        (format t "~&build-kiln-windows: ~A ~A -> ~A~%" bundle builder out)
        ;; bundle.lisp takes IN OUT from the command line, after its own name
        (progv (list argv) (list (list "modus" "--script" "bundle.lisp" builder out))
          (load bundle))))))
