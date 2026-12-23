;;;; build-uefi-builder.lisp -- the ATTESTED BUILDER: a bare-metal x86-64 UEFI image
;;;; that builds a modus release file in-image, with no operating system under it.
;;;;
;;;; The UEFI CL image (mvm/build-uefi-cl-repl.lisp) with three things more:
;;;;
;;;;   - the BUILDER CLI's tooling (MODUS_BUILDER=1 on a hosted CLI, mvm/builder.lisp):
;;;;     the cross pipeline, every boot descriptor and the foreign translators, and
;;;;     %BUILDER-BUILD-IMAGE, which lib/load-mvm.lisp's HOST-BUILD-IMAGE calls on a
;;;;     modus host.  It needs the runtime JIT, so the JIT is on;
;;;;   - a file system for the build: lib/bare-build-host.lisp, a RAM file system
;;;;     behind cl-fileio's *CAB-CALL* seam, filled from one ustar archive the image takes from
;;;;     fw_cfg and checks against its own report's HOST_DATA.  No file system is read at all;
;;;;   - at boot, instead of the REPL, the attested round (lib/bare-build-host.lisp's head):
;;;;     check the archive, build one target of its recipe, write the manifest, ask for the SNP
;;;;     report, and serve the results over HTTP.
;;;;
;;;; LONG-LIVED: nothing here names a release.  One builder, one ROM and one launch measurement
;;;; build every release whose scripts run on this image's Lisp (docs/attested-release.md).
;;;;
;;;; Memory: a fixed layout for a 2.6 GB guest (build-cl-repl-common *X64-BUILDER-HEAP-P*):
;;;; two ~1112 MB semispaces, JIT arena and stack below the heap, the archive above it.  It needs
;;;; RAM to 0xA8000000, so QEMU -m 2688; OUT.layout says so (:RAM-END), and the scripts read it.
;;;;
;;;;   sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp
;;;;   MODUS_CL_REPL_OUT  output path (default /tmp/modus-uefi-builder.efi)
;;;; Then scripts/make-attested-builder.sh (blob, ROM, measurement) and
;;;; scripts/stage0-attested-build.sh (one target's round under stage 0 on a local SNP host).
;;;; The PE file is a container: scripts/snp-stage0-blob.py cuts the kernel out of it, and
;;;; stage 0, not UEFI, starts the builder.  (Booted from UEFI it is a plain, non-SNP boot with
;;;; no inputs; the OVMF measured-boot route ended after a0e9422f, docs/attested-release.md.)

(defvar *cl-repl-platform* :x64)
(defvar *cl-repl-uefi-p* t)
(defvar *x64-builder-image-p* t)
;; the runtime JIT (translate-x64's bare arm: exec pages from the arena the UEFI stub backs)
(defvar *jit-on* t)
;; the builder CLI's tooling (build-cli-common *CLI-BUILDER-P*)
(defvar *cli-builder-p* t)
(defvar *x64-big-heap-p* nil)
;; its own memory layout (build-cl-repl-common %X64-CORE-ADDR)
(defvar *x64-builder-heap-p* t)
#+sbcl (require :sb-posix)   ; CCL and ABCL: lib/*-host-compat.lisp has SB-POSIX:SETENV
(defun %builder-setenv-default (name value)
  (unless (sb-ext:posix-getenv name)
    (funcall (find-symbol "SETENV" "SB-POSIX") name value 1)))
;; An SEV-SNP guest image (build-uefi-cl-repl sets SNP mode for the builder; it runs on a
;; plain machine too: the shim finds no SNP and the image says "no-snp" where it would ask for
;; a report), with the NIC drivers in but not started at boot: lib/bare-build-host.lisp brings
;; the network up after the build, with the address the host names, and serves the results.
(%builder-setenv-default "MODUS_NET_BUILD" "1")
(%builder-setenv-default "MODUS_NET_NOAUTO" "1")
(%builder-setenv-default "MODUS_NET_NOFETCH" "1")
;; the RAM file system and the round, baked (build-cli-common %EXTRA-SOURCE-TEXT): this file's
;; lib/bare-build-host.lisp, then %AB-BAKED-FILES -- natrium's hash sources as strings, which
;; the image LOADs from /image/ before it hashes its inputs.  natrium: MODUS_NATRIUM, else a
;; sibling ../natrium of this tree, else ~/natrium.
(let* ((here (directory-namestring (truename *load-truename*)))
       (tree (truename (merge-pathnames "../" here)))
       (nat (or (sb-ext:posix-getenv "MODUS_NATRIUM")
                (let ((sib (probe-file (merge-pathnames "../natrium/src/sha256.lisp" tree))))
                  (and sib (namestring (merge-pathnames "../natrium/" tree))))
                (namestring (merge-pathnames "natrium/" (user-homedir-pathname)))))
       (out (or (sb-ext:posix-getenv "MODUS_CL_REPL_OUT") "/tmp/modus-uefi-builder.efi"))
       ;; the generated file at ONE relative name: the build records MODUS_EXTRA_SOURCE's
       ;; value in the image (lib/image-config.lisp), so a path naming the output or the
       ;; checkout made the measured image depend on where it was built (measured)
       (rel "scratch/builder-extra.lisp")
       (gen (namestring (merge-pathnames rel tree))))
  (unless (equal (truename *default-pathname-defaults*) tree)
    (error "build-uefi-builder: run it from the tree's root (~A), not ~A" tree *default-pathname-defaults*))
  (ensure-directories-exist gen)
  (%builder-setenv-default "MODUS_CL_REPL_OUT" out)
  (with-open-file (o gen :direction :output :if-exists :supersede :external-format :utf-8)
    (with-open-file (i (merge-pathnames "../lib/bare-build-host.lisp" here) :external-format :utf-8)
      (loop for line = (read-line i nil) while line do (write-line line o)))
    (format o "~%;;; ---- natrium, baked (generated by mvm/build-uefi-builder.lisp)~%")
    (format o "(defun %ab-baked-files ()~%  (list~%")
    (dolist (f '("gossamer" "packages" "util" "sha256" "sha512"))
      (let ((text (with-open-file (i (merge-pathnames (format nil "src/~A.lisp" f) nat) :external-format :utf-8)
                    (let ((s (make-string (file-length i))))
                      (subseq s 0 (read-sequence s i))))))
        (format o "   (cons ~S~%         \"" (format nil "/image/natrium/src/~A.lisp" f))
        (loop for c across text do
          (when (or (char= c #\\) (char= c #\")) (write-char #\\ o))
          (write-char c o))
        (format o "\")~%")))
    (format o "))~%")
    ;; MODUS_AB_FALLBACK_NET (a baked address the image came up on before it had read its
    ;; inputs) is GONE: the network comes up only after the report.  Refuse it loudly rather
    ;; than build an image that ignores it.
    (let ((fb (sb-ext:posix-getenv "MODUS_AB_FALLBACK_NET")))
      (when (and fb (plusp (length fb)))
        (error "build-uefi-builder: MODUS_AB_FALLBACK_NET is no longer supported (the image ~
                brings its network up only after the SNP report)"))))
  (format t "~&;; BUILDER: natrium from ~A, extra source ~A~%" nat gen)
  (funcall (find-symbol "SETENV" "SB-POSIX") "MODUS_EXTRA_SOURCE" rel 1))
(load (merge-pathnames "build-uefi-cl-repl.lisp"
                       (directory-namestring (truename *load-truename*))))
;; The stub copies the image to 0x100000, and the static region starts at 0x03000000
;; (build-cl-repl-common *X64-BUILDER-HEAP-P*'s layout): the image must end below it.
(let* ((out (sb-ext:posix-getenv "MODUS_CL_REPL_OUT"))
       (size (with-open-file (f out :element-type '(unsigned-byte 8)) (file-length f))))
  (when (> (+ #x100000 size) #x03000000)
    (error "builder image ~A is ~D bytes: it would run past 0x03000000 at 0x100000" out size))
  (format t "~&;; BUILDER: image ~D bytes, ends at ~X (layout limit 3000000)~%" size (+ #x100000 size))
  ;; OUT.layout: the addresses the stage-0 entry shim (scripts/snp-stage0-builder.lisp) needs to
  ;; stand in for this image's UEFI stub, as this build set them.  A file beside the image, so
  ;; the image's bytes are the same with or without it.
  (with-open-file (o (format nil "~A.layout" out) :direction :output :if-exists :supersede)
    (let ((*print-base* 16) (*print-radix* t))
      (format o "~S~%"
              (list :kernel-load #x100000
                    :inputs-at modus.mvm::*uefi-core-addr*   ; the image's own business: the shim
                    :inputs-cap modus.mvm::*uefi-inputs-cap* ; and the scripts only report them
                    :stack-top modus.mvm::*x64-stack-top-override*
                    :heap-end modus.mvm::*x64-heap-end-override*
                    :ram-end cl-user::*x64-builder-ram-end*  ; the RAM the layout is drawn for
                    :snp-shared-base modus.mvm::*snp-shared-base*
                    :snp-shared-size modus.mvm::+snp-shared-size+
                    :page-tables modus.mvm::+x64-page-tables-addr+
                    :idt modus.mvm::+snp-idt-addr+
                    :idtr modus.mvm::+snp-idtr-addr+
                    :vc-handler modus.mvm::+snp-vc-addr+
                    :vmgexit-routine modus.mvm::+snp-vmgexit-addr+
                    :snp-status modus.mvm::+snp-status-base+
                    :secrets-copy modus.mvm::+snp-secrets-copy-addr+
                    :memmap modus.mvm::*uefi-memmap-save-at*))))
  (format t "~&;; BUILDER: layout for the stage-0 shim in ~A.layout~%" out))
