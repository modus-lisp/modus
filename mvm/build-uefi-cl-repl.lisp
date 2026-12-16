;;;; build-uefi-cl-repl.lisp — the bare-metal x86-64 CL image (build-x64-cl-repl)
;;;; as a PE32+ EFI application, for real hardware (the T420) and OVMF.
;;;;
;;;; THIN HEAD over mvm/build-cl-repl-common.lisp, exactly like
;;;; build-x64-cl-repl.lisp, plus
;;;;   MODUS_CL_REPL_OUT  output path (default /tmp/modus-uefi-cl.efi)
;;;; and everything build-x64-cl-repl accepts (MODUS_NET_BUILD=1 for E1000).
;;;; mvm/build-uefi-builder.lisp loads it for the attested builder, the one SEV-SNP
;;;; mode image (boot/snp-x64.lisp; it runs under stage 0, docs/snp-stage0.md).
;;;; (MODUS_UEFI_SNP, which made this image an SNP guest under OVMF, is gone with
;;;; that route after a0e9422f.)
;;;;
;;;; Boot: scripts/run-uefi-cl.sh, or by hand with OVMF.
(defvar *cl-repl-platform* :x64)
(defvar *cl-repl-uefi-p* t)
(load (merge-pathnames "../lib/load-mvm.lisp"
                       (directory-namestring (truename *load-truename*))))
;; SEV-SNP mode for the attested builder only, + the shared page for THIS image's NIC
;; (net/arch-x86-cl.lisp puts the E1000 rings at 0x0C000000..0x0C113000).
(setq modus.mvm::*x64-snp-mode*
      (and (boundp 'cl-user::*x64-builder-image-p*) cl-user::*x64-builder-image-p* :snp))
(setq modus.mvm::*snp-shared-base* #x0C000000)
;; DDC triage: MODUS_STATIC_BUILD=1 builds under SBCL with the SAME static-emit
;; configuration modus-sh --compile-uefi forces, to separate "in-image compiler
;; bug" from "static configuration breaks this image".
(when (let ((v (sb-ext:posix-getenv "MODUS_STATIC_BUILD"))) (and v (string= v "1")))
  (setq modus.mvm::*static-build-p* t)
  (setq modus.mvm::*mvm-emit-halves* nil)
  (setq modus.mvm::*mvm-eval-runtime-p* nil)
  (format t "~&;; DDC: *static-build-p* forced T for this SBCL build~%"))
(format t "~&;; UEFI-CL: SNP mode ~A, shared page ~X~%"
        modus.mvm::*x64-snp-mode* modus.mvm::*snp-shared-base*)
(load (merge-pathnames "build-cl-repl-common.lisp"
                       (directory-namestring (truename *load-truename*))))
