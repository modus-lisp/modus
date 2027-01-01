;;;; snp-x64.lisp — the attested builder's SEV-SNP pieces on x86-64
;;;;
;;;; The attested builder (mvm/build-uefi-builder.lisp) is an SEV-SNP guest started by our own
;;;; launch firmware, stage 0 (stage0/), through the entry shim
;;;; scripts/snp-stage0-builder.lisp (docs/snp-stage0.md).  What is here is what those two share
;;;; with the builder's kernel: *X64-SNP-MODE*, which the builder's build sets to :SNP and the
;;;; kernel's own code tests (boot-x64's entry, build-cl-repl-common's sources, translate-x64),
;;;; and the fixed addresses.
;;;;
;;;; THE KERNEL OF AN SNP-MODE IMAGE HAS NO IDT AND NO #VC HANDLER OF ITS OWN.  The shim leaves a
;;;; RESIDENT BLOCK at +SNP-RESIDENT-ADDR+ and an IDT whose 256 gates all lead into it, and every
;;;; one of them ends the guest: keys and RAM zeroed, a line on COM1, the GHCB TERMINATE request,
;;;; HLT for good.  Nothing is emulated and nothing resumes, because the hypervisor can inject any
;;;; vector at any instruction, #VC with any exit code included (docs/attested-release.md).  So
;;;; the kernel must never cause a #VC: its port I/O is a call of the block's I/O routine, which
;;;; asks the hypervisor through the GHCB, its CPUID a look in the launch's CPUID page, whose entries the PSP checked,
;;;; and boot-x64's entry programs no device.  A #VC handler that emulated port I/O, CPUID, MSRs
;;;; and RDTSC was here through 57c42b7d (ASSEMBLE-VC-HANDLER).

(in-package :modus.mvm)

(defvar *x64-snp-mode* nil
  "NIL or :SNP — see the file header.")

(defvar *snp-shared-base* #x05000000
  "The 2 MB identity-map page mapped without the C-bit: fw_cfg's bounce buffer, the PSP's request
   and response pages and the GHCB (its last page).  Set by the build script BEFORE build-image.")
(defconstant +snp-shared-size+  #x200000)

;;; Low RAM (every x64 image's page tables end at #x16FFF; memory map: the entry shim's header).
(defconstant +snp-idt-addr+          #x18000 "256 gates x 16 bytes")
(defconstant +snp-resident-addr+     #x19000 "the resident block, at most a page")
(defconstant +snp-status-base+       #x1A000 "the SNP status block: words for Lisp, below")
(defconstant +snp-secrets-copy-addr+ #x1C000 "the secrets page, copied out of the kernel's way")
(defconstant +snp-cpuid-copy-addr+   #x1E000 "the CPUID page, likewise")
(defconstant +snp-stop-stack-page+   #x1F000 "the stack every exception is taken on (IST1)")
(defconstant +snp-gcm-code+          #x21000 "the crypto block, at most a page")
(defconstant +snp-message-page+      #x22000 "the one page a message to or from the PSP is in the clear in")
(defconstant +snp-memmap+            (+ #x1A000 #x100) "in the status page: the memory map, then the GDT and the TSS")

;;; The status block's words.  +0 u32: 1 under SNP.  +#x28 u64: the secrets page's copy,
;;; or 0.  +#x30: a TAGGED (|3) pointer to the VMGEXIT routine.  +#x38 u64: the
;;; GHCB.  +#x40 u64: the shared region (vessel kernel/net/snp-ghcb.lisp and snp-attest.lisp read
;;; those).  +#x48, +#x50: tagged pointers to the I/O and the wipe routine.  +#x58, +#x60 u64: the
;;; results region and its size.  +#x68 u64: the CPUID page's copy, or 0.  +#x70, +#x78: tagged
;;; pointers to the crypto block's seal/open and to its end of the keys.  +#x88 u64: the message page
;;; (lib/bare-build-host.lisp).
