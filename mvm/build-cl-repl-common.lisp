;;;; build-cl-repl-common.lisp — the shared body of the BARE-METAL AArch64 CL
;;;; REPL images, as a THIN TAIL over mvm/build-cli-common.lisp.
;;;;
;;;; Loaded by BOTH bare-metal AArch64 clean images AFTER each sets the platform
;;;; selector *CL-REPL-PLATFORM*:
;;;;   mvm/build-rpi-cl-repl.lisp   (:rpi)   — Raspberry Pi 3B / Zero 2 W
;;;;                                           kernel8.img, DWC2/USB net stack
;;;;   mvm/build-aarch64.lisp       (:virt)  — QEMU virt fixpoint-MMU kernel,
;;;;                                           PCI/E1000 net stack
;;;;
;;;; Same contract as mvm/build-ansi-common.lisp (the four ANSI gate runners'
;;;; shared harness): the wrapper binds ONE selector, loads this file, and this
;;;; file does everything else — including the build tail.  These are CLEAN
;;;; images: no test corpus is baked in.  See CLAUDE.md "Build taxonomy".
;;;;
;;;; An AArch64 kernel that drops into Modus's own self-hosted Common Lisp REPL
;;;; over the serial port: the CL reader, `eval' = mvm-eval (compile -> MVM
;;;; bytecode -> mvm-interpret), and the CL printer.  There is NO second Lisp
;;;; here — `mvm/repl-source.lisp' (the 708-line toy reader/printer that every
;;;; legacy build-rpi-* and build-pizero2w-* script bakes) is not part of it.
;;;;
;;;; ============================================================
;;;; PLATFORM-DIVERGENT SITES — the complete list.  Everything else in this
;;;; file is byte-for-byte common to both images.
;;;; ============================================================
;;;;
;;;;   1. *JIT-ON*                   :rpi T / :virt NIL.  See the defvar.
;;;;   2. *CLI-ARCH-KERNEL-PROLOGUE* :virt zeroes its own BSS-equivalent slots
;;;;                                 (the RPi does it in the boot preamble).
;;;;   3. *NET-SOURCE*               DWC2/USB/CDC/r8152 vs PCI/E1000, and the
;;;;                                 DMA/state region bases that go with them.
;;;;   4. run-net-pipeline           cdc-ether-init vs pci-assign-bars +
;;;;                                 e1000-probe.  (Everything else in
;;;;                                 *NET-DRIVER-SOURCE* is shared.)
;;;;   5. MODUS_SSH_BUILD            :rpi takes the Pi actor/SSH map; :virt (like the
;;;;                                 PC images) the synchronous server, its SSH
;;;;                                 state where net/arch-aarch64-cl.lisp puts it.
;;;;   6. boot descriptor            boot/boot-rpi-cl.lisp + (build-image
;;;;                                 :target :rpi)  vs  boot/boot-aarch64.lisp
;;;;                                 + :target :fixpoint + the fixpoint NIL
;;;;                                 value and re-entry guard.
;;;;   7. console                    :rpi selects PL011-vs-mini-UART by env;
;;;;                                 :virt leaves *AARCH64-SERIAL-BASE* NIL so
;;;;                                 cross.lisp takes the boot descriptor's
;;;;                                 +TDK-UART-VA+ (0x20000000 -> PA 0x9000000).
;;;;   8. output path                /tmp/piboot/kernel8.img vs
;;;;                                 /tmp/modus-aarch64-cl-repl.bin.
;;;;   9. build-time memory asserts  BCM2837 peripheral window + Pi Zero 2 W
;;;;                                 496 MB board RAM  vs  QEMU virt stack/heap.
;;;;
;;;; ============================================================
;;;; STRUCTURE — CONVERGED WITH THE HOSTED CLIs (task #266).  This file used to
;;;; be a 1825-line PRIVATE FORK of the shared assembly: 28 of its 38 defvars
;;;; were verbatim copies of ones build-cli-common.lisp already defines, and
;;;; among them was a complete copy of the **x64** JIT block (%init-x64-translator
;;;; + mvm/x64-asm.lisp + mvm/translate-x64.lisp) baked into an AARCH64 image,
;;;; dead only because its *jit-on* was NIL.  That is the exact shape of the
;;;; 2026-08-15 console (PL011 vs mini UART) and USB-DMA bugs: a fix lands in one
;;;; assembly and not the other.  Now the JIT block comes from build-cli-common's
;;;; ARCH DISPATCH, so enabling it (task #267) yields the aarch64 translator BY
;;;; CONSTRUCTION rather than by remembering to hand-copy one.
;;;;
;;;; What this file may legitimately contain is BARE-METAL / Pi HARDWARE FACT and
;;;; nothing else.  A capability belongs in build-cli-common.lisp, where every
;;;; image gets it at once.  The divergences that remain are named slots:
;;;;
;;;;   *CLI-BARE-METAL*             T — no Linux syscalls, fds, argv, cli-toplevel
;;;;   *CLI-BARE-METAL-TARBALL*     T — but DO bake lib/tar + lib/install-tarball,
;;;;                                    so the image can install a library it
;;;;                                    fetched itself (and so %IT-EVAL-SOURCE
;;;;                                    exists for the :GENERA / ASDF installers)
;;;;   *CLI-BARE-METAL-NET-SOURCE*  the Pi's own DWC2/USB/IP/HTTP stack
;;;;   *CLI-ARCH-SYSCALL-SOURCE*    `halt' (WFI), never `sys-exit' — see below
;;;;   *CLI-ARCH-PROBE-SOURCE*      lib/serial-repl.lisp + %rpi-gc-bitmap-init
;;;;   *CLI-ARCH-OVERRIDE-SOURCE*   lib/fdt.lisp + %cli-getenv over the
;;;;                                firmware device tree's /chosen/bootargs
;;;;                                (cmdline.txt on hardware, -append in QEMU)
;;;;   *CLI-ARCH-KERNEL-PROLOGUE*   banner, BSS-equivalent zeroing, %gc-init,
;;;;                                GC bitmaps — all before the FIRST allocation
;;;;   *CLI-ARCH-IO-SCRATCH-SOURCE* the globals whose defvar thunks must be
;;;;                                overridden AFTER (init-all-globals)
;;;;   *CLI-ARCH-KERNEL-EPILOGUE*   E2SMOKE, the net pipeline, the serial REPL
;;;;
;;;; and the build tail below: the boot descriptor, the console selection, the
;;;; GC knobs and BUILD-IMAGE.
;;;;
;;;; MEMORY MAP.  IDENTICAL VAs on both platforms — that is what makes this file
;;;; shareable at all.  On the Pi they are plain identity-mapped DRAM (Pi DRAM
;;;; starts at 0); on QEMU virt boot/boot-aarch64.lisp's fixpoint page tables
;;;; remap them onto DRAM at PA 0x40000000+ (VA 0x00000000-0x0FFFFFFF -> PA
;;;; +0x40000000 via L2[0..127], VA 0x10000000-0x101FFFFF -> PA 0x50000000 via
;;;; L2[128]).  Image @0x80000, stack top 0x08000000 growing down, Cheney heap
;;;; [0x09000000, 0x10000000) with the semispace midpoint at 0x0C800000, runtime
;;;; metadata ("BSS") at 0x1000xxxx.  On the Pi everything must additionally
;;;; stay below the BCM2837 peripheral window at 0x3F000000.
;;;;
;;;; Usage: sbcl --dynamic-space-size 12288 --script mvm/build-rpi-cl-repl.lisp
;;;;        sbcl --dynamic-space-size 12288 --script mvm/build-aarch64.lisp
;;;; Run:   qemu-system-aarch64 -M raspi3b -kernel /tmp/piboot/kernel8.img \
;;;;          -serial stdio -serial null -display none
;;;;        qemu-system-aarch64 -machine virt -cpu cortex-a57 -m 512 \
;;;;          -kernel /tmp/modus-aarch64-cl-repl.bin -nographic -no-reboot
;;;; Output path override: MODUS_CL_REPL_OUT.

;;; The platform selector.  The including script binds it BEFORE loading this
;;; file; there is deliberately no default, so a new wrapper that forgets it
;;; fails loudly here instead of silently building a Pi image.
(declaim (special *cl-repl-platform*))
(unless (member *cl-repl-platform* '(:rpi :virt :x64 :i386 :arm32 :mac68k :ppcmac))
  (error "build-cl-repl-common: *CL-REPL-PLATFORM* is ~S; want :RPI, :VIRT, ~
          :X64, :I386, :ARM32, :MAC68K or :PPCMAC."
         *cl-repl-platform*))
(defvar *cl-repl-rpi-p*  (eq *cl-repl-platform* :rpi))
(defvar *cl-repl-virt-p* (eq *cl-repl-platform* :virt))
;; :X64 — the bare-metal x86-64 QEMU-pc image (mvm/build-x64-cl-repl.lisp).
;; Same thin-head contract as :VIRT; the x86 arms are marked at each
;; DIVERGENCE site below.  *CL-REPL-VIRT-P* keeps its aarch64-only meaning.
(defvar *cl-repl-x64-p*  (eq *cl-repl-platform* :x64))
;; Three diagnostic knobs are read by the x64 boot code only under SBCL (boot/boot-x64.lisp,
;; boot/boot-uefi-x64.lisp: #+sbcl ... #-sbcl nil -- image source, where an edit changes the
;; image's source hash).  The image records every knob its build read, so a CCL- or ABCL-hosted
;; image lacked these three and differed from SBCL's by exactly that.  Those hosts read them
;; here, and refuse one that is set: they would record it and not act on it.  The attested
;; builder's kernel installs no IDT (boot-x64: not in an SNP guest), so SBCL's build of it never
;; reads the first two; nor may theirs.
#-(or sbcl modus)
(when *cl-repl-x64-p*
  (dolist (k (if (and (boundp '*x64-builder-image-p*) (symbol-value '*x64-builder-image-p*))
                 '("MODUS_SNP_SPIN_AT")
                 '("MODUS_DF_GATE" "MODUS_FAULT_SPIN" "MODUS_SNP_SPIN_AT")))
    (let ((v (sb-ext:posix-getenv k)))
      (when (and v (plusp (length v)))
        (error "~A is set, and only an SBCL-hosted build acts on it" k)))))

;; :X64 + UEFI — the same image booted through UEFI firmware (mvm/build-uefi-cl-repl.lisp):
;; PE32+ wrapper, boot-uefi-x64's entry stub in front of boot-x64's kernel64
;; entry; the attested builder's SEV-SNP mode (boot/snp-x64.lisp).  Set by the head.
(defvar *cl-repl-uefi-p* nil)
;; MODUS_X64_BIG_HEAP=1 (UEFI x64 only): a heap for big workloads -- a web browser's libraries
;; and pages did not fit the standard layout (two 104 MB semispaces between 0x10000000 and
;; 0x1E000000, the stack and the saved core at 0x20000000; loom's closure thrashed it, 321
;; collections extracting one 13 MB tarball, and came back corrupt).  The heap runs to
;; 0x2C000000 (two ~216 MB semispaces; its metadata above), the stack's top is 0x30000000 (just
;; below the JIT arena), and \CORE.BIN loads at 0x38000000 (just above it).  The machine needs
;; RAM to 0x38000000 + the core: ~1.1 GB.  The stack gets 32 MB and an unmapped guard page below
;; it (boot-x64 EMIT-X64-STACK-GUARD).  Off, every image is byte-identical to before.
(defvar *x64-threads-p*
  (and *cl-repl-x64-p*
       (let ((v (sb-ext:posix-getenv "MODUS_X64_THREADS"))) (and v (string= v "1")))))
(defvar *x64-big-heap-p*
  (and *cl-repl-x64-p* *cl-repl-uefi-p*
       (let ((v (sb-ext:posix-getenv "MODUS_X64_BIG_HEAP"))) (and v (string= v "1")))))
;; MODUS_X64_DYN_HEAP=1 (with MODUS_X64_BIG_HEAP): the heap sized to the machine's RAM below
;; 4 GB instead of the fixed ~216 MB semispaces -- from 0x50000000 (above the core's RAM) as far
;; as the firmware's memory map has free RAM, the collector's metadata after it (boot-x64
;; *X64-DYN-HEAP*, boot-uefi-x64 EMIT-UEFI-DYN-HEAP-LAYOUT).  A machine with too little there
;; gets the fixed layout, and then no core restores (its heap base differs).
(defvar *x64-dyn-heap-p*
  (and *x64-big-heap-p*
       (let ((v (sb-ext:posix-getenv "MODUS_X64_DYN_HEAP"))) (and v (string= v "1")))))
(defvar *x64-dyn-heap-core-source* "
;; THE SIZED HEAP (MODUS_X64_DYN_HEAP) is ABOVE the core's RAM at %CORE-ADDR: a saved heap fits
;; when it leaves the collector's 1 MB margin, and the core the stub loaded (its size in the
;; loader's record at #x1B0F0) ends below the heap the restore copies into.  And a SAVE must not
;; write past from_start: the live heap is there.
(defun %core-heap-fits-p (from used)
  (and (<= used (- (%core-space-size) #x100000))
       (<= (+ (%core-addr) (mem-ref #x1B0F0 :u32)) from)))
(defun %core-write-all (fd addr len)
  (let ((dst (%gc-read64 fd)) (padded (logand (+ len 7) -8)))
    (when (> (+ dst padded) (%core-from-start))
      (error \"save-image: the core would run into the heap at from_start\"))
    (%core-copy-words dst addr len)
    (%gc-write64 fd (+ dst padded))
    len))
;; Where the heap went, from the stub's block at #x6F000 (boot-x64 *X64-DYN-LAYOUT-AT*):
;; (values sized-p semispace-bytes run-end).
(defun %x64-heap-layout ()
  (values (= (mem-ref #x6F060 :u32) 1) (%gc-read64 #x10000050) (%gc-read64 #x6F058)))
")
;; THE ATTESTED BUILDER'S LAYOUT (mvm/build-uefi-builder.lisp binds *X64-BUILDER-HEAP-P* T): it
;; a 2.7 GB SEV-SNP guest (stage 0, docs/snp-stage0.md), every address fixed, everything
;; identity-mapped (no firmware-page remap of the JIT arena).  That size, because q35 gives RAM in
;; one run from 0 only up to 2.75 GB (its MMCONFIG window is at 0xB0000000; with more, RAM below
;; 4 GB stops at 2 GB).  Until 2026-12-16 it was 1 GB (two 316 MB semispaces, a rented server's
;; size): five of the eight release artifacts ran out of heap or collected for two hours in it.
;; Physical:
;;   0x00100000..0x03000000  the image (the stub's copy; 47 MB at most)
;;   0x03000000..0x03200000  the static region (MAKE-STATIC-VECTOR: natrium's fixed memory;
;;                           every x64 CL image's, from *CL-REPL-RPI-CORE-SOURCE*)
;;   0x03200000..0x05C00000  unused (the input archive's slot until it moved above the heap)
;;   0x05C00000..0x09C00000  the JIT arena (64 MB; translate-x64 bumps through it)
;;   0x09C00000..0x0C000000  the stack (top 0x0C000000, 32 MB, its guard and IST below)
;;   0x0C000000..0x0C200000  shared under SNP: fw_cfg's buffer, the PSP's request pages, the GHCB
;;   0x0FD00000..0x10000000  handler frames and the I/O scratch pages (as every x64 image)
;;   0x10000000..0x9C000000  the heap: two ~1112 MB semispaces under a 16 MB guard
;;   0x9C000000..~0x9EA10000 the collector's metadata (page descriptors, start + kind bitmaps)
;;   0xA0000000..0xA8000000  the input archive (128 MB at most), copied in from fw_cfg and checked
;;                           against HOST_DATA by the image (lib/bare-build-host %AB-TAKE-INPUTS)
;;   0xA8000000..0xAF000000  shared under SNP: the results, for the host to read out of the guest's
;;                           memory once the PSP keys are gone (lib/bare-build-host %AB-PUBLISH)
;;   0xAF000000              the end of RAM (*X64-BUILDER-RAM-END*: the shim's, and QEMU's -m); below
;;                           0xB0000000, where q35 moves RAM above 4 GB
;; The image checks the map it was handed against this table before it builds
;; (lib/bare-build-host %AB-CHECK-MEMMAP).
(defvar *x64-builder-heap-p* nil)
;; ... and its image: the builder tooling, the RAM file system, the autorun (set by the head)
(defvar *x64-builder-image-p* nil)
(defun %x64-core-addr ()
  (cond (*x64-builder-heap-p* #xA0000000) (*x64-big-heap-p* #x38000000) (t #x20000000)))
(defun %x64-jit-arena-lo () (if *x64-builder-heap-p* #x05C00000 #x30000000))
(defun %x64-jit-arena-hi () (+ (%x64-jit-arena-lo) (if *x64-builder-heap-p* #x04000000 #x08000000)))
(defvar *x64-builder-heap-end* #x9C000000)
(defvar *x64-builder-results-base* #xA8000000)
(defvar *x64-builder-ram-end* #xAF000000)
(defvar *x64-builder-stack-top* #x0C000000)
;; :I386 — the bare-metal 32-bit x86 QEMU-pc image (mvm/build-i386-cl-repl.lisp).
;; Same thin-head contract as :X64, and the same console: translate-i386's bare
;; path already emits COM1 port I/O for the serial traps (#x0300 write, #x0301
;; read) whenever *I386-LINUX-MODE* is NIL, which is its default.  Networking
;; (MODUS_NET_BUILD=1) is the NE2000 ISA card: net/ne2000.lisp + the adapter
;; net/arch-i386-cl.lisp, run by the QEMU pipeline as on :X64.
(defvar *cl-repl-i386-p* (eq *cl-repl-platform* :i386))
;; Bare i386's native tier (mvm/jit-i386-native.lisp): ON by default since 2026-12-22, as
;; the CLI's is since 2026-11-24; MODUS_I386_JIT=0 builds it off.  Without it every runtime
;; DEFUN is interpreted -- a pea's SHA-256 check ran at ~2.7 ms per byte (20 min per 100 KB).
(defvar *cl-repl-i386-jit*
  (and *cl-repl-i386-p* (not (equal (sb-ext:posix-getenv "MODUS_I386_JIT") "0"))))
;; :ARM32 — the bare-metal ARMv7 QEMU-virt image (mvm/build-arm32-cl-repl.lisp).
;; Its boot stub (boot/boot-arm32-cl.lisp) maps the HOSTED arm32 address picture
;; onto virt's RAM with the MMU, and the translator runs bare traps over the
;; hosted layout (translate-arm32.lisp *ARM32-CL-BARE*).  Console: the PL011.
(defvar *cl-repl-arm32-p* (eq *cl-repl-platform* :arm32))
;; :MAC68K — a bare 68k Macintosh (mvm/build-mac68k-cl-repl.lisp): booted from
;; its own disk's boot blocks by the Mac ROM (boot/boot-mac68k.lisp), the hosted
;; 68k layout kept in RAM, the translator in *68K-MAC-MODE* (bare traps over the
;; hosted layout, arm32's shape).  Console: the ROM's serial driver.  Soft float:
;; the 68LC040 has no FPU.
;; :PPCMAC -- a bare PowerPC Macintosh (mvm/build-ppcmac-cl-repl.lisp): loaded
;; by Open Firmware from its own HFS disk (scripts/ppcmac-disk.lisp), the hosted
;; ppc32 layout kept under BATs (boot/boot-ppcmac.lisp), the translator in
;; *PPC-MAC-MODE* (Mac traps over the hosted layout, arm32's shape).  Console:
;; the ESCC's channel A.
(defvar *cl-repl-ppcmac-p* (eq *cl-repl-platform* :ppcmac))
(defvar *cl-repl-mac68k-p* (eq *cl-repl-platform* :mac68k))
;; The 32-bit images: 30-bit fixnums, 4-byte object headers.
(defvar *cl-repl-32-p* (or *cl-repl-i386-p* *cl-repl-arm32-p* *cl-repl-mac68k-p*
                           *cl-repl-ppcmac-p*))
(defvar *cl-repl-pc-p* (or *cl-repl-x64-p* *cl-repl-i386-p*)
  "T for the PC machines, 64- and 32-bit: no actor scheduler in the net image
   (the SSH server is ip.lisp's synchronous poll loop) and no USB NIC.")
;; A :U64 store is ONE 32-bit store on i386, so the net/SSH texts' 8-byte-stride
;; zero loops would clear half of each block there.  Rewrite them for i386 as
;; two :U32 stores; every other target's text is untouched.  (QEMU hands over
;; zeroed RAM, which is why a half-cleared block works there; hardware does not.)
(defun %replace-all (text old new)
  (let ((out (make-string-output-stream)) (start 0))
    (loop for at = (search old text :start2 start)
          do (write-string text out :start start :end (or at (length text)))
             (unless at (return))
             (write-string new out)
             (setq start (+ at (length old))))
    (get-output-stream-string out)))
(defun %pc32-zero-loops (text)
  (if (not (or *cl-repl-i386-p* *cl-repl-ppcmac-p*))
      text
      (%replace-all text "(setf (mem-ref (+ s (* i 8)) :u64) 0)"
                    "(progn (setf (mem-ref (+ s (* i 8)) :u32) 0) (setf (mem-ref (+ s (* i 8) 4) :u32) 0))")))
(defvar *cl-repl-arm32-virt-p*
  (and *cl-repl-arm32-p*
       (member (string-downcase (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "")) '("" "virt")
               :test #'string=)
       t)
  "T for bare arm32 on QEMU virt (MODUS_ARM32_BOARD unset or virt): PCI, and an E1000 for a
   network build (vessel kernel/net/arch-arm32-cl.lisp).")
(defvar *cl-repl-iphone-net-p*
  (and *cl-repl-arm32-p*
       (member (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") '("iphone3g" "iphone4")
               :test #'string-equal)
       (equal (sb-ext:posix-getenv "MODUS_NET_BUILD") "1")
       t)
  "T for a network build on the iPhone 3G or 4: the phone as a USB Ethernet adapter (CDC-ECM) on its
   dock cable, vessel kernel/iphone/iphone-usb.lisp.  The QEMU pipeline (its PCI step a no-op).")
(defvar *cl-repl-palm-net-p*
  (and *cl-repl-arm32-p*
       (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "palmte2")
       (equal (sb-ext:posix-getenv "MODUS_NET_BUILD") "1")
       t)
  "T for a network build on the Palm Tungsten|E2: Bluetooth PAN (BNEP) as the NIC, vessel
   kernel/palm/palm-net.lisp over kernel/palm/palm-bt.lisp.  The QEMU pipeline (its PCI step a
   no-op); the link is the desk's to bring up (PALM-NET-UP), so build it MODUS_NET_NOAUTO=1.")
(defvar *cl-repl-qemu-p* (or *cl-repl-virt-p* *cl-repl-x64-p* *cl-repl-i386-p* *cl-repl-arm32-virt-p*
                             *cl-repl-iphone-net-p* *cl-repl-palm-net-p*)
  "T for the QEMU machines (virt, pc, and pc on i386): user-mode net, a NIC
   brought up by E1000-PROBE (the E1000 over PCI, or on i386 the NE2000).")

;;; MVM infrastructure, loaded HERE rather than only by build-cli-common: the
;;; board's USB/PCI net stack is READ into the *CLI-BARE-METAL-NET-SOURCE* slot
;;; below, and a slot must be bound BEFORE build-cli-common is loaded.  That
;;; file's own load is guarded on (find-package "MODUS.MVM"), so it loads once.
(load (merge-pathnames "../lib/load-mvm.lisp"
                       (directory-namestring (truename *load-truename*))))

(format t "~%=== Building bare-metal ~A CL REPL image ===~%"
        (cond (*cl-repl-virt-p* "AArch64 QEMU-virt")
              (*cl-repl-x64-p*  "x86-64 QEMU-pc")
              (t "RPi 3B")))

;;; Source readers: READ-FILE-TEXT / MVM-TEXT come from lib/load-mvm.lisp,
;;; loaded just above.

;; net/ sources are read RAW (no package wrapper) — they are flat-namespace
;; bare-metal drivers and none of them declares a package.
(defun %rpi-net-text (rel)
  (let ((p (modus-source (concatenate 'string "net/" rel))))
    (modus.mvm::check-parses p)
    ;; Scoped like MVM-TEXT: a driver's own (in-package ...) (builder
    ;; packages step 3) must not leak into the next spliced file.
    (modus.mvm::%build-package-scoped-source
     (concatenate 'string (read-file-text p) (string #\Newline))
     (concatenate 'string "net/" rel))))

(defvar *pc-console-p*
  (let ((v (sb-ext:posix-getenv "MODUS_PC_CONSOLE")))
    (cond ((and v (string= v "0")) nil)
          ((and v (plusp (length v))) t)
          ;; default: the bare i386 image (a PC without a serial port -- a
          ;; T420 has none -- is its screen and keyboard), and the UEFI image
          ;; (the T420 boots it from USB), but not in SEV-SNP mode (the attested
          ;; builder), whose guest must not touch the PS/2 ports
          (*cl-repl-i386-p* t)
          (t (and *cl-repl-uefi-p*
                  (not (and (boundp 'modus.mvm::*x64-snp-mode*) modus.mvm::*x64-snp-mode*))))))
  "Bake net/pc-console.lisp into a bare x86 image: VGA text + (UEFI) GOP
   output, PS/2 keyboard input, beside COM1.  MODUS_PC_CONSOLE=1 / =0
   overrides the default (on for bare i386, and for UEFI unless SEV-SNP).")

(defparameter *pc-vbe-entry-points*
  '(vbe-init vbe-test-pattern vbe-fill vbe-on-p vbe-base vbe-pitch vbe-width vbe-height
    %vbe-edid-size %vbe-mode-list %vbe-mode-info %vbe-choose %pcbios-int %pcbios-out)
  "net/pc-vbe.lisp's entry points: their names, here in code, keep them through MODUS_SHAKE
   (which keeps every name the build scripts spell) until the image calls them itself.")

(defun %pc-console-text ()
  "net/pc-console.lisp with the data it reads: boot/boot-uefi-x64.lisp's 8x8
   font and PS/2 scancode tables, and whether a GOP framebuffer may be used
   (only a UEFI boot stub fills the #x1B000 words; under multiboot they are
   whatever RAM held)."
  (let ((bytes nil))
    (dolist (qw (symbol-value (find-symbol "*FONT-8X8-QWORDS*" :modus.mvm)))
      (dotimes (i 8) (push (ldb (byte 8 (* 8 i)) qw) bytes)))
    (assert (= (length bytes) 760))
    (format nil "~%(defun pcc-font-bytes () '~S)~%(defun pcc-scan-normal () '~S)~%(defun pcc-scan-shifted () '~S)~%(defun pcc-fb-enabled-p () ~A)~%~A~%"
            (nreverse bytes)
            (coerce (symbol-value (find-symbol "*PS2-SCANCODE-NORMAL*" :modus.mvm)) 'list)
            (coerce (symbol-value (find-symbol "*PS2-SCANCODE-SHIFTED*" :modus.mvm)) 'list)
            (if *cl-repl-uefi-p* "t" "nil")
            (concatenate 'string (%rpi-net-text "pc-console.lisp")
                         ;; bare i386: a VBE framebuffer, chosen in Lisp through the pcboot
                         ;; shim's PM_BIOS (net/pc-vbe.lisp); MODUS_PC_VBE=0 leaves it out
                         (if (and *cl-repl-i386-p*
                                  (not (equal (sb-ext:posix-getenv "MODUS_PC_VBE") "0")))
                             (%rpi-net-text "pc-vbe.lisp")
                             "")))))

(defun %mac-console-text ()
  "mac/mac-console.lisp (vessel) with the 8x8 font it draws in: the bare Mac's
   screen console.  Its keyboard is the translator's getc."
  (let ((bytes nil))
    (dolist (qw (symbol-value (find-symbol "*FONT-8X8-QWORDS*" :modus.mvm)))
      (dotimes (i 8) (push (ldb (byte 8 (* 8 i)) qw) bytes)))
    (format nil "~%(defun macc-font-bytes () '~S)~%~A~%"
            (nreverse bytes) (mvm-text "mac/mac-console.lisp"))))

(defparameter *psion-entry-points*
  '(psion-station-clock psion-blit-selftest psion-blit-bench psion-lcd-init psion-lcd-blit psion-set-time-from-rtc psion-rtc-seconds
    station-clock-app)
  "kernel/psion/psion-lcd.lisp's entry points, named here so MODUS_SHAKE keeps them: nothing in the
   image calls them, the REPL does.")

(defparameter *iphone-entry-points*
  '(iphone-station-clock iphone-lcd-init iphone-lcd-fill iphone-lcd-blit station-clock-app iphone-screen-geometry
    iphone-file %iphone-boot-payload %ip-out32 %ip-in32 iphone-touch-poll)
  "kernel/iphone/iphone-lcd.lisp's entry points, named here so MODUS_SHAKE keeps them.")

(defun %psion-board-p ()
  "The Psion board -- or MODUS_PSION_TEXT=1, which bakes the same text into another arm32 image
   (QEMU versatilepb boots in seconds) to test the clock's code without the screen."
  (and *cl-repl-arm32-p*
       (or (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "psion5mxp")
           (equal (sb-ext:posix-getenv "MODUS_PSION_TEXT") "1"))))

(defun %nokia-board-p ()
  (and *cl-repl-arm32-p*
       (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "nokia105")))

(defun %iphone-board-p ()
  (and *cl-repl-arm32-p*
       (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "iphone3g")))

(defun %iphone4-board-p ()
  (and *cl-repl-arm32-p*
       (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "iphone4")))

(defun %iphone-text ()
  "The iPhone 3G's screen (vessel kernel/iphone/iphone-lcd.lisp), glass's station clock, and the
   desk (kernel/iphone/iphone-desk.lisp), whose console seams replace serial-repl's."
  (format nil "~%~A~%~A~%~A~%~A~A~%~A~%~A~%" (mvm-text "iphone/iphone-screen.lisp")
          (mvm-text "iphone/iphone-lcd.lisp") (%glass-station-clock-text)
          (%font-bytes-defun "IPDESK-FONT-BYTES") (mvm-text "iphone/iphone-desk.lisp")
          (mvm-text "iphone/iphone-payload.lisp") (mvm-text "iphone/iphone-touch.lisp")))

(defun %kindle-board-p ()
  "Board kindle (a PW4) or its QEMU stand-in kindle-sabrelite."
  (and *cl-repl-arm32-p*
       (member (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") '("kindle" "kindle-kt3" "kindle-sabrelite")
               :test #'string-equal)))

(defun %kindle-text ()
  "The Kindle's bare desk (vessel kernel/kindle/): kindle-fb.lisp, glass's station clock with its
   GLASS: framebuffer calls made KDFB- ones, the two KFNT fonts as hex (MODUS_KINDLE_FONT and
   MODUS_KINDLE_BIG_FONT, made by vessel host/kindle/make-font.lisp -- vessel tools/kindle/build-bare.sh
   makes both and the image), kindle-draw.lisp, kindle-keys.lisp, kindle-epdc.lisp, kindle-usb.lisp,
   kindle-bare.lisp."
  (flet ((font-hex (var)
           (let ((path (sb-ext:posix-getenv var)))
             (unless (and path (plusp (length path)))
               (error "board kindle: ~A must name a KFNT font (vessel host/kindle/make-font.lisp)" var))
             (with-open-file (in path :element-type '(unsigned-byte 8))
               (let ((out (make-string (* 2 (file-length in)))))
                 (dotimes (i (file-length in) out)
                   (let ((b (read-byte in)))
                     (setf (char out (* 2 i)) (char "0123456789ABCDEF" (ash b -4))
                           (char out (1+ (* 2 i))) (char "0123456789ABCDEF" (logand b 15))))))))))
    (format nil "~%~A~%~A~%~A~%(defun kd-font-small-hex () ~S)~%(defun kd-font-big-hex () ~S)~%~A~%~A~%~A~%"
            ;; the board's facts the desk needs -- as boot/boot-arm32-cl.lisp's rows have them (this
            ;; text is made before that file is loaded): both boards' GIC CPU interface is the A9
            ;; MPCore's #x00A00100 (VA #x0EC00100, the MPCore page mapped at #x0EC00000); only the
            ;; PW4 has the SNVS RTC (the sabrelite faults on it)
            (format nil "(defconstant +kb-gicc+ #x0EC00100 \"The GIC's CPU interface (the board's :GICC).\")~%~
                         (defconstant +kb-snvs-p+ ~S \"T where the SNVS RTC is there to read.\")~%~
                         (defconstant +kb-usb-p+ ~S \"T on the simulator: touch and keys are USB devices.\")~%~
                         (defconstant +kb-w+ ~D \"The panel's width, pixels.\")~%~
                         (defconstant +kb-h+ ~D \"... its height.\")~%~
                         (defconstant +kb-stride+ ~D \"... and the frame's row, bytes.\")~%"
                    (member (sb-ext:posix-getenv "MODUS_ARM32_BOARD") '("kindle" "kindle-kt3") :test #'string-equal)
                    (string-equal (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "kindle-sabrelite")
                    (first (%kindle-panel)) (second (%kindle-panel)) (third (%kindle-panel)))
            (mvm-text "kindle/kindle-fb.lisp")
            (%kindle-glass-clock-text)
            (font-hex "MODUS_KINDLE_FONT") (font-hex "MODUS_KINDLE_BIG_FONT")
            (mvm-text "kindle/kindle-draw.lisp")
            (concatenate 'string (mvm-text "kindle/kindle-keys.lisp") (string #\Newline)
                         (mvm-text "kindle/kindle-epdc.lisp") (string #\Newline)
                         (mvm-text "kindle/kindle-usb.lisp"))
            (mvm-text "kindle/kindle-bare.lisp"))))

(defun %kindle-panel ()
  "(WIDTH HEIGHT STRIDE) of the board's panel: the PW4's 1072 x 1448 or the KT3's 600 x 800 (rows to
   32 pixels).  The simulator, kindle-sabrelite, takes MODUS_KINDLE_PANEL (pw4 or kt3; default kt3)."
  (let* ((board (string-downcase (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "")))
         (panel (cond ((string= board "kindle") "pw4")
                      ((string= board "kindle-kt3") "kt3")
                      (t (string-downcase (or (sb-ext:posix-getenv "MODUS_KINDLE_PANEL") "kt3"))))))
    (cond ((string= panel "pw4") '(1072 1448 1088))
          ((string= panel "kt3") '(600 800 608))
          (t (error "MODUS_KINDLE_PANEL=~A: pw4 or kt3" panel)))))

(defun %kindle-glass-clock-text ()
  "glass's station clock with KDFB- for GLASS: (the prefix kindle-fb.lisp defines)."
  (let ((text (%glass-station-clock-text)))
    (loop for i = (search "psfb-" text) while i
          do (setf text (concatenate 'string (subseq text 0 i) "kdfb-" (subseq text (+ i 5)))))
    text))
(defun %iphone4-text ()
  "The iPhone 4's screen (vessel kernel/iphone4/iphone4-screen.lisp) under the 3G's blit and
   glass's station clock (kernel/iphone/iphone-lcd.lisp), and the boot payload that brings
   glass.wm (kernel/iphone/iphone-payload.lisp)."
  (format nil "~%~A~%~A~%~A~%~A~%~A~%" (mvm-text "iphone4/iphone4-screen.lisp")
          (mvm-text "iphone/iphone-lcd.lisp") (%glass-station-clock-text)
          (mvm-text "iphone/iphone-payload.lisp") (mvm-text "iphone/iphone-touch.lisp")))

(defun %palm-board-p ()
  "Board palmte2: the Palm Tungsten|E2 (a PXA255; QEMU's tosa its stand-in)."
  (and *cl-repl-arm32-p*
       (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "palmte2")))

(defun %palm-desk-p ()
  "Board palmte2 with its desk (vessel kernel/palm/palm-desk.lisp): MODUS_PALM_FONT and
   MODUS_PALM_BIG_FONT name its two KFNT fonts (vessel host/kindle/make-font.lisp; vessel
   tools/palm/build-desk.sh makes both and the image).  Without them, the station clock alone."
  (and (%palm-board-p)
       (plusp (length (or (sb-ext:posix-getenv "MODUS_PALM_FONT") "")))))

(defun %file-hex (path)
  "The bytes of the file at PATH as a string of hex digits, two a byte."
  (with-open-file (in path :element-type '(unsigned-byte 8))
    (let ((out (make-string (* 2 (file-length in)))))
      (dotimes (i (file-length in) out)
        (let ((b (read-byte in)))
          (setf (char out (* 2 i)) (char "0123456789ABCDEF" (ash b -4))
                (char out (1+ (* 2 i))) (char "0123456789ABCDEF" (logand b 15))))))))

(defun %palm-text ()
  "The Tungsten|E2's screen (vessel kernel/palm/palm-screen.lisp: the PXA LCD controller, 320 x 320,
   16 bits a pixel), its blit and glass's station clock (kernel/palm/palm-lcd.lisp), and the iPhones'
   boot payload, which brings glass.wm (kernel/iphone/iphone-payload.lisp); with the desk
   (%PALM-DESK-P), the buttons and the pen (kernel/palm/palm-input.lisp), the SD card's MODUS.DAT
   (kernel/palm/palm-sd.lisp), the card as a USB disk (kernel/palm/palm-usb.lisp), the Bluetooth radio's UART
   (kernel/palm/palm-bt.lisp), sleep (kernel/palm/palm-sleep.lisp), handwriting
   (kernel/palm/palm-ink.lisp), the fonts, and the desk, whose console seams replace serial-repl's (this text is spliced after it)."
  (format nil "~%~A~%~A~%~A~%~A~%~A" (mvm-text "palm/palm-screen.lisp")
          (mvm-text "palm/palm-lcd.lisp") (%glass-station-clock-text)
          (mvm-text "iphone/iphone-payload.lisp")
          (if (%palm-desk-p)
              (format nil "~A~%~A~%~A~%~A~%~A~%~A~%(defun pd-font-hex () ~S)~%(defun pd-big-font-hex () ~S)~%~A~%"
                      (mvm-text "palm/palm-input.lisp") (mvm-text "palm/palm-sd.lisp")
                      (mvm-text "palm/palm-usb.lisp") (mvm-text "palm/palm-bt.lisp")
                      (mvm-text "palm/palm-sleep.lisp") (mvm-text "palm/palm-ink.lisp")
                      (%file-hex (sb-ext:posix-getenv "MODUS_PALM_FONT"))
                      (%file-hex (or (sb-ext:posix-getenv "MODUS_PALM_BIG_FONT")
                                     (error "board palmte2: MODUS_PALM_BIG_FONT must name a KFNT font")))
                      (mvm-text "palm/palm-desk.lisp"))
              "")))

(defun %glass-station-clock-text ()
  "glass's railway station clock (glass/src/station-clock.lisp, MODUS_GLASS_DIR or the sibling
   checkout), its IN-PACKAGE dropped and its GLASS: framebuffer calls made PSFB- ones (the board's
   shims: vessel kernel/psion/psion-lcd.lisp, kernel/nokia/nokia-lcd.lisp)."
  (let* ((glass (or (let ((v (sb-ext:posix-getenv "MODUS_GLASS_DIR"))) (and v (plusp (length v)) v))
                    (namestring (merge-pathnames "../glass/" *modus-base*))))
         (clock (read-file-text (concatenate 'string glass
                                             (if (char= (char glass (1- (length glass))) #\/) "" "/")
                                             "src/station-clock.lisp")))
         (out (make-string-output-stream)))
    (with-input-from-string (s clock)
      (loop for line = (read-line s nil) while line
            unless (search "(in-package" line)
              do (write-line (let ((l line))
                               (loop for i = (search "glass:" l) while i
                                     do (setf l (concatenate 'string (subseq l 0 i) "psfb-"
                                                             (subseq l (+ i 6)))))
                               l)
                             out)))
    (get-output-stream-string out)))

(defun %font-bytes-defun (name)
  "(defun NAME () '(...)): the 8x8 font (boot/boot-uefi-x64.lisp's) as 760 row bytes."
  (let ((bytes nil))
    (dolist (qw (symbol-value (find-symbol "*FONT-8X8-QWORDS*" :modus.mvm)))
      (dotimes (i 8) (push (ldb (byte 8 (* 8 i)) qw) bytes)))
    (format nil "~%(defun ~A () '~S)~%" name (nreverse bytes))))

(defun %nokia-t9-text ()
  "T9's dictionary for the Nokia desk (vessel kernel/nokia/nokia-desk.lisp %T9-CANDIDATES), ranked
   here so the image need not: one \"DIGITS NAME\" line a word -- +T9-COMMON+ (read off the desk's
   source) in its order, then the host's COMMON-LISP external symbols by length and name -- with
   the desk's key map (letters by the phone's keys, digits as themselves, - + * / ' \" = < > . on 1).
   The image's own DO-EXTERNAL-SYMBOLS is the runtime's, which kernel code may not call."
  (let* ((src (mvm-text "nokia/nokia-desk.lisp"))
         (at (search "(defparameter +t9-common+" src))
         (common (eval (third (read-from-string src t nil :start at))))
         (letters "22233344455566677778889999") (punct "-+*/'\"=<>.")
         (seen (make-hash-table :test 'equal)) (out (make-string-output-stream)))
    (flet ((digits (name)
             (let ((d (make-string (length name))))
               (dotimes (i (length name) d)
                 (let ((c (char name i)))
                   (setf (char d i)
                         (cond ((char<= #\a c #\z) (char letters (- (char-code c) 97)))
                               ((char<= #\0 c #\9) c)
                               ((find c punct) #\1)
                               (t (return nil)))))))))
      (dolist (name (append common
                            (stable-sort (let ((l '()))
                                           (do-external-symbols (s "COMMON-LISP")
                                             (push (string-downcase (symbol-name s)) l))
                                           (sort l #'string<))
                                         #'< :key #'length)))
        (let ((d (digits name)))
          (when (and d (plusp (length d)) (not (gethash name seen)))
            (setf (gethash name seen) t)
            (format out "~A ~A~%" d name)))))
    (get-output-stream-string out)))

(defun %nokia-text ()
  "The Nokia 105's screen and RTC (vessel kernel/nokia/nokia-lcd.lisp), glass's station clock, and
   the desk (kernel/nokia/nokia-desk.lisp), whose console seams replace serial-repl's."
  (format nil "~%~A~%~A~%~A~%~A~%~A" (mvm-text "nokia/nokia-lcd.lisp") (mvm-text "nokia/nokia-cold.lisp")
          (%glass-station-clock-text)
          (format nil "~A~%(defun nkdesk-t9-text () ~S)~%"
                  (%font-bytes-defun "nkdesk-font-bytes")
                  (%nokia-t9-text))
          (mvm-text "nokia/nokia-desk.lisp")))

(defun %psion-text ()
  "The Psion 5mx's screen (vessel kernel/psion/psion-lcd.lisp) and glass's railway station clock
   (glass/src/station-clock.lisp, MODUS_GLASS_DIR or the sibling checkout) on it: the clock's
   IN-PACKAGE dropped and its GLASS: framebuffer calls made the module's PSFB- ones."
  (let* ((glass (or (let ((v (sb-ext:posix-getenv "MODUS_GLASS_DIR"))) (and v (plusp (length v)) v))
                    (namestring (merge-pathnames "../glass/" *modus-base*))))
         (clock (read-file-text (concatenate 'string glass
                                             (if (char= (char glass (1- (length glass))) #\/) "" "/")
                                             "src/station-clock.lisp")))
         (out (make-string-output-stream)))
    (with-input-from-string (s clock)
      (loop for line = (read-line s nil) while line
            unless (search "(in-package" line)
              do (write-line (let ((l line))
                               (loop for i = (search "glass:" l) while i
                                     do (setf l (concatenate 'string (subseq l 0 i) "psfb-"
                                                             (subseq l (+ i 6)))))
                               l)
                             out)))
    (format nil "~%~A~%~A~%~A"
            (mvm-text "psion/psion-lcd.lisp") (get-output-stream-string out)
            ;; the desk (psion/psion-desk.lisp): only on the board itself -- its console seams
            ;; draw on the LCD, which a MODUS_PSION_TEXT test image on QEMU does not have
            (if (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "psion5mxp")
                (let ((bytes nil))
                  (dolist (qw (symbol-value (find-symbol "*FONT-8X8-QWORDS*" :modus.mvm)))
                    (dotimes (i 8) (push (ldb (byte 8 (* 8 i)) qw) bytes)))
                  (format nil "~%(defun psdesk-font-bytes () '~S)~%~A~%"
                          (nreverse bytes) (mvm-text "psion/psion-desk.lisp")))
                ""))))

(defun %rpi-hcon-font-text ()
  "HCON-FONT-BYTES for net/hdmi-console.lisp: boot/boot-uefi-x64.lisp's 8x8
   font (95 glyphs, one little-endian qword each), as 760 row bytes."
  (let ((bytes nil))
    (dolist (qw (symbol-value (find-symbol "*FONT-8X8-QWORDS*" :modus.mvm)))
      (dotimes (i 8) (push (ldb (byte 8 (* 8 i)) qw) bytes)))
    (assert (= (length bytes) 760))
    (format nil "(defun hcon-font-bytes () '~S)" (nreverse bytes))))

;;; ============================================================
;;; ARCH SLOTS — bare-metal AArch64 (BCM2837 / BCM2710A1)
;;; ============================================================

;; :I386 is its own arch here, not :AARCH64.  It used to inherit :AARCH64, so
;; (machine-type) answered "aarch64" and %JIT-BOOT-INIT carried aarch64's
;; layout co-init (*conv-relative*, *a64-x18-base*) into a 32-bit x86 image.
(defvar *cli-arch* (cond (*cl-repl-x64-p* :x64) (*cl-repl-i386-p* :i386)
                         (*cl-repl-arm32-p* :arm32) (*cl-repl-mac68k-p* :68k)
                         (*cl-repl-ppcmac-p* :ppc32)
                         (t :aarch64)))
(defvar *cli-soft-float*
  (or *cl-repl-mac68k-p*
      ;; bare arm32 on a pre-ARMv7 board -- an ARM926 or the Psion's ARM710T, neither
      ;; with a VFP: MODUS_ARM32_BOARD, boot/boot-arm32-cl.lisp's *ARM32-CL-BOARDS*
      ;; (every :V7 NIL row belongs here: a hard-float image's first float op is an
      ;; undefined instruction there -- the Psion died in INIT-SINGLE-FLOAT-EPSILON);
      ;; MODUS_ARM32_SOFT_FLOAT=1 on any
      (and *cl-repl-arm32-p*
           (or (member (string-downcase (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") ""))
                       '("versatilepb" "psion5mxp" "nokia105" "palmte2") :test #'string=)
               (equal (sb-ext:posix-getenv "MODUS_ARM32_SOFT_FLOAT") "1")))
      ;; i386 on an FPU-less 486SX / 386 (build-i386-cli's MODUS_I386_SOFT_FLOAT)
      (and *cl-repl-i386-p*
           (let ((v (sb-ext:posix-getenv "MODUS_I386_SOFT_FLOAT")))
             (and v (plusp (length v)) (not (string= v "0")))))))

;;; BARE-METAL SEAM.  No OS: no Linux syscalls, no fds, no argv, no
;;; cli-toplevel.  The tarball pipeline is kept (untar -> parse .asd ->
;;; topo-sort -> eval), because this image fetches a library over its OWN
;;; USB/CDC stack and installs it in RAM — and because %IT-EVAL-SOURCE, which
;;; that file defines, is what the shared kernel-main's :GENERA and ASDF
;;; installers evaluate their surfaces with.
(defvar *cli-bare-metal* t)
(defvar *cli-bare-metal-tarball* t)

;;; Runtime JIT: ON (flipped 2026-08-24).  The mmap obstacle is gone:
;;; translate-aarch64's trap #x0531 now has a BARE-METAL branch that
;;; bump-allocates exec pages from the reserved region [0x09000000,
;;; 0x0D000000) (Normal-WB, no PXN — already executable; bump word at
;;; 0x08FFFFF0 with a range-check init because real DRAM is not zeroed),
;;; and #x0534 (munmap) is a bare-metal no-op.  Traps #x0532 (BLR) and
;;; #x0533 (DC CVAU / IC IVAU / ISB) were always pure-CPU and work as-is.
;;; This image inherits build-cli-common's ARCH-DISPATCHED aarch64
;;; translator block; the Linux co-init is overridden below
;;; (*rpi-jit-coinit-override*) so runtime-emitted traps use the
;;; bare-metal paths (mini-UART serial, bump-allocator pages).
;;;
;;; DIVERGENCE 1 — :VIRT BUILDS WITH THE JIT OFF, and the reason is an ADDRESS,
;;; not a policy.  translate-aarch64.lisp's bare-metal trap #x0531 HARDCODES the
;;; exec-page region [0x14000000, 0x18000000) and its bump word at 0x13FFFFF0.
;;; On the Pi those are plain identity-mapped DRAM.  Under boot-aarch64.lisp's
;;; fixpoint page tables they are NOT: L2[128..511] map VA 0x10000000-0x3FFFFFFF
;;; as IDENTITY DEVICE memory (the QEMU virt 32-bit PCI MMIO window), so every
;;; JIT page would be written into unbacked MMIO — stores dropped, reads 0, and
;;; the first %jit-call branches into a page of 0x00000000 (UDF).
;;;
;;; RESOLVED 2026-08-30.  translate-aarch64.lisp now takes the region from
;;; (%jit-exec-bump) / (%jit-exec-lo) / (%jit-exec-hi) — DEFUNS, because that
;;; file is baked into the image and a defvar initform would read NIL in-image
;;; (Limitation #7, the #226/#282 shape).  :virt overrides them below with a
;;; real DRAM window, so :virt now builds JIT-ON like the Pi.
;;;
;;; FLIPPED ON, THEN REVERTED 2026-08-30 — the parameterisation below is right
;;; and stays, but turning :virt JIT-ON REGRESSED the image and the region is
;;; not the whole story.  Measured, same tree, only *jit-on* differing:
;;;   JIT OFF: 0 read errors, install completes, cabinet-mount succeeds.
;;;   JIT ON : 6 read errors across SIX files (genera-compat, pagetree/node,
;;;            pagetree/btree, cabinet/packages, cabinet/codec, cabinet/fs)
;;;            with READER-ERROR *and* TYPE-ERROR, a flood of PROGRAM-ERRORs,
;;;            and the run never reaches E1000:OK.
;;; Note the conditions DIFFER from the FP bug's uniform PROGRAM-ERROR, and the
;;; damage is spread across unrelated files — this is not the same defect.
;;; THE REGION IS NOT THE SUSPECT — checked, don't re-chase it.  boot-aarch64
;;; fills L2[0..255] with `(0x40000000 + i*0x200000) | 0x701`: bit0 valid,
;;; SH=inner-shareable, AF set, and NEITHER PXN (53) NOR UXN (54) — so the
;;; window is executable.  The read-only pass ORs AP[2] into L2[0..20] only,
;;; i.e. VA 0..0x02A00000; 0x04000000 is L2[32], well clear of it.  So the
;;; chosen window is writable AND executable, as intended.
;;; That points at the aa64 JIT itself miscompiling on bare metal rather than
;;; at the memory map — consistent with the spread of READER/TYPE errors across
;;; unrelated files.  Next step is a differential: JIT-translate a handful of
;;; forms in-image and compare against mvm-interpret, the way the x64 jitdiff
;;; harness did, rather than another whole-image boot.
;;; Keeping :virt interpret-only for now: correct, just slower.  The Pi/JIT
;;; parity gap this leaves is REAL and still owed before a hardware run.
;;;
;;; ROOT-CAUSED 2026-08-31 — it was NOT "the aa64 JIT miscompiling".  Not ONE
;;; form ever reached native code; the census on a full JIT-ON virt boot read
;;; *jit-native-count* = 0, *jit-fallback-count* = 263, and every R-* reason
;;; counter 0.  The 263 were all *jit-cv-reject* = 261 (+2 non-const forms):
;;; %JIT-CONSTVEC-COVERS-P rejecting every page, because mvm-eval.lisp published
;;; the JIT constant vector at x64's root #x10000F00 while the aarch64 back-end
;;; reads and roots #x10000FD0.  Unrooted, the word went stale at the first
;;; collection — and %JIT-SYNC-CONSTVEC kept ASETting into that recycled
;;; address, which is exactly the "READER-ERROR and TYPE-ERROR spread across six
;;; unrelated files" above: wild heap writes from a JIT that never ran a single
;;; instruction.  Two fixes: the per-target root (mvm-eval.lisp
;;; %JIT-CONSTVEC-ROOT) and the HOST-side exec window (further down this file,
;;; next to the fixpoint-nil-value block) — the image-side %jit-exec-* override
;;; alone left the BAKED %mmap-exec-page pointing at the Pi window, which on
;;; virt is unbacked PCI MMIO.
;;;
;;; MODUS_VIRT_JIT=0 forces :virt back to interpret-only for triage/bisect;
;;; MODUS_VIRT_JIT=1 is the default and matches :rpi.
(defvar *jit-on*
  (cond
    ;; :I386 — there is no i386 JIT at all, so this is not a default, it is the
    ;; only option.  Stated as its own arm rather than falling through.
    (*cl-repl-i386-p* nil)
    ;; :ARM32 — no in-image JIT on 32-bit ARM either (build-cli-common).
    (*cl-repl-arm32-p* nil)
    ;; :MAC68K — no 68k JIT.
    (*cl-repl-mac68k-p* nil)
    ;; :PPCMAC — no PowerPC JIT.
    (*cl-repl-ppcmac-p* nil)
    ;; :X64 bare metal: JIT OFF by default (translate-x64's exec pages come
    ;; from mmap(2) in linux mode; the bare-metal bump allocator the aarch64
    ;; arm has is not ported yet).  MODUS_X64_JIT=1 opts in for the port work.
    (*cl-repl-x64-p*
     (let ((v (sb-ext:posix-getenv "MODUS_X64_JIT")))
       (and v (string= v "1"))))
    ;; :RPI — JIT on by default; MODUS_RPI_JIT=0 builds it OFF.  The knob
    ;; exists because the aarch64 JIT early-binds `#'NAME' (compile-function-ref
    ;; -> :li-func, resolved once when the page is built), so a name CLOS later
    ;; redefines -- every generic function -- leaves the page holding a stale
    ;; object.  That is what blocks ql:quickload: QL-DIST::ENABLED-DISTS calls
    ;; (funcall #'enabledp d) and gets the pre-CLOS gf stub.  Measured on a
    ;; native Pi 5 2026-09-04: JIT ON dies in FIND-SYSTEM; JIT OFF completes
    ;; `ql:quickload :alexandria' in 613 s with flatten/curry correct.
    ((not *cl-repl-virt-p*)
     (let ((v (sb-ext:posix-getenv "MODUS_RPI_JIT")))
       (not (and v (string= v "0")))))
    (t (let ((v (sb-ext:posix-getenv "MODUS_VIRT_JIT")))
         (not (and v (string= v "0")))))))

;;; MODUS_YIELD_NOP=1 — translate the YIELD opcode as NOP instead of SEV+WFE.
;;; YIELD sits at EVERY compiled loop back-edge, including mvm-interpret's own
;;; dispatch loop, so on aa64 every interpreted bytecode op pays one SEV+WFE.
;;; x64 bare metal uses a cheap flag-check and x64 Linux a NOP for the same
;;; opcode; QEMU raspi3b already runs NOP (*aarch64-yield-nop* docstring).
;;; A/B measurement knob first; if the WFE is the measured wall, the non-actor
;;; CL images should default to NOP.
(let ((v (sb-ext:posix-getenv "MODUS_YIELD_NOP")))
  (when (and v (string= v "1"))
    (setq modus.mvm::*aarch64-yield-nop* t)))

;;; :VIRT JIT exec window.  From the build's own memory map: image ends
;;; 0x03933480 and the GC bitmaps start 0x05000000, so [0x04000000,0x05000000)
;;; is 16 MB of unused Normal-WB DRAM inside the VA 0-0FFFFFFF window, clear of
;;; the stack (grows down from 0x08000000) and the heap (0x09000000+).  The bump
;;; word sits just below the region.  Bare-metal DRAM is not zeroed, so the
;;; allocator's own range check re-initialises a garbage bump pointer to base —
;;; see the #x0531 arm.
(defvar *cl-repl-jit-region-source*
  (cond (*cl-repl-virt-p*
         "
(defun %jit-exec-bump () 67108848)
(defun %jit-exec-lo   () 67108864)
(defun %jit-exec-hi   () 83886080)
")
        ;; bare x64 with the JIT: translate-x64's #x0531 bare arm bumps the word at
        ;; 0x10000FB8 through [#x30000000, #x38000000) (%X64-BARE-JIT-LO / -HI), and the
        ;; arena bookkeeping (%CORE-JIT-ARENA-*, %JIT-DATA-PAGE, %JIT-ARENA-ROOM-P) must
        ;; see the same region
        ((and *cl-repl-x64-p* *jit-on*)
         (format nil "
(defun %jit-exec-bump () 268439480)
(defun %jit-exec-lo   () ~D)
(defun %jit-exec-hi   () ~D)
" (%x64-jit-arena-lo) (%x64-jit-arena-hi)))
        (t "")))

;;; ------------------------------------------------------------
;;; BRING-UP CULLS (#209 rung 4).  Chain-loading a 20MB image over a 9600-baud
;;; mini-UART takes ~5.6 hours, so the bring-up image can drop payload the bare
;;; Pi does not need YET.  Both default OFF.
;;;
;;;   (the embedded self-source blob is out by default now -- mvm/cross.lisp
;;;   *EMBED-SOURCE-BLOB*; MODUS_SOURCE_BLOB=1 keeps it, MODUS_RPI_NO_BLOB is accepted)
;;;   MODUS_RPI_NO_TEST_AUX=1  drop mvm/ansi-test-aux.lisp (the ANSI-test
;;;                          helpers).  Not measured: the boot calls
;;;                          %INIT-STANDARD-CHARS, which lives there.
(defun %rpi-cull-p (var)
  (let ((v (sb-ext:posix-getenv var)))
    (and v (plusp (length v)) (not (string= v "0")))))
(defvar *rpi-source-blob* (%rpi-cull-p "MODUS_SOURCE_BLOB"))
(defvar *cli-omit-ansi-test-aux*
  (or (%rpi-cull-p "MODUS_RPI_NO_TEST_AUX")
      ;; the Mac runs no ANSI tests (MODUS_MAC68K_TEST_AUX=1 keeps them)
      (and *cl-repl-mac68k-p* (not (%rpi-cull-p "MODUS_MAC68K_TEST_AUX")))))
(when *rpi-source-blob*
  (setf modus.mvm::*embed-source-blob* t)
  (format t "~&;; MODUS_SOURCE_BLOB: embedded source blob kept~%"))
(when *cli-omit-ansi-test-aux*
  (format t "~&;; CULL: mvm/ansi-test-aux.lisp DROPPED~%"))

;;; ARCH SLOT: `halt', and deliberately NOT `sys-exit'.
;;;
;;; SYS-EXIT is a COMPILER SPECIAL FORM, not a function call: compiler.lisp's
;;; dispatch sends it to compile-sys-exit, filed under "--- Linux Syscalls ---",
;;; which unconditionally emits TRAP #x0500 -> a literal SVC.  Bare metal has no
;;; OS to service that, so it raises a synchronous exception.  Measured:
;;;   !!FAULT E0000000056000500 L000000000325cd4c      (ESR EC=0x15 = SVC)
;;; and the emitted sequence  mov x0,x26 / mov x0,#0 / svc #0x500  was read back
;;; out of RAM through the QEMU gdbstub and found byte-identical in the image
;;; FILE (file offset = vaddr - #x80000) — i.e. BAKED IN, not corruption.
;;;
;;; The (defun sys-exit (code) ... (halt)) below does NOT protect us: the
;;; compiler intrinsifies the NAME, so that defun is dead code.  A build CANNOT
;;; override a compiler special form by defining a function of the same name.
;;; See task #269 — the other bare-metal builds have the same live bug, and
;;; build-aarch64/build-x64 are ANSI gate runners where sys-exit is how the run
;;; TERMINATES, so do NOT blanket-replace them.
;;;
;;; KEEP THIS COMMENT OUTSIDE THE SOURCE STRING.  Text inside the strings in this
;;; file is COMPILED INTO THE IMAGE; adding a comment there changed the emitted
;;; image from offset #x89 onward (GENERIC-MULTIPLY's code included), which
;;; destroys any ability to attribute a behaviour change to a one-form edit.
(defvar *cli-arch-syscall-source*
  (if *cl-repl-x64-p*
      "
;; BARE METAL x86-64: HLT in a loop — wakes on any IRQ and halts again.
(defun halt ()
  (loop (hlt)))
(defun sys-exit (code)
  (let ((c code)) c)
  (halt))
"
      "
;; BARE METAL: no process model.  WFI in a loop (TRAP #x0304 = WFI on
;; AArch64) wakes on any IRQ and immediately WFIs again — effectively idle.
;; The x64 sibling uses (loop (hlt)); this is the same shape on ARM.
(defun halt ()
  (loop (trap #x0304)))
(defun sys-exit (code)
  (let ((c code)) c)
  (halt))
"))

;; BOOT SQUARES, x64: the stub's (boot-uefi-x64.lisp EMIT-UEFI-SQUARE) go on here in green,
;; at columns 13 and up, so a machine with no console and no serial port (a Mac) shows how far
;; it got: 13 the first Lisp, 14 the core restored, 15 the restart hook next.  Source text for the
;; prologue and the restore below; "" on other targets.
(defun %x64-boot-square-src (idx)
  (if (and *cl-repl-x64-p*
           (not (and (boundp 'modus.mvm::*x64-snp-mode*) modus.mvm::*x64-snp-mode*)))
      (format nil "    (when (= (mem-ref #x1B020 :u32) 1)
      (let* ((pitch (* 4 (mem-ref #x1B008 :u32)))
             (b (+ (mem-ref #x1B000 :u64) (* 8 pitch) (* 4 (+ 8 (* 20 ~D))))))
        (dotimes (y 14) (dotimes (x 14) (setf (mem-ref (+ b (* y pitch) (* 4 x)) :u32) #x00FF00)))))
" idx)
      ""))

;;; ARCH SLOT: baked ahead of kernel-main.  The hosted CLIs put their JIT/argv
;;; probe apparatus here; a bare board puts its console and its collector's
;;; bitmap reservation, both of which kernel-main calls.
(defvar *cli-arch-probe-source*
  (concatenate 'string
    (string #\Newline)
    ;; The serial REPL itself: CL reader + EVAL(=mvm-eval) + CL printer over the
    ;; UART.  This is the bare-metal counterpart of lib/cli-toplevel.lisp, which
    ;; the hosted payload supplies and *CLI-BARE-METAL* omits.
    (mvm-text "lib/serial-repl.lisp")
    ;; Single-threaded answers to the SB-THREAD shim's primitives (the shim is
    ;; boot-evaluated here too; net/hosted-sync.lisp is hosted-only).
    (mvm-text "net/bare-sync.lisp")
    ;; The message log (kmsg / kmsg-dump): a ring per core, appends that never
    ;; allocate.  An image keeps one where its board names a region below.
    (mvm-text "lib/bare-log.lisp")
    ;; i386: SLEEP on the clock the image has (the PIT's ticks, translate-i386
    ;; *I386-PIT-CLOCK*) -- bare-sync's %SLEEP-MS is a busy loop sized for one
    ;; board, which a 486 and a modern PC are not.  The PowerPC Mac's clock is
    ;; the timebase (translate-ppc's #x0310/#x0311), the same contract.
    (if (or *cl-repl-i386-p* *cl-repl-ppcmac-p*)
        "
(defun %sleep-ms (ms)
  (let ((end (+ (rdtsc) (ceiling (* (max ms 0) (cntfrq)) 1000))))
    (loop (when (>= (rdtsc) end) (return nil))))
  nil)
(defun %monotonic-ns ()
  (floor (* (rdtsc) 1000000000) (cntfrq)))
;; net/bare-sync.lisp's mutex arena: 32 KB of low RAM nothing else uses (the pcboot shim and
;; MODUS.COM keep to segments #x1000-#x4000 and #x7000; the stub to #x8000-#x8300, #x1B000-
;; #x2AFFF and #x90000), identity-mapped by the stub: 511 cells.  The prologue zeroes its
;; count on every boot, a restored core's included (the arena is not in the core).
(declaim (overridable %bare-sync-arena))
(defun %bare-sync-arena () (values #x50000 #x58000))
;; ... and its cells are handed out round-robin, never exhausted.  bare-sync never reclaims a
;; cell, and a desk makes framebuffers (two mutexes each) as windows open, so a fixed pool
;; would run out mid-session.  With one thread a mutex is a flag store and nothing waits, so
;; two objects sharing a cell cannot block each other.  A cell is zeroed on its first use only.
(declaim (overridable %sync-cell))
(defun %sync-cell ()
  (let* ((n (mem-ref #x50000 :u32))
         (a (+ #x50000 64 (* (mod n 511) 64))))
    (when (< n 511) (dotimes (i 8) (%gc-write64 (+ a (* i 8)) 0)))
    (setf (mem-ref #x50000 :u32) (+ n 1))
    a))
"
        "")
    ;; bare arm32: SLEEP on the board's clock too (traps #x0310 / #x0311: the
    ;; generic timer on virt, the SP804 on versatilepb) -- the busy loop was
    ;; sized for another board: (sleep 2) returned after ~0.4 s.  Its mutex arena
    ;; is the hosted image's, in the low block (i386's at #x50000 is inside the arm32 image), so
    ;; a saved core carries it.  Without one a library's DEFVAR of a lock failed and left the
    ;; variable unbound (natrium's *POOL-LOCK*).
    (if *cl-repl-arm32-p*
        "
(defun %sleep-ms (ms)
  (let ((end (+ (rdtsc) (ceiling (* (max ms 0) (cntfrq)) 1000))))
    (loop (when (>= (rdtsc) end) (return nil))))
  nil)
(defun %monotonic-ns ()
  (floor (* (rdtsc) 1000000000) (cntfrq)))
(declaim (overridable %bare-sync-arena))
(defun %bare-sync-arena () (values #x10022000 #x10028000))
;; round-robin, as the PC's: with one thread two mutexes sharing a cell cannot block each other
(declaim (overridable %sync-cell))
(defun %sync-cell ()
  (let* ((n (mem-ref #x10022000 :u32))
         (a (+ #x10022000 64 (* (mod n 383) 64))))
    (when (< n 383) (dotimes (i 8) (%gc-write64 (+ a (* i 8)) 0)))
    (setf (mem-ref #x10022000 :u32) (+ n 1))
    a))
;;; A DEVICE REGISTER, one 32-bit access (i386's and the Mac's seam names): a :U32 MEM-REF is two
;;; 16-bit halves here (a u32 may be a bignum), which a register takes as two whole writes.  The
;;; address and the value go through the words translate-arm32's MMIO-DO-READ32 / -WRITE32 use
;;; (+ARM32-MMIO-SCRATCH+, #x1300 / #x1308), the access between them one LDR or STR.  The
;;; boards' drivers (vessel kernel/iphone/, kernel/kindle/) all come through here.
(declaim (overridable %mmio-read32))
(defun %mmio-read32 (addr)
  (setf (mem-ref #x1300 :u32) addr)
  (mmio-do-read32)
  (mem-ref #x1308 :u32))
(declaim (overridable %mmio-write32))
(defun %mmio-write32 (addr value)
  (setf (mem-ref #x1300 :u32) addr)
  (setf (mem-ref #x1308 :u32) value)
  (mmio-do-write32)
  value)
"
        "")
    ;; x64 (multiboot and UEFI): the same two, on the clock %PC-TSC-HZ calibrates (the x64 arm
    ;; of *CLI-ARCH-OVERRIDE-SOURCE*), and the same arena, which boot-x64's entry zeroes on
    ;; every boot -- low RAM below the stub's page tables' neighbours (0x10000..0x1BFFF) and
    ;; clear of everything a bare x64 image places.  Without it %BARE-SYNC-ARENA is (0 0) and
    ;; every mutex a glass desk makes is cell 0.
    ;; (the attested builder has them under SNP too: see the clock below)
    (if (and *cl-repl-x64-p*
             (or *x64-builder-image-p*
                 (not (and (boundp 'modus.mvm::*x64-snp-mode*) modus.mvm::*x64-snp-mode*))))
        "
(defun %sleep-ms (ms)
  (let ((hz (%pc-tsc-hz)))
    (if (> hz 0)
        (let ((end (+ (rdtsc) (ceiling (* (max ms 0) hz) 1000))))
          (loop (when (>= (rdtsc) end) (return nil))))
        (let ((i 0) (n (* ms 20000)))
          (loop (when (>= i n) (return nil)) (setq i (+ i 1))))))
  nil)
(declaim (overridable %bare-sync-arena))
(defun %bare-sync-arena () (values #x50000 #x58000))
(declaim (overridable %sync-cell))
(defun %sync-cell ()
  (let* ((n (mem-ref #x50000 :u32))
         (a (+ #x50000 64 (* (mod n 511) 64))))
    (when (< n 511) (dotimes (i 8) (%gc-write64 (+ a (* i 8)) 0)))
    (setf (mem-ref #x50000 :u32) (+ n 1))
    a))
;; HOW THE UEFI STUB'S LOAD OF \\CORE.BIN WENT (boot-uefi-x64.lisp EMIT-UEFI-CORE-LOAD): the
;; last step it tried, that call's EFI status, the file's size and where it had to be read
;; (0: at 0x20000000 itself), and how many of the JIT arena's 64 pages it backed with RAM of its
;; own (EMIT-UEFI-ARENA-ALLOC; the rest are identity-mapped), under the banner.  On a machine whose screen is the only witness,
;; this is how a core that did not restore says why.  Multiboot images have no such stub.
(defun %srepl-after-banner ()
  (let ((step (mem-ref #x1B0E0 :u32)))
    (unless (> step 11)
      (write-string-serial \"UEFI CORE.BIN: step \") (print-dec step)
      (write-string-serial \" status \") (print-dec (mem-ref #x1B0E8 :u32))
      (write-string-serial \" size \") (print-dec (mem-ref #x1B0F0 :u32))
      (write-string-serial \" moved from \") (print-dec (mem-ref #x1B0F8 :u32))
      (write-string-serial \" jit pages \") (print-dec (mem-ref #x1B0D8 :u32))
      (write-string-serial (if (%core-requested-p) \" (a core is in RAM)\" \" (no core in RAM)\"))
      (write-char-serial 10)
      ;; ... and in blocks a webcam can read, on GOP's screen: a white square per step
      ;; reached, the status's low byte as eight bits (red 1, grey 0, high bit first),
      ;; then green when a core is in RAM, red when not.
      (when (= (mem-ref #x1B020 :u32) 1)
        (let ((base (mem-ref #x1B000 :u64)) (pitch (* 4 (mem-ref #x1B008 :u32))))
          (flet ((sq (col row rgb)
                   (let ((x0 (+ 40 (* col 50))) (y0 (+ 300 (* row 60))))
                     (dotimes (y 40)
                       (let ((a (+ base (* (+ y0 y) pitch) (* x0 4))))
                         (dotimes (x 40) (setf (mem-ref (+ a (* x 4)) :u32) rgb)))))))
            (dotimes (i (max step 1)) (sq i 0 (if (= step 0) #x404040 #xFFFFFF)))
            (let ((st (logand (mem-ref #x1B0E8 :u32) 255)))
              (dotimes (b 8) (sq b 1 (if (logbitp (- 7 b) st) #xFF0000 #x404040))))
            (sq 0 2 (if (%core-requested-p) #x00FF00 #xFF0000))))))))
"
        "")
    ;; The PowerPC Mac's mutex arena: 64 KB of low RAM below the scratch pages
    ;; (boot/boot-ppcmac.lisp's map).  Without one, %SYNC-CELL's cells are
    ;; address 0 -- every SB-THREAD lock glass makes would write the page of
    ;; exception vectors.
    (if *cl-repl-ppcmac-p*
        "
(declaim (overridable %bare-sync-arena))
(defun %bare-sync-arena () (values #x07D00000 #x07D10000))
;; ... and its cells there: the i386 arm above (shared with this one for the
;; clock) hands out cells at #x50000, which here is the image's own code -- each
;; mutex glass made zeroed 64 bytes of it, and the boot died at the next call
;; through them.  The same round robin over this arena's 1023 cells; the stub
;; zeroes the arena, its count included, on every boot.
(declaim (overridable %sync-cell))
(defun %sync-cell ()
  (let* ((n (mem-ref #x07D00000 :u32))
         (a (+ #x07D00000 64 (* (mod n 1023) 64))))
    (when (< n 1023) (dotimes (i 8) (%gc-write64 (+ a (* i 8)) 0)))
    (setf (mem-ref #x07D00000 :u32) (+ n 1))
    a))

;;; THE BOOT PAYLOAD (scripts/ppcmac-disk.lisp --payload): a second ELF segment
;;; Open Firmware loads at #x04800000 (up to 32 MB, below the stack), memory no
;;; layout uses (boot/boot-ppcmac.lisp's map).  \"MDPL\", a count, then per
;;; entry a name (u32 length, bytes) and its data (u32 length, bytes, padded to
;;; 4).  A .lisp entry is evaluated as LOAD would (%IT-EVAL-SOURCE), in order --
;;; under the native tier its DEFUNs become native code; any other entry is
;;; kept, as an octet vector, in *PPCMAC-FILES* by name.  Run before the REPL;
;;; a failing entry is reported and the rest go on.
;;;
;;; THE FASL CACHE (mvm/fasl.lisp) makes the second boot of an image fast:
;;;   \"fasl-record\"  (an empty entry) -- record each source's fasl in memory,
;;;                   and send it on the serial port as it closes:
;;;                   FASL <key> <length> NL <hex> NL (scripts/ppcmac/fasl-record.py
;;;                   collects them);
;;;   \"fasl:KEY\"     -- a fasl that boot recorded: in the cache before the
;;;                   sources, which then replay instead of compiling.
;;; A fasl replays only in the image that recorded it (its key holds the build).
;;; PCI DEVICE REGISTERS: one 32-bit access, in the bus's (little-endian) byte
;;; order.  (setf (mem-ref a :u32) v) cannot be one: on a 32-bit target a u32
;;; may be a bignum, so it is two 16-bit stores -- right for memory, wrong for a
;;; register, which takes each half as a whole write.  These go through
;;; translate-ppc's Mac traps #x0330 / #x0331 (i386's MMIO-DO-READ32 /
;;; -WRITE32): the address and the value in words at #x07F80100 / #x07F80108,
;;; LWBRX / STWBRX between, SYNC after.  Kernel functions, so native code:
;;; the interpreter never meets the traps.
(defun ppcmac-in32le (addr)
  (setf (mem-ref #x07F80100 :u32) addr)
  (mmio-do-read32)
  (mem-ref #x07F80108 :u32))
(defun ppcmac-out32le (addr value)
  (setf (mem-ref #x07F80100 :u32) addr)
  (setf (mem-ref #x07F80108 :u32) value)
  (mmio-do-write32)
  value)
(defun ppcmac-sync () (memory-barrier) nil)
;;; A big-endian word at a physical address that no BAT maps (a graphics card's
;;; registers): translate-ppc's TRAP #x0571 borrows DBAT7 for the access.  The
;;; mailbox: +0 the PA, +4 0 load / 1 store, +8 the value.  A G4e only.
(defun ppcmac-phys-in32 (pa)
  (setf (mem-ref #x07F80180 :u32) pa)
  (setf (mem-ref #x07F80184 :u32) 0)
  (%ppcmac-phys)
  (mem-ref #x07F80188 :u32))
(defun ppcmac-phys-out32 (pa value)
  (setf (mem-ref #x07F80180 :u32) pa)
  (setf (mem-ref #x07F80184 :u32) 1)
  (setf (mem-ref #x07F80188 :u32) value)
  (%ppcmac-phys)
  value)
;;; THE SCREEN BLIT: the rectangle X0 Y0 X1 Y1 (exclusive; clipped by the
;;; caller) of a glass framebuffer's pixels -- PIXELS, a SIMPLE-VECTOR of XRGB
;;; fixnums W a row -- to the screen at SCREEN (its top-left pixel's address),
;;; PITCH bytes a row, DEPTH 8, 16 or 32 bits; at 8, TABLE (32768 bytes) maps
;;; each 5-5-5 colour to a CLUT index.  One native loop, translate-ppc's TRAP
;;; #x0570 (PPC-EMIT-MAC-BLIT): the operands but the two vectors in the mailbox
;;; at #x07F80140.  A kernel function, so native: the interpreter never meets
;;; the trap.  Nothing is checked here: a rectangle outside PIXELS or the
;;; screen writes where it says.
(defun ppcmac-blit (pixels w table screen pitch depth x0 y0 x1 y1)
  (when (and (< x0 x1) (< y0 y1))
    (setf (mem-ref #x07F80140 :u32) (+ screen (* y0 pitch) (* x0 (ash depth -3))))
    (setf (mem-ref #x07F80144 :u32) pitch)
    (setf (mem-ref #x07F80148 :u32) (* 4 (+ (* y0 w) x0)))
    (setf (mem-ref #x07F8014C :u32) (* 4 w))
    (setf (mem-ref #x07F80150 :u32) (- x1 x0))
    (setf (mem-ref #x07F80154 :u32) (- y1 y0))
    (setf (mem-ref #x07F80158 :u32) depth)
    (%ppcmac-blit pixels table))
  nil)
(defvar *ppcmac-files* nil)
(defun %ppcmac-u32 (a) (+ (* 65536 (mem-ref a :u16)) (mem-ref (+ a 2) :u16)))
(defun %ppcmac-octets (a n)
  (let ((v (make-array n :element-type (quote (unsigned-byte 8)))))
    (dotimes (i n v) (setf (aref v i) (mem-ref (+ a i) :u8)))))
(defun ppcmac-file (name)
  (cdr (assoc name *ppcmac-files* :test (function string=))))
(defun %ppcmac-hex-out (data)
  (let ((digits \"0123456789abcdef\") (col 0))
    (dotimes (i (length data))
      (let ((b (aref data i)))
        (write-char-serial (char-code (char digits (ash b -4))))
        (write-char-serial (char-code (char digits (logand b 15))))
        (setq col (+ col 1))
        (when (= col 64) (write-char-serial 10) (setq col 0))))
    (write-char-serial 10)))
(defun %ppcmac-fasl-dump ()
  \"Send each fasl recorded since the last call (FASL key length, hex).\"
  (let ((keys (reverse *fasl-recorded*)))
    (setq *fasl-recorded* nil)
    (dolist (k keys)
      (let ((b (cdr (assoc k *fasl-mem* :test (function string=)))))
        (when b
          (write-string-serial \"FASL \") (write-string-serial k) (write-string-serial \" \")
          (print-dec (length b)) (write-char-serial 10)
          (%ppcmac-hex-out b)
          (write-string-serial \"FASL-END\") (write-char-serial 10)))
      ;; sent: out of the heap (a whole payload's fasls would fill it)
      (setq *fasl-mem* (remove k *fasl-mem* :key (function car) :test (function string=))))))
;; THE BOOT'S PROGRESS BAR (boot-ppcmac.lisp: the first stage draws 0..30%, the
;; stub 30..35%): FROM% .. TO% of the screen's width, 8 rows ending 16 above its
;; bottom, from the boot info (+4 the framebuffer's VA, +8 width, +12 height,
;; +16 linebytes, +20 depth).  Ink #xFF on 8 bits, 0 deeper.
(defun %ppcmac-bar (from to)
  (let ((fb (%ppcmac-u32 #x07F80004)))
    (when (> fb 0)
      (let* ((w (%ppcmac-u32 #x07F80008)) (h (%ppcmac-u32 #x07F8000C))
             (lb (%ppcmac-u32 #x07F80010)) (bpp (floor (%ppcmac-u32 #x07F80014) 8))
             (ink (if (= bpp 1) 255 0))
             (x0 (* bpp (floor (* w from) 100))) (x1 (* bpp (floor (* w to) 100))))
        (dotimes (r 8)
          (let ((a (+ fb (* (+ (- h 24) r) lb))))
            (do ((x x0 (+ x 1))) ((>= x x1)) (setf (mem-ref (+ a x) :u8) ink))))))))
;; THE SAVED CORE (boot/boot-ppcmac.lisp +PPCMAC-CORE+, scripts/ppcmac/core-save.py): the
;; payload's entry core-save, after its libraries.  Nothing may allocate once the allocation
;; pointer is read; the harness takes VA and VL from the registers.
(defun %ppcmac-core-save ()
  (let ((n (let ((k 0)) (dotimes (i (%co-max)) (when (= (svref *co-state* i) 1) (setq k (+ k 1)))) k)))
    (if (> n 1)
        (progn (write-string-serial \"CORE-REFUSED: threads \") (print-dec n) (write-char-serial 10))
        (progn
          ;; the in-place collector (one space: to_start is from_start) slides the heap together
          ;; when its request word says so (translate-ppc.lisp +PPC-IGC-REQUEST+)
          (when (= (%core-from-start) (%core-to-start)) (setf (mem-ref #x10000E7C :u32) 1))
          (%gc-force-to-space-0)
          (write-string-serial \"CORE-SAVE native=\")
          (print-dec (if (and (boundp (quote *nppc-ptr*)) (integerp *nppc-ptr*)) *nppc-ptr* 0))
          (write-char-serial 10)
          (halt)))))
(defun %ppcmac-boot-payload ()
  ;; what is compiled from here on -- the payload, the REPL's forms -- gets
  ;; SAFEPOINTs at its loop back-edges (compiler.lisp *BARE-SAFEPOINTS*), where
  ;; net/ppcmac-threads.lisp preempts; the deadline word starts clear (real RAM
  ;; is not zeroed)
  (setf (mem-ref #x07240FF4 :u32) 0)
  (setq *park-safepoints* t)
  (setq *bare-safepoints* t)
  ;; ... and logs its special bindings, from before the first of them
  ;; (net/ppcmac-threads.lisp BINDINGS; the image's own code does already)
  (%layout-if :co-log (progn (setq *hosted-layout* (list :co-log 1)) (co-init)) nil)
  (let ((a #x04800000))
    (unless (boundp (quote *fasl-mem*)) (setq *fasl-mem* nil))
    (when (and (= (mem-ref a :u16) #x4D44) (= (mem-ref (+ a 2) :u16) #x504C))
      (let ((n (%ppcmac-u32 (+ a 4))) (p (+ a 8)) (nfasl 0))
        (write-string-serial \"payload: \") (print-dec n) (write-string-serial \" entries\")
        (write-char-serial 10)
        (dotimes (i n)
          (let* ((nl (%ppcmac-u32 p))
                 (name (map (quote string) (function code-char) (%ppcmac-octets (+ p 4) nl)))
                 (q (+ p 4 (* 4 (ceiling nl 4))))
                 (dl (%ppcmac-u32 q))
                 (fasl (and (> (length name) 5) (string= \"fasl:\" name :end2 5)))
                 ;; a fasl stays where the firmware put it: (address . length)
                 (data (if fasl (cons (+ q 4) dl) (%ppcmac-octets (+ q 4) dl))))
            (setq p (+ q 4 (* 4 (ceiling dl 4))))
            (%ppcmac-bar 35 (+ 35 (floor (* 60 (+ i 1)) n)))
            (cond
              (fasl
               (fasl-mem-put (subseq name 5) data)
               (setq nfasl (+ nfasl 1)))
              ((string= name \"core-save\") (%ppcmac-core-save))
              ((string= name \"fasl-record\")
               (setq *fasl-recorded* nil)
               (setq *fasl-record-mem* t)
               (write-string-serial \"  fasl: recording\") (write-char-serial 10))
              (t
               (when (> nfasl 0)
                 (write-string-serial \"  fasl: \") (print-dec nfasl) (write-string-serial \" cached\")
                 (write-char-serial 10)
                 (setq nfasl 0))
               (write-string-serial \"  \") (write-string-serial name) (write-char-serial 10)
               (if (and (> (length name) 5) (string= \".lisp\" name :start2 (- (length name) 5)))
                   (progn
                     (handler-case (%it-eval-source (%it-utf8-bytes-to-string data) name)
                       (t (c) (write-string-serial \"  payload error: \")
                              (handler-case (write-object c) (t (c2) c2 nil))
                              (write-char-serial 10)))
                     (when (%fasl-record-mem-p) (%ppcmac-fasl-dump)))
                   (setq *ppcmac-files* (cons (cons name data) *ppcmac-files*)))))))))))
"
        "")
    ;; The Pi's mutex arena: the top of the uncached USB-DMA window, above the
    ;; HDMI console's state and font.  Zeroed by the kernel prologue.
    ;; The Pi's log: 384 KB of the same window, which a board reset does not
    ;; clear (the old USB ISR ring's neighbourhood, unused by the CL image).
    (if *cl-repl-rpi-p*
        "
(declaim (overridable %bare-sync-arena))
(defun %bare-sync-arena () (values #x111F2000 #x111FF000))
(defun %kmsg-region () (values #x110A0000 #x60000))
;; THE SERIAL RING: every byte the console writes, also kept in 64 KB of the same window
;; (translate-aarch64 *AARCH64-SERIAL-RING*, which the trap writes: +0 the byte count,
;; the data at +16).  Header: +4 the count when this boot started, +8 when the previous
;; one did, +12 'SRNG'.  Counts are u32 and run on across resets, like kmsg's boots.
(defun %serial-ring () #x111C0000)
(defun %serial-ring-boot ()
  (let ((r (%serial-ring)))
    (if (= (mem-ref (+ r 12) :u32) #x474E5253)
        (progn (setf (mem-ref (+ r 8) :u32) (mem-ref (+ r 4) :u32))
               (setf (mem-ref (+ r 4) :u32) (mem-ref r :u32)))
        (progn (setf (mem-ref r :u32) 0) (setf (mem-ref (+ r 4) :u32) 0)
               (setf (mem-ref (+ r 8) :u32) 0) (setf (mem-ref (+ r 12) :u32) #x474E5253)))))
(defun serial-ring-count ()
  \"Bytes written to the serial console since the ring began (u32, runs on across boots).\"
  (mem-ref (%serial-ring) :u32))
(defun serial-ring-boot-start ()
  \"SERIAL-RING-COUNT as it was when this boot began.\"
  (mem-ref (+ (%serial-ring) 4) :u32))
(defun serial-ring-bytes (from to)
  \"The serial bytes numbered FROM..TO (counts as SERIAL-RING-COUNT gives them), as an octet
   vector: only the 64 KB before the current count are kept, so an older FROM is raised.\"
  (let* ((r (%serial-ring))
         ;; the ring holds the 64 KB before the CURRENT count: a range older than that is
         ;; partly written over, and only its newest part is still there
         (keep (max 0 (- 65536 (logand (- (mem-ref r :u32) to) #xFFFFFFFF))))
         (n (min (logand (- to from) #xFFFFFFFF) keep))
         (from (logand (- to n) #xFFFFFFFF))
         (out (make-array n :element-type (quote (unsigned-byte 8)))))
    (dotimes (i n out)
      (setf (aref out i) (mem-ref (+ r 16 (logand (+ from i) #xFFFF)) :u8)))))
(defun dmesg (&key previous)
  \"What the console printed this boot (with :PREVIOUS T, the boot before), as a string:
   the last 64 KB at most, older bytes having been written over.\"
  (let* ((r (%serial-ring)) (now (mem-ref r :u32)) (boot (mem-ref (+ r 4) :u32))
         (b (if previous
                (serial-ring-bytes (mem-ref (+ r 8) :u32) boot)
                (serial-ring-bytes boot now))))
    (map (quote string) (function code-char) b)))
;; THE HEAP'S SIZE COMES FROM THE BOARD (boot-rpi-cl.lisp's memory map): region 0 runs
;; from 0x12000000 to 4 MB below the top of the ARM's RAM, as the VideoCore reports it
;; -- 448 MiB on a Zero at the firmware's default gpu_mem=64, 480 at gpu_mem=32, 960 MiB
;; on a 1 GB Pi 3B or QEMU raspi3b -- capped at 0x20000000, where the GC bitmaps' cover
;; ends.  Kernel-main asks before the heap is published, so both run with no heap:
;; raw stores and fixnum arithmetic only, and bounded waits, because a mailbox that does
;; not answer must cost a boot nothing worse than the smallest board's heap.
(defun %rpi-arm-ram-top ()
  \"The top of the ARM's RAM from the VideoCore property mailbox (GET_ARM_MEMORY,
   tag 0x00010005): base + size, or 0 when the firmware does not answer.\"
  (let ((b #x111F0000) (mbox #x3F00B880) (i 0))
    (setf (mem-ref b :u32) 32)                     ; buffer size
    (setf (mem-ref (+ b 4) :u32) 0)                ; a request
    (setf (mem-ref (+ b 8) :u32) #x10005)          ; GET_ARM_MEMORY
    (setf (mem-ref (+ b 12) :u32) 8)               ; value buffer: base, size
    (setf (mem-ref (+ b 16) :u32) 0)
    (setf (mem-ref (+ b 20) :u32) 0)
    (setf (mem-ref (+ b 24) :u32) 0)
    (setf (mem-ref (+ b 28) :u32) 0)               ; end tag
    (loop (when (or (> i 1000000)
                    (zerop (logand (mem-ref (+ mbox #x38) :u32) #x80000000)))
            (return nil))
          (setq i (+ i 1)))
    (setf (mem-ref (+ mbox #x20) :u32) (logior #xC0000000 b 8))   ; channel 8, bus alias
    (setq i 0)
    (loop (when (> i 1000000) (return 0))
          (when (zerop (logand (mem-ref (+ mbox #x18) :u32) #x40000000))
            (mem-ref mbox :u32)                    ; take the answer off the queue
            (return (if (= (mem-ref (+ b 4) :u32) #x80000000)
                        (+ (mem-ref (+ b 20) :u32) (mem-ref (+ b 24) :u32))
                        0)))
          (setq i (+ i 1)))))
(defun %rpi-heap-end (top)
  \"Where region 0 ends on a board whose ARM RAM ends at TOP: 4 MB below it, capped at
   0x20000000, a multiple of 4 MB, and never below the smallest board's 0x1BC00000.\"
  (let ((e (- (min top #x20000000) #x400000)))
    (max #x1BC00000 (* #x400000 (floor e #x400000)))))
"
        "")
    ;; SMP (MODUS_RPI_THREADS=1): threads on the secondary cores, replacing the above
    ;; (AFTER the arena line: its own %BARE-SYNC-ARENA is cacheable RAM, which the
    ;; SMP mutexes' LDAXR/STLXR need -- last-defun-wins).
    (if (and (or *cl-repl-rpi-p* *cl-repl-virt-p*)
             (let ((v (sb-ext:posix-getenv "MODUS_RPI_THREADS"))) (and v (> (length v) 0) (string/= v "0"))))
        (concatenate 'string
          (mvm-text "net/bare-threads.lisp")
          ;; QEMU virt: EL1 and PSCI CPU_ON instead of EL2 and the spin table.
          (if *cl-repl-virt-p* (mvm-text "net/bare-threads-virt.lisp") "")
          ;; The Pi: its memory map puts the thread heaps below region 0
          ;; (boot-rpi-cl.lisp), and its saved core is not in the arena.
          (if *cl-repl-rpi-p*
              "
(defun %bt-arena () #x0D000000)
(defun %bt-core-addr () (%core-addr))
"
              ""))
        "")
    ;; MODUS_X64_THREADS=1: preemptive threads on the bare x64 core (docs/x64-bare-threads.md):
    ;; the Pi's core-0 layer, then its x86-64 map, stubs and runtime lock (last-defun-wins;
    ;; after the x64 mutex arena above).
    (if *x64-threads-p*
        (concatenate 'string (mvm-text "net/bare-threads.lisp") (mvm-text "net/bare-threads-x64.lisp")
                     ;; coroutines of the main thread, on the same records and switch
                     (mvm-text "net/bare-coroutines-x64.lisp")
                     ;; SB-DEBUG:LIST-BACKTRACE's walker (hosted has net/hosted-backtrace.lisp):
                     ;; micros' debugger lists its frames on the desk
                     (mvm-text "net/bare-backtrace-x64.lisp"))
        "")
    ;; port I/O of interpreted code, a function's first calls among it
    (if *cl-repl-x64-p* (mvm-text "net/bare-interp-io-x64.lisp") "")
    ;; The PC console (x86-64): after serial-repl, whose console seams it
    ;; replaces by last-defun-wins.
    (if (and (or *cl-repl-x64-p* *cl-repl-i386-p*) *pc-console-p*) (%pc-console-text) "")
    (if *cl-repl-mac68k-p* (%mac-console-text) "")
    ;; The small Macs' toplevel walker: EVAL runs a form of special forms and
    ;; calls without the compiler (mvm/toplevel-walk.lisp).
    (if (and *cl-repl-mac68k-p*
             (equal (sb-ext:posix-getenv "MODUS_TOPLEVEL_WALK") "1"))
        (mvm-text "mvm/toplevel-walk.lisp")
        "")
    (if (%psion-board-p) (%psion-text) "")
    (if (%nokia-board-p) (%nokia-text) "")
    (if (%iphone-board-p) (%iphone-text) (if (%iphone4-board-p) (%iphone4-text) ""))
    (if (%palm-board-p) (%palm-text) "")
    (if (%kindle-board-p) (%kindle-text) "")
    ;; A board net build carries net/usb-hid-split.lisp, which is spliced
    ;; BEFORE this text: its console must be bound HERE, after serial-repl's
    ;; seam defaults, or the defaults win (last-defun-wins).  Read off the
    ;; environment because *NET-BUILD-P* is defined further down.
    (if (and *cl-repl-rpi-p*
             (equal (sb-ext:posix-getenv "MODUS_NET_BUILD") "1"))
        (concatenate 'string "
(defun %console-init ()
  ;; The screen first, so everything after it (the USB-HID line, the banner)
  ;; shows on it too.  A display failure must not cost the keyboard.
  ;; Already up when a restored core brought it up before the REPL.
  (unless (hcon-ready-p) (handler-case (hcon-init) (t (c) nil)))
  (hid-console-init))
(defun %console-read-char () (hid-console-read-char))
"
          ;; The non-blocking serial check must poll the UART READ-CHAR-SERIAL
          ;; reads -- the same choice as the translator's serial co-init below
          ;; (mini UART for a chainloaded board, MODUS_RPI_MINIUART overrides).
          (if (let ((v (sb-ext:posix-getenv "MODUS_RPI_MINIUART"))
                    (c (sb-ext:posix-getenv "MODUS_RPI_CHAINLOAD")))
                (if (and v (plusp (length v)))
                    (not (string= v "0"))
                    (equal c "1")))
              ";; mini UART AUX_MU_LSR (0x3F215054): bit 0 = data ready.
(defun hid-serial-ready-p ()
  (not (zerop (logand (mem-ref #x3F215054 :u32) 1))))
"
              ""))
        "")
    "
;; #160 bitmaps, bare-metal flavour — see the call in kernel-main for why.
;; gc.lisp's %gc-bitmap-init uses %mmap-exec-page, which does not exist here.
;;
;; Both bases are published with the SAME convention gc.lisp's readers expect:
;; (setf (mem-ref .. :u64)) stores value<<1 and %gc-bitmap-base et al read it
;; back through the matching halving, exactly as the hosted path does — do NOT
;; \"helpfully\" pre-shift these.  page_base is the lowest address the maps cover:
;; PAGE-BASE when given (the Pi's maps start at its JIT arena, below the thread heaps
;; and region 0), else from_start, matching %gc-bitmap-init.
;;
;; NON-ALLOCATING by construction: raw mem-ref stores and fixnum arithmetic
;; only.  It runs before init-symbol-table, so there is no heap to allocate
;; from yet, and a bignum here would fault rather than collect.
(defun %rpi-gc-bitmap-init (obj-base cons-base nbytes &optional page-base)
  (let ((i 0))
    (loop
      (when (>= i nbytes) (return nil))
      (setf (mem-ref (+ obj-base i) :u64) 0)
      (setf (mem-ref (+ cons-base i) :u64) 0)
      (setq i (+ i 8))))
  (setf (mem-ref #x10000E00 :u64) (or page-base (%gc-from-start)))
  (setf (mem-ref #x10000E18 :u64) obj-base)
  (setf (mem-ref #x10000E40 :u64) cons-base)
  nil)

"))

;;; ARCH SLOT: late last-defun-wins overrides, spliced right after the bridge.
;;;
;;; %CLI-GETENV — REAL, not a stub (task #271).
;;;
;;; There is no process environment on bare metal, and the hosted definition
;;; lives in lib/cli-toplevel.lisp — part of the payload *CLI-BARE-METAL* omits.
;;; But the SHARED kernel-main's :GENERA and ASDF installers consult
;;; MODUS_NO_GENERA / MODUS_NO_ASDF through it, so until now this slot held
;;; `(defun %cli-getenv (name) nil)': every knob was permanently "unset" and
;;; ~55 KB of Genera + ASDF source went through the in-image compiler on EVERY
;;; boot with no way to decline it.
;;;
;;; A board is not an environment-less machine; it is a machine whose
;;; environment comes from FIRMWARE.  boot/boot-rpi-cl.lisp now saves the
;;; device-tree pointer the AArch64 boot protocol passes in X0, and lib/fdt.lisp
;;; reads /chosen/bootargs out of that tree and splits it into KEY=VALUE pairs
;;; — which on a real Pi is the contents of cmdline.txt and under QEMU is
;;; `-append'.  So MODUS_NO_ASDF=1 in cmdline.txt now does on hardware exactly
;;; what MODUS_NO_ASDF=1 in the environment does on a hosted image, with no
;;; rebuild.
;;;
;;; The parse is LAZY — first call, then cached (see lib/fdt.lisp's header for
;;; why boot time would be the wrong place, and for the full guard list).  This
;;; slot therefore contributes exactly one line of its own.
;;; SAVE-AND-DIE on the Pi -- and, since 2026-10, the bare x64/UEFI image, which
;;; splices this same source with %core-addr overridden to 0x20000000 (see
;;; *cli-arch-override-source*) -- (lib/save-image.lisp, docs/save-and-die.md).  There
;;; is no file: the core is the RAM range at +core-addr+ = 0x18000000 (free
;;; DRAM above the JIT region, below the 448 MiB the board has), placed there
;;; by the boot loader (U-Boot `tftpboot 0x18000000 ql.core', QEMU
;;; `-device loader,file=…,addr=0x18000000') and detected by its magic word.
;;; The shared code's `fd' is the address of a cursor word here; read/write
;;; are 8-byte word copies (no allocation, exact bits — a u64 load/store pair
;;; round-trips a tagged pointer), padded to 8 so every section starts
;;; aligned.  The Pi's arena is the JIT region [%jit-exec-lo, bump) with the
;;; bump word at %jit-exec-bump; the bitmaps are at their own fixed addresses
;;; and travel as slices.  Saving ends with CORE-END=<addr> on serial so a
;;; QEMU harness can dump exactly [0x18000000, addr) through the gdbstub.
(defvar *cl-repl-rpi-core-source* (concatenate 'string "
;; What a restored core runs before the REPL (see *cli-arch-core-resume*): a
;; function designator, set just before SAVE-AND-DIE so the heap carries it.
(defvar *core-restart-hook* nil)
(declaim (overridable %core-addr))
(defun %core-addr () #x18000000)
;; A core may come from a board with more RAM, or from QEMU's 1 GiB raspi3b: region 0
;; is sized from the RAM (%RPI-HEAP-END), so any semispace size restores as long as the
;; saved heap fits this one, leaves the collector's guard, and ends below the core's
;; own RAM, which the restore is still reading while it fills the heap.
(defun %core-geometry-ok-p (saved-size) (and saved-size t))
(defun %core-heap-fits-p (from used)
  (and (<= used (- (%core-space-size) #x100000))
       (<= (+ from used) (%core-addr))))
;; The board region of boot-rpi-cl.lisp's memory map: (values BASE BYTES), RAM that
;; modus leaves alone for the board's own use (kiln keeps its RAM cabinet there).
(defun %rpi-board-ram () (values #x03200000 #x02000000))
;; The static region of the same map: MAKE-STATIC-VECTOR's RAM on the board (mvm-eval.lisp).
(defun %static-region () (values #x03000000 #x00200000))
;; NARROW STRINGS ON (prelude.lisp %NARROW-STRINGS-P): the aarch64 collector
;; sizes #x13 as bytes, so the reader makes them.  Last definition wins.
(defun %narrow-strings-p () t)
(defun %core-cursor-slot () #x10000F60)
;; Restore progress (lib/save-image.lisp %CORE-PROGRESS): the phase into a word
;; of the Device RAM window (0x111Fxxxx survives a board reset; this word is
;; between the HDMI font and the mutex arena, and the prologue does not clear it),
;; readable afterwards from U-Boot (md 0x111F1F00) or the next boot's REPL.
(defun %core-progress (k) (setf (mem-ref #x111F1F00 :u32) k))
;; Before restoring: say how far the PREVIOUS boot's restore got (the word above
;; survives a RUN-pin reset, so a boot that hung is read by the next one, and the
;; restore itself is not touched -- printing from inside it has always made the
;; hang go away), then give a person one second to skip the restore and get the
;; bare REPL instead.  8 = it finished; 0 = it never reached phase 1 (or the
;; board was powered off, which clears the word).
(defun %core-pre-restore ()
  (let ((last (mem-ref #x111F1F00 :u32)))
    (write-string-serial \"LAST-RESTORE-PHASE=\")
    (print-dec last)
    (write-char-serial 10)
    (setf (mem-ref #x111F1F00 :u32) 0)
    ;; A SPLIT CORE (U-Boot netboot): U-Boot sits at the top of RAM while it loads,
    ;; so only [0x18000000, ~0x1CB00000) is free for the core there.  The spill address
    ;; must be outside the heap's LOWER semispace (boot-rpi-cl.lisp's memory map),
    ;; which the restore fills while it reads the core.  The loader
    ;; then puts the file's tail at a SPILL address and leaves a descriptor at
    ;; 0x111F1F10: 'SPLT', the slot end, the spill address.  Taken here into
    ;; 0x111F1F20/24 for %CORE-READ-ALL and cleared, so a descriptor surviving a
    ;; RUN-pin reset can never redirect a later boot's restore.  No descriptor
    ;; (QEMU, an SD card): slot end 0, the core is read contiguously as ever.
    (if (= (mem-ref #x111F1F10 :u32) #x53504C54)
        (progn (setf (mem-ref #x111F1F20 :u32) (mem-ref #x111F1F14 :u32))
               (setf (mem-ref #x111F1F24 :u32) (mem-ref #x111F1F18 :u32)))
        (setf (mem-ref #x111F1F20 :u32) 0))
    (setf (mem-ref #x111F1F10 :u32) 0)
    ;; bytes already waiting are line noise from the reset, not a person
    (dotimes (i 64)
      (if (hid-serial-ready-p) (read-char-serial) (return nil)))
    (write-string-serial \"CORE-SKIP? (a byte on serial within 1 s: no restore)\")
    (write-char-serial 10)
    (let ((t0 (mem-ref #x3F003004 :u32)) (go t))
      (loop
        (when (> (logand (- (mem-ref #x3F003004 :u32) t0) #xFFFFFFFF) 1000000) (return nil))
        (when (hid-serial-ready-p) (read-char-serial) (setq go nil) (return nil)))
      (unless go (write-string-serial \"CORE-SKIPPED\") (write-char-serial 10))
      go)))
(defun %core-requested-p ()
  ;; The magic is a HEADER FIELD written with (setf (mem-ref .. :u64) magic),
  ;; i.e. deposited as magic<<1, so read it the same halving way -- NOT the
  ;; bit-exact %gc-read64 the raw cursor uses.
  ;; EQ, NOT =: with no core there the word is whatever the RAM holds, and on
  ;; real hardware (and always under SEV-SNP, where unwritten memory decrypts
  ;; to noise) it can carry a pointer tag; = then dereferenced it as a number
  ;; object and faulted in %COMPLEX-P before the first prompt.  The magic is a
  ;; fixnum, so EQ is the exact test and touches nothing.
  (eq (mem-ref (%core-addr) :u64) (%core-magic)))
(defun %core-open-in ()
  (%gc-write64 (%core-cursor-slot) (%core-addr))
  (%core-cursor-slot))
(defun %core-open-out (path)
  (%gc-write64 (%core-cursor-slot) (%core-addr))
  (%core-cursor-slot))
(defun %core-close (fd)
  (write-string-serial \"CORE-END=\")
  (print-dec (%gc-read64 fd))
  (write-char-serial 10)
  0)
(defun %core-copy-words (dst src nbytes)
  ;; Bit-EXACT 64-bit copy, NBYTES rounded up to 8.  Two :u32 halves, NOT one
  ;; :u64: a :u64 load returns raw>>1 and a :u64 store writes value<<1, so a
  ;; tagged pointer (odd low bits) loses its low bit and the whole heap
  ;; corrupts.  A :u32 load's <<1 and a :u32 store's >>1 cancel, so the half
  ;; round-trips exactly, and neither half ever materialises a >=2^62 word (no
  ;; bignum, no allocation mid-restore).  The fd cursor is a RAW address word,
  ;; so read it with %gc-read64, not mem-ref.
  (let ((i 0) (padded (logand (+ nbytes 7) -8)))
    (loop
      (when (>= i padded) (return padded))
      (setf (mem-ref (+ dst i) :u32)     (mem-ref (+ src i) :u32))
      (setf (mem-ref (+ dst i 4) :u32)   (mem-ref (+ src i 4) :u32))
      (setq i (+ i 8)))))
(defun %core-read-all (fd addr len)
  ;; The cursor walks the core as one contiguous file; past a split core's slot
  ;; end (see %CORE-PRE-RESTORE) the bytes live at the spill address instead.
  ;; Every cursor value stays 8-aligned and the slot end is page-aligned, so a
  ;; read straddling the end splits on a word boundary.
  (let ((src (%gc-read64 fd)) (padded (logand (+ len 7) -8))
        (b (mem-ref #x111F1F20 :u32)))
    (if (or (= b 0) (<= (+ src padded) b))
        (%core-copy-words addr src len)
        (let ((sp (mem-ref #x111F1F24 :u32)))
          (if (>= src b)
              (%core-copy-words addr (+ sp (- src b)) len)
              (let ((n1 (- b src)))
                (%core-copy-words addr src n1)
                (%core-copy-words (+ addr n1) sp (- len n1))))))
    (%gc-write64 fd (+ src padded))
    len))
(defun %core-write-all (fd addr len)
  (let ((dst (%gc-read64 fd)) (padded (logand (+ len 7) -8)))
    (%core-copy-words dst addr len)
    (%gc-write64 fd (+ dst padded))
    len))
(defun %core-open-path-at (addr) -1)
;; CARRY THE JIT ARENA.  The old comment here claimed the bare-aa64 JIT
;; translates nothing so no exec pages exist -- that is FALSE on this image:
;; a client load drove the exec bump to ~0x140D0000, and a heap function whose
;; code pointer landed in that region became a DANGLING raw fn-pointer once the
;; core (which did not carry the arena) was restored -- `blr' into a zeroed
;; page, the silent !!FAULT that stopped the alexandria install at a
;; funcall-of-a-loader-closure.  So the Pi carries [%jit-exec-lo, bump) exactly
;; as hosted carries its arena; the shared save/restore does the rest (writes
;; the arena, restores it, sets the bump word, IC-invalidates).  The
;; conservative-root bitmaps stay separate (fixed 0x05000000/0x05100000) and
;; still travel as slices.  bump is RANGE-VALIDATED: an uninitialised or
;; garbage bump word reports 0 (no arena) rather than a runaway length.
;; When the image is built MODUS_RPI_JIT=0 the exec-region accessors
;; (%jit-exec-bump / -lo / -hi) are UNRESOLVED and return the NIL sentinel, so
;; every one is guarded with integerp: a non-integer means no JIT and therefore
;; no arena (report 0), NOT `%gc-read64 NIL' -> mem-ref of NIL's machine word
;; (0xDEAD0001>>1 = 0x6F568000) -> data abort inside %save-image.  A
;; JIT-enabled image returns real integers and carries [lo,bump) as before.
(defun %core-jit-arena-lo () (let ((l (%jit-exec-lo))) (if (integerp l) l 0)))
;; The arena ENDS at the region's top: hosted's lo + 512 MB put the JIT's data
;; pages at 0x33FF4000 -- RAM under QEMU's 1 GB raspi3b, but past the Zero's
;; 512 MB, where they alias 0x13FF4000 and the first full page overwrites the
;; bump word at 0x13FFFFF0.
(defun %core-jit-arena-hi () (let ((h (%jit-exec-hi))) (if (integerp h) h 0)))
(defun %core-jit-bump-slot () (%jit-exec-bump))
(defun %core-jit-arena-bump ()
  ;; JIT off: no region, no arena -> 0.  JIT on: the exec REGION always exists
  ;; (plain executable DRAM) but the bump WORD is only set by the trap's first
  ;; %mmap-exec-page, so report the region base for an uninitialised / out-of-
  ;; range bump (a fresh restore then passes the shared guard, which dies on 0,
  ;; and a pre-JIT save writes an EMPTY arena, never a runaway length); a valid
  ;; in-range bump means real JIT pages -> carry [lo,bump).
  (let ((slot (%jit-exec-bump)) (lo (%jit-exec-lo)) (hi (%jit-exec-hi)))
    (if (and (integerp slot) (integerp lo) (integerp hi))
        ;; The two halves, NOT %gc-read64: this runs before the runtime is
        ;; initialised (the restore precedes init-all-globals), and on a cold
        ;; board the word is DRAM fill (0x5555...), whose high half sends
        ;; %gc-read64 through bignum arithmetic -- the restore hung there.
        (let ((b (mem-ref slot :u32)) (bh (mem-ref (+ slot 4) :u32)))
          ;; HI ITSELF IS A FULL ARENA, not garbage (#x0531 leaves the bump there when a page ends
          ;; exactly at the top): taking it for an uninitialised word saved an EMPTY arena.
          (if (and (= bh 0) (>= b lo) (<= b hi)) b lo))
        0)))
(defun %core-jit-lossy-p () nil)
(defun %core-die (msg)
  (write-string-serial msg) (write-char-serial 10) (halt))
(defun %core-post-restore () nil)
;; The shared SAVE-AND-DIE ends in (sys-exit 0), and on bare metal SYS-EXIT is a
;; compiler intrinsic whose defun is dead (see *cli-arch-syscall-source*), so
;; the machine fell back into the REPL after CORE-END.  Halt outright: the
;; harness reads CORE-END, dumps the range, and is done with this boot.
(defun save-and-die (path)
  (%save-image path)
  (halt))
"
  ;; SMP (MODUS_RPI_THREADS=1): the sync-cell arena (net/bare-threads.lisp, 0x10300000)
  ;; travels in the core as its EXTRA range -- its header and the cells handed out.
  ;; Every SB-THREAD mutex the saved image made (warp's, glass's: at load) is a cell
  ;; there, outside the heap; without them a restored image's mutex words are whatever
  ;; the DRAM holds (0x55555555 on a cold Zero: HELD), and the arena's count restarts
  ;; at 0 under them, handing the same cells out again.
  (let ((v (sb-ext:posix-getenv "MODUS_RPI_THREADS")))
    (if (and v (> (length v) 0) (string/= v "0"))
        "
(defun %core-extra-addr () #x10300000)
(defun %core-extra-len ()
  (let ((n (mem-ref #x10300000 :u32)))
    (if (< n 8191) (+ 64 (* 64 n)) #x80000)))
(defun %core-extra-ok-p (addr len)
  (and (= addr #x10300000) (<= (+ addr len) #x10380000)))
"
        ""))))

(defvar *cli-arch-override-source*
  (if *cl-repl-mac68k-p*
      ;; THE 68k MAC: no device tree and nothing to read MODUS_* knobs from;
      ;; the clock is the same text as the boards below, over #x0310/#x0311,
      ;; which the Mac translator answers with the ROM's Ticks (60 Hz).
      (concatenate 'string "
(defun %cli-getenv (name) nil)
;;; THE CLOCK ON BARE METAL.  cl-fileio.lisp's GET-INTERNAL-REAL-TIME and
;;; GET-UNIVERSAL-TIME wrap a Linux syscall in a handler-case, expecting the
;;; bare-metal case to fall through to a counter.  It cannot: an SVC with no
;;; OS is a synchronous exception, and on a Pi that is the silent `!!FAULT'
;;; spin (ESR 0x56000000 = EC 0x15, SVC from AArch64) -- the fault was
;;; measured at GET-INTERNAL-REAL-TIME+0xbc inside a restored quicklisp core.
;;; Nothing on the board may reach syscall3; route both to the CNTVCT
;;; counter, exactly as %timer-universal-time's docstring says a bare-metal
;;; build must select explicitly.  MICROSECONDS: the boot init below sets
;;; internal-time-units-per-second to 1000000 (the hosted definition), and
;;; this used to return milliseconds against it — every bare-metal timing
;;; read 1000× too small (a 20 s reel decode on the Zero 2 W reported as
;;; 20 ms, 2026-09-10).  Split the division so the product never leaves
;;; the fixnum range: CNTVCT at 19.2/54 MHz × 10^6 overflows 62 bits in days.
(defun get-internal-real-time ()
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0))
        (let ((ticks (rdtsc)))
          (+ (* (floor ticks hz) 1000000)
             (floor (* (mod ticks hz) 1000000) hz)))
        0)))
;;; THE DATE is not the machine's to know: no RTC, so the counter is seconds since boot.
;;; SET-UNIVERSAL-TIME is how something that does know (an SNTP answer, net/bare-sockets.lisp
;;; BARE-NTP-TIME) tells it; the offset is a global SET at run time (a DEFVAR initform does not
;;; run here), unbound -- 0 -- in a core saved before anybody did, which is right: the counter
;;; restarts with every boot.
(defun get-universal-time ()
  (+ (%timer-universal-time)
     (if (boundp '*universal-time-offset*) (symbol-value '*universal-time-offset*) 0)))
(defun set-universal-time (ut)
  \"Tell a board with no clock that it is UT (seconds since 1900) now.  UT.\"
  (setf (symbol-value '*universal-time-offset*) (- ut (%timer-universal-time)))
  ut)
;;; ... and the nanosecond seams under them, which the hot-function JIT calls
;;; directly to time interpreted calls: cl-fileio.lisp's defaults are the same
;;; clock_gettime SVC, so the first DEFUN trampoline on the board faulted
;;; (ESR 0x56000000, during the boot-time eval of the baked compat source).
;;; One core and no scheduler, so run time is real time.
(defun %irt-ns ()
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0))
        (let ((ticks (rdtsc)))
          (+ (* (floor ticks hz) 1000000000)
             (floor (* (mod ticks hz) 1000000000) hz)))
        0)))
(defun %irun-ns () (%irt-ns))
")
  (if *cl-repl-x64-p*
      ;; x86 QEMU-pc: no device tree; nothing to read MODUS_* knobs from yet.
      ;; SAVE-AND-DIE rides along: the same RAM-range core as the Pi, at
      ;; 0x20000000 -- ABOVE the bare x64 heap (0x10000000..0x1E000000) and its
      ;; MCGC metadata (0x1E000000..), inside the stub's 4 GB identity map, so
      ;; the machine needs more than 512 MB (QEMU -m 1024).  The x64 bare JIT is
      ;; off by default and %jit-exec-* are unresolved here, so the integerp
      ;; guards in the shared core source report "no arena".
      (concatenate 'string
       (if *x64-builder-image-p*
           ;; THE ATTESTED BUILDER: the environment is what the input archive's
           ;; /build/main.lisp sets with SB-POSIX:SETENV (net/sb-sys-shim.lisp keeps it
           ;; in SB-POSIX::*ENVIRONMENT-CHANGES*), so the kernel's own readers see the
           ;; build's knobs too -- and MODUS_FASL is 0 unless set: there is no cache
           ;; directory here, and a build must not depend on one.
           "
(defun %cli-getenv (name)
  (let* ((p (find-package \"SB-POSIX\"))
         (s (and p (find-symbol \"*ENVIRONMENT-CHANGES*\" p)))
         (c (and s (boundp s) (assoc name (symbol-value s) :test (function string=)))))
    (cond (c (cdr c))
          ((string= name \"MODUS_FASL\") \"0\")
          (t nil))))
"
           "
(defun %cli-getenv (name) nil)
") *cl-repl-rpi-core-source* "
" (format nil "(defun %core-addr () #x~X)" (%x64-core-addr)) "
;; The Pi's restore diagnostics do not apply here: its skip window is timed by
;; the BCM2835 system timer at #x3F003004, which on x86 never advances (the
;; wait never ends, and only a byte on serial -- which SKIPS the restore --
;; leaves it), and its progress word #x111F1F00 is inside the bare x64 heap.
;; Back to lib/save-image.lisp's defaults.  Last definition wins.
(defun %core-progress (k) k)
;; ENOUGH RAM FOR WHAT THE CORE COVERS.  A core restores the JIT arena at 0x30000000 and runs from
;; it, and the JIT's bump runs across all of [#x30000000, #x38000000).  The UEFI stub backs each
;; 2 MB page of it with RAM the firmware hands out (EMIT-UEFI-ARENA-ALLOC; the count at #x1B0D8),
;; and a page it could not back stays identity-mapped -- on a machine without RAM there the code
;; went into nothing and faulted somewhere unrelated (measured under QEMU at -m 768 before the
;; remap: no desk, no reason).  So test the last words of every page; if one is not RAM, say so
;; and boot the plain REPL instead.
(defun %core-pre-restore ()
  (let ((bad nil))
    (dotimes (i 64)
      (let ((a (+ #x30000000 (* i #x200000) #x1FFFF0)))
        (setf (mem-ref a :u32) #x1234567 (mem-ref (+ a 4) :u32) #x7654321)
        (unless (and (= (mem-ref a :u32) #x1234567) (= (mem-ref (+ a 4) :u32) #x7654321))
          (setq bad i) (return))))
    (if (null bad)
        t
        (progn
          (write-string-serial \"core: not restored -- the JIT arena's 2 MB page \")
          (print-dec bad)
          (write-string-serial \" at 0x30000000 has no RAM behind it (the firmware gave \")
          (print-dec (mem-ref #x1B0D8 :u32))
          (write-string-serial \" of 64 pages above the core)\")
          (write-char-serial 10)
          nil))))
;; AN ALLOCATION THAT DOES NOT FIT AFTER A FULL COLLECTION.  The sized checks call this
;; (translate-x64, %X64-BARE-EXHAUSTED-TARGET); before it they went ahead and ran past the limit
;; into memory the next collection copies over -- measured: extracting a 13 MB tarball on the 104
;; MB-semispace desk came back as a truncated, corrupt list.  An ERROR, not a STORAGE-CONDITION:
;; a desk window's or a command's (error (e) ...) handler takes it, which is the point.
(defun %heap-exhausted ()
  (error \"heap exhausted: an allocation does not fit after a full collection\"))
;; THE GEOMETRY, READ EXACTLY.  boot-x64's stub stores the GC control block and
;; the MCGC config words RAW (as hosted x64's does), so lib/save-image.lisp's
;; mem-ref :u64 defaults HALVE them: a core saved with them claimed its heap
;; started at #x08000800 and saved 136 MB of RAM below the real heap
;; (#x10001000), then refused to restore.  Hosted x64's overrides
;; (build-generic-cli), with the bare kind bitmap: [bitmap base] + the delta
;; word at #x10000F98, which the bare stub stores.
(defun %core-from-start () (%gc-read64 #x10000040))
(defun %core-to-start () (%gc-read64 #x10000048))
(defun %core-space-size () (%gc-read64 #x10000050))
(defun %core-page-base () (%gc-read64 #x10000E00))
(defun %core-bitmap-base () (%gc-read64 #x10000E18))
(defun %core-cons-bitmap-base () (+ (%core-bitmap-base) (%gc-read64 #x10000F98)))
;; %RESTORE-IMAGE reads the header to (+ (%CORE-HEAP-BASE from) 256): from - 512
;; there is the metadata page itself on this layout.  A free page under the
;; io-buf page instead.
(defun %core-heap-base (from) #x0FEFF000)
;; The metadata window, with the JIT constant-vector root (0x10000F00) restored
;; IN PLACE: JIT code in the arena reads its constants through it (hosted x64's).
(defun %core-restore-window (fd stage)
  (%core-slice fd stage #x60)
  (%core-slice fd #x10000060 8)
  (%core-slice fd stage #x18)
  (%core-slice fd #x10000080 16)
  (%core-slice fd stage #xB8)
  (%core-slice fd #x10000148 8)
  (%core-slice fd stage #x20)
  (%core-slice fd #x10000170 8)
  (%core-slice fd stage #xD88)
  (%core-slice fd #x10000F00 8)
  (%core-slice fd stage #x98)
  (%core-slice fd #x10000FA0 16)
  (%core-slice fd #x10000FB0 8)
  (%core-slice fd stage #x18)
  (%core-slice fd #x10000FD0 8)
  (%core-slice fd stage #x28))
;; THE CORE IS ONE CONTIGUOUS RANGE HERE.  The Pi's %CORE-READ-ALL above also follows a
;; SPLIT core (U-Boot's netboot leaves the tail at a spill address) through a descriptor
;; word at 0x111F1F20, which the Pi's %CORE-PRE-RESTORE clears in its Device RAM.  On
;; this layout 0x111F1F20 is INSIDE THE HEAP: once a restored heap reached past it (a desk's
;; ~35 MB did; a small core's did not), whatever object landed there read as a slot end,
;; and every later slice -- the bitmaps, then the JIT arena -- was taken from the wrong
;; place.  The restored process then ran bytecode as code (measured: the arena at
;; 0x307A5000 held x86 in the core file and MVM bytecode after the restore).
(defun %core-read-all (fd addr len)
  (let ((src (%gc-read64 fd)) (padded (logand (+ len 7) -8)))
    (%core-copy-words addr src len)
    (%gc-write64 fd (+ src padded))
    len))
;; THE CONS-KIND BITMAP's offset from the object-start bitmap: bare x64 stores it at run time
;; (#x10000F98, EMIT-X64-ADD-KIND-DELTA), where the hosted CLI bakes a constant.  The Lisp walks
;; that parse objects -- %CENSUS-CONS-BITMAP, so the generational audits and ROOM -- read it
;; here; without it they took address 0 for the bitmap and misparsed the first object.  (The
;; attested builder's lib/bare-build-host.lisp defines the same.)
(defun %core-kindbitmap-delta () (%gc-read64 #x10000F98))
"
       (if *x64-dyn-heap-p* *x64-dyn-heap-core-source* "")
       ;; THE ATTESTED BUILDER keeps the clock under SNP (its log's times, the hot-function JIT's
       ;; budget), but at a NOMINAL rate: measuring the TSC takes the PIT, a device of the host's,
       ;; and the host can scale and offset the TSC anyway.  2.0 GHz is the EPYC 7C13's.
       (if (and (boundp 'modus.mvm::*x64-snp-mode*) modus.mvm::*x64-snp-mode* (not *x64-builder-image-p*))
           ""
           (concatenate 'string "
;;; THE CLOCK ON A BARE PC.  Trap #x0311 (CNTFRQ) answers 0 on bare x64 -- no
;;; OS clock to measure the TSC against -- and cl-fileio's defaults are a Linux
;;; syscall, so GET-INTERNAL-REAL-TIME read 0 and the hot-function JIT's 10 ms
;;; budget never fired: one expensive call never promoted its DEFUN.  The
;;; reference is the 8254's channel 2, as in Linux's pit_calibrate_tsc: gate on
;;; and speaker off (port #x61), mode 0 with a 10 ms count, and OUT2 (#x61 bit
;;; 5) rises at zero.  Measured once, kept in a global SET at run time (a
;;; DEFVAR initform does not run here).  No PIT answering within ~5 s of TSC
;;; (a chipset that gates it off) leaves 0, \"no clock\", the old answer.  Not
;;; under SEV-SNP: that guest must not touch legacy ports.
;;;   KEPT IN A WORD, NOT A SYMBOL (2026-12-14): every GET-INTERNAL-REAL-TIME asks for the rate, and
;;; BOUNDP + SYMBOL-VALUE of a quoted symbol in image code look the symbol up by name -- 22% of an
;;; idle T420 desk's samples (vessel bare-perf).  The word is hosted x64's (#x10000CB8, mvm/
;;; fixed-addresses :X64-TSC-HZ), cleared by the kernel prologue (RAM is not zeroed) and by
;;; %CORE-POST-RESTORE: a core carries the heap, and with the rate in a symbol the T420 desk ran
;;; its clocks at the rate measured where its core was built -- a 2.0 GHz build host under
;;; QEMU, against the T420's 2.49 GHz: every interval 25% short.  Only a plausible rate is
;;; taken from the word.
"
            (if *x64-builder-image-p*
                "(defun %pc-tsc-hz () 2000000000)
"
                "(defun %pc-tsc-hz ()
  (let ((hz (mem-ref #x10000CB8 :u64)))
    (if (and (> hz 10000000) (< hz 100000000000))
        hz
        (let ((latch 11932))
          (io-out-byte #x61 (logior (logand (io-in-byte #x61) #xFC) 1))
          (io-out-byte #x43 #xB0)
          (io-out-byte #x42 (logand latch #xFF))
          (io-out-byte #x42 (ash latch -8))
          (let ((t0 (rdtsc)) (cap 17179869184))
            (loop while (and (zerop (logand (io-in-byte #x61) #x20))
                             (< (- (rdtsc) t0) cap)))
            (let* ((dt (- (rdtsc) t0))
                   (v (if (< dt cap) (floor (* dt 1193182) latch) 0)))
              (setf (mem-ref #x10000CB8 :u64) v)
              v))))))
")
            "(defun %core-post-restore () (setf (mem-ref #x10000CB8 :u64) 0) nil)
(defun get-internal-real-time ()
  (let ((hz (%pc-tsc-hz)))
    (if (> hz 0)
        (let ((ticks (rdtsc)))
          (+ (* (floor ticks hz) 1000000)
             (floor (* (mod ticks hz) 1000000) hz)))
        0)))
(defun %irt-ns ()
  (let ((hz (%pc-tsc-hz)))
    (if (> hz 0)
        (let ((ticks (rdtsc)))
          (+ (* (floor ticks hz) 1000000000)
             (floor (* (mod ticks hz) 1000000000) hz)))
        0)))
(defun %irun-ns () (%irt-ns))
;;; THE DATE, as the boards have it: seconds since boot on the same clock, plus an offset
;;; SET-UNIVERSAL-TIME stores once something knows the date (the T420 desk: SNTP, or the
;;; CMOS clock).  cl-fileio's GET-UNIVERSAL-TIME is a Linux syscall, which answers ~0 here,
;;; and without a SET-UNIVERSAL-TIME the desk redefined GET-UNIVERSAL-TIME with a closure --
;;; which late-bound callers saw and its own native code did not (the Clock read 19:00:00).
(defun %pc-uptime-s ()
  (let ((hz (%pc-tsc-hz))) (if (> hz 0) (floor (rdtsc) hz) 0)))
(defun get-universal-time ()
  (+ (%pc-uptime-s)
     (if (boundp '*universal-time-offset*) (symbol-value '*universal-time-offset*) 0)))
(defun set-universal-time (ut)
  \"Tell this PC what time it is: UT (seconds since 1900) now.  UT.\"
  (setf (symbol-value '*universal-time-offset*) (- ut (%pc-uptime-s)))
  ut)
")))
      (concatenate 'string
        (string #\Newline)
        (mvm-text "lib/fdt.lisp")
        (string #\Newline)
        ;; the A53 performance counters (pmu-measure, pmu-start/pmu-read): EL2 only
        (mvm-text "lib/a64-pmu.lisp")
        "
(defun %cli-getenv (name) (%bootargs-lookup (%fdt-bootargs) name))
;;; THE CLOCK ON BARE METAL.  cl-fileio.lisp's GET-INTERNAL-REAL-TIME and
;;; GET-UNIVERSAL-TIME wrap a Linux syscall in a handler-case, expecting the
;;; bare-metal case to fall through to a counter.  It cannot: an SVC with no
;;; OS is a synchronous exception, and on a Pi that is the silent `!!FAULT'
;;; spin (ESR 0x56000000 = EC 0x15, SVC from AArch64) -- the fault was
;;; measured at GET-INTERNAL-REAL-TIME+0xbc inside a restored quicklisp core.
;;; Nothing on the board may reach syscall3; route both to the CNTVCT
;;; counter, exactly as %timer-universal-time's docstring says a bare-metal
;;; build must select explicitly.  MICROSECONDS: the boot init below sets
;;; internal-time-units-per-second to 1000000 (the hosted definition), and
;;; this used to return milliseconds against it — every bare-metal timing
;;; read 1000× too small (a 20 s reel decode on the Zero 2 W reported as
;;; 20 ms, 2026-09-10).  Split the division so the product never leaves
;;; the fixnum range: CNTVCT at 19.2/54 MHz × 10^6 overflows 62 bits in days.
(defun get-internal-real-time ()
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0))
        (let ((ticks (rdtsc)))
          (+ (* (floor ticks hz) 1000000)
             (floor (* (mod ticks hz) 1000000) hz)))
        0)))
;;; THE DATE is not the machine's to know: no RTC, so the counter is seconds since boot.
;;; SET-UNIVERSAL-TIME is how something that does know (an SNTP answer, net/bare-sockets.lisp
;;; BARE-NTP-TIME) tells it; the offset is a global SET at run time (a DEFVAR initform does not
;;; run here), unbound -- 0 -- in a core saved before anybody did, which is right: the counter
;;; restarts with every boot.
(defun get-universal-time ()
  (+ (%timer-universal-time)
     (if (boundp '*universal-time-offset*) (symbol-value '*universal-time-offset*) 0)))
(defun set-universal-time (ut)
  \"Tell a board with no clock that it is UT (seconds since 1900) now.  UT.\"
  (setf (symbol-value '*universal-time-offset*) (- ut (%timer-universal-time)))
  ut)
;;; ... and the nanosecond seams under them, which the hot-function JIT calls
;;; directly to time interpreted calls: cl-fileio.lisp's defaults are the same
;;; clock_gettime SVC, so the first DEFUN trampoline on the board faulted
;;; (ESR 0x56000000, during the boot-time eval of the baked compat source).
;;; One core and no scheduler, so run time is real time.
(defun %irt-ns ()
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0))
        (let ((ticks (rdtsc)))
          (+ (* (floor ticks hz) 1000000000)
             (floor (* (mod ticks hz) 1000000000) hz)))
        0)))
(defun %irun-ns () (%irt-ns))
"
        (if *cl-repl-rpi-p* *cl-repl-rpi-core-source* "")
        ;; a core from a file on the card when the firmware placed none; REBOOT (:TRYBOOT)
        (if *cl-repl-rpi-p* (mvm-text "lib/core-from-card.lisp") "")
        ;; PACKED (UNSIGNED-BYTE 32) AND DOUBLE-FLOAT VECTORS ON (prelude.lisp %U32-VECTORS-P,
        ;; %F64-VECTORS-P), on bare AArch64 (the Pi and QEMU virt): the layout hosted AArch64
        ;; has (build-aarch64-cli), so a pea's AArch64 layer is one for both.  Not in the
        ;; shared core source above, which the bare x64 images include too and whose
        ;; compilers do not set *U32-VECTORS-P*
        (if (or *cl-repl-rpi-p* *cl-repl-virt-p*)
            ;; ... and no 32-bit (#x15) strings in-image, as hosted AArch64 and this build's own
            ;; compile (*STRING32-P* NIL).  Here, not beside the shared block's %NARROW-STRINGS-P:
            ;; the bare x64 images have them, as hosted x64 does
            (format nil "~%(defun %u32-vectors-p () t)~%(defun %f64-vectors-p () t)~%(defun %string32-strings-p () nil)~%")
            "")
        ;; GPIO / system timer / activity LED (what the mini-Lisp rpi-periph image had).
        (if *cl-repl-rpi-p* (%rpi-net-text "bcm2835-gpio.lisp") "")))))





;;; DIVERGENCE 2 — WHO ZEROES THE BSS-EQUIVALENT SLOTS.
;;;
;;; The Pi's boot/boot-rpi-cl.lisp step 0 bulk-zeroes 0x10000000..0x10001000
;;; plus 0x10010000 before a single Lisp instruction runs (see the :rpi branch
;;; below for why that is the only legal place for the BULK form).
;;; boot/boot-aarch64.lisp's fixpoint entry does not: it builds page tables,
;;; brings up the UART and jumps.  So on :virt kernel-main has to do it, and it
;;; has to do it BEFORE the banner, not after — write-string-serial resolves a
;;; global, which walks the alist head at 0x10000080, so a banner printed over
;;; garbage is a fault before any diagnostic exists to report it.  (QEMU zero-
;;; fills DRAM, which is exactly why this must be written down rather than
;;; relied upon: it is invisible under emulation and fatal on silicon.)
;;;
;;; The list is an ENUMERATION and therefore has the weakness the :rpi comment
;;; names — a newly added metadata word will not be here.  It is the same list
;;; mvm/build-aarch64-ansi.lisp's kernel-main uses, which is the authority for
;;; what QEMU virt needs, plus 0x10000F00 (the DTB pointer slot lib/fdt.lisp
;;; reads; nothing on virt writes it, and %FDT-PLAUSIBLE-P must see a
;;; deterministic 0 rather than whatever the firmware left).
;;;
;;; NOT ZEROED, deliberately: 0x10000160/168, the code_base/code_end pair
;;; emit-aarch64-code-bounds-init wrote during boot.  FUNCTIONP's range arm
;;; depends on them.
(defvar *cl-repl-virt-kernel-prologue* "
  ;; BSS-EQUIVALENT INIT, first thing: see the build script's comment.
  (setf (mem-ref #x10000080 :u64) 0)
  ;; The global-cell cache root + its init guard.  Hosted, the kernel zeroes
  ;; the BSS; on bare metal this window is ordinary RAM and a non-fixnum
  ;; garbage word here would be dereferenced as the cache vector by the first
  ;; compiled special read.
  (setf (mem-ref #x10000FA0 :u64) 0)
  (setf (mem-ref #x10000FA8 :u64) 0)
  (setf (mem-ref #x10000FB0 :u64) 0)   ; static-literal vector root
  (setf (mem-ref #x10000088 :u64) 0)
  (setf (mem-ref #x10000090 :u64) 0)
  (setf (mem-ref #x10000098 :u64) 0)
  (setf (mem-ref #x10000148 :u64) 0)
  (setf (mem-ref #x10000150 :u64) 0)
  (setf (mem-ref #x10000158 :u64) 0)
  (setf (mem-ref #x10000170 :u64) 0)
  (setf (mem-ref #x10000180 :u64) 0)
  (setf (mem-ref #x10000188 :u64) 0)
  (setf (mem-ref #x10000190 :u64) 0)
  (setf (mem-ref #x10000198 :u64) 0)
  (setf (mem-ref #x100001A0 :u64) 0)
  (setf (mem-ref #x100001A8 :u64) 0)
  (setf (mem-ref #x100001B0 :u64) 0)
  (setf (mem-ref #x100001B8 :u64) 0)
  (setf (mem-ref #x100001C0 :u64) 0)
  (setf (mem-ref #x100001C8 :u64) 0)
  (setf (mem-ref #x100001D0 :u64) 0)
  (setf (mem-ref #x10000C10 :u64) 0)
  (setf (mem-ref #x10000C18 :u64) 0)
  (setf (mem-ref #x10000C20 :u64) 0)
  (setf (mem-ref #x10000C30 :u64) 0)
  (setf (mem-ref #x10000C38 :u64) 0)
  (setf (mem-ref #x10000C40 :u64) 0)
  (setf (mem-ref #x10000C48 :u64) 0)
  (setf (mem-ref #x10000C50 :u64) 0)
  (setf (mem-ref #x10000C58 :u64) 0)
  (setf (mem-ref #x10000C70 :u64) 0)
  (setf (mem-ref #x10000C80 :u64) 0)
  (setf (mem-ref #x10000CD0 :u64) 0)
  (setf (mem-ref #x10000CD8 :u64) 0)
  (setf (mem-ref #x10000D40 :u64) 0)
  (setf (mem-ref #x10000D48 :u64) 0)
  (setf (mem-ref #x10000D50 :u64) 0)
  (setf (mem-ref #x10000D58 :u64) 0)
  (setf (mem-ref #x10000D60 :u64) 0)   ; main's binding stack (prelude): none
  (setf (mem-ref #x10000DA0 :u64) 0)
  (setf (mem-ref #x10000F00 :u64) 0)
  (setf (mem-ref #x10000FD0 :u64) 0)
  ;; #286 GC pause-statistics block (start/total/max/last/bytes/lastb).  The
  ;; native collector ACCUMULATES into F28/F30/F40, so garbage here is not a
  ;; wrong first reading, it is a permanently wrong reading.  The Pi gets these
  ;; from boot-rpi-cl.lisp's bulk zero of 0x10000000..0x10001000; QEMU virt has
  ;; no bulk form, hence these six lines.  See mvm/gc.lisp's slot map.
  (setf (mem-ref #x10000F20 :u64) 0)
  (setf (mem-ref #x10000F28 :u64) 0)
  (setf (mem-ref #x10000F30 :u64) 0)
  (setf (mem-ref #x10000F38 :u64) 0)
  (setf (mem-ref #x10000F40 :u64) 0)
  (setf (mem-ref #x10000F48 :u64) 0)
  (setf (mem-ref #x10000F50 :u64) 0)
  ;; Handler-stack depth (AArch64 helpers) -- 0x10010000, not x64's 0x10000400.
  (setf (mem-ref #x10010000 :u64) 0)

  ;; Banner: proves native code is executing and the UART is alive before any
  ;; runtime init runs.  cross.lisp bound the serial base from the boot
  ;; descriptor (+tdk-uart-va+ = VA 0x20000000 -> PA 0x09000000, the QEMU virt
  ;; PL011), so this is the first thing that exercises the page tables.
  (write-string-serial \"MODUS-CL\")
  (write-char-serial 10)

  ;; GC METADATA -- must precede the first allocation.  Identical geometry to
  ;; the Pi image: 112 MB split into two 56-MB semispaces, from-start
  ;; 0x09000000, to-start 0x0C800000, stack scan base = the boot SP
  ;; (+tdk-stack-va+ = 0x08000000).  boot-aarch64.lisp sets x24/x25 from
  ;; +tdk-cons-base-va+ / +tdk-cons-limit-va+, which are those same values.
  (%gc-init #x09000000 #x07000000 #x08000000)

  ;; #160 OBJECT-START + CONS-KIND BITMAPS -- see the :rpi branch for the full
  ;; rationale.  Same addresses: VA 0x05000000 / 0x05100000 are L2[40]/L2[40]
  ;; here, i.e. normal cacheable DRAM at PA 0x45000000, clear of both the image
  ;; and the stack.  Asserted at build time below.
  (%rpi-gc-bitmap-init #x05000000 #x05100000 #xE0000)

  ;; NO (setup-irq) / (nic-irq-unmask) here.  The ANSI gate runner needs the
  ;; GICv2 + vtimer for its per-test deadline; a REPL polls the UART and wants
  ;; no interrupts at all, so *AARCH64-SETUP-IRQ-ENABLE* stays NIL below.

")

;; (*LISP-SPIN-AT* / %LISP-SPIN-FORM: MODUS_LISP_SPIN_AT, described below; defined here
;; because the x64 prologue already uses them: k-prologue, k-zeroed, k-serial.)
(defvar *lisp-spin-at*
  (let ((v (sb-ext:posix-getenv "MODUS_LISP_SPIN_AT")))
    (and v (plusp (length v)) (string-downcase v))))
(defun %lisp-spin-form (name)
  (if (equal name *lisp-spin-at*)
      (progn (format t "~&;; Lisp boot: SPIN POINT at ~A~%" name) "  (loop)
")
      ""))
;;; ARCH SLOT: hardware setup that must precede the FIRST allocation.
(defvar *cl-repl-x64-kernel-prologue*
  (concatenate 'string
  (%lisp-spin-form "k-prologue")
  "
  (setf (mem-ref #x10000080 :u64) 0)   ; global variable table head
  ;; The global-cell cache root + its init guard.  Hosted, the kernel zeroes
  ;; the BSS; on bare metal this window is ordinary RAM and a non-fixnum
  ;; garbage word here would be dereferenced as the cache vector by the first
  ;; compiled special read.
  (setf (mem-ref #x10000FA0 :u64) 0)
  (setf (mem-ref #x10000FA8 :u64) 0)
  (setf (mem-ref #x10000FB0 :u64) 0)   ; static-literal vector root
  (setf (mem-ref #x10000088 :u64) 0)   ; symbol intern table
  (setf (mem-ref #x10000090 :u64) 0)   ; MV count
  (setf (mem-ref #x10000098 :u64) 0)   ; MV values
  (setf (mem-ref #x10000C30 :u64) 0)   ; fault diag slots
  (setf (mem-ref #x10000C38 :u64) 0)
  (setf (mem-ref #x10000C40 :u64) 0)
  (setf (mem-ref #x10000C48 :u64) 0)
  (setf (mem-ref #x10000C50 :u64) 0)
  (setf (mem-ref #x10000C58 :u64) 0)
  (setf (mem-ref #x10000DA0 :u64) 0)   ; safepoint boundary
  (setf (mem-ref #x10000CB8 :u64) 0)   ; the TSC's rate (%PC-TSC-HZ): measured on this machine
"
  (%lisp-spin-form "k-zeroed")
  (%x64-boot-square-src 13)
  "  (write-string-serial \"MODUS-CL\")
  (write-char-serial 10)
"
  (%lisp-spin-form "k-serial")))

;;; :I386 arm of DIVERGENCE 2.  Same slots as the :X64 prologue, but written
;;; :U32 — a 32-bit target has no business storing :U64, and on i386
;;; compile-mem-ref splits a promoting width into two halves.  (That split is
;;; buggy for a general value — it writes the LOW half into both — but zero is
;;; zero either way, and being explicit costs nothing.)  Each 64-bit slot is
;;; zeroed as two words so the upper half cannot be left as garbage.
(defvar *cl-repl-i386-kernel-prologue*
  (with-output-to-string (s)
    (dolist (addr '(#x10000080     ; global variable table head
                    #x10000088     ; symbol intern table
                    #x10000090     ; MV count
                    #x10000098     ; MV values
                    #x10000C30 #x10000C38 #x10000C40   ; fault diag slots
                    #x10000C48 #x10000C50 #x10000C58
                    #x10000D60     ; main's binding stack (prelude): none
                    #x10000DA0))   ; safepoint boundary
      (format s "  (setf (mem-ref #x~X :u32) 0)~%" addr)
      (format s "  (setf (mem-ref #x~X :u32) 0)~%" (+ addr 4)))
    (format s "  (write-string-serial \"MODUS-CL\")~%")
    (format s "  (write-char-serial 10)~%")))

;;; :X64 arm of DIVERGENCE 2 — boot-x64.lisp's stub writes the MCGC config page
;;; itself (mcgc-store #x10000E00 ...) before kernel-main; only the runtime's
;;; own BSS-equivalent slots need zeroing (the list the retired standalone
;;; build-x64-cl-repl.lisp driver zeroed).
(defvar *cli-arch-kernel-prologue*
 (if *cl-repl-32-p*
  *cl-repl-i386-kernel-prologue*
 (if *cl-repl-x64-p*
  *cl-repl-x64-kernel-prologue*
  (if *cl-repl-virt-p*
      *cl-repl-virt-kernel-prologue*
      "
  ;; The HDMI console's ready word (net/hdmi-console.lisp) is in Device RAM,
  ;; which survives a board reset: clear it before the first character, or the
  ;; banner below is drawn into the previous boot's framebuffer.
  (setf (mem-ref #x111F0800 :u32) 0)
  ;; The message log (lib/bare-log.lisp) is in the same window and is KEPT across a
  ;; reset on purpose: count this boot, so the previous one's messages stay readable.
  (%kmsg-boot)
  ;; ... and the serial ring (dmesg), also kept: this boot starts where the last one ended
  (%serial-ring-boot)
  ;; Same for net/bare-sync.lisp's mutex arena: its cell count and clock.
  (setf (mem-ref #x111F2000 :u32) 0)
  (%gc-write64 #x111F2008 0)
  ;; ... and the I/O core's copy helpers' magic word (net/r8152.lisp R8152-META + 16).
  ;; Its code page is this boot's to hand out again, so a magic the previous boot left
  ;; made R8152-ENSURE-HELPERS trust a page now holding other code: after a warm reset
  ;; the first received frame jumped into the thread layer's core-entry stub and the
  ;; network core faulted (address 0 under QEMU, DRAM's fill pattern on a Zero).
  (setf (mem-ref #x11404010 :u32) 0)
  ;; ... and net/bare-threads.lisp's (cacheable: the SMP mutexes need exclusives).
  (setf (mem-ref #x10300000 :u32) 0)
  (%gc-write64 #x10300008 0)
  ;; ... and the main thread's time-slice deadline (net/bare-threads.lisp, PREEMPTION):
  ;; a threaded image's loops read it, and DRAM is not zero at reset.
  (%gc-write64 #x10083F00 0)
  ;; ... and the shared-store guard's resume address and main's marker, which the
  ;; threaded fault vector reads (net/bare-threads.lisp %BT-GUARD-TRAP).
  (%gc-write64 #x10213028 0)
  (%gc-write64 #x10213030 0)
  (%gc-write64 #x10005058 0)
  ;; Banner first: proves native code is executing and the UART is alive
  ;; before any runtime init runs.
  (write-string-serial \"MODUS-CL\")
  (write-char-serial 10)

  ;; NO BSS-EQUIVALENT INIT HERE.  It used to be a ~22-entry list of individual
  ;; (setf (mem-ref #x1000xxxx :u64) 0) slots, and it was wrong twice over: it
  ;; ran AFTER the banner above — so write-string-serial's own global reads
  ;; already walked the garbage alist head at 0x10000080 — and an enumeration
  ;; can only cover the slots someone remembered, leaving any newly added
  ;; metadata word uninitialised on hardware and fine under emulation.
  ;; boot/boot-rpi-cl.lisp step 0 now bulk-zeroes 0x10000000..0x10001000 plus
  ;; 0x10010000 before a single Lisp instruction runs, which is also the only
  ;; place the bulk form is legal: the two words that must survive
  ;; (0x10000F00 DTB pointer, 0x10000160/168 code bounds) are written by that
  ;; same preamble afterwards.

  ;; GC METADATA — must precede the first allocation.  The x64 bare image gets
  ;; this from boot-x64.lisp's kernel64 entry; the AArch64 boot publishes only
  ;; x24/x25, so kernel-main has to publish the semispace metadata itself
  ;; (same call the QEMU-virt bare image makes).  Heap is 112 MB split into two
  ;; 56-MB semispaces: from-start 0x09000000, to-start 0x0C800000.
  ;; boot-rpi-cl.lisp sets x25 = the midpoint so the first overflow trips the GC
  ;; trampoline rather than running off the end of the from-space.  The third
  ;; argument is the conservative stack scan base — keep it equal to the boot
  ;; SP (+rpi-cl-stack-top+).  The geometry is boot-rpi-cl.lisp's memory map
  ;; (+rpi-cl-heap-base+ .. +rpi-cl-heap-end+); %RPI-MEMORY-MAP-ASSERTS checks
  ;; that these literals agree with it.
  ;; The size is the board's (%RPI-HEAP-END).  The stub set the allocation limit for the
  ;; smallest board's midpoint, which is below this one, so raise it the same guard short
  ;; of the new midpoint.  Nothing has allocated yet.
  (let* ((top (%rpi-arm-ram-top))
         (size (- (%rpi-heap-end top) #x12000000)))
    (%gc-init #x12000000 size #x08000000)
    (set-alloc-limit (- (+ #x12000000 (ash size -1)) #x100000)))

  ;; #160 OBJECT-START + CONS-KIND BITMAPS, bare-metal flavour.
  ;;
  ;; %gc-bitmap-init (gc.lisp) reserves these with %mmap-exec-page, which does
  ;; not exist here, so bare metal had NO bitmap: %gc-is-start degraded to T and
  ;; every conservative candidate was copied.  That was survivable only while
  ;; the collector forwarded almost nothing (the %gc-read64 word/2 bug, fixed in
  ;; b65730c).  With forwarding actually working, false roots get copied using
  ;; DATA as a header — measured twice on this image: a copy loop walking off
  ;; DRAM (ESR #x97000010), and a false root near the top of the upper semispace
  ;; copying past 0x10000000 onto the GC metadata at 0x10000040, i.e. the
  ;; collector overwriting its own saved_rsp (tell: phase trace 12345 -> 1S2345).
  ;;
  ;; Fixed RAM instead of mmap.  1 bit / 16-byte granule over everything a heap
  ;; object may live in -- the JIT arena, the thread heaps and region 0, i.e.
  ;; 0x09000000 .. 0x20000000 -- = 0x17000000/128 = 0x2E0000 bytes per bitmap, at
  ;; 0x08000000 / 0x08400000: above the main stack top, below the JIT arena.  Both
  ;; bounds are asserted at build time.  MUST run before the
  ;; first allocation (init-symbol-table, just below) so every mutator alloc
  ;; records its start bit, and after %gc-init because page_base is read from
  ;; from_start.
  ;;
  ;; DRAM is not guaranteed zero at reset, so the regions are cleared explicitly
  ;; — a stale bit would validate a false root, which is the whole failure this
  ;; exists to prevent.  Non-allocating: raw mem-ref stores only.
  ;; FIRST the firmware's device tree is moved out of their way (lib/fdt.lisp
  ;; %FDT-KEEP): QEMU puts it where the threaded build's bitmaps go.
  (%fdt-keep)
  (%rpi-gc-bitmap-init #x08000000 #x08400000 #x2E0000 #x09000000)
  ;; What the board gave region 0 (allocating is legal from here on).
  (write-string-serial \"HEAP=2x\")
  (print-dec (ash (%gc-space-size) -20))
  (write-string-serial \"MB RAM=\")
  (print-dec (ash (%rpi-arm-ram-top) -20))
  (write-string-serial \"MB\")
  (write-char-serial 10)

  ;; NOTE: no (setup-irq) / (nic-irq-unmask) here.  Those program a GICv2,
  ;; which a BCM2837 does not have (it uses the BCM interrupt controller), and
  ;; nothing in this image needs interrupts — the REPL polls the UART.

")))) ; i386 / x64 / virt / rpi

;;; ARCH SLOT: spliced immediately AFTER (init-all-globals) and before the shared
;;; ANSI-constant block.  Its documented purpose is the *cstr-scratch* /
;;; *io-buf-addr* pair, and those are the reason the slot exists at all — on this
;;; board cl-fileio.lisp's defvar thunks restore #x1DF00000 / #x1DE00000, which
;;; are outside the declared heap.  The rest of the block is the same class:
;;; globals whose init thunks either do not run (limitation #7) or run with a
;;; hosted value.  (%init-clos-protocol used to be here too; the shared
;;; kernel-main now calls it, just before this slot.)
;;;
;;; It also carries the #271 DTB REPORT — one line naming the device-tree
;;; pointer the firmware passed, the /chosen/bootargs string read out of it, and
;;; the value of MODUS_PROBE.  It lives HERE, and not in the epilogue, for one
;;; reason: this is the earliest point in kernel-main at which allocation is
;;; legal (heap up, globals initialised) and it is still BEFORE the :GENERA and
;;; ASDF installers, which are the first real consumers of %CLI-GETENV.  So the
;;; boot log states what the machine was told before anything acts on it — and
;;; it is the call that populates lib/fdt.lisp's cache, which means the walk
;;; happens at a point where a fault would be attributable, rather than inside
;;; an installer's handler-case.  Wrapped, because a diagnostic must never be
;;; the thing that stops a boot.
;; SMP (MODUS_RPI_THREADS=1): the per-core thread heaps live at 0x0D000000..0x10000000
;; (net/bare-threads.lisp), below region 0.  The collector rejects any root whose granule
;; has no start bit, and the Pi's bitmaps cover everything a heap object may live in --
;; page_base 0x09000000 up to 0x20000000 -- for every Pi build, threaded or not.
(defvar cl-user::*rpi-threads-p*
  (and (or *cl-repl-rpi-p* *cl-repl-virt-p*)
       (let ((v (sb-ext:posix-getenv "MODUS_RPI_THREADS")))
         (and v (> (length v) 0) (string/= v "0")))))
;; ... and DRAM is not zero at reset (a cold Zero reads 0x55555555): the threads layer's
;; control words outside the window must start at zero, BEFORE a core restore -- the
;; thread table (its "cores are up" word made %BT-INIT skip starting them, so the desk
;; waited on cores that never ran), the whole sync-cell arena (a cell is a mutex word:
;; garbage is a HELD lock, and its own allocation lock is at +0x10), and the JIT bump
;; word, which the restore reads before anything sets it.  A restore then brings the
;; saved arena back (%CORE-EXTRA-*).
;; :VIRT has no such line (its prologue predates the threads layer): give it the
;; Pi's zeroing first, after its handler-depth line, so the edit below applies.
(when (and cl-user::*rpi-threads-p* *cl-repl-virt-p*)
  (let* ((old "  (setf (mem-ref #x10010000 :u64) 0)")
         (at (search old *cli-arch-kernel-prologue*)))
    (unless at (error "SMP: the virt prologue's handler-depth line moved; update build-cl-repl-common"))
    (setq *cli-arch-kernel-prologue*
          (concatenate 'string (subseq *cli-arch-kernel-prologue* 0 (+ at (length old)))
                       "
  ;; net/bare-threads.lisp's words outside its tables (see the :rpi prologue).
  (setf (mem-ref #x10300000 :u32) 0)
  (%gc-write64 #x10300008 0)
  (%gc-write64 #x10083F00 0)
  (%gc-write64 #x10213028 0)
  (%gc-write64 #x10213030 0)
  (%gc-write64 #x10005058 0)"
                       (subseq *cli-arch-kernel-prologue* (+ at (length old)))))))
(when cl-user::*rpi-threads-p*
  (let* ((old "  (%gc-write64 #x10005058 0)")
         (at (search old *cli-arch-kernel-prologue*))
         (new "  (%gc-write64 #x10005058 0)
  (let ((a #x10213000)) (loop (when (>= a #x10214000) (return nil)) (setf (mem-ref a :u64) 0) (setq a (+ a 8))))
  (let ((a #x10300000)) (loop (when (>= a #x10380000) (return nil)) (setf (mem-ref a :u64) 0) (setq a (+ a 8))))
  (setf (mem-ref #x08FFFFF0 :u64) 0)"))
    (unless at (error "SMP: the prologue's guard-marker line moved; update build-cl-repl-common"))
    (setq *cli-arch-kernel-prologue*
          (concatenate 'string (subseq *cli-arch-kernel-prologue* 0 at) new
                       (subseq *cli-arch-kernel-prologue* (+ at (length old)))))))

(defvar *cli-arch-io-scratch-source*
  (if (or *cl-repl-x64-p* *cl-repl-mac68k-p* *cl-repl-ppcmac-p*)   ; no device tree to probe
      (concatenate 'string "  (setq *cstr-scratch* #x0FE00000)
  (setq *io-buf-addr*  #x0FF00000)
  (setq *scratch-mmapped* nil)
  (setq *filesystem* nil)
  (setq *default-pathname-defaults* \"/\")
  (setq *gensym-counter* 0)
  (setq *gentemp-counter* 0)
  (setq internal-time-units-per-second 1000000)
  (setq most-positive-fixnum  4611686018427387903)
  (setq most-negative-fixnum -4611686018427387904)
"
      (if *cli-omit-ansi-test-aux* "" "  (%init-standard-chars)
")
      "  (%init-boole-constants)
  (setq *serial-repl-buf* nil)
  (setq *serial-repl-len* 0)
  (setq *serial-repl-cap* 0)
")
      "  (setq *cstr-scratch* #x0FE00000)
  (setq *io-buf-addr*  #x0FF00000)
  (setq *scratch-mmapped* nil)
  (setq *filesystem* nil)
  (setq *default-pathname-defaults* \"/\")
  (setq *gensym-counter* 0)
  (setq *gentemp-counter* 0)
  (setq internal-time-units-per-second 1000000)
  (setq most-positive-fixnum  4611686018427387903)
  (setq most-negative-fixnum -4611686018427387904)
  (%init-standard-chars)
  (%init-boole-constants)
  (handler-case
      (progn
        (write-string-serial \"DTB ptr=\")
        (print-dec (%fdt-base))
        (write-string-serial \" bootargs=[\")
        (let ((a (%fdt-bootargs)))
          (if (null a) (write-string-serial \"<none>\") (write-string-serial a)))
        (write-string-serial \"] MODUS_PROBE=[\")
        (let ((v (%cli-getenv \"MODUS_PROBE\")))
          (if (null v) (write-string-serial \"<nil>\") (write-string-serial v)))
        (write-string-serial \"]\")
        (write-char-serial 10))
    (t (c) nil))
  (setq *serial-repl-buf* nil)
  (setq *serial-repl-len* 0)
  (setq *serial-repl-cap* 0)
"))

;;; :I386: the shared text above is 64-bit.  Its two scratch buffers
;;; (#x0FE00000 / #x0FF00000) fall INSIDE the i386 heap (64 MB .. 512 MB), and
;;; its fixnum limits are 62-bit -- bignums on a 30-bit-fixnum target.  Moved
;;; below the heap (59 / 60 MB: above the page directory at 58 MB) and set to
;;; i386's fixnum range.
(when *cl-repl-32-p*
  (dolist (pair (append
                 ;; i386 runs the hosted picture: the hosted CLI's scratch pages
                 ;; in the fixed block (build-i386-cli.lisp).  :ARM32 the same,
                 ;; at the hosted arm32 CLI's addresses (build-arm32-cli.lisp):
                 ;; its boot stub maps only what the image uses, sized to the RAM.
                 (cond (*cl-repl-i386-p* '(("#x0FE00000" . "#x10004000")
                                           ("#x0FF00000" . "#x10008000")))
                       (*cl-repl-arm32-p* '(("#x0FE00000" . "#x10001000")
                                            ("#x0FF00000" . "#x10002000"))))
                 '(("4611686018427387903" . "1073741823")
                  ("-4611686018427387904" . "-1073741824"))))
    (let ((at (search (car pair) *cli-arch-io-scratch-source*)))
      (unless at (error "32-bit: ~A moved out of *CLI-ARCH-IO-SCRATCH-SOURCE*" (car pair)))
      (setq *cli-arch-io-scratch-source*
            (concatenate 'string (subseq *cli-arch-io-scratch-source* 0 at) (cdr pair)
                         (subseq *cli-arch-io-scratch-source* (+ at (length (car pair)))))))))

;;; :PPCMAC: the two scratch pages below boot-ppcmac's 128 MB of low RAM.  And
;;; getdents' 1 MB scratch: cl-fileio's #x1DD00000 is inside the 224 MB heap
;;; (#x10000000..#x1E000000).  The Mac has no getdents (no syscalls at all), so
;;; nothing should write it; the top MB of the low window (boot-ppcmac.lisp
;;; +PPCMAC-LOW-WINDOW+) is where a write would at least hurt nothing.
(when *cl-repl-ppcmac-p*
  (dolist (pair '(("#x0FE00000" . "#x07E00000") ("#x0FF00000" . "#x07F00000")))
    (let ((at (search (car pair) *cli-arch-io-scratch-source*)))
      (unless at (error "ppcmac: ~A moved out of *CLI-ARCH-IO-SCRATCH-SOURCE*" (car pair)))
      (setq *cli-arch-io-scratch-source*
            (concatenate 'string (subseq *cli-arch-io-scratch-source* 0 at) (cdr pair)
                         (subseq *cli-arch-io-scratch-source* (+ at (length (car pair))))))))
  (setq *cli-arch-io-scratch-source*
        (concatenate 'string *cli-arch-io-scratch-source*
                     "  (setq *%dirent-buf-addr* #x0FF00000)
")))

;;; :RPI: the two scratch pages were at the top of the old heap; boot-rpi-cl.lisp's
;;; memory map puts the thread heaps there now, and the pages in the free RAM above
;;; the runtime window, beside the scheduler block and the SSH state.
(when *cl-repl-rpi-p*
  (dolist (pair '(("#x0FE00000" . "#x10C00000") ("#x0FF00000" . "#x10D00000")))
    (let ((at (search (car pair) *cli-arch-io-scratch-source*)))
      (unless at (error "rpi: ~A moved out of *CLI-ARCH-IO-SCRATCH-SOURCE*" (car pair)))
      (setq *cli-arch-io-scratch-source*
            (concatenate 'string (subseq *cli-arch-io-scratch-source* 0 at) (cdr pair)
                         (subseq *cli-arch-io-scratch-source* (+ at (length (car pair)))))))))

;;; ============================================================
;;; NET BUILD (MODUS_NET_BUILD=1) — #209 rung 2: HTTP over the board's NIC
;;; ============================================================
;;;
;;; When enabled, append the board's net stack (arch adapter + NIC driver +
;;; IP/TCP/ARP/DHCP + HTTP client) to the image and drive a DHCP -> TCP ->
;;; HTTP GET pipeline from kernel-main.
;;;
;;; DIVERGENCE 3/4 — the NIC and its bring-up, and NOTHING else:
;;;   :rpi   arch-rpi-cl + dwc2 + usb + cdc-ether + r8152,   (cdc-ether-init)
;;;   :virt  arch-aarch64-cl + e1000,                        (pci-assign-bars
;;;                                                           + e1000-probe)
;;; net/ip.lisp, net/http-client.lisp, the response-cap / tcp-rx-copy /
;;; http-fetch-impl overrides and the whole fetch-install-call driver are
;;; SHARED.  This is the DWC2/E1000 pair build-aarch64-ansi.lisp's own
;;; MODUS_NET_BUILD used to fork; the driver text below is deliberately shaped
;;; like that one so the three stay diffable.
;;;
;;; EVERY var here is "" when the flag is off, and the kernel-main call site is
;;; a spliced "" too, so the default (rung 1) image is unaffected.
;;;
;;; No SSH and no crypto: a plain-HTTP fetch needs only the NIC, IP and the
;;; HTTP client.  No actors either — the fetch runs synchronously in
;;; kernel-main, so there is no yield/context-switch to corrupt cons cells
;;; (MVM active limitation #5).
;;;
;;; WHY THIS WORKS WHERE build-rpi-ssh DOES NOT.  The legacy repl-source RPi
;;; SSH image wedges under QEMU 7.2 at the FIRST USB control transfer
;;; (`D1E' = GET_DEVICE_DESCRIPTOR failed), and a `-trace usb_dwc2*' capture
;;; shows why: HCCHAR is written twice as 0x00000040, i.e. WITHOUT the CHENA
;;; enable bit, so QEMU is never asked to run a packet (zero usb_dwc2_packet_*
;;; events in 265k trace lines).  `(hcchar-chena)' is `(ash 1 31)', and
;;; compile-ash only INLINES a constant shift count <= 30 — 31 routes to the
;;; runtime function `bignum-ash', which does not exist in a repl-source image,
;;; so the constant evaluates to 0 and the OR is a no-op.  (`(ash 1 29)' for
;;; GUSBCFG force-host is <= 30 and does reach the register, which is why the
;;; controller inits and the port reports FS before it stalls.)  In THIS image
;;; bignum-ash is present — it comes in with mvm/cl-eval.lisp as part of
;;; *bridge-source*, which is concatenated BEFORE the net stack — so
;;; (ash 1 31) yields 2147483648, CHENA is set, and enumeration proceeds.
;;; The DWC2 driver was never broken; it was the runtime under it.
(defvar *net-build-p*
  (let ((v (sb-ext:posix-getenv "MODUS_NET_BUILD")))
    (and v (string= v "1"))))

;; MODUS_SSH_BUILD=1 — fold the crypto layer (SHA-256/512, ChaCha20, Poly1305,
;; X25519, Ed25519) into the CL host-net image, staging toward a bare-metal SSH
;; server.  Additive: "" when off, so the HTTP image is byte-identical.  Crypto
;; is separable from the SSH transport/actor stack — it depends only on pure
;; arithmetic + a scratch region at (e1000-state-base)+0x100, both of which the
;; CL host adapter (arch-rpi-cl.lisp) already provides, and which does NOT
;; overlap r8152.lisp's NIC state (+0x08..+0x44).  Building it VERIFIES the
;; crypto sources MVM-compile for AArch64 under the CL/mvm-eval image (the heavy
;; 32-bit rotations are exactly where a compile-ash/bignum gap would surface).
;; The SSH transport (actors + ssh.lisp + a fresh actor/SSH address map for the
;; 0x11000000 layout) is the next layer and needs on-hardware iteration.
;;
;; DIVERGENCE 5 — :RPI ONLY.  Every address in *SSH-ADDR-MAP-SOURCE* below is a
;; Pi DRAM fact (0x12000000-0x16000000, chosen against boot-rpi-cl's page table
;; and the Pi Zero 2 W's 496 MB ceiling).  Under the fixpoint MMU those VAs are
;; identity-mapped PCI DEVICE memory, so the same map would silently put the
;; actor stacks and the crypto scratch in MMIO.  A :virt SSH image needs its own
;; map derived from the QEMU virt layout; until someone writes one, refuse the
;; flag loudly rather than build something that cannot work.
(defvar *ssh-build-p*
  (let ((v (sb-ext:posix-getenv "MODUS_SSH_BUILD")))
    (and v (string= v "1"))))

;; The SYNCHRONOUS server -- no actor scheduler, ip.lisp's poll loop serves each
;; connection inline, the NIC already up from the pipeline -- on the PC images and
;; on QEMU virt.  Only the Pi runs the actor/USB shape.
(defvar *ssh-sync-p* (or *cl-repl-pc-p* *cl-repl-virt-p* *cl-repl-ppcmac-p* *cl-repl-arm32-virt-p*
                         *cl-repl-iphone-net-p* *cl-repl-palm-net-p*))

;; THE NETWORK SERVICE: a threaded Pi SSH build serves SSH through it (net/net-service.lisp,
;; net/ssh-inetd.lisp) -- SSH-BOOT starts the USB I/O core, the service and the server, and
;; RETURNS, leaving the main thread to the REPL.  MODUS_SSH_NETACTOR=1 keeps the old server
;; (NET-ACTOR-MAIN polling the NIC on the main thread, forever).
(defvar *ssh-service-p*
  (and *cl-repl-rpi-p* (not *cl-repl-virt-p*) *ssh-build-p*
       (let ((v (sb-ext:posix-getenv "MODUS_RPI_THREADS"))) (and v (> (length v) 0) (string/= v "0")))
       (not (let ((v (sb-ext:posix-getenv "MODUS_SSH_ISOLATED"))) (and v (> (length v) 0) (string/= v "0"))))
       (not (let ((v (sb-ext:posix-getenv "MODUS_SSH_NETACTOR"))) (and v (> (length v) 0) (string/= v "0"))))))

(defun %ns-escape (text)
  "TEXT as the inside of a Lisp string literal."
  (with-output-to-string (o)
    (loop for c across text do (when (member c '(#\\ #\")) (write-char #\\ o)) (write-char c o))))

(defun %net-service-source-text ()
  (format nil "
(defun %net-service-source ()
  \"~A\")

(defun %install-net-service ()
  \"Evaluate the network service's source, once.\"
  (unless (fboundp 'net-service-start)
    (%it-eval-kernel-source (%net-service-source) \"net-service\"))
  t)

(defvar *ssh-boot-dhcp* nil
  \"T: SSH-BOOT asks DHCP for the address before the I/O core takes the NIC, keeping the static
   one (10.0.0.2 via 10.0.0.1) when nothing answers.  A card sets it from its bootargs (NET=dhcp).\")

(defun %ssh-boot-dhcp ()
  \"DHCP on the bound NIC, polled from this core (the I/O core is not running yet).  T when an
   address was leased.\"
  (let* ((st (e1000-state-base))
         (gw0 (mem-ref (+ st #x1C) :u32)))
    (setf (mem-ref (+ st #x60) :u32) 0)
    ;; AGAIN AND AGAIN for about 40 s: DHCP-CLIENT sends one DISCOVER, and on a board the bus
    ;; reset just before it drops the adapter's link, which takes seconds to come back --
    ;; and the server at the other end (a router, NetworkManager's dnsmasq) may only start
    ;; when that link does.  Measured on a Zero: the one DISCOVER never reached dnsmasq.
    (let ((t0 (get-universal-time)))
      (loop
        (handler-case (dhcp-client) (error () nil))
        (when (or (eql (mem-ref (+ st #x60) :u32) 3)
                  (> (- (get-universal-time) t0) 40))
          (return nil))
        (setf (mem-ref (+ st #x1C) :u32) gw0)
        (setf (mem-ref (+ st #x60) :u32) 0)))
    (if (eql (mem-ref (+ st #x60) :u32) 3)
        ;; leased: DHCP-PARSE-OFFER kept the gateway as a host-order number, and the I/O core
        ;; reads +0x1C as the address's four bytes in network order, as SSH-BOOT writes it
        (let ((gw (mem-ref (+ st #x1C) :u32)))
          (dotimes (i 4) (setf (mem-ref (+ st #x1C i) :u8) (logand (ash gw (* -8 (- 3 i))) 255)))
          (kmsg-event 1 \"DHCP\" (mem-ref (+ st #x18) :u32) (mem-ref (+ st #x1C) :u32) 1)
          t)
        (progn (setf (mem-ref (+ st #x1C) :u32) gw0)
               (kmsg-event 2 \"DHCP\" 0 0 0)
               nil))))

(defun %ssh-boot-serve ()
  \"SSH-BOOT's last step on a threaded Pi: the USB I/O core, the network service, the SSH
   server on it -- then back to the caller (the REPL).\"
  ;; THE BUS, FROM A RESET OF THE ROOT PORT (net/usb-tree.lisp): U-Boot's state no longer
  ;; matters -- after a netboot the RTL8153 came up three different ways (ND:R, ND:0, CDC:E2
  ;; then a CDC binding that never received).  Every hub at any depth, the keyboard and mouse
  ;; wherever they are, the network adapter by its CDC-ECM configuration.
  (usbt-enumerate)
  (usbt-bind-hid)
  (when (> (usbt-bind-nic) 0) (hid-request-high-speed-reserve))
  (when (and *ssh-boot-dhcp* (> (usb-netdev-get) 0)) (%ssh-boot-dhcp))
  (kmsg-event (if (zerop (usb-netdev-get)) 3 1) \"NICB\" (usb-netdev-get) (usbt-count) 0)
  (usbe-start)
  (%install-net-service)
  (funcall 'ssh-serve)
  t)
"
          (%ns-escape
           ;; the files' own text: evaluated in the image, which reads their IN-PACKAGE
           (apply #'concatenate 'string
                  (mapcar (lambda (f)
                            (let ((p (modus-source (concatenate 'string "net/" f))))
                              ;; not the sockets shim: it names SB-BSD-SOCKETS, which the build host
                              ;; does not load (build-cli-common carries it unchecked too)
                              (unless (string= f "sb-bsd-sockets-shim.lisp") (modus.mvm::check-parses p))
                              (concatenate 'string (read-file-text p) (string #\Newline))))
                          '("tcp-conns.lisp" "sb-bsd-sockets-shim.lisp" "bare-sockets.lisp"
                            "net-service.lisp" "main-jobs.lisp" "ssh-inetd.lisp"))))))

;; MODUS_SSH_ISOLATED=1 (with MODUS_SSH_BUILD=1 and MODUS_RPI_THREADS=1): the
;; isolated server -- see net/isolated-cl.lisp.  Threads are the substrate, so
;; it is refused without them rather than built half-working.
(defvar *ssh-isolated-p*
  (let ((v (sb-ext:posix-getenv "MODUS_SSH_ISOLATED")))
    (and v (string= v "1"))))
(when (and *ssh-isolated-p*
           (not (and *ssh-build-p* (or *cl-repl-rpi-p* *cl-repl-virt-p*)
                     (let ((v (sb-ext:posix-getenv "MODUS_RPI_THREADS")))
                       (and v (plusp (length v)) (string/= v "0"))))))
  (error "MODUS_SSH_ISOLATED=1 needs MODUS_SSH_BUILD=1 and MODUS_RPI_THREADS=1 on the ~
          :RPI or :VIRT platform: its sessions are bare-threads (net/bare-threads.lisp)."))
;; MODUS_SSH_AUTOSTART=1 (with MODUS_SSH_BUILD=1) — start the SSH server from
;; kernel-main right after the net pipeline, instead of waiting for (ssh-boot) at
;; the REPL.  The server never returns, so the REPL is not reached.  Used by the
;; attested-SSH image: nothing is typed at a console that does not exist.
(defvar *ssh-autostart-p*
  (let ((v (sb-ext:posix-getenv "MODUS_SSH_AUTOSTART")))
    (and *ssh-build-p* v (string= v "1"))))
;; MODUS_LISP_SPIN_AT=<name> -- a `(loop)' at that one point of the Lisp boot,
;; the Lisp-side twin of the UEFI stub's MODUS_SNP_SPIN_AT spin points: on a
;; machine nobody can see, a guest found spinning at ~100% CPU got there.
;; Names: k-prologue, k-zeroed, k-serial (x64 prologue), km-* (kernel-main, see
;; build-cli-common), pre-pipeline, post-probe (x64 pipeline), pre-ssh, post-ssh-return,
;; k-selfcheck, k-autorun (the attested builder's round).
;; Unset, every insertion is "" and the image is unchanged.  (*LISP-SPIN-AT* and
;; %LISP-SPIN-FORM are defined above the x64 prologue, their first user.)
;; Crypto source, spliced into *net-source* after ip.lisp.  "" unless SSH build.
(defvar *crypto-source*
  (if *ssh-build-p*
      (concatenate 'string
        (%rpi-net-text "crypto.lisp")        (string #\Newline)
        (%rpi-net-text "crypto-fast.lisp")   (string #\Newline))
      ""))
;; (:I386 used to splice net/crypto-32-fast.lisp here, with its limb offset
;; rewritten by %REPLACE-ALL: crypto-fast cached raw limb addresses across its
;; bignum products, which a 30-bit tower makes an allocation.  crypto-fast
;; now keeps its limbs as fixnums in the vector's slots and takes no raw
;; address at all (docs/w32.md, M4), so every image runs the one field source
;; and crypto-32-fast.lisp is deleted.)

;; Actor/SSH address map for the CL host image's memory layout.  The legacy
;; block (arch-raspi3b) sits at 0x0200_0000/0x0600_0000, which lands INSIDE this
;; 58 MB image and would corrupt code; shift +0x10000000 (the same shift
;; arch-rpi-cl applied to the net block → 0x1100_0000).  All in Normal-WB RAM
;; per boot-rpi-cl's page table (0x11200000-0x3EFFFFFF is Normal-WB; the USB DMA
;; window 0x11000000-0x111FFFFF is Device — actor code must NOT run there).
;; arch-rpi-cl does NOT define these, so there is no last-defun-wins conflict.
(defvar *ssh-addr-map-source*
  (cond
    ((not *ssh-build-p*) "")
    ;; :X64 (QEMU pc / UEFI): no actors -- the CL server is the synchronous poll
    ;; loop (ssh-server -> net-actor-main, connections served inline), so only
    ;; the SSH state needs a home.  arch-x86-cl.lisp puts ssh-conn/ssh-ipc INSIDE
    ;; the 2 MB region 0x0C000000.. that the SNP boot maps SHARED (C=0): the
    ;; per-connection block holds the host private key (+0x110) and the session
    ;; keys, and shared memory is the hypervisor's to read.  They live above it.
    ;; e1000-state-base moves too: it is CPU-only state (the NIC DMAs only into
    ;; the ring/buffer areas), and +0x710 is the HOST PRIVATE KEY, +0x62C the
    ;; PRNG -- the last SSH secrets that were still in host-readable memory.
    ;; fe-scratch-base keeps its +0x900 relation to it.  ssh-ipc ends at
    ;; 0x0C280000 + 76800*8 = 0x0C316000.
    ;; :I386 takes the same map: the same DRAM is free there (above its NE2000
    ;; buffers at #x04000000, below its heap at #x10100000).
    ;; :VIRT: none -- net/arch-aarch64-cl.lisp already puts the NIC state, the
    ;; per-connection block and ssh-ipc in DRAM (PA 0x50260000..0x50396000,
    ;; identity-mapped by L1[1]), clear of the image, heap and DMA rings.
    (*cl-repl-virt-p* "")
    ;; bare arm32 on QEMU virt: net/arch-arm32-cl.lisp's net block holds them
    ((or *cl-repl-arm32-virt-p* *cl-repl-iphone-net-p* *cl-repl-palm-net-p*) "")
    ;; :PPCMAC: net/arch-ppcmac-cl.lisp puts them in the free DRAM at #x073..
    (*cl-repl-ppcmac-p* "")
    (*cl-repl-pc-p*
     "
(defun ssh-conn-base ()      #x0C200000)
(defun ssh-ipc-base ()       #x0C280000)
(defun e1000-state-base ()   #x0C320000)
(defun fe-scratch-base ()    #x0C320900)
")
    (t
      "
;; The scheduler block, in the free RAM above the runtime window (boot-rpi-cl.lisp's
;; memory map): SSH-BOOT's SMP-INIT / ACTOR-INIT / POOL-INIT write the per-CPU words,
;; the 8 KB actor table, the scheduler state and the 128 KB mailbox pool.  Nothing on
;; this board spawns an actor (sessions are bare-threads), so actor stacks, staging
;; and actor heaps are never touched; they get addresses inside the block, not RAM.
(defun percpu-data-base ()   #x10900000)
(defun sched-lock-addr ()    #x10900200)
(defun actor-table-base ()   #x10910000)
(defun sched-state-base ()   #x10912000)
(defun scratch-addr ()       #x10912050)
(defun decode-ptr-addr ()    #x10912058)
(defun actor-stack-base ()   #x10920000)
(defun mailbox-pool-base ()  #x10940000)
(defun mailbox-pool-limit () #x10960000)
(defun pool-state-base ()    #x10960000)
(defun staging-base-addr ()  #x10980000)
(defun actor-heap-base ()    #x109C0000)
;; SSH CPU-side scratch MUST be Normal-WB, not the Device USB-DMA window: the
;; SSH stack does UNALIGNED u32 stores into e1000-state (ssh-init-strings @
;; +0x1000, crypto @ +0x680) and ssh-ipc, which Device-nGnRnE memory faults
;; (ESR alignment). arch-rpi-cl puts these at 0x1106/8/11_0000 (inside the 2 MB
;; Device block). Relocate to Normal-WB RAM; the DMA buffers
;; (usb-dma/e1000-rx/tx-buf/desc, cdc-rx = e1000-rx-buf-base) STAY in the Device
;; window — they are separate addresses and not referenced off e1000-state.  Above
;; the runtime window with the scheduler block (boot-rpi-cl.lisp's memory map).
(defun e1000-state-base ()   #x10A00000)
(defun ssh-conn-base ()      #x10A10000)
(defun ssh-ipc-base ()       #x10B00000)
")))

;; SSH transport: address map + actor scheduler + net-actor + SSH server.
;; actors-net-overrides.lisp comes AFTER ip.lisp (which also defines
;; net-actor-main) so its actor-aware version wins under last-defun-wins.
;; NOTE (staged, not yet functional): actor-spawn/nfn-lookup are native-fn-addr
;; stubs in the arch adapters; running net-actor-main as a CL/mvm-eval function
;; needs them rewired to the CL fn-table — live-REPL work once the NIC is up.
;; SINGLE-THREADED SSH (no actor scheduler): ssh.lisp and ip.lisp carry the
;; inline net-accept-connection -> ssh-connection-handler -> ssh-handle-connection
;; path (sidesteps the actor context-switch), the capture-aware %serial-byte SSH
;; output routing needs, and the crypto helpers (pre-compute-server-eph /
;; -host-sign, ed25519-sign-fast, ssh-random, usb-keepalive) -- formerly
;; net/aarch64-overrides.lisp, merged into them 2026-10-09.  actors.lisp
;; is kept only so ssh.lisp's actor-spawn reference resolves; net-actor-main (the
;; poll loop) comes from ip.lisp and yields as a no-op when the actor system is
;; uninitialised, so calling it directly IS the single-threaded server.
;; Its native-eval = (eval-sexp ...) is the DELETED tree-walker; override it with
;; the CL image's production eval so the SSH shell evaluates via mvm-eval.
(defvar *ssh-x64-actor-stubs*
  ";; :X64 has no actor scheduler in this image: ip.lisp's net-actor-main polls
;; (arch-x86-cl's YIELD is an io-delay) and every connection is served inline.
(defun actor-spawn (fn) 0)
(defun actor-exit () 0)
(defun try-receive () 0)
(defun send (target message) 0)
(defun smp-init () 0)
(defun actor-init () 0)
")

(defvar *ssh-transport-source*
  (if *ssh-build-p*
      (concatenate 'string
        *ssh-addr-map-source*                     (string #\Newline)
        (if *ssh-sync-p* *ssh-x64-actor-stubs* (%rpi-net-text "actors.lisp")) (string #\Newline)
        (%rpi-net-text "ssh.lisp")                (string #\Newline)
        ;; The board's part of the SSH interface, bound at boot by
        ;; %BIND-BOARD-SSH-SEAMS -- :X64: TSC-timed waits and RDRAND for
        ;; SSH-RANDOM; :RPI: the BCM2835/2837 hardware RNG for SSH-RANDOM and
        ;; natrium's entropy (%MODUS-HARDWARE-ENTROPY); :PPCMAC: the same two
        ;; from memory-timing jitter.
        (cond (*cl-repl-x64-p* (%rpi-net-text "ssh-x64-cl.lisp"))
              (*cl-repl-rpi-p* (%rpi-net-text "hwrng-bcm2835.lisp"))
              ;; :PPCMAC: memory-access timing jitter, health-tested
              (*cl-repl-ppcmac-p* (%rpi-net-text "jitter-ppcmac.lisp"))
              (t "")) (string #\Newline)
        "(defun native-eval (form) (eval form))"  (string #\Newline)
        ;; :I386: SSH's waits on the PIT clock (GET-INTERNAL-REAL-TIME), not
        ;; poll counts alone -- ssh-x64-cl.lisp's policy, with the PIT for the
        ;; TSC.  The default version wait is 50 polls of one packet each; after
        ;; a connection, the NE2000 ring still holds its tail (the client's last
        ;; segments, slirp's retransmits), and the 50 polls went on those: the
        ;; next client's version arrived 6 ms after the banner and the server
        ;; had already given up ("#VX 51 0 0": 51 polls, buffer empty, peer
        ;; open).  Every connection after the first failed that way once the
        ;; key exchange stopped taking long enough for the ring to drain.
        (if (or *cl-repl-i386-p* *cl-repl-ppcmac-p*)
            "(defun %i386-ssh-clock () (get-internal-real-time))
(defun %i386-ssh-wait-expired-p (count limit since)
  (or (modus.ssh:ssh-peer-closed-p)
      (and (> count limit)
           (> (- (get-internal-real-time) since) (* 15 internal-time-units-per-second)))))
(defun %i386-ssh-version-wait-expired-p (count since)
  (or (modus.ssh:ssh-peer-closed-p)
      (and (> count 50)
           (> (- (get-internal-real-time) since) (* 2 internal-time-units-per-second)))))
(defun %bind-i386-ssh-seams ()
  (setf (fdefinition 'modus.ssh:ssh-preauth-clock) (function %i386-ssh-clock))
  (setf (fdefinition 'modus.ssh:ssh-wait-expired-p) (function %i386-ssh-wait-expired-p))
  (setf (fdefinition 'modus.ssh:ssh-version-wait-expired-p)
        (function %i386-ssh-version-wait-expired-p)))
"
            "")
        (string #\Newline)
        ;; ssh-handle-connection fix + trace live in net/ssh.lisp.
        ;; FIX: single-threaded server handles ONE connection at a time.  Guard
        ;; against RE-ENTRANT net-accept-connection: while inside a connection
        ;; (flag ssh-ipc+0x60450 = 1), a reconnect SYN must NOT spawn a nested
        ;; accept — that crosses the per-conn receive buffers (the client's KEXINIT
        ;; ends up unread while a nested handler reads a fresh version).  Data
        ;; segments (non-SYN) still deliver to the active connection.
        "(defun net-handle-tcp (buf pkt-len)
  (let ((src-ip (buf-read-u32-mem buf 26))
        (src-port (buf-read-u16-mem buf 34))
        (dst-port (buf-read-u16-mem buf 36))
        (tcp-flags (mem-ref (+ buf 47) :u8)))
    (if (eq (logand tcp-flags #x12) #x02)
        (when (zerop (mem-ref (+ (ssh-ipc-base) #x60450) :u32))
          (when (eq dst-port (mem-ref (+ (ssh-ipc-base) #x60438) :u32))
            (setf (mem-ref (+ (ssh-ipc-base) #x60450) :u32) 1)
            (net-accept-connection src-ip src-port dst-port buf)
            (setf (mem-ref (+ (ssh-ipc-base) #x60450) :u32) 0)))
        (let ((conn (net-find-connection src-ip src-port dst-port)))
          (when (not (= conn (- 0 1)))
            (net-deliver-data conn buf pkt-len tcp-flags))))))"
        (string #\Newline)
        ;; CL-native exec path: the shared ssh-do-eval-expr (net/ssh.lisp)
        ;; calls eval-sexp (the DELETED tree-walker) + buf-read-list (the legacy
        ;; repl-source reader) — neither exists in this image, so exec produced
        ;; no output.  Route the command through the REAL CL stack instead:
        ;; read-from-string -> eval (eval2) -> prin1-to-string -> channel data.
        ;; What the form PRINTS goes to the channel too: *standard-output* is
        ;; bound to a string stream around the eval and its contents precede the
        ;; `= VALUE' line, so a client can read lines a function writes (the
        ;; attestation report from SNP-ATTEST-SSH is 19 of them) and not only
        ;; the value.  Serial no longer sees that output; it is the session's.
        "(declaim (overridable ssh-eval-line))
(defun ssh-eval-line (ssh cmd cmd-len)
  (let ((s (make-string cmd-len)) (out nil))
    (dotimes (i cmd-len) (aset s i (code-char (aref cmd i))))
    (let ((result (handler-case
                      (let ((so (make-string-output-stream)))
                        (let ((r (let ((*standard-output* so)) (eval (read-from-string s)))))
                          (setq out (get-output-stream-string so))
                          r))
                    (t (c) (list (quote error) c)))))
      (let ((rs (handler-case (prin1-to-string result)
                  (t (c) (prin1-to-string (quote unprintable))))))
        (let ((rl (length rs)) (ol (if out (length out) 0)))
          (let ((arr (make-array (+ ol rl 3))))
            (dotimes (i ol) (aset arr i (char-code (aref out i))))
            (aset arr ol 61) (aset arr (+ ol 1) 32)
            (dotimes (i rl) (aset arr (+ ol 2 i) (char-code (aref rs i))))
            (aset arr (+ ol 2 rl) 10)
            (modus.ssh:ssh-send-string ssh arr (+ ol rl 3))))))))"
        (string #\Newline)
        ;; SHELL-path fix (completes the interactive SSH loop): the active
        ;; ssh-do-eval-expr (net/ssh.lisp) used eval-sexp (the
        ;; DELETED tree-walker) + buf-read-list (the legacy repl-source reader),
        ;; so interactive SSH input evaluated to NOTHING (only the prompt came
        ;; back).  Loaded LAST => wins last-defun-wins.  The edited line is the
        ;; raw bytes at ssh-ipc-base+0x28, length edit-line-len; route through the
        ;; SAME CL stack as exec (ssh-eval-line: read-from-string -> eval ->
        ;; prin1-to-string -> channel data).
        "(defun ssh-do-eval-expr (ssh)
    (let ((len (edit-line-len)))
      (when (> len 0)
        (let ((cmd (make-array len)))
          (dotimes (i len)
            (aset cmd i (mem-ref (+ (+ (ssh-ipc-base) #x28) i) :u8)))
          (ssh-eval-line ssh cmd len)))))"
        (string #\Newline)
        ;; INTERACTIVE-shell fix: the stock ssh-handle-channel-data drives bytes
        ;; through the ssh.lisp line editor (handle-edit-byte + edit
        ;; state) which does not integrate with this image, so typed/piped input
        ;; never reached eval (only the prompt came back; exec worked because it
        ;; bypasses the editor).  Override it (loaded after ssh.lisp) to
        ;; accumulate raw channel bytes in ssh-ipc scratch (0x60500 count /
        ;; 0x60510 buf, both zeroed by ssh-boot, above ssh.lisp's <=0x60450) and,
        ;; on CR/LF, eval the line through the SAME proven CL path as exec
        ;; (ssh-eval-line) and reprompt.  EXEC is untouched (it never calls this).
        "(defun ssh-handle-channel-data (ssh payload plen)
    (let ((data-len (modus.ssh:ssh-get-u32 payload 5))
          (naddr (+ (ssh-ipc-base) #x60500))
          (baddr (+ (ssh-ipc-base) #x60510)))
      (let ((i 0))
        (loop
          (when (>= i data-len) (return nil))
          (let ((b (aref payload (+ 9 i))))
            (if (or (eq b 10) (eq b 13))
                (let ((n (mem-ref naddr :u32)))
                  (when (> n 0)
                    (let ((cmd (make-array n)))
                      (dotimes (k n) (aset cmd k (mem-ref (+ baddr k) :u8)))
                      (ssh-eval-line ssh cmd n)))
                  (setf (mem-ref naddr :u32) 0)
                  (modus.ssh:ssh-send-prompt ssh))
                (let ((n (mem-ref naddr :u32)))
                  (when (< n 4000)
                    (setf (mem-ref (+ baddr n) :u8) b)
                    (setf (mem-ref naddr :u32) (+ n 1))))))
          (setq i (+ i 1))))))"
        (string #\Newline)
        ;; One-shot single-threaded SSH bring-up: zero the Normal-WB scratch
        ;; (uninitialised DRAM on real HW), adopt the NIC, static IP 10.0.0.2,
        ;; register listen port 22, crypto pre-compute, actor/mailbox init, then
        ;; the synchronous poll loop.  Called from the REPL; net-actor-main
        ;; blocks, serving inline (net-accept-connection -> ssh-handle-connection).
        (if *ssh-sync-p*
            ;; :X64 / :I386 / :VIRT -- the NIC is already up from run-net-pipeline (PCI, E1000,
            ;; DHCP into e1000-state-base +24/+28), so only the SSH state is
            ;; zeroed and seeded (state +0x600..+0x900 is the SSH-side part of
            ;; e1000-state: key-set flag, PRNG, host key; the NIC/DHCP words below
            ;; it stay).  No USB probe, no static address, no actors.
            ;; MODUS_LISP_SPIN_AT=ssh-zeroed|ssh-seeded|ssh-keyed|ssh-signed|
            ;; ssh-netup puts a spin point between the steps (nothing otherwise).
            (%pc32-zero-loops (concatenate 'string "(defun ssh-boot ()
  (let ((s (+ (e1000-state-base) #x600))) (dotimes (i 96) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (let ((s (ssh-ipc-base))) (dotimes (i 76800) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (let ((s (ssh-conn-base))) (dotimes (i 8192) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (setf (mem-ref (+ (ssh-ipc-base) #x60438) :u32) 22)
" (%lisp-spin-form "ssh-zeroed") "  (modus.ssh:ssh-seed-random)
  (modus.ssh:ssh-init-strings)
" (%lisp-spin-form "ssh-seeded") "  (modus.ssh:ssh-use-default-key)
" (%lisp-spin-form "ssh-keyed") "  (modus.ssh:pre-compute-host-sign)
" (%lisp-spin-form "ssh-signed") "  (modus.ssh:pre-compute-server-eph (conn-ssh 0))
  (write-string-serial \"NETUP\") (write-char-serial 10)
" (%lisp-spin-form "ssh-netup") "  (let ((n 0)) (loop (when (or (zerop (modus.net:nic-receive)) (> n 2000)) (return ())) (setq n (+ n 1))))
  (net-actor-main))"))
        (concatenate 'string "(defun ssh-boot ()
  (let ((s (e1000-state-base))) (dotimes (i 1024) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (let ((s (ssh-ipc-base))) (dotimes (i 76800) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (let ((s (ssh-conn-base))) (dotimes (i 8192) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (net-usb-probe)
  (setf (mem-ref (+ (e1000-state-base) 24) :u32) 33554442)
  (setf (mem-ref (+ (e1000-state-base) 28) :u32) 16777226)
  (setf (mem-ref (+ (ssh-ipc-base) #x60438) :u32) 22)
  (modus.ssh:ssh-seed-random)
  (modus.ssh:ssh-init-strings)
  (modus.ssh:ssh-use-default-key)
  (modus.ssh:pre-compute-host-sign)
  (modus.ssh:pre-compute-server-eph (conn-ssh 0))
  (smp-init)
  (actor-init)
  (write-string-serial \"NETUP\") (write-char-serial 10)
" (if *ssh-service-p* "  (%ssh-boot-serve))" "  (net-actor-main))")))
        (string #\Newline)
        ;; usb-netdev.lisp LAST: runtime USB NIC binding + hot-plug.  Its
        ;; e1000-send/receive/rx-buf DISPATCHERS win over r8152's forwarders
        ;; (last-defun-wins), net-usb-probe (called by ssh-boot above) picks the
        ;; driver at runtime (RTL8153 -> r8152, else CDC-ECM) and latches it, and
        ;; the real usb-netdev-hotplug-poll overrides ip.lisp's no-op stub so the
        ;; net-actor-main loop re-binds on a USB connect/disconnect edge.
        ;; :X64 has no USB NIC and no hot-plug: usb-netdev.lisp overrides E1000-RECEIVE,
        ;; E1000-SEND, E1000-RX-BUF and E1000-PROBE with USB-backed versions that probe
        ;; for a USB NIC on every poll (the "ND:0" stream) -- the E1000 never gets polled.
        (if *ssh-sync-p* "" (%rpi-net-text "usb-netdev.lisp"))         (string #\Newline)
        ;; MODUS_SSH_ISOLATED=1: the net domain and each SSH session are
        ;; separate threads that exchange bytes only by copy (net/isolated-cl.lisp,
        ;; the CL successor of isolated-net.lisp).  LAST: it replaces the accept,
        ;; deliver, send, wait and eval seams above by last-defun-wins.
        (if *ssh-isolated-p* (%rpi-net-text "isolated-cl.lisp") "")  (string #\Newline)
        ;; THE NETWORK SERVICE (threaded Pi builds): one core-0 thread owns the NIC
        ;; (net/net-service.lisp), the SSH server is its client with each session on a core
        ;; of its own (net/ssh-inetd.lisp), over many-connection TCP (net/tcp-conns.lisp).
        ;; Kernel SOURCE, evaluated by SSH-BOOT the first time (it needs CLOS and the
        ;; SB-THREAD surface, which exist only once the image is up): carried as a string,
        ;; so nothing host-side reads it.
        (if *ssh-service-p* (%net-service-source-text) "")  (string #\Newline)
        ;; :VIRT has no USB host to hot-plug: each poll pass only steps the sessions.
        (if (and *ssh-isolated-p* *cl-repl-virt-p*)
            (format nil "~%(defun usb-netdev-hotplug-poll () (%iso-net-step))~%")
            ""))
      ""))

;;; DIVERGENCE 3 — the arch adapter + the NIC driver.  Everything downstream of
;;; this block (ip.lisp, http-client.lisp, the overrides, the driver) is shared.
;;;
;;; BOTH adapters are the "-cl" flavour, and that suffix is load-bearing.  The
;;; legacy adapters — net/arch-raspi3b.lisp and net/arch-aarch64.lisp — each
;;; carry a MINIATURE RUNTIME (make-array / aref / aset / array-length /
;;; numberp / try-alloc-obj / tag-as-object) because in the `repl-source' images
;;; those ARE the runtime.  Here the full CL runtime is already in the image and
;;; the net stack is concatenated AFTER it, so under last-defun-wins those
;;; legacy definitions would REPLACE the real ones with an incompatible object
;;; layout (element-count << 15, byte-packed payload) and even (+ 1 2) would
;;; fail.  Their DMA/state bases are wrong here too: arch-raspi3b's 0x01000000
;;; block and arch-aarch64's 0x41000000 block both land INSIDE this ~57 MB
;;; kernel image, so the NIC would DMA over native code.  See each -cl file's
;;; header.
;; :ARM32 has no NIC adapter: arch-arm32 went with the mini-Lisp (d4ae00fe),
;; and the fall-through below is the Raspberry Pi board stack -- DWC2, R8152,
;; the VideoCore mailbox at #x3F00B880 -- which on QEMU virt data-aborts at the
;; first mailbox read (HDMI-RD) and, with no abort handler, loops at the vector
;; right after "DTB ptr".  Refuse rather than build that image.
;; ... and QEMU virt now has one (vessel kernel/net/arch-arm32-cl.lisp: PCI + the E1000).
(when (and *net-build-p* *cl-repl-arm32-p* (not *cl-repl-arm32-virt-p*) (not *cl-repl-iphone-net-p*)
           (not *cl-repl-palm-net-p*))
  (error "MODUS_NET_BUILD=1 on :ARM32: only the virt board has a NIC adapter ~
          (vessel kernel/net/arch-arm32-cl.lisp).  For the crypto layer alone: MODUS_CRYPTO_BUILD=1."))
(defvar *net-nic-source*
  (if (not *net-build-p*)
      ""
      (if *cl-repl-palm-net-p*
          ;; the Palm: the arm32 adapter's helpers, then Bluetooth PAN (its blocks in RAM's top megabyte)
          (concatenate 'string
            (%rpi-net-text "arch-arm32-cl.lisp")   (string #\Newline)
            (mvm-text "palm/palm-net.lisp")        (string #\Newline))
      (if *cl-repl-iphone-net-p*
          ;; the iPhone 3G: the arm32 adapter's net block and helpers, then the phone's USB
          ;; device-mode Ethernet (its PCI-ASSIGN-BARS a no-op)
          (concatenate 'string
            (%rpi-net-text "arch-arm32-cl.lisp")   (string #\Newline)
            (mvm-text "iphone/iphone-usb.lisp")    (string #\Newline))
      (if *cl-repl-arm32-virt-p*
          ;; bare arm32 on QEMU virt: the E1000, then the adapter (its seams win)
          (concatenate 'string
            (%rpi-net-text "e1000.lisp")           (string #\Newline)
            (%rpi-net-text "arch-arm32-cl.lisp")   (string #\Newline))
      (if *cl-repl-i386-p*
          (concatenate 'string
            ;; NE2000 ISA (port I/O) and the E1000 family on PCI (QEMU's e1000,
            ;; a ThinkPad T420's 82579LM), picked when NIC-PROBE runs.  The
            ;; adapter comes AFTER both drivers: it moves the NE2000's host
            ;; buffers out of the image and overrides e1000.lisp's two seams
            ;; (E1000-MAP-BAR, E1000-DMA-ADDR) -- see its header.
            (%rpi-net-text "ne2000.lisp")          (string #\Newline)
            (%rpi-net-text "e1000.lisp")           (string #\Newline)
            (%rpi-net-text "arch-i386-cl.lisp")    (string #\Newline))
      (if *cl-repl-ppcmac-p*
          (concatenate 'string
            ;; the PowerPC Mac's GMAC (Sun GEM), the board's adapter, and the
            ;; cooperative threads the desk and the SSH server share the CPU by
            (%rpi-net-text "arch-ppcmac-cl.lisp")  (string #\Newline)
            (%rpi-net-text "sungem.lisp")          (string #\Newline)
            (%rpi-net-text "ppcmac-threads.lisp")  (string #\Newline)
            ;; modus's actor runtime (MODUS:ACTORS-*) on those threads
            (%rpi-net-text "ppcmac-actors.lisp")   (string #\Newline))
      (if *cl-repl-x64-p*
          (concatenate 'string
            (%rpi-net-text "arch-x86-cl.lisp")     (string #\Newline)
            (%rpi-net-text "e1000.lisp")           (string #\Newline)
            ;; virtio-net AFTER e1000: its e1000-probe/send/receive/rx-buf
            ;; wrappers win (last-defun-wins) and pick virtio when the PCI scan
            ;; finds one, the E1000 otherwise.
            (%rpi-net-text "virtio-net.lisp")      (string #\Newline)
            ;; THE NIC/DHCP STATE BLOCK: arch-x86-cl.lisp does not place it (i386's
            ;; adapter does), and only an SSH build's address map did, so every x64
            ;; network image built WITHOUT SSH died in RUN-NET-PIPELINE's first step
            ;; (an UNDEFINED-FUNCTION, surfacing as a TYPE-ERROR).  The SSH map's
            ;; addresses; an SSH build has them from that map (a second DEFUN would
            ;; be an undeclared redefinition).
            (if *ssh-build-p*
                ""
                "
(defun e1000-state-base ()   #x0C320000)
(defun fe-scratch-base ()    #x0C320900)
"))
      (if *cl-repl-virt-p*
          (concatenate 'string
            ;; QEMU virt: PCI ECAM + E1000.  arch-aarch64-cl.lisp also carries
            ;; the fixpoint-MMU BAR assignment (VA 0x11000000, NOT 0x10000000 —
            ;; that VA is remapped to the runtime metadata DRAM) and relocates
            ;; every DMA/state region to PA-identity 0x502xxxxx.
            (%rpi-net-text "arch-aarch64-cl.lisp") (string #\Newline)
            (%rpi-net-text "e1000.lisp")           (string #\Newline)
            ;; NO RX-RING-DEPTH OVERRIDE.  e1000.lisp's portable default of 128
            ;; is what this platform's DMA map can hold: at 256 the rx buffers
            ;; span 50201000..50281000 and bury e1000-state-base (50260000),
            ;; fe-scratch-base (50260900) and ssh-conn-base (50280000), so the
            ;; NIC DMA's frames over the TCP state block partway through any
            ;; transfer long enough to reach descriptor 190.  See the LAYOUT
            ;; block in net/arch-aarch64-cl.lisp for what has to move first.
            ;;
            ;; If a depth override is ever reinstated it MUST be spliced here,
            ;; after e1000.lisp: arch files are spliced BEFORE the driver, so a
            ;; defun there loses to the driver's default under last-defun-wins
            ;; (Limitation 1).
            )
          (concatenate 'string
            (%rpi-net-text "arch-rpi-cl.lisp")   (string #\Newline)
            (%rpi-net-text "dwc2.lisp")          (string #\Newline)
            (%rpi-net-text "usb.lisp")           (string #\Newline)
            (%rpi-net-text "cdc-ether.lisp")     (string #\Newline)
            ;; r8152.lisp AFTER cdc-ether: its e1000-probe/send/receive/rx-buf
            ;; defuns override the CDC-ECM ones (last-defun-wins) — on real
            ;; RTL8153 silicon the ECM config NAKs all bulk-IN, so the NIC is
            ;; driven in vendor config 1 with an explicit RX enable.
            (%rpi-net-text "r8152.lisp")         (string #\Newline)
            ;; hdmi-fb.lisp: modus's DISPLAY PATH — VideoCore HDMI framebuffer +
            ;; the glass blit seam.  Independent of the NIC (self-contained
            ;; hdmi-* defuns over mem-ref + the property mailbox at 0x3F00B880);
            ;; spliced here because board builds are always net builds.
            (%rpi-net-text "hdmi-fb.lisp")       (string #\Newline)
            ;; USB keyboard + mouse behind the board's hub: split transactions
            ;; (dwc2-split) and the HID driver, which overrides lib/serial-repl's
            ;; %console-init / %console-read-char seams (this text is spliced
            ;; after it), so the REPL reads serial OR the keyboard.
            ;; HDMI text console: every WRITE-CHAR-SERIAL also draws here
            ;; (the compiler hook is set below for this build).  Needs
            ;; hdmi-fb.lisp's mailbox helpers and the generated 8x8 font.
            (%rpi-hcon-font-text)                (string #\Newline)
            (%rpi-net-text "hdmi-console.lisp")  (string #\Newline)
            (%rpi-net-text "dwc2-split.lisp")    (string #\Newline)
            (%rpi-net-text "usb-hid-split.lisp") (string #\Newline)
            ;; The I/O core: the USB host controller owned by one core, woken
            ;; from WFI by its interrupt (stage 1: routing + the wake probe).
            (%rpi-net-text "usb-io-core.lisp")   (string #\Newline)
            ;; the whole USB tree, hubs inside hubs, from a reset of the root port: the
            ;; keyboard, mouse and network adapter wherever they are; the I/O core's
            ;; recovery and SSH-BOOT enumerate through it
            (%rpi-net-text "usb-tree.lisp")      (string #\Newline)
            ;; the network stack on the I/O core: ARP, ICMP, IP, TCP, UDP in a static block,
            ;; run by the engine's loop once ION-START hands it the network
            (%rpi-net-text "io-net.lisp")        (string #\Newline)
            ;; ... and its engine's start/stop, which need bare threads
            (if (let ((v (sb-ext:posix-getenv "MODUS_RPI_THREADS")))
                  (and v (> (length v) 0) (string/= v "0")))
                (%rpi-net-text "usb-engine-threads.lisp")
                "")
            (string #\Newline)
            ;; LPCM audio into the firmware's HDMI link (polled MAI FIFO), fed from a ring
            ;; any thread can fill -- the Zero desk's audio thread pumps it.
            (%rpi-net-text "hdmi-audio.lisp")    (string #\Newline)
            ;; The boot SD card, read only (SDHOST, adopting U-Boot's setup):
            ;; the sector source for a pagetree/cabinet store on a partition.
            (%rpi-net-text "sdhost.lisp")        (string #\Newline)
            ;; ... and read-write through the Arasan controller, for a board the firmware
            ;; booted alone (kiln zero's cards): EMMC-INIT, EMMC-READ/WRITE-SECTORS.
            ;; Nothing calls it at boot.
            (%rpi-net-text "emmc.lisp")          (string #\Newline)))))))))))

;; THE NIC INTERFACE (builder packages step 3): net/nic.lisp's MODUS.NET
;; NIC-SEND / -RECEIVE / -RX-BUF / -PROBE, which ip.lisp, ssh.lisp and
;; tcp-conns.lisp call, go BEFORE the drivers; after them, %BIND-NIC-SEAMS binds
;; the interface to this image's driver with (setf fdefinition), and kernel-main
;; calls it right after INIT-ALL-GLOBALS (the arch slot below).  The NE2000,
;; E1000, virtio, CDC-ECM and RTL8153 drivers have packages of their own.
(defun %nic-binding-text ()
  (flet ((bind (send receive rx-buf probe read-reg)
           (format nil "  (setf (fdefinition 'modus.net:nic-send) (function ~A))
  (setf (fdefinition 'modus.net:nic-receive) (function ~A))
  (setf (fdefinition 'modus.net:nic-rx-buf) (function ~A))
  (setf (fdefinition 'modus.net:nic-probe) (function ~A))
  (setf (fdefinition 'modus.net:nic-read-reg) (function ~A))"
                   send receive rx-buf probe read-reg)))
    (cond
      (*cl-repl-i386-p*
       ;; an E1000 on PCI if there is one (and a net block to DMA from), else
       ;; the NE2000: NIC-PROBE rebinds the interface to whichever answered
       (format nil "~%(defun %pick-e1000-or-ne2k ()
  (if (and (modus.board::pc-net-block-p) (= (modus.net.e1000:e1000-hw-probe) 1))
      (progn
        (setf (fdefinition 'modus.net:nic-send) (function modus.net.e1000:e1000-hw-send))
        (setf (fdefinition 'modus.net:nic-receive) (function modus.net.e1000:e1000-hw-receive))
        (setf (fdefinition 'modus.net:nic-rx-buf) (function modus.net.e1000:e1000-hw-rx-buf))
        (setf (fdefinition 'modus.net:nic-read-reg) (function modus.net.e1000:e1000-read-reg))
        1)
      (modus.net.ne2000:ne2k-probe)))
(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "modus.net.ne2000:ne2k-send" "modus.net.ne2000:ne2k-receive"
                     "modus.net.ne2000:ne2k-rx-buf" "%pick-e1000-or-ne2k"
                     "modus.net::no-read-reg")))
      (*cl-repl-x64-p*
       ;; virtio or E1000, decided when NIC-PROBE runs: it probes virtio, and
       ;; rebinds the interface to whichever NIC answered.
       (format nil "~%(defun %pick-virtio-or-e1000 ()
  (if (= (modus.net.virtio:virtio-net-probe) 1)
      (progn
        (setf (fdefinition 'modus.net:nic-send) (function modus.net.virtio:virtio-net-send))
        (setf (fdefinition 'modus.net:nic-receive) (function modus.net.virtio:virtio-net-receive))
        (setf (fdefinition 'modus.net:nic-rx-buf) (function modus.net.virtio:virtio-net-rx-buf))
        (setf (fdefinition 'modus.net:nic-read-reg) (function modus.net::no-read-reg))
        1)
      (modus.net.e1000:e1000-hw-probe)))
(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "modus.net.e1000:e1000-hw-send" "modus.net.e1000:e1000-hw-receive"
                     "modus.net.e1000:e1000-hw-rx-buf" "%pick-virtio-or-e1000"
                     "modus.net.e1000:e1000-read-reg")))
      (*cl-repl-palm-net-p*
       (format nil "~%(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (concatenate 'string
                 (bind "modus.board::palm-bnep-send" "modus.board::palm-bnep-receive"
                       "modus.board::palm-bnep-rx-buf" "modus.board::palm-bnep-probe"
                       "modus.net::no-read-reg")
                 ;; the desk's Bluetooth app finds the stack through this (NIL without it)
                 "
  (setq modus-int::*bt-net-fns* (list (function modus.board::palm-net-up) (function modus.board::palm-net-ip)
                                      (function modus.board::palm-net-ping-gw)))")))
      (*cl-repl-iphone-net-p*
       (format nil "~%(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "modus.board::iphone-ecm-send" "modus.board::iphone-ecm-receive"
                     "modus.board::iphone-ecm-rx-buf" "modus.board::iphone-ecm-probe"
                     "modus.net::no-read-reg")))
      ((or *cl-repl-virt-p* *cl-repl-arm32-virt-p*)
       (format nil "~%(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "modus.net.e1000:e1000-hw-send" "modus.net.e1000:e1000-hw-receive"
                     "modus.net.e1000:e1000-hw-rx-buf" "modus.net.e1000:e1000-hw-probe"
                     "modus.net.e1000:e1000-read-reg")))
      (*cl-repl-ppcmac-p*
       (format nil "~%(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "modus.net.sungem:gem-send" "modus.net.sungem:gem-receive"
                     "modus.net.sungem:gem-rx-buf" "modus.net.sungem:gem-probe"
                     "modus.net::no-read-reg")))
      ;; the boards with usb-netdev (the SSH builds): NIC-PROBE picks the
      ;; RTL8153 or CDC-ECM, as does a hot-plug edge, and the rest dispatch
      ;; on that choice
      (*ssh-build-p*
       (format nil "~%(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "usb-nic-send" "usb-nic-receive"
                     "usb-nic-rx-buf" "net-usb-probe"
                     "modus.net::no-read-reg")))
      (t
       ;; the other board builds: CDC-ECM only
       (format nil "~%(defun %bind-nic-seams ()
  (modus.net::%define-nic-seams)
~A)~%"
               (bind "modus.net.cdc:cdcether-send" "modus.net.cdc:cdcether-receive"
                     "modus.net.cdc:cdcether-rx-buf" "modus.net.cdc:cdcether-probe"
                     "modus.net::no-read-reg"))))))

;; The bare Mac's threads: the serial REPL's wait for a key lets the others run
;; (the SSH server, while a REPL on the main thread waits).  Appended to the
;; probe slot, AFTER lib/serial-repl.lisp's %CONSOLE-READ-CHAR, which it replaces;
;; in the net source it came before and lost.  ESCC channel A, RR0 bit 0 (mac-io
;; +#x13020), as the desk's SERIAL-BYTE-WAITING-P reads it.
(when (and *net-build-p* *cl-repl-ppcmac-p*)
  (setq *cli-arch-probe-source*
        (concatenate 'string *cli-arch-probe-source*
                     ;; the SB-THREAD shim's primitives on those threads, after
                     ;; net/bare-sync.lisp's single-threaded ones (see its header)
                     (string #\Newline) (%rpi-net-text "ppcmac-sync.lisp") "
(defun %console-read-char ()
  (when (%co-active-p)
    (loop (when (logtest (mem-ref #x08013020 :u8) 1) (return nil))
          (co-yield)))
  (read-char-serial))
")))

(when *net-build-p*
  (setq *net-nic-source*
        (concatenate 'string (%rpi-net-text "nic.lisp") (string #\Newline)
                     *net-nic-source* (%nic-binding-text)))
  (setq *cli-arch-io-scratch-source*
        (concatenate 'string *cli-arch-io-scratch-source*
                     (format nil "~%  (%bind-nic-seams)~%")
                     ;; the SSH interface (net/ssh.lisp): its defaults, then
                     ;; what this image's adapters replace
                     (if *ssh-build-p*
                         (format nil "  (modus.ssh::%bind-ssh-seams)~%~A~A~A"
                                 (if (or *cl-repl-x64-p* *cl-repl-rpi-p* *cl-repl-ppcmac-p*)
                                     (format nil "  (modus.board::%bind-board-ssh-seams)~%") "")
                                 (if (or *cl-repl-i386-p* *cl-repl-ppcmac-p*)
                                     (format nil "  (%bind-i386-ssh-seams)~%") "")
                                 (if *ssh-isolated-p*
                                     (format nil "  (%bind-isolated-ssh-seams)~%") ""))
                         ""))))

;; The Mac console draws every WRITE-CHAR-SERIAL on the Mac's screen too.
(when *cl-repl-mac68k-p*
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: the Mac's screen, 8x8 font, beside serial port A (mac/mac-console.lisp)~%"))

;; The Psion's desk draws every WRITE-CHAR-SERIAL in its REPL panel too (psion/psion-desk.lisp).
(when (and *cl-repl-arm32-p*
           (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "psion5mxp"))
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: the Psion 5mx's LCD desk, 8x8 font, beside UART1 (psion/psion-desk.lisp)~%"))

;; The Nokia 105's desk draws every WRITE-CHAR-SERIAL in its REPL strip too (nokia/nokia-desk.lisp).
(when (and *cl-repl-arm32-p*
           (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "nokia105"))
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: the Nokia 105's screen strip, 8x8 font, beside the harness console (nokia/nokia-desk.lisp)~%"))

;; The Palm's desk shows every WRITE-CHAR-SERIAL in its Lisp application too (palm/palm-desk.lisp).
(when (%palm-desk-p)
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: the Palm's desk, its Lisp application, beside FFUART (palm/palm-desk.lisp)~%"))

;; The iPhone's desk draws every WRITE-CHAR-SERIAL in its REPL panel too (iphone/iphone-desk.lisp).
(when (and *cl-repl-arm32-p*
           (string-equal (or (sb-ext:posix-getenv "MODUS_ARM32_BOARD") "") "iphone3g"))
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: the iPhone 3G's desk, 8x8 font, beside UART0 (iphone/iphone-desk.lisp)~%"))

;; The Kindle's bare desk draws every WRITE-CHAR-SERIAL in its console too (vessel kernel/kindle/kindle-bare.lisp).
(when (%kindle-board-p)
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: the Kindle's e-ink desk, IosevkaTerm, beside UART1 (vessel kernel/kindle/kindle-bare.lisp)~%"))

;; The PC console draws every WRITE-CHAR-SERIAL on the screen too.
(when (and (or *cl-repl-x64-p* *cl-repl-i386-p*) *pc-console-p*)
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
  (format t "~&;; CONSOLE: VGA text~A + PS/2 keyboard, beside COM1 (net/pc-console.lisp)~%"
          (if *cl-repl-uefi-p* " + GOP framebuffer" "")))

;; The Zero board net build mirrors the serial console to HDMI: every
;; WRITE-CHAR-SERIAL compiled into the image calls net/hdmi-console.lisp's
;; %CONSOLE-WRITE-CHAR (mvm/compiler.lisp *WRITE-CHAR-SERIAL-HOOK*).
(when (and *cl-repl-rpi-p* *net-build-p*)
  (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char))

(defvar *net-source*
  (if *net-build-p*
      (concatenate 'string
        ;; The arch adapter + NIC driver (DIVERGENCE 3, above).
        *net-nic-source*
        (%rpi-net-text "ip.lisp")            (string #\Newline)
        ;; MODUS_SSH_BUILD=1 folds crypto + the SSH transport here (after ip.lisp
        ;; so ssh-seed-random sees the NIC state and net-actor-main overrides
        ;; ip.lisp's); both "" otherwise.
        *crypto-source*
        *ssh-transport-source*
        ;; The Pi's SSH key exchange spent ~9 of its ~9.5 s in USB-KEEPALIVE
        ;; (aarch64-overrides.lisp): 100 x IO-DELAY (1.5 ms each: 5000 UART
        ;; reads) per call, called every 16 squarings of every field inversion,
        ;; every 32 ladder steps of X25519, every 4 bytes of ED-BASE-MULT and 3x
        ;; in SSH-HANDLE-KEX -- ~60 calls, 155 ms each.  The arithmetic is ~20
        ;; ms.  It kept a USB GADGET's host from declaring the link dead during
        ;; crypto; here modus is the USB HOST and the RTL8153 queues what
        ;; arrives, so waiting buys nothing -- and the polls it made DROPPED
        ;; any TCP segment they read.  Spliced after the transport so it wins.
        ;; EVERY CL image, not only the Pi: none of them is a USB gadget, and the
        ;; stock keepalive is 100 x (IO-DELAY = 5000 console-register reads, plus
        ;; a NIC poll that drops what it reads) per call -- 8 calls in every X25519
        ;; ladder.  Under QEMU a register read is a trap: QEMU virt's X25519 took
        ;; ~27 s with it and ~35 ms is the Pi's without; the PC images' ~50-60 s
        ;; SSH connections were the same cost.
        (if *ssh-build-p*
            (format nil "~%(declaim (overridable usb-keepalive))~%(defun usb-keepalive () 0)~%")
            "")
        ;; Threaded :VIRT maps VA 0x10200000-0x1FFFFFFF to DRAM, so the E1000's
        ;; BARs go where the fixpoint map still has PCI identity space.
        (if (and *cl-repl-virt-p* cl-user::*rpi-threads-p*)
            (format nil "~%(defun %pci-bar-base () #x30000000)~%")
            "")
        ;; The Pi's TCP fast paths over the RTL8153 (net/r8152-post.lisp):
        ;; overrides of ip.lisp's seams, so spliced after it.
        (if *cl-repl-rpi-p* (concatenate 'string (%rpi-net-text "r8152-post.lisp") (string #\Newline)) "")
        ;; the message log leaves the board: syslog over UDP (KMSG-SHIP-STEP), run by the
        ;; network service's shipper thread (net/net-service.lisp).  After ip.lisp: it
        ;; sends with ip.lisp's UDP-SEND.
        (if *cl-repl-rpi-p* (concatenate 'string (%rpi-net-text "kmsg-ship.lisp") (string #\Newline)) "")
        (%rpi-net-text "http-client.lisp")   (string #\Newline)
        ;; Bigger HTTP response buffer.  The stock http-fetch-impl caps a
        ;; response at 4096 bytes and tcp-rx-copy bounds its copy to 4096 — too
        ;; small for a tarball.  Default is the same 32 KB override
        ;; build-aarch64-ansi.lisp's net build uses, so the two images fetch
        ;; identically sized bodies; MODUS_NET_BUFSZ raises it for a bigger
        ;; library (alexandria's .tar is 276480 bytes).  Baked as a defun, not a
        ;; defvar: MVM active limitation #7 means a defvar initform never runs.
        ;;
        ;; NOT OPTIONAL for a real library: %net-resp-cap is baked at BUILD time,
        ;; and past the cap tcp-rx-copy silently DROPS bytes while the log still
        ;; prints the full "FETCHED bytes=" length.  An 88%-zero-filled tarball
        ;; then presents as a wild-pointer data abort deep inside arithmetic.
        (format nil "~%(defun %net-resp-cap () ~D)~%"
                (or (let ((v (sb-ext:posix-getenv "MODUS_NET_BUFSZ")))
                             (and v (plusp (length v)) (parse-integer v)))
                    32768))
        ;; Where a byte vector's byte 0 sits relative to its tagged word: the
        ;; object tag is 9 and the payload follows a 16-byte header on a 64-bit
        ;; target (+7) but a 4-byte header on a 32-bit one (+4 - 9 = -5).
        ;; TCP-RX-COPY's word copy writes there; +7 put every i386 body, and
        ;; until 2026-12-23 every arm32 one, 12 bytes late (and 12 bytes past
        ;; the vector's end).
        (format nil "~%(defun %u8-data-delta () ~D)~%" (if *cl-repl-32-p* -5 7))
        "
(defun tcp-rx-copy (dest dest-off)
  (let ((buf (modus.net:nic-rx-buf)))
    (let ((ip-total (buf-read-u16-mem buf 16))
          (tcp-hdr-len (ash (logand (mem-ref (+ buf 46) :u8) #xF0) -2)))
      (let ((data-len (- ip-total (+ 20 tcp-hdr-len))))
        ;; Four bytes per load straight into DEST's packed data (byte K of a u8
        ;; vector is at word+7+K), not a byte at a time through AREF with a
        ;; %NET-RESP-CAP call per byte.  Clipped to the cap once.  The LOADS
        ;; must be ALIGNED: the RX buffer is DMA memory mapped DEVICE, where an
        ;; unaligned access is an alignment fault (ESR 0x96000021 at
        ;; rx+0x4E: desc 24 + headers 54 put the payload on a 2-byte
        ;; boundary).  So bytes up to a 4-byte source boundary, then aligned
        ;; words; DEST is ordinary memory and takes unaligned stores.
        (let* ((data-base (+ (+ buf 34) tcp-hdr-len))
               (n (max 0 (min data-len (- (length dest) dest-off))))
               (da (+ (%val->word dest) (%u8-data-delta) dest-off))
               ;; The RTL8153's RX buffer is ordinary cacheable RAM: copy its
               ;; whole 64-byte chunks natively (net/r8152.lisp R8152-NCOPY).
               (i (if (eq (usb-netdev-get) 2) (modus.net.r8152:r8152-ncopy da data-base n) 0)))
          (loop
            (when (or (>= i n) (zerop (logand (+ data-base i) 3))) (return nil))
            (setf (aref dest (+ dest-off i)) (mem-ref (+ data-base i) :u8))
            (setq i (+ i 1)))
          ;; NOTHING MAY CONS BETWEEN TAKING DA AND THE LAST STORE: DA is DEST's
          ;; raw address, and a collection moves DEST.  On i386 a fixnum is 30
          ;; bits, so a :U32 load of a word with its top bits set made a BIGNUM
          ;; -- and when that allocation collected, the rest of the segment went
          ;; to DEST's old address: a 10.9 MB fetch came back with 1284 zero
          ;; bytes at 1648976 (the moved array's), and freed memory took the
          ;; data.  Where a :U32 is not a fixnum, :U16 halves, which never cons.
          ;; The test itself must not cons either: #xFFFFFFFF is a BIGNUM
          ;; constant on i386, built at every evaluation (measured: 16 bytes
          ;; per call of a census helper).  #x3FFFFFFF is i386's
          ;; MOST-POSITIVE-FIXNUM and a fixnum everywhere.
          (if (> most-positive-fixnum #x3FFFFFFF)
              (loop
                (when (> (+ i 4) n) (return nil))
                (setf (mem-ref (+ da i) :u32) (mem-ref (+ data-base i) :u32))
                (setq i (+ i 4)))
              (loop
                (when (> (+ i 4) n) (return nil))
                (setf (mem-ref (+ da i) :u16) (mem-ref (+ data-base i) :u16))
                (setf (mem-ref (+ da i 2) :u16) (mem-ref (+ data-base i 2) :u16))
                (setq i (+ i 4))))
          (loop
            (when (>= i n) (return nil))
            (setf (aref dest (+ dest-off i)) (mem-ref (+ data-base i) :u8))
            (setq i (+ i 1)))
          data-len)))))
(defun %http-ci-match (buf at word)
  (let ((i 0) (n (length word)))
    (loop
      (when (>= i n) (return t))
      (let ((c (aref buf (+ at i))))
        (when (and (>= c 65) (<= c 90)) (setq c (+ c 32)))
        (when (not (eql c (char-code (char word i)))) (return nil)))
      (setq i (+ i 1)))))
(defun %http-full-length (buf len)
  \"Header bytes + Content-Length, once the whole header is in BUF[0,LEN); else 0.\"
  (let ((i 0) (cl -1) (hdr-end -1))
    (loop
      (when (or (>= (+ i 3) len) (>= hdr-end 0)) (return nil))
      (when (and (eql (aref buf i) 13) (eql (aref buf (+ i 1)) 10)
                 (eql (aref buf (+ i 2)) 13) (eql (aref buf (+ i 3)) 10))
        (setq hdr-end (+ i 4)))
      (when (and (< cl 0) (< (+ i 16) len) (%http-ci-match buf i \"content-length:\"))
        (let ((j (+ i 15)) (v 0))
          (loop (when (or (>= j len) (not (eql (aref buf j) 32))) (return nil)) (setq j (+ j 1)))
          (loop (when (or (>= j len) (< (aref buf j) 48) (> (aref buf j) 57)) (return nil))
                (setq v (+ (* v 10) (- (aref buf j) 48))) (setq j (+ j 1)))
          (setq cl v)))
      (setq i (+ i 1)))
    (if (and (>= hdr-end 0) (>= cl 0)) (+ hdr-end cl) 0)))
(defun http-fetch-impl (url url-len)
  (let ((scheme-end (url-skip-http url url-len)))
    (let ((host-end (url-host-end url scheme-end url-len)))
      (let ((port (url-parse-port url host-end url-len))
            (path-start (url-path-off url scheme-end url-len)))
        (let ((host-len (- host-end scheme-end))
              (path-len (- url-len path-start)))
          (let ((ip (resolve-host url scheme-end host-end)))
            (when (zerop ip)
              (%serial-byte 68) (%serial-byte 78) (%serial-byte 83)
              (%serial-byte 58) (%serial-byte 48) (%serial-byte 10)
              (return 0))
            (when (zerop (tcp-connect ip port))
              (%serial-byte 84) (%serial-byte 67) (%serial-byte 80)
              (%serial-byte 58) (%serial-byte 70) (%serial-byte 10)
              (return 0))
            (let ((req-buf (make-array 512)))
              (let ((req-len (http-build-get url scheme-end host-len
                                              path-start path-len req-buf)))
                (tcp-send req-buf req-len)))
            ;; IDLE BOUND IS A DURATION, NOT AN ITERATION COUNT.  This loop used
            ;; to stop after 20 consecutive empty polls.  That is not a timeout:
            ;; how much real time 20 polls span depends entirely on how fast the
            ;; loop runs.  Interpreted, they spanned long enough that the
            ;; server's next packet always arrived inside the window.  Once the
            ;; aarch64 JIT began compiling this loop (runtime-DEFUN native fix),
            ;; the same 20 polls elapsed almost instantly and the fetch returned
            ;; a TRUNCATED body mid-transfer -- 97723 then 31483 bytes of a
            ;; 348160-byte tar, the varying length tracking wherever the
            ;; server's pacing happened to leave a gap.  Downstream that read as
            ;; `setup.lisp bytes=0' with no error, because a short read is not
            ;; an error anywhere in this path.
            ;;
            ;; The speedup did not break this; it revealed it.  Any wait
            ;; expressed in iterations is a latent bug on a machine that might
            ;; get faster.  %timer-universal-time is the CNTVCT-based clock
            ;; (seconds), so the bound now costs at most +NET-IDLE-SECS+ of real
            ;; time and is speed-independent.  tcp-state going to 0 remains the
            ;; PRIMARY termination; this is only the safety net for a peer that
            ;; never closes.
            ;; A BYTE vector, not a generic array: at the 4 MB cap a generic
            ;; array is 32 MB, twice the 16 MB alloc-overshoot guard band, and
            ;; the first big fetch ran the heap off its semispace (every later
            ;; form then met wrecked objects -- TYPE-ERROR NIL, #(#\\O NIL)).
            (let ((resp (make-array (%net-resp-cap) :element-type (quote (unsigned-byte 8))))
                  (resp-len 0)
                  (done 0)
                  (last-rx (%timer-universal-time)))
              (loop
                (when (not (zerop done)) (return 0))
                (let ((n (tcp-receive 300)))
                  (if (> n 0)
                      (progn
                        ;; GROW rather than drop: %NET-RESP-CAP is now the
                        ;; starting size.  Past a fixed cap tcp-rx-copy used to
                        ;; discard bytes while resp-len still counted them.
                        ;; Sized ONCE from Content-Length when the header has
                        ;; arrived (doubling cost 5/10/20/50 ms stalls on a 4 MB
                        ;; body); doubling only when the server sent none.
                        (when (> (+ resp-len n) (length resp))
                          (let ((bigger (make-array (max (* 2 (+ (length resp) n))
                                                         (%http-full-length resp resp-len))
                                                    :element-type (quote (unsigned-byte 8)))))
                            (replace bigger resp :end2 resp-len)
                            (setq resp bigger)))
                        (let ((copied (tcp-rx-copy resp resp-len)))
                          (setq resp-len (+ resp-len copied)))
                        (setq last-rx (%timer-universal-time)))
                      nil))
                (when (zerop (tcp-state)) (setq done 1))
                (when (> (- (%timer-universal-time) last-rx) 30)
                  (setq done 2)))
              ;; SAY WHICH CONDITION ENDED THE TRANSFER.  A short read is not an
              ;; error anywhere in this path, so a truncated body is otherwise
              ;; indistinguishable from a complete one -- that is how 97723
              ;; bytes of a 348160-byte tar reached the untar loop and presented
              ;; as `setup.lisp bytes=0' five steps later.  done=1 means the peer
              ;; closed (a genuine end); done=2 means WE gave up while the peer
              ;; still had the connection open, i.e. the body is TRUNCATED.
              (write-string-serial \"RXEND why=\") (print-dec done)
              (write-string-serial \" len=\") (print-dec resp-len)
              (write-char-serial 10)
              (tcp-close)
              (cons resp resp-len))))))))
"
        (string #\Newline))
      ""))

;; The URL is baked as a real defun (not a defvar — MVM active limitation #7
;; means a defvar initform never runs at boot).  MODUS_NET_URL overrides it.
(defvar *net-url-source*
  (if *net-build-p*
      (format nil "~%(defun %net-fetch-url () ~S)~%(defun %lib-call-expr () ~S)~%(defun %ql-http-base () ~S)~%"
              (or (sb-ext:posix-getenv "MODUS_NET_URL")
                  "http://10.0.2.2:8080/sha1.tar")
              ;; #263 rung 3: the expression evaluated AFTER the fetched system
              ;; is installed + loaded.  A STRING, read at runtime — the build
              ;; reader cannot read `sha1:sha1-hex' (no SHA1 package until the
              ;; library loads).  Override with MODUS_LIB_EXPR.
              (or (sb-ext:posix-getenv "MODUS_LIB_EXPR")
                  "(sha1:sha1-hex \"abc\")")
              ;; Base URL for bare-metal ql:quickload: <base><name>.tar is
              ;; fetched over HTTP and installed from the in-memory bytes.  Also
              ;; a defun (limitation #7).  Default is the :8086 proxy that mirrors
              ;; the Quicklisp dist (sha1.tar, alexandria.tar, ...).
              (or (sb-ext:posix-getenv "MODUS_QL_BASE")
                  "http://10.0.2.2:8086/"))
      ""))

;; The rung-2 pipeline: bring the USB NIC up, DHCP for an address, fetch a
;; .tar over real HTTP and report its length + an FNV-1a-32 checksum so the
;; body can be verified byte-for-byte against the file the host served; then
;; (rung 3) INSTALL it, LOAD its sources and CALL a function from it.  The
;; installer itself — lib/tar.lisp + lib/install-tarball.lisp — is NOT here: it
;; comes from build-cli-common's *CLI-BARE-METAL-TARBALL* branch, baked with the
;; CL runtime, which is earlier in the blob and therefore a backward reference.
;;; PLATFORM-INDEPENDENT half of the driver: URL building, the FNV-1a checksum,
;;; the fetch, the report, and the fetch->install->call sequence.  Only
;;; run-net-pipeline (the NIC bring-up that precedes all of this) diverges, and
;;; it is spliced on below.
(defvar *net-driver-common-source* "
;; Build a byte-array URL from a Lisp string (chars are CHARACTERS in the real
;; CL reader — char-code them, unlike the legacy repl-source images where a
;; string slot already held the code).
(defun %net-url (s)
  (let* ((n (length s)) (arr (make-array n)))
    (dotimes (i n) (aset arr i (char-code (char s i))))
    (cons arr n)))

;; FNV-1a 32-bit over the first N bytes of ARR.  Every intermediate fits in a
;; 62-bit fixnum (2^32 * 2^24), so no bignum path is involved.
(defun %net-fnv1a (arr n)
  (let ((h 2166136261) (i 0))
    (loop
      (when (>= i n) (return h))
      (when (zerop (logand i 1023))
        (write-string-serial \"[f\") (print-dec i) (write-string-serial \"]\"))
      (setq h (logand (* (logxor h (aref arr i)) 16777619) #xFFFFFFFF))
      (setq i (+ i 1)))))

;; Fetch URL-STRING; return (body-array . body-length) or NIL.
(defun net-fetch-bytes (url-string)
  (let* ((u (%net-url url-string))
         (result (http-fetch-impl (car u) (cdr u))))
    (if (or (null result) (eq result 0))
        nil
        (let* ((resp (car result))
               (resp-len (cdr result))
               (body-off (http-find-body resp resp-len)))
          ;; byte vector, same reason as RESP above: a generic copy of a 5 MB
          ;; tarball is 40 MB, past the alloc guard band.
          (let* ((blen (- resp-len body-off))
                 (out (make-array blen :element-type (quote (unsigned-byte 8)))))
            (replace out resp :start2 body-off)     ; both packed: word copy
            (cons out blen))))))

;; Fetch URL-STRING and REPORT it: body length, the first four bytes (a .tar.gz
;; must start 1F 8B 08) and an FNV-1a-32 of the whole body, which is what makes
;; the transfer verifiable byte-for-byte against the file the server holds.
;; A real defun (not driver-only text) so it lands in the symbol-function table
;; and can be called from the REPL as well as from the boot pipeline.
(defun net-fetch-report (url-string)
  (handler-case
      (let ((tb (net-fetch-bytes url-string)))
        (if (null tb)
            (progn (write-string-serial \"FETCH-FAIL\") (write-char-serial 10) 0)
            (progn
              (write-string-serial \"FETCHED bytes=\")
              (print-dec (cdr tb)) (write-char-serial 10)
              (write-string-serial \"HEAD4=\")
              (let ((k 0))
                (loop (when (>= k 4) (return nil))
                      (print-hex-byte (aref (car tb) k)) (write-char-serial 32)
                      (setq k (+ k 1))))
              (write-char-serial 10)
              (write-string-serial \"OUTLEN=\") (print-dec (length (car tb)))
              (write-char-serial 10)
              (write-string-serial \"FNV1A=\")
              (print-dec (%net-fnv1a (car tb) (cdr tb)))
              (write-char-serial 10)
              (cdr tb))))
    (t (c) (write-string-serial \"FETCH-ERR\") (write-char-serial 10) -1)))

;; Print the dotted quad held as a big-endian NUMBER in the u32 at ADDR.  The
;; DHCP router option (state+0x1C) is stored this way by dhcp-parse-offer, so
;; reading its four bytes in memory order prints them reversed.
(defun %net-print-ip-u32 (addr)
  (let ((v (mem-ref addr :u32)))
    (print-dec (logand (ash v -24) 255)) (write-char-serial 46)
    (print-dec (logand (ash v -16) 255)) (write-char-serial 46)
    (print-dec (logand (ash v -8) 255))  (write-char-serial 46)
    (print-dec (logand v 255))))

;; --- #263 rung 3 -------------------------------------------------------------
;; Fetch the archive ONCE, report it (rung-2 evidence: length / magic / FNV-1a),
;; then INSTALL it (untar -> .asd -> component order -> read+eval each file) and
;; CALL a function from the freshly loaded system.
;;
;; The call expression is a STRING read at runtime, never a literal in this
;; source: `(sha1:sha1-hex \"abc\")' cannot be READ at build time because the
;; SHA1 package does not exist until the library has loaded.  %lib-call-expr is
;; baked as a defun (MVM active limitation #7: a defvar initform never runs at
;; boot) and is overridable with MODUS_LIB_EXPR.
(defun net-install-and-call (url-string)
  ;; lib/tar.lisp's (defvar *tar-block-size* 512) init-thunk does NOT run at
  ;; boot, so the variable is NIL and (+ off *tar-block-size*) wedges
  ;; tar-do-entries.  Set it explicitly.  Same fix build-aarch64-ansi.lisp makes.
  (setq *tar-block-size* 512)
  (handler-case
      (let ((tb (net-fetch-bytes url-string)))
        (if (null tb)
            (progn (write-string-serial \"LIB-FETCH-FAIL\") (write-char-serial 10) nil)
            (progn
              (write-string-serial \"FETCHED bytes=\")
              (print-dec (cdr tb)) (write-char-serial 10)
              (write-string-serial \"HEAD4=\")
              (let ((k 0))
                (loop (when (>= k 4) (return nil))
                      (print-hex-byte (aref (car tb) k)) (write-char-serial 32)
                      (setq k (+ k 1))))
              (write-char-serial 10)
              (write-string-serial \"FNV1A=\")
              (print-dec (%net-fnv1a (car tb) (cdr tb))) (write-char-serial 10)
              ;; --- INSTALL: untar + parse .asd + read/eval every component ---
              (let ((sys (handler-case (install-tarball-from-bytes (car tb))
                           (t (c) nil))))
                (write-string-serial \"LIB-SYSTEM=\")
                (if (stringp sys) (write-string-serial sys)
                    (write-string-serial \"<install-failed>\"))
                (write-char-serial 10))
              ;; --- CALL: evaluate an expression from the installed system ---
              (write-string-serial \"LIB-EXPR=\")
              (write-string-serial (%lib-call-expr)) (write-char-serial 10)
              (write-string-serial \"LIB-VALUE=\")
              (handler-case
                  (let ((v (eval (read-from-string (%lib-call-expr)))))
                    (cond ((stringp v) (write-string-serial v))
                          ((integerp v) (print-dec v))
                          ((null v) (write-string-serial \"NIL\"))
                          (t (handler-case (write-object v)
                               (t (c) (write-string-serial \"<unprintable>\"))))))
                (t (c)
                  (write-string-serial \"<call-error> \")
                  (handler-case (write-object c)
                    (t (c2) (write-string-serial \"<err>\")))))
              (write-char-serial 10)
              t)))
    (t (c) (write-string-serial \"LIB-ERR\") (write-char-serial 10) nil)))

;; --- bare-metal ql:quickload over the network -------------------------------
;; The true `ql:quickload' front-end for the bare image.  Mirrors
;; modus-quicklisp/setup.lisp's %ql-quickload (keyword/string/symbol designator
;; -> <base><name>.tar -> install-tarball) but with an HTTP FETCH backend
;; (net-fetch-bytes -> install-tarball-from-bytes) in place of the filesystem
;; read, because bare metal has no filesystem.  ql-net-setup makes `ql:quickload'
;; nameable at the REPL; run-net-pipeline calls it once the NIC/DHCP are up.
(defun %ql-name-string (name)
  (cond ((stringp name) name)
        ((symbolp name) (string-downcase (symbol-name name)))
        (t (princ-to-string name))))

(defun %ql-quickload-net (name)
  (let* ((nm (%ql-name-string name))
         (url (concatenate 'string (%ql-http-base) nm \".tar\")))
    (write-string-serial \"; ql:quickload \") (write-string-serial nm)
    (write-string-serial \" <- \") (write-string-serial url) (write-char-serial 10)
    (let ((tb (net-fetch-bytes url)))
      (if (null tb)
          (progn (write-string-serial \"; ql:quickload fetch failed\")
                 (write-char-serial 10)
                 (error \"ql:quickload: fetch failed\"))
          (progn
            (write-string-serial \"FETCHED bytes=\") (print-dec (cdr tb))
            (write-char-serial 10)
            (install-tarball-from-bytes (car tb) nm)
            nm)))))

(defun ql-net-setup ()
  (handler-case
      (progn
        (unless (find-package \"QL\") (make-package \"QL\" :use (list \"CL\")))
        (let ((sym (intern \"QUICKLOAD\" \"QL\")))
          (export sym \"QL\")
          (setf (symbol-function sym) (function %ql-quickload-net)))
        (write-string-serial \"; ql:quickload ready (base \")
        (write-string-serial (%ql-http-base)) (write-string-serial \")\")
        (write-char-serial 10)
        t)
    (t (c) (write-string-serial \"; ql-net-setup failed\") (write-char-serial 10) nil)))

")

;;; DIVERGENCE 4 — the NIC bring-up, and only that.  Both arms print the same
;;; NET-PIPELINE-START / IP= / GW= / NET-PIPELINE-DONE trace and both end in the
;;; SHARED net-install-and-call, so a boot log from either board reads the same.
;;;
;;; :VIRT.  There is no firmware to program the PCI BARs on bare metal, so
;;; pci-assign-bars runs first (arch-aarch64-cl.lisp's fixpoint-aware version:
;;; BARs at VA 0x11000000, because VA 0x10000000-0x101FFFFF is remapped to the
;;; runtime metadata DRAM and a BAR there would route register accesses into
;;; RAM and the NIC would never answer).  e1000-probe then finds the device and
;;; sets up the rings.  Unlike cdc-ether-init it has no success return value to
;;; test, so the abort arm keys on the DHCP result instead: an all-zero IP after
;;; dhcp-client means nothing answered and there is no point fetching.
;; MODUS_NET_STATIC=1 — the RPi auto-pipeline uses a STATIC IP (10.0.0.2, GW
;; 10.0.0.1) instead of DHCP.  The Anker r8152 link to modus-pi has no DHCP
;; server on the 10.0.0.x subnet (dhcp-client draws a stale 10.0.2.x lease from
;; elsewhere and the fetch TCP:F's), while a static address matches ssh-boot's
;; own working configuration.  Used to auto-install an app tarball (e.g. reel)
;; at boot, before net-actor-main, then drop to the serial REPL.
(defvar *net-static-p*
  (let ((v (sb-ext:posix-getenv "MODUS_NET_STATIC")))
    (and v (string= v "1"))))

(defvar *net-rpi-addr-block*
  (if *net-static-p*
      ;; static 10.0.0.2 / GW 10.0.0.1 (bytes as ssh-boot writes them)
      "(setf (mem-ref (+ (e1000-state-base) 24) :u32) 33554442)
          (setf (mem-ref (+ (e1000-state-base) 28) :u32) 16777226)"
      "(dotimes (attempt 8)
            (when (zerop (mem-ref (+ (e1000-state-base) #x18) :u8))
              (handler-case (dhcp-client) (t (c) nil))))"))

;; The RPi pipeline's NIC bring-up.  cdc-ether-init "succeeds" (returns 1) on
;; the Anker RTL8153 but never passes traffic (TCP:F on every fetch); the r8152
;; adopt lives in usb-netdev.lisp's net-usb-probe, which only SSH builds carry.
;; When it is present, use it — zeroing the NIC/IP state first, as ssh-boot does
;; (bare-metal DRAM is garbage) — and report 1 so the pipeline proceeds.
(defvar *net-rpi-nic-init*
  (if *ssh-build-p*
      "(progn (let ((s (e1000-state-base))) (dotimes (i 1024) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
                        (net-usb-probe) 1)"
      "(modus.net.cdc:cdc-ether-init)"))

;; MODUS_NET_IP + MODUS_NET_GW (dotted quads) -- a STATIC address for the x64
;; pipeline instead of DHCP.  A provider whose network has no DHCP server
;; (VPSBG: "networking must be configured statically within the image") never
;; answers a DISCOVER, so the image never takes its address and nothing answers
;; ARP for it.  ip.lisp has no netmask -- every frame goes to the gateway's MAC
;; -- so a /32 with an off-subnet gateway is exactly these two words, stored
;; the way dhcp-client stores them, which is NOT the same for both:
;;   +0x18 our address: wire-order BYTES, so the u32 is a + b*2^8 + c*2^16 + d*2^24
;;   +0x1C the gateway: the NUMBER a*2^24 + b*2^16 + c*2^8 + d (DHCP option 3
;;         read big-endian; arp-resolve HTONLs it, %net-print-ip-u32 prints it)
(defun %ipv4-octets (dotted)
  (let ((parts (loop with start = 0
                     for dot = (position #\. dotted :start start)
                     collect (parse-integer dotted :start start :end dot)
                     while dot do (setq start (1+ dot)))))
    (assert (and (= (length parts) 4) (every (lambda (b) (<= 0 b 255)) parts)) ()
            "not a dotted IPv4 address: ~S" dotted)
    parts))
(defun %ipv4-le-u32 (dotted)
  (destructuring-bind (a b c d) (%ipv4-octets dotted) (+ a (* 256 b) (* 65536 c) (* 16777216 d))))
(defun %ipv4-be-u32 (dotted)
  (destructuring-bind (a b c d) (%ipv4-octets dotted) (+ (* 16777216 a) (* 65536 b) (* 256 c) d)))

(defvar *net-x64-addr-block*
  (concatenate 'string
   (%lisp-spin-form "post-probe")
  (let ((ip (sb-ext:posix-getenv "MODUS_NET_IP"))
        (gw (sb-ext:posix-getenv "MODUS_NET_GW")))
    (if (and ip gw (plusp (length ip)) (plusp (length gw)))
        (format nil "  (let ((s (e1000-state-base)))
    (setf (mem-ref (+ s #x18) :u32) ~D)    ; ~A
    (setf (mem-ref (+ s #x1C) :u32) ~D))   ; gateway ~A
" (%ipv4-le-u32 ip) ip (%ipv4-be-u32 gw) gw)
        "  (dotimes (attempt 8)
    (when (zerop (mem-ref (+ (e1000-state-base) #x18) :u8))
      (handler-case (dhcp-client) (t (c) nil))))
"))))

;; An autostart SSH image is a server: it has no library to fetch, and on a
;; real network the slirp address the fetch targets does not exist, so the
;; attempt only delays the SSH server.
;; ... nor does an image that only wants the network up (MODUS_NET_NOFETCH=1: kiln t420's desk,
;; whose pipeline otherwise spent two TCP timeouts on a slirp address at every boot).
(defvar *net-x64-fetch-block*
  (if (or *ssh-autostart-p* (equal (sb-ext:posix-getenv "MODUS_NET_NOFETCH") "1"))
      "          (write-string-serial \"NET-FETCH-SKIPPED\") (write-char-serial 10))))"
      "          (handler-case (ql-net-setup) (t (c) nil))
          (net-install-and-call (%net-fetch-url)))))"))

;; :PPCMAC: the GMAC Open Firmware left running (no PCI work), DHCP from the
;; other end (the Pi's dnsmasq; QEMU's slirp), else the address a network boot
;; used: 10.0.0.9, gateway 10.0.0.1.  No library fetch: the image is a desk.
(defvar *net-ppcmac-pipeline-source*
  (%pc32-zero-loops "(defun dhcp-wait-tries () 250000)
;; The crypto's keep-alive (called every 16 squarings of a field inversion, every
;; 32 ladder steps of X25519, ...): the other threads' turn on the time slice, so
;; an SSH key exchange (~10 s on a 1.33 GHz G4) no longer freezes the desk.
;; Spliced after *NET-SOURCE*'s stub (USB-KEEPALIVE = 0), so it wins.
(defun usb-keepalive () (co-yield-if-due) 0)
;; NET-ACTOR-MAIN's idle step, a SEAM (net/nic.lisp's mechanism): it calls through
;; *YIELD-FN*, so a (setf fdefinition) at run time rebinds the compiled callers too.
;; A wait by default; the desk (scripts/ppcmac/ppcmac-desk.lisp) makes it a turn of
;; the desk, so the screen and SSH share the one thread.  On a thread of its own
;; (the desk's DESK-NET-START, net/ppcmac-threads.lisp) nothing came in, so the
;; others' turn at once: IO-DELAY yields only once its 2 ms slice is spent, and an
;; idle server held the CPU that long at every turn -- every hop between two other
;; threads paid 2.6 ms of polling under QEMU.
(defvar *yield-fn* nil)
(defun yield () (funcall *yield-fn*))
;; ... and not even polling: the thread waits until the GMAC writes the next RX
;; descriptor (or 20 ms pass), skipped by the scheduler meanwhile.  A CO-YIELD
;; per desk turn made the idle PowerBook 40% busy polling an empty ring, at the
;; desk's ~2000 turns a second (2026-12-12).
(defun %idle-wait ()
  (if (= (mem-ref #x07240FF0 :u32) 1)
      (if (eq (fdefinition 'modus.net:nic-receive) (function modus.net.sungem:gem-receive))
          (let ((a (modus.net.sungem::gem-rx-wait-addr)))
            (%co-wait :word a (mem-ref a :u32) (%co-deadline 20)))
          (co-yield))
      (io-delay)))
(defun run-net-pipeline ()
  (write-string-serial \"NET-PIPELINE-START\") (write-char-serial 10)
  (modus-int::%define-seam 'yield '*yield-fn*)
  ;; (a kernel DEFVAR's initform does not run: the cell may be unbound)
  (unless (and (boundp '*yield-fn*) *yield-fn*) (setf (fdefinition 'yield) (function %idle-wait)))
  (let ((s (e1000-state-base))) (dotimes (i 1024) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  (if (zerop (handler-case (modus.net:nic-probe) (t (c) 0)))
      (progn (write-string-serial \"NET-PIPELINE-ABORT\") (write-char-serial 10) nil)
      (let ((state (e1000-state-base)))
        ;; No cable (a laptop booted from its own disk): asking for an address now would only
        ;; time out into the fixed one below.  On a thread of its own, wait for the cable, then
        ;; start the chip again so it takes the duplex the two ends agreed on.
        (when (and (= (mem-ref #x07240FF0 :u32) 1) (not (modus.net.sungem::gem-link-p)))
          (write-string-serial \"NET: no cable\") (write-char-serial 10)
          (loop until (modus.net.sungem::gem-link-p) do (%co-wait :wake 0 0 (%co-deadline 500)))
          (write-string-serial \"NET: cable in\") (write-char-serial 10)
          (handler-case (modus.net:nic-probe) (t (c) 0)))
        (dotimes (attempt 4)
          (when (zerop (mem-ref (+ state #x18) :u8))
            (handler-case (dhcp-client) (t (c) nil))))
        (when (zerop (mem-ref (+ state #x18) :u8))
          (setf (mem-ref (+ state #x18) :u8) 10) (setf (mem-ref (+ state #x19) :u8) 0)
          (setf (mem-ref (+ state #x1A) :u8) 0) (setf (mem-ref (+ state #x1B) :u8) 9)
          (setf (mem-ref (+ state #x1C) :u8) 10) (setf (mem-ref (+ state #x1D) :u8) 0)
          (setf (mem-ref (+ state #x1E) :u8) 0) (setf (mem-ref (+ state #x1F) :u8) 1))
        (write-string-serial \"IP=\")
        (print-dec (mem-ref (+ state #x18) :u8)) (write-char-serial 46)
        (print-dec (mem-ref (+ state #x19) :u8)) (write-char-serial 46)
        (print-dec (mem-ref (+ state #x1A) :u8)) (write-char-serial 46)
        (print-dec (mem-ref (+ state #x1B) :u8)) (write-char-serial 10)
        (write-string-serial \"NET-PIPELINE-DONE\") (write-char-serial 10)
        t)))
"))

(defvar *net-pipeline-defun-source*
  (if *cl-repl-ppcmac-p* *net-ppcmac-pipeline-source*
  (if *cl-repl-qemu-p*
      (%pc32-zero-loops (concatenate 'string ";; QEMU user-mode net: slirp answers a DISCOVER in tens of ms, which is more
;; than 2500 of the x86 adapter's io-delays (DHCP:F five times, then the OFFERs
;; found queued in the RX ring).  Wait longer per attempt; the count only
;; matters when no answer comes.
(defun dhcp-wait-tries () " (if *cl-repl-palm-net-p* "8000" "250000") ")
(defun run-net-pipeline ()
  (write-string-serial \"NET-PIPELINE-START\") (write-char-serial 10)
  ;; 0. Zero the whole fixed e1000-state block (8 KB: NIC/DHCP/ARP/TCP words,
  ;;    the Ed25519 constants and their init flag at +0x5D0, fe-scratch at
  ;;    +0x900, the SSH strings at +0x1000).  It is fixed-address RAM, not BSS:
  ;;    QEMU hands it over zeroed, real hardware does not, and under SEV-SNP a
  ;;    never-written page reads as garbage.  ssh-boot later re-zeroes only the
  ;;    SSH part (+0x600..+0x900), so a garbage +0x5D0 used to skip
  ;;    ed25519-init and leave the signing constants unset.
  (let ((s (e1000-state-base))) (dotimes (i 1024) (setf (mem-ref (+ s (* i 8)) :u64) 0)))
  ;; 1. PCI bring-up: assign BARs (no firmware did it), then probe the E1000.
  ;;    e1000-probe prints its own MAC / link diagnostics.
  (handler-case (pci-assign-bars) (t (c) nil))
  (handler-case (modus.net:nic-probe) (t (c) nil))
  ;; 2. DHCP.  Prints DHCP:D / DHCP:O / DHCP:R / DHCP:A itself.
  ;;    Retry: on QEMU's e1000 model the first DISCOVER after a NIC reset draws
  ;;    a reply only after a fixed post-reset settle (STATUS.LU is already up),
  ;;    which the poll window can miss under TCG; a second DISCOVER once the NIC
  ;;    has cycled is answered immediately.  Re-run the client until it has an
  ;;    address (state+0x18) or the attempts run out.  The failing attempts also
  ;;    burn the settle time, so a later one hits the fast path.
" *net-x64-addr-block* "  (let ((state (e1000-state-base)))
    (write-string-serial \"IP=\")
    (print-dec (mem-ref (+ state #x18) :u8)) (write-char-serial 46)
    (print-dec (mem-ref (+ state #x19) :u8)) (write-char-serial 46)
    (print-dec (mem-ref (+ state #x1A) :u8)) (write-char-serial 46)
    (print-dec (mem-ref (+ state #x1B) :u8)) (write-char-serial 10)
    (write-string-serial \"GW=\")
    (%net-print-ip-u32 (+ state #x1C)) (write-char-serial 10)
    ;; 3. HTTP GET of the library .tar from the QEMU slirp gateway, then
    ;;    (rung 3) install it, load it, and call a function from it.
    (if (zerop (mem-ref (+ state #x18) :u8))
        (progn (write-string-serial \"NET-PIPELINE-ABORT\") (write-char-serial 10))
        (progn
          ;; NIC + DHCP are up: make `ql:quickload' nameable at the REPL, then
          ;; run the baked sha1 self-test (evidence the install path works).
" *net-x64-fetch-block* "
  (write-string-serial \"NET-PIPELINE-DONE\") (write-char-serial 10))
"))
      (format nil "(defun run-net-pipeline ()
  (write-string-serial \"NET-PIPELINE-START\") (write-char-serial 10)
  ;; 1. DWC2 host controller + USB enumeration + CDC Ethernet.
  ;;    Prints DWC2:OK / PORT:xx / USB:vvvv:pppp / MAC:.. / CDC:OK itself.
  (let ((r (handler-case ~A (t (c) 0))))
    (write-string-serial \"CDC-INIT=\") (print-dec r) (write-char-serial 10)
    (if (zerop r)
        (progn (write-string-serial \"NET-PIPELINE-ABORT\") (write-char-serial 10))
        (progn
          ;; 2. Address: DHCP, or a baked STATIC 10.0.0.2 (MODUS_NET_STATIC=1).
          ~A
          (let ((state (e1000-state-base)))
            (write-string-serial \"IP=\")
            (print-dec (mem-ref (+ state #x18) :u8)) (write-char-serial 46)
            (print-dec (mem-ref (+ state #x19) :u8)) (write-char-serial 46)
            (print-dec (mem-ref (+ state #x1A) :u8)) (write-char-serial 46)
            (print-dec (mem-ref (+ state #x1B) :u8)) (write-char-serial 10)
            (write-string-serial \"GW=\")
            (%net-print-ip-u32 (+ state #x1C)) (write-char-serial 10))
          ;; 3. HTTP GET of the library .tar from the QEMU slirp gateway, then
          ;;    (rung 3) install it, load it, and call a function from it.
          (net-install-and-call (%net-fetch-url)))))
  (write-string-serial \"NET-PIPELINE-DONE\") (write-char-serial 10))
" *net-rpi-nic-init* *net-rpi-addr-block*))))

;; :IPHONE3G: NET-ACTOR-MAIN's idle step as a seam, as on the PowerPC Mac: a no-op until
;; the desk (vessel kernel/iphone/iphone-glass.lisp, DESK-NET-START) makes it a desk turn,
;; so glass.wm and the synchronous SSH server share the one thread.
(defvar *net-iphone-yield-source* "
(defvar *yield-fn* nil)
(defun yield () (let ((f *yield-fn*)) (if f (funcall f) 0)))
")

(defvar *net-driver-source*
  (if *net-build-p*
      (concatenate 'string *net-driver-common-source* *net-pipeline-defun-source*
                   (if *cl-repl-iphone-net-p* *net-iphone-yield-source* ""))
      ""))

;; MODUS_NET_NOAUTO=1 — build the net stack IN but do not start it.
;;
;; This is the on-hardware development knob.  With the pipeline spliced,
;; kernel-main runs DHCP -> TCP -> HTTP before the REPL, which is exactly wrong
;; when the NIC is one Modus cannot drive yet: DHCP does not error, it WAITS,
;; so the board looks wedged and never reaches a prompt.  With NOAUTO the whole
;; stack — dwc2 host, usb enumeration, cdc-ether, ip, http-client — is compiled
;; in and reachable by name, and the image boots straight to the serial REPL,
;; where `(dwc2-init)`, `(usb-enumerate)`, `(usb-control-transfer ...)` and
;; `(usb-bulk-receive ...)` can be driven BY HAND against real silicon.  The
;; pipeline is then just `(run-net-pipeline)` typed at the prompt.
;;
;; That turns bring-up for a new NIC from a ~20-minute rebuild per hypothesis
;; into a line typed at a live board.
(defvar *net-noauto-p*
  (let ((v (sb-ext:posix-getenv "MODUS_NET_NOAUTO")))
    (and v (string= v "1"))))

;; Spliced into kernel-main.  "" when the flag is off => zero bytes added.
(defvar *net-pipeline-call*
  (concatenate 'string
    (%lisp-spin-form "pre-pipeline")
    (if (and *net-build-p* (not *net-noauto-p*))
        "  (handler-case (run-net-pipeline) (t (c) nil))
"
        "")
    (if *ssh-autostart-p*
        (concatenate 'string
          (%lisp-spin-form "pre-ssh")
          "  (handler-case (ssh-boot) (t (c) nil))
"
          (%lisp-spin-form "post-ssh-return"))
        "")))

;;; BARE-METAL NET SEAM.  build-cli-common splices this right after
;;; *STAGE2-TEST-SOURCE* — after the CL runtime, the compiler and mvm-eval so the
;;; arch adapter's own definitions win under last-defun-wins (arch-rpi-cl.lisp
;;; deliberately overrides WRITE-BYTE), and BEFORE the driver, whose kernel-main
;;; calls run-net-pipeline.  It is ALSO spliced into *ALL-RUNTIME-SOURCE*, so
;;; every defun here reaches the symbol-function table and every token here
;;; reaches *SYM-NAME-TABLE*.
;;; BARE-METAL JIT co-init override.  build-cli-common's aarch64 co-init sets
;;; *aarch64-linux-mode* T (runtime-emitted traps = Linux syscalls).  On bare
;;; metal the runtime translator must instead emit the BARE-METAL trap paths:
;;; serial via the UART this build selected (mirrored from the build-time
;;; console selection above), exec pages via the #x0531 bump allocator.  Wins
;;; over the common co-init by last-defun-wins (net-source is appended after
;;; the JIT translator block in *all-runtime-source*).  Also zero the bump
;;; word explicitly at init — cheap belt to the trap's own range-check braces.
;;; NOTE: the serial globals (*aarch64-serial-base* etc.) are not set until
;;; the console-selection block AFTER build-cli-common loads, so this defvar
;;; re-derives the SAME choice from the env vars directly (identical logic to
;;; boot-rpi-cl.lisp's *rpi-cl-chainload* + the console block below).
;;;
;;; ...AND IT MUST HONOUR DIVERGENCE 7.  (Found 2026-08-31, once the constvec
;;; fix let :virt actually reach native code.)  The re-derivation above is the
;;; :RPI console choice, unconditionally — but :VIRT's console is neither Pi
;;; UART: it is the PL011 reached through the fixpoint page tables at
;;; +TDK-UART-VA+ = VA 0x20000000 (PA 0x09000000), which is exactly why the
;;; console block below sets NOTHING on :virt and lets cross.lisp bind the
;;; descriptor's :serial-base for the image build.
;;;
;;; That binding is BUILD-TIME ONLY.  WRITE-CHAR-SERIAL is a compiler INTRINSIC
;;; (trap #x0300), so the runtime JIT emits it INLINE against the RUNTIME value
;;; of *aarch64-serial-base* — and this co-init was handing :virt the Pi's
;;; 0x3F201000, an identity-mapped device VA with nothing behind it.  A JIT'd
;;; (write-char-serial c) therefore wrote into the void.  Measured: with the
;;; constvec fix in and 247 forms running native, the probe printed everything
;;; that went through the BAKED write-string-serial and then WEDGED on the
;;; first JIT-inlined write-char-serial.  An ordinary DEFUN hides this — a JIT'd
;;; caller CALLs the baked one, which carries the right UART — so only the
;;; intrinsics diverge, which is why it survived this long.
(defvar *rpi-jit-coinit-override*
  (if (and *jit-on* (not *cl-repl-x64-p*))
      (let* ((chain (let ((v (sb-ext:posix-getenv "MODUS_RPI_CHAINLOAD")))
                      (and v (string= v "1"))))
             (mini (and (not *cl-repl-virt-p*)
                        (let ((v (sb-ext:posix-getenv "MODUS_RPI_MINIUART")))
                          (if (and v (plusp (length v)))
                              (not (string= v "0"))
                              chain)))))
        (format nil "
(declaim (overridable %init-aarch64-translator))
(defun %init-aarch64-translator ()
  (let ((map (make-array 23)))
    (aset map 0 0) (aset map 1 1) (aset map 2 2) (aset map 3 3)
    (aset map 4 19) (aset map 5 20) (aset map 6 21) (aset map 7 22) (aset map 8 23)
    (aset map 9 6) (aset map 10 7) (aset map 11 4) (aset map 12 5)
    (aset map 13 8) (aset map 14 nil) (aset map 15 nil)
    (aset map 16 0) (aset map 17 24) (aset map 18 25) (aset map 19 26)
    (aset map 20 31) (aset map 21 29) (aset map 22 nil)
    (setq *a64-vreg-to-phys* map)
  (setq *a64-x18-base* t))   ; x18 = convention base (translate-aarch64), a defvar whose init never runs in-image
  (when (null *mvm-label-counter*) (setq *mvm-label-counter* 0))
  (setq *aarch64-stack-align-16* nil)
  (setq *aarch64-linux-mode* nil)
  (setq *aarch64-gc-native-mcgc* t)
  (setq *aarch64-gc-trampoline-call-via-bl* nil)
  (setq *aarch64-gc-trampoline-label* 1)
  ;; Mirror the BAKED alloc-overshoot guard band (build-cl-repl-common sets
  ;; *aarch64-gc-limit-guard* #x100000 for the image build).  The in-image
  ;; value is the defvar's 0, so anything the runtime translator emits that
  ;; reads it -- a trampoline exit -- would hand the mutator an UNGUARDED
  ;; limit.  Bare x64 lost alexandria to exactly this class (283cccf).
  (setq *aarch64-gc-limit-guard* #x100000)
  ;; ... which is only safe while runtime-compiled code sizes its checks
  ;; (mvm-eval's FUSE-GC-CHECKS): set here, not left to a defvar's initform.
  (setq *gc-check-fusion-enabled* t)
  ;; *aarch64-gc-bitmap-enabled* at runtime: MUST be T — while NIL, objects
  ;; allocated by JIT'd code carry no object-start/cons-kind bit and the
  ;; native GC's bitmap gate (applied by scan_word to EVERY scanned word,
  ;; not just stack roots) refuses to FORWARD any reference to them: a
  ;; runtime DEFMETHOD's JIT-materialized specializer list goes stale at the
  ;; first collection and every runtime-defined GF loses dispatch (#281 —
  ;; the exact bug found and fixed on the hosted CLI, de6b02c).  The
  ;; recursive-exception-storm-at-first-JIT-alloc that once made this
  ;; enable look unsafe was symptom 3 of the alloc-overshoot guard-band
  ;; bug, root-caused and fixed in bfca1db (*aarch64-gc-limit-guard* 8MB),
  ;; and the enable was verified clean there (QEMU raspi3b, alexandria
  ;; through the JIT, bitmap-enabled image).  Default is therefore ON;
  ;; MODUS_RPI_JIT_BITMAP=0 builds it out for triage.
  ~A
  ;; #282 layer 2: JIT-mode li-const reads the pool object THROUGH the
  ;; GC-updated constant vector at #x10000FD0 instead of baking its heap
  ;; address into the instruction stream.  A baked address is only re-baked
  ;; when the seam re-enters the thunk, so a collection that fired WHILE a
  ;; thunk was running left the rest of that run reading stale from-space --
  ;; on the hosted CLI that was a crash after about 5500 loop iterations.
  ;; (NO TILDE IN THIS BLOCK: it is a host FORMAT template, so a tilde is a
  ;; directive -- same class of trap as the no-double-quotes rule.)  The
  ;; native trampoline scans #x10000FD0 as a fixed root (translate-aarch64),
  ;; and this image always uses that trampoline.
  ;;
  ;; ZERO THE ROOT FIRST, and note this is NOT ceremony on bare metal: DRAM
  ;; comes up with whatever was in it (QEMU zero-fills, silicon does not --
  ;; see the zeroed-DRAM dependency found on the real Pi Zero 2 W).  A garbage
  ;; word here would be read back as a tagged vector and its length taken.
  ;; %jit-constvec treats 0 as no-vector-installed, which is the safe state.
  (setf (mem-ref #x10000FD0 :u64) 0)
  (setq *aarch64-jit-constvec-p* t)
  ;; LINKAGE CELLS: proper CL late binding for out-of-module native CALLs, so a
  ;; callee (re)definition (e.g. reel's -neon.lisp kernels replacing the scalar
  ;; ones) is seen by precompiled callers.  Set here to defeat Limitation 7 on
  ;; the board image, exactly as the sibling JIT flags above.
  (setq *jit-linkage-cells* t)
  ;; #307: let a runtime-JIT page arm a REAL handler frame by calling the
  ;; image's push/pop helpers through the VA slots the boot stub recorded,
  ;; instead of rejecting the page.  Gated on the slot, not on a build flag:
  ;; zero means this image predates the boot-stub block and BLR through a zero
  ;; is a wild branch, which on bare metal is a silent spin.  Every function
  ;; containing an unwind-protect, a handler-case or a dynamic binding was
  ;; being interpreted without this.
  (when (> (mem-ref #x10000F90 :u64) 0)
    (setq *aarch64-jit-handler-va-slots-p* t))
  ~A
  ;; Seed the exec-page bump pointer THROUGH the same accessors the trap's
  ;; bare-metal arm reads, not through the Pi literals.  On :virt the literals
  ;; 0x13FFFFF0 / 0x14000000 are the QEMU PCI MMIO window (L2[159]/L2[160],
  ;; device nGnRnE, nothing behind it), so this store went nowhere while the
  ;; allocator it was meant to seed lives at 0x03FFFFF0.  Harmless either way --
  ;; the #x0531 arm range-checks the word and resets an out-of-range one to the
  ;; region base -- but an init that writes a different address than the thing
  ;; it initialises is exactly the divergence class this file keeps tripping on.
  (setf (mem-ref (%jit-exec-bump) :u64) (%jit-exec-lo))
  t)
"
                (concatenate 'string
                  (let ((v (sb-ext:posix-getenv "MODUS_RPI_JIT_BITMAP")))
                    (if (and v (string= v "0"))
                        ";; bitmap-enable OFF (MODUS_RPI_JIT_BITMAP=0 triage build)"
                        "(setq *aarch64-gc-bitmap-enabled* t)"))
                  ;; SMP phase 2: the in-image JIT must emit the same per-thread-window
                  ;; accesses as the image (defvar inits never run in-image).
                  ;; (CL-USER::*RPI-THREADS-P*, not boot-rpi-cl's *RPI-CL-THREADS*: that
                  ;; file is loaded AFTER this text is built, so the old test was always
                  ;; false and runtime-JIT'd code on a thread wrote MAIN's window.)
                  ;; THE WIDTH MARKS ARE ON WITH OR WITHOUT THREADS, as hosted AArch64
                  ;; has them (hosted-layout-env LAYOUT-COINIT-TEXT): the per-thread
                  ;; window bit and the convention-region bit.  With no window
                  ;; (*A64-TLS-WINDOW* off) the translator masks both, so the code
                  ;; is unchanged -- but the bytecode is the hosted image's, and a
                  ;; pea's AArch64 layer written there replays here.  So is the main
                  ;; binding stack's block, #x10020000 as hosted-layout-env puts it:
                  ;; here it is only ever NAMED, by inline paths behind the flag word
                  ;; #x10000D60, which nothing on a bare image sets (its %DYNB-MAIN-INIT
                  ;; is net/hosted-sync.lisp's) -- #x10020000 is the other threads'
                  ;; windows on a bare board (fixed-addresses :A64-BARE-OTHER-WINDOWS).
                  (concatenate 'string "
  (setq *tls-window* t) (setq *tls-window-a64* t) (setq *conv-relative* t)
  (setq *hosted-layout* (list* :main-dynb #x10020000 *hosted-layout*))"
                    (if cl-user::*rpi-threads-p*
                        "
  (setq *a64-tls-window* t) (setq *a64-tls-tsd-offset* nil)"
                        "")))
                (cond
                  ;; :VIRT — the fixpoint UART VA, NOT a Pi peripheral address.
                  ;; Same PL011 register layout as the QEMU raspi3b arm below;
                  ;; only the base differs, because boot-aarch64.lisp's L2[256]
                  ;; maps VA 0x20000000 to PA 0x09000000.  Must match
                  ;; boot-aarch64.lisp's +TDK-UART-VA+ / :SERIAL-BASE.
                  (*cl-repl-virt-p*
                   "(setq *aarch64-serial-base* #x20000000)
  (setq *aarch64-serial-width* 0)
  (setq *aarch64-serial-tx-poll* nil)
  (setq *aarch64-serial-rx-poll* (list #x18 4 :tbnz))")
                  (mini
                   "(setq *aarch64-serial-base* #x3F215040)
  (setq *aarch64-serial-width* 2)
  (setq *aarch64-serial-tx-poll* (list #x14 5 :tbz))
  (setq *aarch64-serial-rx-poll* (list #x14 0 :tbz))
  (setq *aarch64-serial-ring* #x111C0000)")
                  (t
                   "(setq *aarch64-serial-base* #x3F201000)
  (setq *aarch64-serial-width* 0)
  (setq *aarch64-serial-tx-poll* nil)
  (setq *aarch64-serial-rx-poll* (list #x18 4 :tbnz))
  (setq *aarch64-serial-ring* #x111C0000)"))))
      ""))

;; SEV-SNP attestation (docs/snp-guest.md): the guest-message framing over the
;; in-tree AES-GCM plus the GHCB/secrets-page platform half.  "" unless the head
;; set SNP mode (the attested builder), so every other image is byte-identical.
(defvar *snp-attest-source*
  (if (and (boundp 'modus.mvm::*x64-snp-mode*) modus.mvm::*x64-snp-mode*
           ;; the attested builder's requests are its own (lib/bare-build-host.lisp %AB-PSP-REPORT),
           ;; sealed by its entry shim's constant-time AES-GCM: no key is ever a Lisp object there
           (not *x64-builder-image-p*))
      (concatenate 'string
        (mvm-text "crypto/aes.lisp")       (string #\Newline)
        (mvm-text "crypto/gcm.lisp")       (string #\Newline)
        (mvm-text "crypto/snp-guest.lisp") (string #\Newline)
        (mvm-text "net/snp-attest.lisp")   (string #\Newline))
      ""))

;; MODUS_SSH_AUTH_KEY_HEX (32-byte Ed25519 public key, 64 hex) and
;; MODUS_SSH_HOST_KEY_HEX (32-byte Ed25519 private seed, 64 hex) — a
;; `ssh-use-default-key' override that installs them instead of the all-zero
;; default, and sets the auth flag so only the baked key is accepted.  It lands
;; after ssh.lisp (last-defun-wins), and ssh-boot zeroes the SSH state BEFORE it
;; calls ssh-use-default-key, so the bake survives the zeroing.
(defvar *ssh-key-override-source*
  (let ((auth (sb-ext:posix-getenv "MODUS_SSH_AUTH_KEY_HEX"))
        (host (sb-ext:posix-getenv "MODUS_SSH_HOST_KEY_HEX")))
    (if (and *ssh-build-p* auth host (= (length auth) 64) (= (length host) 64))
        (flet ((bytes-form (hex)
                 (with-output-to-string (s)
                   (format s "(let ((k (make-array 32)))")
                   (dotimes (i 32)
                     (format s " (aset k ~D #x~2,'0X)" i
                             (parse-integer hex :start (* i 2) :end (+ (* i 2) 2) :radix 16)))
                   (format s " k)"))))
          (format nil "~%(defun modus.ssh::ssh-use-default-key ()~%  (modus.ssh:ssh-set-host-key ~A)~%  (modus.ssh:ssh-mem-store (modus.ssh:ssh-auth-key-addr) ~A 32)~%  (setf (mem-ref (+ (e1000-state-base) #x770) :u32) 1))~%"
                  (bytes-form host) (bytes-form auth)))
        "")))

;; net/snp-ghcb.lisp -- the GHCB protocol (status block, VMGEXIT, device MMIO
;; through the hypervisor) -- under both its users: the virtio NIC and SNP
;; attestation.  First in the net source because the MVM compiler folds
;; defconstants positionally and snp-attest.lisp uses its +SNP-W-*+ words.
;; %SNP-BUILD-MODE is the build's *X64-SNP-MODE* as a number (0 plain, 1 :snp),
;; so a plain image never reads the SNP status block: only an SNP-mode image
;; (the attested builder) has one written, and bare-metal RAM is not zeroed.
(defvar *snp-ghcb-source*
  (let ((mode (and (boundp 'modus.mvm::*x64-snp-mode*) modus.mvm::*x64-snp-mode*)))
    (if (and *cl-repl-x64-p* (or *net-build-p* mode))
        (concatenate 'string
          (format nil "(defun %snp-build-mode () ~D)~%"
                  (case mode (:snp 1) (t 0)))
          (%rpi-net-text "snp-ghcb.lisp") (string #\Newline))
        "")))

;;; MODUS_CRYPTO_BUILD=1 -- the crypto layer (crypto.lisp + crypto-fast.lisp)
;;; WITHOUT a NIC, for a platform that has no network adapter: today :ARM32,
;;; whose net adapter went with the mini-Lisp (d4ae00fe).  The one thing crypto
;;; needs from an adapter is its fixed state block: the SHA-256 K table at
;;; (e1000-state-base)+0x100, the Ed25519 constants, and FE-SCRATCH-BASE.  On
;;; arm32 that is VA #x0F900000 -- mapped DRAM between the L1 table
;;; (#x0F800000, 16 KB) and the I/O scratch pages (#x0FE00000), below 2^29, and
;;; not heap memory, so nothing moves it.  test/w32-x25519-bare.py uses it
;;; (W32_X25519_ARCH=arm32) for the 30-bit collector check of crypto-fast.
(defvar *crypto-only-p*
  (let ((v (sb-ext:posix-getenv "MODUS_CRYPTO_BUILD")))
    (and v (string= v "1"))))
(when (and *crypto-only-p* *net-build-p*)
  (error "MODUS_CRYPTO_BUILD=1 is crypto WITHOUT the net stack; MODUS_NET_BUILD=1 ~
          MODUS_SSH_BUILD=1 already includes it."))
(when (and *crypto-only-p* (not *cl-repl-arm32-p*))
  (error "MODUS_CRYPTO_BUILD=1: only :ARM32 has a state block defined for it; ~
          this platform has a NIC adapter -- MODUS_NET_BUILD=1 MODUS_SSH_BUILD=1 ~
          MODUS_NET_NOAUTO=1 builds crypto in without starting the NIC."))
(defvar *crypto-only-source*
  (if *crypto-only-p*
      (concatenate 'string
        (format nil "~%(defun e1000-state-base () #x0F900000)~%~
                     (defun fe-scratch-base () #x0F900900)~%~
                     (defun usb-keepalive () 0)~%")
        ;; The two byte-buffer helpers crypto.lisp takes from net/ip.lisp (not
        ;; in this image: it is the IP stack).  Copies of ip.lisp's, same names
        ;; and results, as net/hosted-ssh.lisp carries for the same reason; the
        ;; SHA-256/512 vectors on the arm32 crypto image are their check.
        "(defun buf-read-u32 (buf off)
  (logior (ash (aref buf off) 24) (ash (aref buf (+ off 1)) 16)
          (ash (aref buf (+ off 2)) 8) (aref buf (+ off 3))))
(defun buf-write-u32 (buf off val)
  (aset buf off (logand (ash val -24) #xFF))
  (aset buf (+ off 1) (logand (ash val -16) #xFF))
  (aset buf (+ off 2) (logand (ash val -8) #xFF))
  (aset buf (+ off 3) (logand val #xFF)))
"
        (%rpi-net-text "crypto.lisp")        (string #\Newline)
        (%rpi-net-text "crypto-fast.lisp")   (string #\Newline))
      ""))

(defvar *cli-bare-metal-net-source*
  ;; *cl-repl-jit-region-source* LAST: its %jit-exec-* defuns must come after
  ;; translate-aarch64.lisp's defaults so last-defun-wins picks the :virt DRAM
  ;; window.  Empty string on :rpi, which keeps the translator's own values.
  (concatenate 'string *snp-ghcb-source*
               *net-source* *crypto-only-source*
               *net-url-source* *net-driver-source*
               *rpi-jit-coinit-override* *cl-repl-jit-region-source*
               *snp-attest-source* *ssh-key-override-source*
               ;; no kernel under it: with no filesystem installed, a file primitive asks an
               ;; empty one (mvm/cl-fileio.lisp %CAB-NO-OS-P) instead of trapping on a Linux
               ;; syscall.  x64, AArch64 (QEMU virt and the Pi) and ARM32: on bare AArch64 the
               ;; trap escaped IGNORE-ERRORS, so pea's codegen-fingerprint cache write (an
               ;; ENSURE-DIRECTORIES-EXIST under /root) stopped the REPL form that asked whether
               ;; a layer is usable; on bare ARM32 an OPEN never returned (40 minutes of CPU
               ;; under QEMU before it was killed).  Not the 68k Mac: it answers some of those
               ;; syscalls itself.
               (if (or *cl-repl-x64-p* *cl-repl-virt-p* *cl-repl-rpi-p* *cl-repl-arm32-p*) "
(defun modus.runtime::%cab-no-os-p () t)
" "")))

;;; ARCH SLOT: the toplevel entry / probe program.  The hosted CLIs hand off to
;;; cli-toplevel here; this image runs the same E2SMOKE self-check the bare ANSI
;;; gate runs, then the net pipeline, then the serial REPL.
;;; What a restored Pi process runs instead of boot init: straight to the
;;; toplevel the epilogue would have reached (no E2SMOKE; the net pipeline
;;; only when the build auto-starts it).
(defvar *cli-arch-core-resume*
  (if (or *cl-repl-rpi-p* *cl-repl-x64-p*)
      (concatenate 'string
        "    ;; The screen FIRST, so every line after this one shows on it too.  The
    ;; restored process must bring the console up itself: nothing else will
    ;; before a restart hook runs, and the HDMI state block (Device RAM) still
    ;; holds whatever a previous boot left there -- a stale framebuffer and an
    ;; exec page the restore has just overwritten.  (A board reset keeps DRAM:
    ;; the desk faulted executing that page on one load address and drew into
    ;; a dead framebuffer -- the firmware's rainbow square -- on a cold boot.)
"
        ;; THE PI'S THREAD LAYER'S WORDS ARE NOT IN THE CORE, so a cold boot (a card:
        ;; firmware, no U-Boot) finds them holding whatever DRAM held -- QEMU zeroes RAM and
        ;; never showed it.  Measured on a Zero: core 0's CPU id (per-CPU block +16) read
        ;; 0x5555..., and the first kmsg on core 0 (%BT-CORE-ID) faulted through it; a non-zero
        ;; "up" flag would make %BT-INIT skip itself.  Both as a fresh boot has them: CPU 0,
        ;; threads not started.  PI ONLY: these are the Pi's addresses.  On bare x64 they are
        ;; heap, and since x64 has a thread layer of its own (vessel net/bare-threads-x64.lisp,
        ;; which defines %BT-UP-P too) the stores zeroed whatever object the restore had put
        ;; there -- measured on a T420 desk core: slot 42396 of the JIT constant vector, :CLASS,
        ;; so the disk driver's (GETF DEV :CLASS) read NIL and the desk lost its disk.  x64's
        ;; thread words need no reset: its "up" flag is in a table %BT-INIT allocates, and
        ;; its CPU id is GS-relative.
        (if *cl-repl-rpi-p*
            "    (when (fboundp (quote %bt-up-p))
      (setf (mem-ref #x10213008 :u32) 0)
      (setf (mem-ref #x10080010 :u64) 0))
"
            "")
        (%x64-boot-square-src 14)
        "    (when (fboundp (quote hcon-init))
      (handler-case (hcon-init) (t (c) nil)))
    (handler-case (%fdt-after-restore) (t (c) nil))   ; THIS boot's bootargs, not the builder's
    (write-string-serial \"CORE-RESTORED\") (write-char-serial 10)
    ;; ... and USB, for the same reason: boot init brings the keyboard and mouse
    ;; up (%CONSOLE-INIT), a restored core skips boot init, and the controller
    ;; holds nothing a reset did not clear.  Unconditionally from the top: after
    ;; a RUN-pin reset HID-FIND-HUB can still find the hub answering while the
    ;; host side is unconfigured, and HID-CONSOLE-INIT then skipped the bring-up.
    ;; Only for the desk; the REPL's console init otherwise.  HID-CONSOLE-INIT runs once a
    ;; boot (the flag is cleared here: the core may have been saved with it set) and keeps
    ;; a bus U-Boot already brought up (net/usb-hid-split.lisp).
    (when (boundp (quote *hid-console-up*)) (setq *hid-console-up* nil))
    (when (and (fboundp (quote hid-console-init))
               (boundp (quote *core-restart-hook*)) *core-restart-hook*)
      (handler-case (hid-console-init) (t (c) nil)))
    ;; A restored core skips boot init, so raise the ARM clock here too (the
    ;; firmware idles at 600 MHz on a Zero 2 W); same guarded call as the
    ;; fresh-boot path before E2SMOKE.
    (when (fboundp (quote hdmi-arm-clock-max))
      (handler-case (let ((r (hdmi-arm-clock-max)))
                      (write-string-serial \"ARMCLK=\") (print-dec (car r)) (write-string-serial \"->\")
                      (print-dec (cadr r)) (write-char-serial 10))
        (t (c) nil)))
"       *net-pipeline-call*
        ;; SHIP JIT=1: a restored core adopts the SAME JIT default as a fresh
        ;; boot (*jit-on*) instead of being forced OFF.  The historical forced-
        ;; OFF is retired now that all three of its reasons are resolved:
        ;;   (a) retry-on-hot keeps one-shot LOAD forms interpreted, so JIT=1 no
        ;;       longer taxes ql:quickload (was ~10x slower; now interpret-speed);
        ;;   (b) cores carry the JIT exec arena (43efbe0) — no dangling fn-pointer
        ;;       on restore;
        ;;   (c) a restored ql core under *use-jit*=t was board-validated
        ;;       (quickload alexandria; flatten/iota correct, native-count 0).
        ;; MODUS_RPI_JIT=0 builds still restore JIT-off (*jit-on* NIL).
        (if *jit-on*
            "    (setq *use-jit* t)
"
            "    (setq *use-jit* nil)
")
        (%x64-boot-square-src 15)
        ;; THE RESTART HOOK.  A core saved for a standalone boot (kiln zero
        ;; --sd-image) sets *CORE-RESTART-HOOK* before SAVE-AND-DIE; the restored
        ;; process calls it here -- the desk, say -- and falls into the REPL when
        ;; it returns.  NIL (the default, and any core saved without it): straight
        ;; to the REPL as before.
        ;; A byte on the serial console within 2 s skips it: that is how a person
        ;; at the console, or the QEMU rig verifying the core, gets the REPL.  The
        ;; check PEEKS (data-ready), so that byte still reaches the REPL.  Pi only
        ;; (the 1 MHz system timer); elsewhere the hook just runs.
        "    (when (and (boundp (quote *core-restart-hook*)) *core-restart-hook*)
      (write-string-serial \"CORE-RESTART-HOOK (a key, or a byte on serial, within 2 s: the REPL instead)\")
      (write-char-serial 10)
      (let ((skip nil))
"
        (if *cl-repl-rpi-p*
            "        ;; Bytes ALREADY waiting are not a person at the console: a reset leaves
        ;; a stray byte in the mini UART often enough that a card boot fell into
        ;; the REPL instead of the desk.  Drop them (bounded), then open the window.
        (dotimes (i 64)
          (if (and (fboundp (quote hid-serial-ready-p)) (hid-serial-ready-p))
              (read-char-serial)
              (return nil)))
        (let ((t0 (mem-ref #x3F003004 :u32)))
          (loop
            (when (or skip (> (logand (- (mem-ref #x3F003004 :u32) t0) #xFFFFFFFF) 2000000)) (return nil))
            (when (and (fboundp (quote hid-serial-ready-p)) (hid-serial-ready-p)) (setq skip t))
            ;; ...or a key on the USB keyboard (brought up just above, HID-CONSOLE-INIT): the
            ;; REPL then reads that keyboard and draws on the HDMI console, as the serial one
            ;; does.  The key itself is taken off the ring, not handed to the REPL.
            (when (and (not skip) (fboundp (quote hid-split-poll)) (fboundp (quote hid-ready-p))
                       (hid-ready-p))
              (handler-case (hid-split-poll) (t (c) nil))
              (when (>= (hid-ring-pop) 0) (setq skip t)))))
"
            "")
        "        (unless skip
          (handler-case (funcall *core-restart-hook*)
            (t (c) (write-string-serial \"RESTART-HOOK-DIED: \")
                   (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
                   (write-char-serial 10))))))
    (handler-case (cl-serial-repl)
      (t (c) (write-string-serial \"REPL-DIED: \")
             (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
             (write-char-serial 10)))
    (halt)
")
      ""))

(defvar *cli-arch-kernel-epilogue*
  (concatenate 'string
  (%lisp-spin-form "k-selfcheck")
  "
  ;; --- in-image self-check ------------------------------------------------
  ;; Same E2SMOKE probes the bare ANSI gate runs: prove compile->bytecode->
  ;; interpret works (including a defun in one form called from a later one)
  ;; BEFORE handing the machine to the user.  add=3 sqr=25 defcall=49
  ;; persist-call=36 persist-fn=45.
  ;; ARM clock: the firmware hands over at its idle clock (600 MHz on a Zero 2 W);
  ;; ask for the maximum before anything is timed.  Bounded mailbox spins, so
  ;; QEMU (which answers 0) and a build without hdmi-fb.lisp cannot hang here.
  (when (fboundp (quote hdmi-arm-clock-max))
    (handler-case (let ((r (hdmi-arm-clock-max)))
                    (write-string-serial \"ARMCLK=\") (print-dec (car r)) (write-string-serial \"->\")
                    (print-dec (cadr r)) (write-char-serial 10))
      (t (c) nil)))
  (write-string-serial \"E2SMOKE-START\") (write-char-serial 10)
  (write-string-serial \"add=\")
  (print-dec (handler-case (mvm-eval (quote (+ 1 2))) (t (c) -1)))
  (write-char-serial 10)
  (write-string-serial \"sqr=\")
  (print-dec (handler-case (mvm-eval (quote (let ((x 5)) (* x x)))) (t (c) -1)))
  (write-char-serial 10)
  (write-string-serial \"defcall=\")
  (print-dec (handler-case
                 (mvm-eval-forms (list (quote (defun sq (x) (* x x))) (quote (sq 7))))
               (t (c) -1)))
  (write-char-serial 10)
  (handler-case (mvm-eval (quote (defun pf (x) (* x 9)))) (t (c) nil))
  (write-string-serial \"persist-call=\")
  (print-dec (handler-case (mvm-eval (quote (pf 4))) (t (c) -1)))
  (write-char-serial 10)
  (write-string-serial \"persist-fn=\")
  (print-dec (handler-case (funcall (quote pf) 5) (t (c) -1)))
  (write-char-serial 10)
  (write-string-serial \"E2SMOKE-END\") (write-char-serial 10)
"
    ;; --- #209 rung 2: DWC2/USB -> DHCP -> TCP -> HTTP GET -------------------
    ;; "" unless MODUS_NET_BUILD=1.
    *net-pipeline-call*
    "
  ;; #306: boot is over — enable the JIT's late-bound call bridge for what the
  ;; REPL evaluates (OFF through boot; see *jit-bridge-on* in mvm-eval.lisp).
  (setq *jit-bridge-on* t)
  ;; --- the REPL (lib/serial-repl.lisp) ------------------------------------
  ;; A condition that unwinds PAST the REPL's own handlers ends the machine;
  ;; say which one, or the serial log just stops (that silence cost an
  ;; afternoon on an intermittent alexandria install, 2026-10-01).
  (handler-case (cl-serial-repl)
    (t (c) (write-string-serial \"REPL-DIED: \")
           (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
           (write-char-serial 10)))
  (halt))
"))

;;; :PPCMAC: the boot payload runs after boot, before the REPL.
(when *cl-repl-ppcmac-p*
  (let* ((old "  ;; --- the REPL (lib/serial-repl.lisp) ------------------------------------")
         (at (search old *cli-arch-kernel-epilogue*)))
    (unless at (error "ppcmac: the REPL moved in *CLI-ARCH-KERNEL-EPILOGUE*"))
    (setq *cli-arch-kernel-epilogue*
          (concatenate 'string (subseq *cli-arch-kernel-epilogue* 0 at)
                       "  (handler-case (%ppcmac-boot-payload)
    (t (c) (write-string-serial \"payload died\") (write-char-serial 10)))
"
                       (subseq *cli-arch-kernel-epilogue* at)))))

;;; ... and a restored core (boot/boot-ppcmac.lisp) has everything boot made: its kernel-main
;;; goes to the payload, which then holds only what the core does not (the desk), and the REPL.
;;; The prologue clears roots that are now the core's.
(when *cl-repl-ppcmac-p*
  (let ((at (search "  (write-string-serial \"MODUS-CL\")" *cli-arch-kernel-prologue*)))
    (unless at (error "ppcmac core: the prologue's banner moved"))
    (setq *cli-arch-kernel-prologue*
          (concatenate 'string "  (unless (eql (mem-ref #x07F8004C :u32) 1)
" (subseq *cli-arch-kernel-prologue* 0 at) "  )
" (subseq *cli-arch-kernel-prologue* at))))
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source* "
(defun %core-requested-p () (eql (mem-ref #x07F8004C :u32) 1))
(defun %core-pre-restore () t)
(defun %restore-image () nil)
(defun %core-post-restore () nil)
"))
  (setq *cli-arch-core-resume* "    (write-string-serial \"MODUS-CORE\")
    (write-char-serial 10)
    (handler-case (%ppcmac-boot-payload)
      (t (c) (write-string-serial \"payload died\") (write-char-serial 10)))
    (handler-case (cl-serial-repl)
      (t (c) (write-string-serial \"REPL-DIED\") (write-char-serial 10)))
    (halt)
"))

;;; THE ATTESTED BUILDER (mvm/build-uefi-builder.lisp sets *X64-BUILDER-IMAGE-P*): the attested
;;; round (lib/bare-build-host.lisp %AB-AUTORUN) INSTEAD of the REPL.  %AB-STOP does not return:
;;; the serial port is the host's, and a REPL on it would let the host ask the PSP for a report
;;; over any REPORT_DATA under this image's measurement.  Unset, every image is unchanged.
(when *x64-builder-image-p*
  (let* ((old "  ;; --- the REPL (lib/serial-repl.lisp) ------------------------------------")
         (at (search old *cli-arch-kernel-epilogue*)))
    (unless at (error "builder: the REPL moved in *CLI-ARCH-KERNEL-EPILOGUE*"))
    ;; its console goes through the resident block's I/O routine, never an OUT of its own
    ;; (lib/bare-build-host.lisp %CONSOLE-WRITE-CHAR)
    (setq modus.mvm::*write-char-serial-hook* 'modus.mvm::%console-write-char)
    (setq *cli-arch-kernel-epilogue*
          (concatenate 'string (subseq *cli-arch-kernel-epilogue* 0 at)
                       (%lisp-spin-form "k-autorun")
                       "  (handler-case (%ab-autorun)
    (t (c) (write-string-serial \"AB-AUTORUN-DIED\") (write-char-serial 10)))
  (%ab-stop)
"
                       (subseq *cli-arch-kernel-epilogue* at)))))

;;; :MAC68K: its boot files now (their layout is needed by the texts below):
;;; the image's first act is to set the runtime-data region's delta for the
;;; compiler it carries (boot-mac68k MAC68K-COINIT-TEXT), and its I/O scratch
;;; pages are real addresses in the Mac's RAM.
(when *cl-repl-mac68k-p*
  (mvm-load "boot/boot-linux-68k.lisp")
  (mvm-load "boot/boot-mac68k.lisp")
  ;; in the scratch text, not the prologue: that runs AFTER INIT-ALL-GLOBALS,
  ;; which would put *CONV-DELTA* back to its initform 0 (measured: runtime
  ;; code then stored to the virtual MV count)
  (setq *cli-arch-io-scratch-source*
        (concatenate 'string (funcall (find-symbol "MAC68K-COINIT-TEXT" "MODUS.MVM"))
                     *cli-arch-io-scratch-source*))
  (let ((scr (symbol-value (find-symbol "+MAC68K-SCRATCH+" "MODUS.MVM")))
        ;; the I/O buffer: the layout's :IO-BUF where it names one (the Classic's
        ;; 4 MB has no room for 256 KB of it), else 256 KB past the scratch page
        (iob (or (getf (cdr (assoc (symbol-value (find-symbol "*MAC68K-MACHINE*" "MODUS.MVM"))
                                   (symbol-value (find-symbol "*MAC68K-LAYOUTS*" "MODUS.MVM"))))
                       :io-buf)
                 (+ (symbol-value (find-symbol "+MAC68K-SCRATCH+" "MODUS.MVM")) #x40000))))
    (dolist (pair (list (cons "#x0FE00000" (format nil "#x~8,'0X" scr))
                        (cons "#x0FF00000" (format nil "#x~8,'0X" iob))))
      (let ((at (search (car pair) *cli-arch-io-scratch-source*)))
        (unless at (error "mac68k: ~A moved out of *CLI-ARCH-IO-SCRATCH-SOURCE*" (car pair)))
        (setq *cli-arch-io-scratch-source*
              (concatenate 'string (subseq *cli-arch-io-scratch-source* 0 at) (cdr pair)
                           (subseq *cli-arch-io-scratch-source* (+ at (length (car pair))))))))))

;;; :MAC68K: the 68k REPL's size switches, as mvm/build-68k-cli.lisp reads them.
;;; Every bare 32-bit target: element 0 of an (unsigned-byte 8) vector is 4 bytes
;;; past a 4-byte header, the object tag 9: -5.  cl-fileio.lisp's default is
;;; x86-64's 7, which every hosted CLI overrides and no bare image did (the
;;; i386 SHA-256 routine, handed a bare vector's address 12 bytes late, hashed
;;; the wrong bytes).
(when *cl-repl-32-p*
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source*
                     (string #\Newline) "(defun %u8-vector-data-offset () -5)" (string #\Newline))))

;;; PACKED (UNSIGNED-BYTE 32) AND DOUBLE-FLOAT VECTORS ON on bare x64 (prelude.lisp
;;; %U32-VECTORS-P, %F64-VECTORS-P; 2026-12-22): the layout hosted x64 has (build-generic-cli),
;;; so one x64 pea layer is for hosted, Windows, the REPL and the desk.  The x64 collectors
;;; are hosted x64's (#x17 4-byte lanes, #x18 a leaf; gc.lisp's leaf table has both).  The
;;; compiler's arms for them: *U32-VECTORS-P* / *F64-VECTORS-P* below.
(when *cl-repl-x64-p*
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source*
                     (string #\Newline) "(defun %u32-vectors-p () t)"
                     (string #\Newline) "(defun %f64-vectors-p () t)"
                     ;; ... and the in-image compiler's x64 shape, JIT or no JIT (prelude.lisp
                     ;; %IMAGE-TLS-WIDTH-P: the bare x64 REPL, which never starts its JIT, wrote
                     ;; width 3 where every other x64 image writes 7, and no fault fix-up call)
                     (string #\Newline) "(defun %image-tls-width-p () t)"
                     (string #\Newline) "(defun %image-hc-fault-fixup-p () t)" (string #\Newline))))

;;; MODUS_NARROW_STRINGS=1: the reader and the name tables make one-byte
;;; strings, and pooled literals are narrow (set below, once MODUS.MVM exists).
;;; MODUS_SMALL_IMAGE is build-cli-common's own.  Bare i386 and bare arm32 the
;;; same: their collectors size #x13 as bytes (translate-i386's copy_object and
;;; typed walk, translate-arm32's ARM32-EMIT-OBJECT-SIZE) and never scan it.
(when (and (or *cl-repl-mac68k-p* *cl-repl-i386-p* *cl-repl-arm32-p*)
           (let ((v (sb-ext:posix-getenv "MODUS_NARROW_STRINGS")))
             (and v (> (length v) 0) (string/= v "0"))))
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source*
                     (string #\Newline) "(defun %narrow-strings-p () t)" (string #\Newline)
                     ;; but not 32-bit strings: compiler.lisp *STRING32-P*
                     "(defun %string32-strings-p () nil)" (string #\Newline)
                     ;; and SUBSEQ of a narrow string is narrow (prelude)
                     "(defun %base-subseq-p () t)" (string #\Newline)
                     ;; and every fresh string is narrow (compiler.lisp *BASE-STRINGS-ONLY*)
                     (if (or (equal (sb-ext:posix-getenv "MODUS_68K_WIDE_STRINGS") "1")
                             (and (or *cl-repl-i386-p* *cl-repl-arm32-p*)
                                  (equal (sb-ext:posix-getenv "MODUS_WIDE_STRINGS") "1")))
                         ""
                         "(defun %base-strings-only-p () t)")
                     (string #\Newline)))
  (defparameter cl-user::*68k-pool-narrow* t))

;;; :MAC68K'S KERNEL PROLOGUE: the banner only.  The 32-bit prologue it shared
;;; (*CL-REPL-I386-KERNEL-PROLOGUE*) zeroes the global table, the symbol table,
;;; the MV slots and the fault slots -- BSS-equivalent init that the Mac's boot
;;; stub already does for the whole low block on a boot from scratch, and that
;;; runs BEFORE kernel-main's core check: on a boot from a saved core it wiped
;;; the core's global and symbol tables (measured: TYPE-OF of a condition was
;;; NIL, and the first form typed faulted).
(when *cl-repl-mac68k-p*
  (setq *cli-arch-kernel-prologue* "  (write-string-serial \"MODUS-CL\")
  (write-char-serial 10)
"))

;;; :MAC68K: THE STATIC HEAP AND THE SAVED CORE (MODUS_68K_GC_STATIC, which
;;; follows MODUS_SMALL_IMAGE as on the hosted 68k CLI).  After boot the heap is
;;; frozen (mvm/68k-gc-static.lisp, as mvm/build-68k-cli.lisp does).  On the
;;; Classic layout a boot whose stub found the SAVE flag (the build's core run,
;;; scripts/mac68k-core.lisp) then sends its core over serial port A -- "MCOR",
;;; the low block's address and the static ranges, the low block, the static
;;; objects and conses -- and stops; a boot whose stub found a CORE (the low
;;; block's #x10006014 set, as the core was saved) skips boot init and goes
;;; straight to the REPL.
(defun %mac68k-small-image-env-p ()
  "MODUS_SMALL_IMAGE's rule, read before build-cli-common defines *SMALL-IMAGE*."
  (let ((s (sb-ext:posix-getenv "MODUS_SMALL_IMAGE")))
    (and s (plusp (length s)) (not (string= s "0")))))
;;; :MAC68K: COLD NAMES (mvm/mac68k-cold.lisp): with the saved core, the names
;;; *SYM-NAME-TABLE* holds are also written to IMAGE.cold, which mac68k-core.lisp
;;; puts on the core's disk, and the core run drops the table (430 KB of a
;;; Classic's static heap).  Follows the static heap; MODUS_MAC68K_COLD_NAMES=0
;;; keeps the table.
(defvar *mac-cold-names-out*
  (and *cl-repl-mac68k-p*
       (let ((v (sb-ext:posix-getenv "MODUS_MAC68K_COLD_NAMES"))
             (gs (sb-ext:posix-getenv "MODUS_68K_GC_STATIC")))
         (and (not (equal v "0"))
              (cond ((null gs) (%mac68k-small-image-env-p)) ((string= gs "0") nil) (t t))
              (concatenate 'string (or (sb-ext:posix-getenv "MODUS_CL_REPL_OUT")
                                       "/tmp/modus-mac68k-cl-repl.bin")
                           ".cold")))))

;;; BARE ARM32 HAS NO RUNTIME JIT: its JIT gates are false at compile time (compiler.lisp
;;; *FOLD-JIT-GATES*), so the IFs they decide keep their other branch only and MODUS_SHAKE drops the
;;; JIT bookkeeping behind them.  MODUS_FOLD_JIT_GATES=0 compiles them as calls again.
;;; Not with the native tier (MODUS_ARM32_JIT=1, mvm/jit-arm32-native.lisp): it needs mvm-eval's
;;; JIT bookkeeping -- the module registry its seams translate from.
(when (and *cl-repl-arm32-p* (not (equal (sb-ext:posix-getenv "MODUS_FOLD_JIT_GATES") "0"))
           (not (equal (sb-ext:posix-getenv "MODUS_ARM32_JIT") "1")))
  (setq modus.mvm::*fold-jit-gates* t))

;;; THE NOKIA 105 (board nokia105): the same COLD NAMES pages, written to IMAGE.cold for vessel
;;; tools/nokia/nokia-pack.lisp to put in the flash, where vessel kernel/nokia/nokia-cold.lisp
;;; reads them in place once the core has dropped *SYM-NAME-TABLE* (the arm32 freeze, below).
;;; Its own variable: *MAC-COLD-NAMES-OUT* also turns on the Mac's init-only text.
(defvar *nokia-cold-names-out*
  (and (%nokia-board-p)
       (not (equal (sb-ext:posix-getenv "MODUS_NOKIA_COLD_NAMES") "0"))
       (concatenate 'string (or (sb-ext:posix-getenv "MODUS_CL_REPL_OUT") "/tmp/modus-nokia.bin")
                    ".cold")))

;;; :MAC68K: INIT-ONLY TEXT (cross.lisp *POOL-INIT-ONLY*), with the saved core:
;;; the boot tables' packed text (symbol, function and global names) goes last
;;; in the resident image, where mac68k-core.lisp starts the static heap over it.
;;; MODUS_MAC68K_INIT_ONLY=0 keeps it in the pool.
(defvar *mac-init-only*
  (and *mac-cold-names-out*
       (not (equal (sb-ext:posix-getenv "MODUS_MAC68K_INIT_ONLY") "0"))
       (make-hash-table :test 'equal)))
;;; ... and so is CL's runtime macro source (mvm/runtime-cl-macros.lisp's
;;; *MODUS-RUNTIME-MACROS*, a list of DEFMACRO strings boot READs and EVALs):
;;; ~30 KB of the pool.  The freeze drops the list, so nothing points there.
(when *mac-init-only*
  (with-open-file (in (merge-pathnames "runtime-cl-macros.lisp" *load-truename*))
    (let ((*package* (make-package (gensym "RTM") :use '(:cl))) (n 0))
      (loop for form = (read in nil in)
            until (eq form in)
            when (and (consp form) (eq (car form) 'defvar)
                      (string= (symbol-name (second form)) "*MODUS-RUNTIME-MACROS*"))
              do (dolist (x (cdr (third form)))
                   (when (stringp x) (setf (gethash x *mac-init-only*) t) (incf n)))
                 (return))
      (when (zerop n) (error "mac68k: no *MODUS-RUNTIME-MACROS* strings in runtime-cl-macros.lisp"))
      (format t "~&;; mac68k: ~D runtime macro texts init-only~%" n))))
;;; ... and the name lists only package setup reads (%INIT-PACKAGES, at boot):
;;; CL's 978 exported names and MODUS-INT's exports to the runtime, ~18 KB.
(when *mac-init-only*
  (dolist (site '(("cl-conditions.lisp" "(defun %standard-cl-symbol-names")
                  ("kernel-packages.lisp" "(defun %modus-int-runtime-exports")))
    (let* ((text (with-open-file (in (merge-pathnames (first site) *load-truename*))
                   (let ((s (make-string (file-length in))))
                     (subseq s 0 (read-sequence s in)))))
           (at (search (second site) text))
           (q (and at (search "(let ((text \"" text :start2 at)))
           (str (and q (read-from-string text t nil :start (+ q 12)))))
      (unless (and (stringp str) (> (length str) 1000))
        (error "mac68k: no name list after ~A in ~A" (second site) (first site)))
      (setf (gethash str *mac-init-only*) t))))

;;; COMPILE-COMPOUND SPLIT (mvm/split-dispatch.lisp), MODUS_SPLIT_COMPOUND=1.  The
;;; image's copy of the compiler gets COMPILE-COMPOUND's ~300-clause COND as a
;;; binary search over the operator's name hash, short clauses in its leaves and
;;; 69 handler functions for the rest, so compiling a form runs the code for its
;;; own operator, not the whole 96 KB function.  OFF by default: measured on the
;;; 1 MB Plus (DEFMACRO's stream loads), it cut COMPILE-COMPOUND's own paging
;;; 1,259 -> 485 KB but the form's total only 13,848 -> 13,540 loads, and no form
;;; got faster -- the small leaves (GETHASH, STRING= ...) thrash because a form's
;;; ~740 KB of code does not fit a 136 KB cache, not because of this walk -- and
;;; it costs 3.4 KB resident (handler stubs) on a map with 1.6 KB to spare.
(let ((v (sb-ext:posix-getenv "MODUS_SPLIT_COMPOUND")))
  (when (and v (string= v "1"))
    (load (merge-pathnames "split-dispatch.lisp" *load-truename*))
    (multiple-value-bind (text handlers keys)
        (funcall 'split-cond-dispatch (mvm-text "mvm/compiler.lisp")
                 :head "(defun compile-compound (form env dest)"
                 :cond-marker (format nil "~%    (cond~%")
                 :lambda-list "(form env dest op op-name)"
                 :block "compile-compound" :prefix "%cc-split"
                 ;; MODUS_SPLIT_INLINE_MAX=N: inline a clause into the search's
                 ;; leaf only up to N characters (default 400).  Small: more
                 ;; handlers, and COMPILE-COMPOUND itself only the search.
                 :inline-max (let ((m (sb-ext:posix-getenv "MODUS_SPLIT_INLINE_MAX")))
                               (if (and m (plusp (length m))) (parse-integer m) 400)))
      (when (boundp 'cl-user::*compiler-source*)
        (error "split-dispatch: *COMPILER-SOURCE* is already set"))
      (defvar cl-user::*compiler-source* text)   ; build-cli-common's (in CL-USER)
      (format t "~&;; split-dispatch: COMPILE-COMPOUND -> ~D handlers over ~D keys~%"
              handlers keys))))

;;; Bare i386 with the native tier (*CL-REPL-I386-JIT*, MODUS_I386_JIT=0 off): the tier
;;; (mvm/jit-i386-native.lisp) in build-cli-common's late arch slot, its code area the one
;;; the boot stub maps (a bare PC has no mmap): %N386-AREA, by last-defun-wins.
(when *cl-repl-i386-jit*
  (defvar cl-user::*cli-arch-late-source*
    (concatenate 'string (mvm-text "mvm/jit-pads.lisp") (string #\Newline)
                 (mvm-text "mvm/jit-i386-native.lisp") "
(defun %n386-area ()
  \"Bare metal: the code area boot/boot-i386-cl.lisp mapped at +N386-AREA-ADDR+,
   its size in the stub's word at #x80A8 (0: none, and runtime code stays
   interpreted).\"
  (let ((n (mem-ref #x80A8 :u32)))
    (when (zerop n) (error \"jit-i386-native: the boot stub mapped no code area\"))
    (setq *n386-ptr* +n386-area-addr+ *n386-end* (+ +n386-area-addr+ n -1024))))
(defun %n386-fixed-area ()
  \"The area's top kilobyte, kept out of the tier's allocation (%N386-AREA): for
   fixed routines (the SHA-256 compression), usable while the tier is off.\"
  (let ((n (mem-ref #x80A8 :u32)))
    (and (> n 4096) (+ +n386-area-addr+ n -1024))))
(defun %pad-tier-paged-head ()
  \"The stub's words: +I386-CL-V-PLO+, not 0 when the code is paged; +I386-CL-V-PADS+.\"
  (if (zerop (mem-ref #x8054 :u32)) nil #x80B4))
(defun %n386-allowed-p ()
  \"Not while booting to be saved as a core (SAVECORE, scripts/dos386-core.py):
   the core holds the heap, not the code area, so a function translated now
   would be a pointer into an empty area after the restore -- measured: every
   form boot had run natively jumped into zeros.  The restored image starts
   the tier at its first DEFUN.  SAVELATER the same: the save comes after an install.\"
  (not (or (%i386-core-save-requested-p) (%i386-core-save-later-p))))
")))

;;; :MAC68K + MODUS_68K_JIT=1: the runtime threaded JIT (mvm/jit-68k.lisp) in
;;; build-cli-common's late arch slot, with the layout's :JIT-AREA as its code
;;; area (a Mac has no mmap).  Layouts without one get no JIT.
(when (and *cl-repl-mac68k-p* (equal (sb-ext:posix-getenv "MODUS_68K_JIT") "1")
           (not (equal (sb-ext:posix-getenv "MODUS_T68_NOBAKE") "1")))
  (let ((lo (let ((v (getf (cdr (assoc modus.mvm::*mac68k-machine* modus.mvm::*mac68k-layouts*)) :jit-area-lo)))
              (and v (+ v modus.mvm::*mac68k-shift*))))   ; MODUS_MAC68K_SHIFT
        (hi (let ((v (getf (cdr (assoc modus.mvm::*mac68k-machine* modus.mvm::*mac68k-layouts*)) :jit-area-hi)))
              (and v (+ v modus.mvm::*mac68k-shift*))))
        (cap (or (getf (cdr (assoc modus.mvm::*mac68k-machine* modus.mvm::*mac68k-layouts*)) :jit-max-bytecode)
                 2048))
        (auto (getf (cdr (assoc modus.mvm::*mac68k-machine* modus.mvm::*mac68k-layouts*)) :jit-on-defun t)))
    (unless (and lo hi)
      (error "MODUS_68K_JIT=1: the ~S map has no :JIT-AREA (use classicos)" modus.mvm::*mac68k-machine*))
    ;; The seams are REPLACED in the text (one DEFUN each, nothing for a
    ;; redefinition to get wrong).  The variable is CL-USER's: build-cli-common
    ;; reads in CL-USER (its one IN-PACKAGE is inside a string), and binding
    ;; MODUS.MVM's instead left the image with the hosted defaults -- the core
    ;; run then translated E2SMOKE's DEFUN and went to mmap a code area.
    (flet ((swap (text head old new)
             (let* ((i (or (search head text) (error "jit-68k.lisp: no ~A" head)))
                    (j (or (search old text :start2 i) (error "jit-68k.lisp: ~A body" head))))
               (concatenate 'string (subseq text 0 j) new (subseq text (+ j (length old)))))))
      ;; THE NATIVE TIER (the translator + mvm/jit-68k-native.lisp) is baked by
      ;; build-cli-common's *CLI-ARCH-JIT-TRANSLATOR-SOURCE*, for every 68k JIT
      ;; image, hosted or Mac.
      (defvar cl-user::*cli-arch-late-source*   ; build-cli-common's (in CL-USER)
        (swap (swap (swap (swap (swap (swap (swap (mvm-text "mvm/jit-68k.lisp")
                    "(defun %t68-fixed-area ()" (format nil "~%  nil)")
                    ;; the loader's words (+MAC68K-HEAP-SLOT+ +8/+12: an
                    ;; application's area from its partition), else the
                    ;; layout's.  Fixed-width hex: the relocating pair's two
                    ;; builds must spell every address in as many characters.
                    (format nil "~%  (let ((lo (+ (* (mem-ref #x10006060 :u16) 65536) (mem-ref #x10006062 :u16))))~
                                 ~%    (if (zerop lo) (cons #x~8,'0X #x~8,'0X)~
                                 ~%        (cons lo (+ (* (mem-ref #x10006064 :u16) 65536) (mem-ref #x10006066 :u16))))))"
                            lo hi))
              "(defun %t68-allowed-p ()" (format nil "~%  t)")
              (format nil "~%  (%core-requested-p))"))
              ;; cold native code shares the area: its floor is the JIT's end,
              ;; and what the JIT reserves is the loader's limit (translate-68k
              ;; +68K-COLD-FLOOR+ / +68K-JIT-TOP+)
              "(defun %t68-limit ()" (format nil "~%  *t68-end*)")
              (format nil "~%  (let ((f (+ (* (mem-ref #x10006068 :u16) 65536) (mem-ref #x1000606A :u16))))~
                           ~%    (if (and (> f 0) (< f *t68-end*)) f *t68-end*)))"))
              "(defun %t68-reserve (top)" (format nil "~%  top)")
              (format nil "~%  (setf (mem-ref #x1000606C :u16) (ash top -16))~
                           ~%  (setf (mem-ref #x1000606E :u16) (logand top #xFFFF))~
                           ~%  top)"))
              ;; big modules stay interpreted (see its docstring)
              "(defun %t68-max-bytecode ()" (format nil "~%  nil)") (format nil "~%  ~D)" cap))
              ;; translate at DEFUN, or only at (compile 'f)
              "(defun %t68-on-defun-p ()" (format nil "~%  t)") (format nil "~%  ~A)" (if auto "t" "nil")))
              ;; a 68020 or later must not run the new code from a stale cache
              "(defun %t68-flush-code ()" (format nil "~%  nil)") (format nil "~%  (syscall3 3 0 0 0))"))))
    (format t "~&;; mac68k: the threaded JIT, its code at #x~X-#x~X, modules to ~D bytes, ~A~%"
            lo hi cap (if auto "at each DEFUN" "at (compile 'f)"))))

;;; :MAC68K: a redefined image function reaches the image's own callers (behind mvm-eval,
;;; whose seams it overrides), with the JIT or without
(when *cl-repl-mac68k-p*
  (defvar cl-user::*cli-arch-late-source* "")
  (setq cl-user::*cli-arch-late-source*
        (concatenate 'string cl-user::*cli-arch-late-source* (string #\Newline)
                     (mvm-text "mvm/mac68k-redefine.lisp"))))

;;; :MAC68K: AOT RUNTIME MACROS.  mvm/runtime-cl-macros.lisp keeps CL's runtime
;;; macros (WHEN, DOTIMES, PUSH, CASE ...) as DEFMACRO strings that boot READs
;;; and EVALs: each expander became an interpreted closure, 56 KB of bytecode in a
;;; Classic's saved heap, and every expansion ran in the bytecode interpreter.
;;; Here each string becomes an image function instead -- %RTM-k of the whole
;;; form, binding the macro's (required + &REST) lambda list from its CDR -- that
;;; the build compiles like any other, and %INSTALL-AOT-RUNTIME-MACROS registers
;;; them as a runtime DEFMACRO would (%DEFINE-COMPILE-TIME-MACRO).  Its string in
;;; the list becomes NIL, which the installer skips.  MODUS_MAC68K_AOT_MACROS=0
;;; keeps the strings.
;;; The Nokia 105 board too (2026-12-05): the expanders were 126 KB of its core (52 macros), its
;;; code is in the flash anyway.  MODUS_NOKIA_AOT_MACROS=0 keeps the strings there.
(when (or (and *cl-repl-mac68k-p* (not (equal (sb-ext:posix-getenv "MODUS_MAC68K_AOT_MACROS") "0")))
          (and (%nokia-board-p) (not (equal (sb-ext:posix-getenv "MODUS_NOKIA_AOT_MACROS") "0"))))
  (let* ((text (mvm-text "mvm/runtime-cl-macros.lisp"))
         (at (or (search "(defvar *modus-runtime-macros*" text)
                 (error "mac68k: no *MODUS-RUNTIME-MACROS* in runtime-cl-macros.lisp")))
         (spans nil) (defs nil) (regs nil) (k 0)
         (rt (copy-readtable nil))
         (string-reader (get-macro-character #\" rt)))
    ;; read the list, noting where each string literal starts and ends
    (set-macro-character #\"
                         (lambda (stream ch)
                           (let ((start (1- (file-position stream)))
                                 (str (funcall string-reader stream ch)))
                             (push (list start (file-position stream) str) spans)
                             str))
                         nil rt)
    (with-input-from-string (in text :start at)
      (let ((*readtable* rt) (*package* (make-package (gensym "RTM") :use '(:cl))))
        (read in)))
    (setq spans (reverse spans))
    (dolist (sp spans)
      (let ((src (third sp)))
        (unless (and (> (length src) 10) (string-equal (subseq src 0 10) "(defmacro "))
          (error "mac68k: ~S in *MODUS-RUNTIME-MACROS* is not a DEFMACRO" (subseq src 0 (min 40 (length src)))))
        (let ((*package* (make-package (gensym "RTM") :use '(:cl))))
          (multiple-value-bind (name p1) (read-from-string src t nil :start 10)
            (multiple-value-bind (params p2) (read-from-string src t nil :start p1)
              (let ((req nil) (rest nil) (body (subseq src p2 (position #\) src :from-end t))))
                ;; compiled in MODUS-INT, where boot read the strings; the
                ;; runtime's own helpers they call are named as such
                (dolist (h '("%correctable-case-form" "%rmw-place" "%setf-expansion"
                             "%apply-setf-expander" "%find-setf-expander"))
                  (loop for i = (search (format nil "(~A " h) body) while i
                        do (setq body (concatenate 'string (subseq body 0 (1+ i)) "modus.runtime::"
                                                   (subseq body (1+ i))))))
                (loop for (x . more) on params
                      do (cond ((string= (symbol-name x) "&REST") (setq rest (car more)) (return))
                               ((char= (char (symbol-name x) 0) #\&)
                                (error "mac68k: ~A's lambda list ~S" name params))
                               (t (push x req))))
                (setq req (nreverse req))
                (push (format nil "(defun %rtm-~D (%rtm-form)~%  (let* ((%rtm-args (cdr %rtm-form))~{~%         ~A~})~%    %rtm-args~%~A))~%"
                              k
                              (append (loop for r in req for i from 0
                                            collect (format nil "(~A (nth ~D %rtm-args))" (symbol-name r) i))
                                      (when rest
                                        (list (format nil "(~A (nthcdr ~D %rtm-args))" (symbol-name rest) (length req)))))
                              body)
                      defs)
                (push (format nil "    (funcall def (intern ~S int) (function %rtm-~D))~%"
                              (symbol-name name) k)
                      regs)
                (incf k)))))))
    ;; the strings out of the list (from the end, so earlier spans stay put)
    (dolist (sp (reverse spans))
      (setq text (concatenate 'string (subseq text 0 (+ at (first sp))) "nil"
                              (subseq text (+ at (second sp))))))
    ;; ... and the expanders in their place, in the runtime's own package (the
    ;; bodies call its internals, %RMW-PLACE and the like)
    (let* ((default "(defun %install-aot-runtime-macros () nil)")
           (d (or (search default text)
                  (error "mac68k: no default %INSTALL-AOT-RUNTIME-MACROS in runtime-cl-macros.lisp"))))
      (setq text (concatenate 'string (subseq text 0 d)
                              ;; registered as a runtime DEFMACRO registers its
                              ;; expander; the compiler's function by name, since it
                              ;; is MODUS-INT's and this is the runtime's package
                              (format nil "~{~A~}(defun %install-aot-runtime-macros ()~%  (let* ((int (find-package \"MODUS-INT\"))~%         (def (fdefinition (intern \"%DEFINE-COMPILE-TIME-MACRO\" int)))~%         (old *package*))~%    ;; in MODUS-INT, as %RT-INSTALL-ONE read and evaluated the strings~%    (setq *package* int)~%~{~A~}    (setq *package* old))~%  t)"
                                      (reverse defs) (reverse regs))
                              (subseq text (+ d (length default))))))
    (when (boundp 'cl-user::*rt-macros-source*)
      (error "mac68k: *RT-MACROS-SOURCE* is already set; the AOT macros would be lost"))
    (defvar cl-user::*rt-macros-source* text)   ; build-cli-common's (in CL-USER)
    (format t "~&;; mac68k: ~D runtime macros compiled into the image~%" k)))

;;; :MAC68K: FLOPPY FILES (mvm/mac68k-files.lisp): fs-fat's lib/fat32.lisp
;;; compiled INTO the image as kernel code -- its DEFPACKAGE, IN-PACKAGE and
;;; DECLAIM left out, nothing else touched -- with mvm/mac68k-disk-io.lisp and
;;; mvm/mac68k-files.lisp, whose %MAC-FILES-INSTALL the core run calls to make
;;; the package FLOPPY.  (LOADed as text in the core run instead, it stayed
;;; bytecode: a Mac translates at DEFUN and the core run cannot.)  On for
;;; MODUS_MAC68K_MACHINE=floppy (the 8 MB floppy set: its second disk is
;;; FAT12); MODUS_MAC68K_FILES=1 / 0 says otherwise.  fs-fat is FS_FAT, else a
;;; checkout beside this one.  Its names do not collide with the kernel's
;;; (checked when this went in: 115 DEFUNs and DEFVARs, none defined here).
(defun %mac68k-drop-forms (text heads)
  "TEXT without its top-level forms whose first symbol is one of HEADS."
  (let ((out (make-string-output-stream)) (pos 0) (n (length text)))
    (loop
      (let ((k (loop for i from pos below n
                     when (and (char= (char text i) #\()
                               (or (= i 0) (char= (char text (1- i)) #\Newline))
                               (some (lambda (h) (let ((e (+ i 1 (length h))))
                                                   (and (<= e n) (string-equal h text :start2 (1+ i) :end2 e)
                                                        (member (char text e) '(#\Space #\Newline)))))
                                     heads))
                       return i)))
        (unless k (write-string text out :start pos) (return (get-output-stream-string out)))
        (write-string text out :start pos :end k)
        (setq pos (let ((*read-suppress* t)) (nth-value 1 (read-from-string text t nil :start k))))))))

(defvar *mac68k-files-text*
  (let ((on (sb-ext:posix-getenv "MODUS_MAC68K_FILES")))
    (when (and *cl-repl-mac68k-p*
               (if (and on (plusp (length on)))
                   (string/= on "0")
                   (member (or (sb-ext:posix-getenv "MODUS_MAC68K_MACHINE") "") '("floppy" "floppy4")
                           :test (function string-equal))))
      (let* ((e (sb-ext:posix-getenv "FS_FAT"))
             (lib (if (and e (plusp (length e)))
                      (merge-pathnames "lib/fat32.lisp"
                                       (if (char= (char e (1- (length e))) #\/) e (concatenate 'string e "/")))
                      (merge-pathnames "../fs-fat/lib/fat32.lisp" *modus-base*))))
        (unless (probe-file lib)
          (error "mac68k: floppy files need fs-fat: set FS_FAT (no ~A)" lib))
        (format t "~&;; mac68k: floppy files: ~A compiled in, with mvm/mac68k-files.lisp~%" lib)
        (concatenate 'string
                     (%mac68k-drop-forms (read-file-text lib) '("defpackage" "in-package" "declaim"))
                     (string #\Newline) (mvm-text "mvm/mac68k-disk-io.lisp")
                     (string #\Newline) (mvm-text "mvm/mac68k-files.lisp"))))))

;;; :MAC68K: no Genera / SB-* / ASDF surface source (build-cli-common's
;;; MODUS_NO_SURFACES), following MODUS_SMALL_IMAGE: a Mac has no environment
;;; to switch them off in, no sockets or threads for them to wrap, and the text
;;; was 440 KB of the image's constant pool.  MODUS_NO_SURFACES=0 keeps them.
(defvar *no-surfaces*
  (let ((v (sb-ext:posix-getenv "MODUS_NO_SURFACES")))
    (cond ((null v) (and *cl-repl-mac68k-p* (%mac68k-small-image-env-p)))
          ((string= v "0") nil) (t t))))
(defvar *mac68k-gc-static*
  (and *cl-repl-mac68k-p*
       (let ((v (sb-ext:posix-getenv "MODUS_68K_GC_STATIC")))
         (cond ((null v) (%mac68k-small-image-env-p)) ((string= v "0") nil) (t t)))))
(when *mac68k-gc-static*
  (let* ((tags3 (let ((v (sb-ext:posix-getenv "MODUS_68K_TAGS3")))
                  (cond ((null v) (%mac68k-small-image-env-p)) ((string= v "0") nil) (t t))))
         (text (mvm-text "mvm/68k-gc-static.lisp"))
         ;; the low block's size (boot-mac68k MAC68K-ALLOC-START): the crossing
         ;; table is its last 8 KB, and the core sends all of it
         (low (let ((f (find-symbol "MAC68K-ALLOC-START" "MODUS.MVM")))
                (if (and f (fboundp f)) (funcall f) #x20000))))
    (dolist (p (if tags3
                   '(("GRAN-1" . "7") ("MINUS-GRAN" . "-8") ("MAX-SHIFT" . "10") ("MINUS-KSHIFT" . "-3"))
                   '(("GRAN-1" . "15") ("MINUS-GRAN" . "-16") ("MAX-SHIFT" . "11") ("MINUS-KSHIFT" . "-4"))))
      (loop for i = (search (car p) text) while i
            do (setq text (concatenate 'string (subseq text 0 i) (cdr p)
                                       (subseq text (+ i (length (car p))))))))
    (let ((cross (format nil "#x~X" (+ #x10000000 low -8192))))
      (loop with start = 0
            for i = (search "#x1001E000" text :start2 start) while i
            do (setq text (concatenate 'string (subseq text 0 i) cross
                                       (subseq text (+ i (length "#x1001E000"))))
                     start (+ i (length cross)))))
    (when *mac-cold-names-out*
      (setq text (concatenate 'string text (string #\Newline) (mvm-text "mvm/mac68k-cold.lisp"))))
    ;; FLOPPY FILES: fs-fat and the FLOPPY package's functions, native
    (when *mac68k-files-text*
      (setq text (concatenate 'string text (string #\Newline) *mac68k-files-text*)))
    ;; THE CORE RUN PROMOTES BY COUNT ALONE: a runtime DEFUN's trampoline also
    ;; goes native after 10 ms interpreted (mvm-eval %JIT-HOT-NS), and under an
    ;; emulator that is the host's timing -- measured, two core runs of one
    ;; build (Basilisk II) saved different heaps (a closure where the other had
    ;; garbage), so the shift pair a relocatable image is made from
    ;; (mac68k-reloc-disk.lisp) no longer differed by relocations alone.
    (setq text (concatenate 'string text "
(defun %jit-hot-ns ()
  (if (eql (mem-ref #x1000602C :u32) 1) 1099511627776 10000000))
"))
    (setq *cli-arch-override-source*
          (concatenate 'string *cli-arch-override-source* (string #\Newline) text
                       "
;; THE MAC'S SAVED CORE (boot/boot-mac68k.lisp, scripts/mac68k-core.lisp).
(defun %core-requested-p () (eql (mem-ref #x10006014 :u32) 1))
(defun %core-pre-restore () t)
(defun %restore-image () nil)
(defun %core-post-restore () nil)
(defun %mac-send-u32 (v)
  (write-char-serial (logand (ash v -24) 255)) (write-char-serial (logand (ash v -16) 255))
  (write-char-serial (logand (ash v -8) 255)) (write-char-serial (logand v 255)))
(defun %mac-send-range (a n)
  (let ((i 0))
    (loop (when (>= i n) (return nil))
          (write-char-serial (mem-ref (+ a i) :u8))
          (setq i (+ i 1)))))
(defun %mac-send-core ()
  \"Send this boot's core on serial port A and stop: right after the freeze,
   allocating nothing (no saved word may point at the young space, which a
   core does not carry), the low block made as a core boot must find it.\"
  (setf (mem-ref #x1000921C :u32) 0)             ; the screen console off: bytes only
  (let ((olo (mem-ref #x10006004 :u32)) (ohi (mem-ref #x10006008 :u32))
        (clo (mem-ref #x1000600C :u32)) (chi (mem-ref #x10006010 :u32))
        (base (%conv-addr #x10000000)))
    (setf (mem-ref #x10006014 :u32) 1)           ; a core
    (setf (mem-ref #x10006000 :u32) 0)           ; no freeze request
    (setf (mem-ref #x1000601C :u32) 0)           ; cards off until %GC-CARDS-INIT
    (setf (mem-ref #x10000400 :u32) 0)           ; handler depth
    (setf (mem-ref #x10000180 :u32) 0)           ; armed jmpbuf
    (setf (mem-ref #x10000360 :u32) 0)           ; capped pushes
    (write-char-serial 77) (write-char-serial 67) (write-char-serial 79) (write-char-serial 82)
    (%mac-send-u32 base) (%mac-send-u32 olo) (%mac-send-u32 ohi)
    (%mac-send-u32 clo) (%mac-send-u32 chi)
    (%mac-send-range base "
            (princ-to-string low) ")
    (%mac-send-range olo (- ohi olo))
    (%mac-send-range clo (- chi clo))
    (halt)))
")))
  ;; after the boot self-check: freeze, then (the core run) send the core
  (let* ((k "(write-string-serial \"E2SMOKE-END\") (write-char-serial 10)
")
         (at (search k *cli-arch-kernel-epilogue*)))
    (unless at (error "mac68k: E2SMOKE-END moved out of *CLI-ARCH-KERNEL-EPILOGUE*"))
    (setq *cli-arch-kernel-epilogue*
          (concatenate 'string (subseq *cli-arch-kernel-epilogue* 0 (+ at (length k)))
                       (if *mac68k-files-text* "  (%mac-files-install)
" "")
                       "  ;; boot's own compiled forms (E2SMOKE) are not worth 66 KB of a
  ;; Classic's static heap: the cache refills from the REPL's forms
  (setq *mvm-eval-cache* nil)
  ;; the runtime macros' source texts are init-only (installed at boot)
  (setq *modus-runtime-macros* nil)
  ;; one string per name across the function and name tables (mvm-eval.lisp)
  (compact-names)
"
                       (if *mac-cold-names-out* "  (%cold-names-drop)
  ;; the pinned globals table's buckets at one per two entries, and the dicts
  ;; that never grow at their counts.  NOT a table a session adds to (the
  ;; function and symbol tables): measured, a right-sized symbol table full
  ;; after 256 new symbols doubles in one allocation the Classic's 128 KB young
  ;; semispace cannot hold (heap exhausted).
  (%mac-shrink-buckets (modus.runtime::%globals-table))
  ;; the image's functions go to disk (mac68k-cold.lisp COLD FUNCTIONS); the
  ;; table keeps what boot defined, with room for a session's
  (%cold-fns-cut)
  (%mac-right-size *symbol-function-table* 256)
  (%mac-right-size *kernel-fn-names* 0)
  (%mac-right-size *kernel-global-names* 0)
" "")
                       (if (and (equal (sb-ext:posix-getenv "MODUS_68K_JIT") "1")
                                (not (equal (sb-ext:posix-getenv "MODUS_T68_NOBAKE") "1")))
                           "  ;; the threaded JIT's tables (the shape index, the constant cells, the area
  ;; pointer) made HERE,
  ;; so they are frozen into the core: on a Classic they cost minutes at the
  ;; first DEFUN.  Nothing is translated (%T68-ALLOWED-P), so the code area,
  ;; which the core does not carry, is still empty.
  (handler-case (%t68-init)
    (error (c) (write-string-serial \"T68-INIT-FAILED\") (write-char-serial 10)))
"
                           "")
                       ;; ... and the native tier's: its export table found HERE
                       ;; (in an all-native image a scan of the code, measured
                       ;; 21 s on a Quadra 950 at the first DEFUN), saved with the core
                       (if (and (equal (sb-ext:posix-getenv "MODUS_68K_JIT") "1")
                                (not (equal (sb-ext:posix-getenv "MODUS_68K_NATIVE") "0"))
                                (not (equal (sb-ext:posix-getenv "MODUS_T68_NOBAKE") "1")))
                           "  (handler-case (%n68-init)
    (error (c) (write-string-serial \"N68-INIT-FAILED\") (write-char-serial 10)))
"
                           "")
                       "  ;; the closure-environment slot (translate-68k M68K-CENV-ADDR, the
  ;; hosted convention block at #x10000A00) still holds the LAST closure's
  ;; environment -- COMPACT-NAMES' MAPHASH lambda, over its 12,000-name table:
  ;; measured, 400 KB the freeze kept.  No closure runs here.
  (setf (mem-ref #x10000A08 :u32) 0)
  (%gc-static-freeze)
"
                       (if *mac-cold-names-out* "  (%cold-fns-hand-over)
" "")
                       "  (when (eql (mem-ref #x1000602C :u32) 1) (%mac-send-core))
"
                       (subseq *cli-arch-kernel-epilogue* (+ at (length k))))))
  ;; a core boot: the cards (the core's are for where its heap was), then the REPL
  (setq *cli-arch-core-resume* "    (%gc-cards-init)
    (setq *jit-bridge-on* t)
    ;; MODUS_MAC_CORE_PROBES: which subsystem a resumed core breaks in
    (when (eql (mem-ref #x10006030 :u32) 1)
      (write-string-serial \"P1 eval=\")
      (print-dec (handler-case (mvm-eval (quote (+ 1 2)))
                   (t (c) (write-string-serial \"ERR \")
                          (handler-case (write-object (type-of c)) (t (c2) (write-string-serial \"?type\")))
                          (write-char-serial 32)
                          (handler-case (write-object c) (t (c2) (write-string-serial \"?print\")))
                          (write-char-serial 32) -1)))
      (write-char-serial 10)
      (write-string-serial \"P2 read=\")
      (print-dec (handler-case (read-from-string \"42\") (t (c) -1))) (write-char-serial 10)
      (write-string-serial \"P3 typep=\")
      (print-dec (handler-case (if (typep (list 1) (quote list)) 1 0) (t (c) -1))) (write-char-serial 10)
      (write-string-serial \"P4 print=\")
      (handler-case (write-object 7) (t (c) (write-string-serial \"ERR\"))) (write-char-serial 10)
      (write-string-serial \"P5 eval-read=\")
      (print-dec (handler-case (mvm-eval (read-from-string \"(+ 1 2)\")) (t (c) -1))) (write-char-serial 10))
    (handler-case (cl-serial-repl)
      (t (c) (write-string-serial \"REPL-DIED\") (write-char-serial 10)))
    (halt)
"))

;;; THE i386 SAVED CORE (boot/boot-i386-cl.lisp, scripts/dos386-core.py).
;;; Boot init -- the symbol, package and function tables, the defvar thunks,
;;; the runtime macros and the shims compiled from source -- is the same work
;;; on every boot: about 5 s of QEMU, 60 s on a 486DX2-66, three minutes on a
;;; 486SX-25.  So the build boots the image once under QEMU with SAVECORE in
;;; its Multiboot command line, collects until the live data is at the bottom of the lower
;;; semispace, and stops before the REPL; the harness reads the low block, the
;;; heap and the bitmap slices out of the guest and appends them to the image.
;;; A later boot's entry stub copies them back (#x8024 says it did) and
;;; kernel-main goes straight to the REPL.  The heap is at a fixed virtual
;;; address on every machine, so nothing is relocated; only the words the stub
;;; computes from the machine's RAM (semispace size, limit, bitmap bases) are
;;; this machine's.
(when *cl-repl-i386-p*
  ;; the roots the prologue zeroes are the restored core's on a core boot (the
  ;; stub zeroed the whole block on a cold one)
  (let ((at (search "  (write-string-serial \"MODUS-CL\")" *cli-arch-kernel-prologue*)))
    (unless at (error "i386 core: the prologue's banner moved"))
    ;; THE MUTEX ARENA (net/bare-sync.lisp, %BARE-SYNC-ARENA below) is low RAM, not heap:
    ;; a core does not carry it, so its cell count is reset on EVERY boot, a restored one
    ;; included -- a count left in RAM by the firmware would make every MAKE-MUTEX (two per
    ;; glass framebuffer) answer "arena exhausted".  A restored mutex and a new one may then
    ;; share a cell; with one thread a lock is a flag store, so that is harmless.
    (setq *cli-arch-kernel-prologue*
          (concatenate 'string "  (setf (mem-ref #x50000 :u32) 0)
  (setf (mem-ref #x50004 :u32) 0)
  (unless (eql (mem-ref #x8024 :u32) 1)
" (subseq *cli-arch-kernel-prologue* 0 at) "  )
" (subseq *cli-arch-kernel-prologue* at))))
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source* "
(defun %core-requested-p () (eql (mem-ref #x8024 :u32) 1))
;; What a restored core runs before the REPL: a function designator, set before the save
;; (kiln t420: (setq modus-int::*core-restart-hook* 'kiln-t420-main)), carried by the heap.
(defvar *core-restart-hook* nil)
(defun %core-pre-restore () t)
(defun %restore-image () nil)
(defun %core-post-restore () nil)
(defun %i386-cmdline-has-p (word)
  ;; WORD in the Multiboot command line (QEMU -append), which the entry stub
  ;; copied to #x8200 (boot-i386-cl.lisp +I386-CL-CMDLINE+).
  (let ((i 0) (hit nil) (n (length word)))
    (loop
      (when (or hit (>= i 248) (eql (mem-ref (+ #x8200 i) :u8) 0)) (return nil))
      (let ((k 0))
        (loop
          (when (>= k n) (setq hit t) (return nil))
          (unless (eql (mem-ref (+ #x8200 i k) :u8) (char-code (char word k))) (return nil))
          (setq k (+ k 1))))
      (setq i (+ i 1)))
    hit))
(defun %i386-core-save-requested-p ()
  ;; SAVECORE: save the core as boot init ends, before the REPL
  (%i386-cmdline-has-p \"SAVECORE\"))
(defun %i386-core-save-later-p ()
  ;; SAVELATER: this boot will be saved, but later -- by whoever drives the REPL
  ;; (kiln t420: install the desk, then (%I386-CORE-SAVE)) -- so the native tier
  ;; stays off as for SAVECORE, and nothing saves at boot
  (%i386-cmdline-has-p \"SAVELATER\"))
(defun %i386-core-save ()
  \"Collect until the live data is at the bottom of the lower semispace, say
   where it ends, and stop: scripts/dos386-core.py reads the guest from here.
   Nothing may allocate after the allocation pointer is read.\"
  (when (fboundp (quote %pads-unpatch)) (%pads-unpatch))
  (%gc-force-to-space-0)
  (let ((free (get-alloc-ptr)))
    (write-string-serial \"CORE-SAVE free=\")
    (print-dec free)
    (write-string-serial \" bm1=\")
    (print-dec (mem-ref #x10000E18 :u32))
    (write-string-serial \" bm2=\")
    (print-dec (mem-ref #x10000E40 :u32))
    (write-string-serial \" page=\")
    (print-dec (mem-ref #x10000E00 :u32))
    (write-string-serial \" handlers=\")
    (print-dec (mem-ref #x10000400 :u32))
    ;; the native tier's code in use, from the area's base (#x12000000): a core saved
    ;; after it ran carries this too, and the stub puts it back where it was
    (write-string-serial \" jit=\")
    (print-dec (if (and (boundp (quote *n386-ptr*)) (integerp *n386-ptr*))
                   (- *n386-ptr* #x12000000)
                   0))
    (write-char-serial 10)
    (halt)))
"))
  ;; save just before the REPL, after the last boot-time setq
  (let* ((k "  (handler-case (cl-serial-repl)
    (t (c) (write-string-serial \"REPL-DIED: \")")
         (at (search k *cli-arch-kernel-epilogue*)))
    (unless at (error "i386 core: the epilogue's REPL call moved"))
    (setq *cli-arch-kernel-epilogue*
          (concatenate 'string (subseq *cli-arch-kernel-epilogue* 0 at)
                       "  (when (%i386-core-save-requested-p) (%i386-core-save))
"
                       (subseq *cli-arch-kernel-epilogue* at))))
  ;; A restored core runs its restart hook (kiln t420's desk) when it was saved with one, as
  ;; the Pi's does; the REPL when the hook returns, or when there is none.
  (setq *cli-arch-core-resume* "    (write-string-serial \"MODUS-CORE\")
    (write-char-serial 10)
    (when (and (boundp (quote *core-restart-hook*)) *core-restart-hook*)
      (write-string-serial \"CORE-RESTART-HOOK\")
      (write-char-serial 10)
      (handler-case (funcall *core-restart-hook*)
        (t (c) (write-string-serial \"RESTART-HOOK-DIED: \")
               (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
               (write-char-serial 10))))
    (handler-case (cl-serial-repl)
      (t (c) (write-string-serial \"REPL-DIED: \")
             (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
             (write-char-serial 10)))
    (halt)
"))

;;; THE ARM32 SAVED CORE (boot/boot-arm32-cl.lisp, scripts/arm32-core.py) --
;;; the i386 core's design on arm32's heap.  The build boots the image once
;;; under QEMU with a request word at VA #x1040 (QEMU's -device loader puts it in
;;; RAM before the reset); just before the REPL the image collects into the
;;; lower semispace -- objects copied UP from its start, conses DOWN from its
;;; end -- and stops, and the harness reads the low block, the two runs and
;;; their kind bytes out of the guest and appends them to the image.  A later
;;; boot's stub copies them back to the same VAs, as a STATIC span below two
;;; fresh semispaces the collector walks (by kind byte) but never copies, and
;;; sets the core flag (stub variable +40, VA #x1028); kernel-main then goes
;;; straight to the REPL.  Only the words the stub computes from the RAM are
;;; this machine's.
(when *cl-repl-arm32-p*
  ;; the low-block slots the prologue zeroes are the restored core's on a core
  ;; boot (the stub zeroed the whole block on a cold one)
  (let ((at (search "  (write-string-serial \"MODUS-CL\")" *cli-arch-kernel-prologue*)))
    (unless at (error "arm32 core: the prologue's banner moved"))
    (setq *cli-arch-kernel-prologue*
          (concatenate 'string "  (unless (eql (mem-ref #x1028 :u32) 1)
" (subseq *cli-arch-kernel-prologue* 0 at) "  )
" (subseq *cli-arch-kernel-prologue* at))))
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source* "
(defun %core-requested-p () (eql (mem-ref #x1028 :u32) 1))
;; the native tier's limit, as the boot stub set it (its variable +176; jit-arm32-native
;; %NARM-LIMIT): bare only -- a hosted image has nothing at VA #x1000
(defun %narm-stub-limit () (mem-ref #x10B0 :u32))
;; call pads in paged code (mvm/jit-pads.lisp): the pager's list is the stub's +180
(defun %arm32-pads-paged-head () (if (zerop (mem-ref #x108C :u32)) nil #x10B4))
(defun %arm32-pad-there-p (pad)
  ;; not on a page the packer left out, the boot-only code's: its stream is empty
  (let ((b (mem-ref #x108C :u32)))
    (or (zerop b)
        (< pad (+ #x10000 (mem-ref (+ b #x204) :u32)))
        (let ((x (+ b (mem-ref (+ b #x20C) :u32) (* 4 (ash (- pad #x10000) -13)))))
          (/= (mem-ref x :u32) (mem-ref (+ x 4) :u32))))))
;; What a restored core runs before the REPL: a function designator, set before
;; the save, carried by the heap (i386's).
(defvar *core-restart-hook* nil)
(defun %core-pre-restore () t)
(defun %restore-image () nil)
(defun %core-post-restore () nil)
(defun %arm32-core-save-requested-p ()
  ;; scripts/arm32-core.py's request word: #x5A7EC0 at VA #x1040 (RAM + #x1040)
  (eql (mem-ref #x1040 :u32) #x5A7EC0))
(defun %core-shrink-buckets (ht)
  \"A pinned table's bucket vector at one bucket per two entries (a power of two, at
   least 256): mvm/mac68k-cold.lisp %MAC-SHRINK-BUCKETS, for the arm32 freeze.\"
  (let ((holder (and ht (modus.runtime::%ht-bucket-holder ht))))
    (when (and holder (modus.runtime::%ht-pinned-p ht))
      (let ((old (modus.runtime::%ht-h-vec holder)) (cnt (modus.runtime::%ht-h-count holder)) (n 256))
        (when (and old (not (eq old (modus.runtime::%ht-nohash))) (not (consp old)))
          (loop (when (>= (* 2 n) cnt) (return nil)) (setq n (* n 2)))
          (when (< n (%prim-array-length old))
            (let ((vec (modus.runtime::%ht-new-bucket-vec n)) (cur (car ht))
                  (strcmp? (modus.runtime::%ht-h-strcmp holder)))
              (loop
                (when (null cur) (return nil))
                (let ((pair (car cur)))
                  (modus.runtime::%ht-bucket-put vec (car pair) pair strcmp?))
                (setq cur (cdr cur)))
              (modus.runtime::%ht-h-set-vec holder vec)
              n)))))))
(defun %core-right-size (ht slack)
  \"A compact dict at its count plus SLACK: mvm/mac68k-cold.lisp %MAC-RIGHT-SIZE.  One with
   less room than that gets it too: full, it doubles at the first name a session adds.\"
  (let ((holder (and ht (modus.runtime::%ht-bucket-holder ht))))
    (when holder
      (let ((dict (modus.runtime::%ht-h-vec holder)))
        (when (consp dict)
          (let ((cap (+ (modus.runtime::%ht-h-count holder) slack))
                (old (ash (- (%prim-array-length (cdr dict)) 2) -1)))
            (unless (= cap old)
              (modus.runtime::%htd-rebuild ht holder dict cap
                                           (modus.runtime::%ht-h-strcmp holder))
              cap)))))))
(defun %arm32-core-freeze ()
  \"What the Mac's freeze drops before its core is saved (build-cl-repl-common's :MAC68K
   epilogue), here before arm32's: boot's compiled forms, the runtime macros' source,
   one string per name across the name tables, the closure-environment slot's last
   environment, and slack in the tables that will not grow.\"
  (setq *mvm-eval-cache* nil)
  ;; the evaluator's bytecode buffer, as long as the longest form so far made it (256 KB after a
  ;; payload): a short one, which grows again
  (setq *mvm-eval-buffer* (make-mvm-buffer :bytes (make-array 16384 :element-type '(unsigned-byte 8))))
  (setq *modus-runtime-macros* nil)
  ;; the native tier's modules translated whole: their bytecode and tables (jit-arm32-native)
  (when (fboundp (quote narm-prune)) (narm-prune))
  (compact-names)
"
        (if (%nokia-board-p) "  (%nokia-fb-pool-fill 104 104 2)
  (%opcode-vecs)
  (setq *opcode-table* nil)
  (%nokia-cold-syms-cut)
  (%nokia-warm-up)
  (setq *mvm-eval-cache* nil)
  (%nokia-cold-names-drop)
  (%nokia-cold-fns-cut)
" "")
        "  (%core-shrink-buckets (modus.runtime::%globals-table))
  (%core-right-size *symbol-function-table* 256)
  ;; the interned symbols: the Palm's core had 8445 in a table of 8446, and the second name typed
  ;; there took 200 KB at once, of a heap of 1 MB
  (%core-right-size (mem-ref #x10000088 :u64) 512)
  (%core-right-size *kernel-fn-names* 0)
  (%core-right-size *kernel-global-names* 0)
  (setf (mem-ref #x10000A08 :u32) 0))
(defun %arm32-core-save ()
  \"Collect until the live data is in the LOWER semispace (the one a cold stub
   sets up first), say so, and stop: scripts/arm32-core.py reads the guest
   from here -- VA and VL from the registers, the rest from the Cheney block.
   Nothing may allocate after the collection but this report.\"
  (when (fboundp (quote %pads-unpatch)) (%pads-unpatch))
  (%arm32-core-freeze)
"
        (if (equal (sb-ext:posix-getenv "MODUS_ARM32_JIT") "1")
            (concatenate 'string
             ;; an LZ4-paged board (the Palm): interpreted modules' bytecode out of the heap, to
             ;; the code area's top (jit-arm32-native %JIT-PAGE-OUT-BYTECODE), whose pages the
             ;; packer makes paged code; elsewhere it would only move it, and lengthen the file
             ;; (by the board's name: its row is in the boot file, which is not loaded yet)
             (if (%palm-board-p)
                 "  (when (and (boundp '*narm-ready*) *narm-ready*) (%jit-page-out-bytecode))
"
                 "")
             "  ;; the native tier's code area end, for scripts/arm32-core.py (0: nothing translated)
  (setf (mem-ref #x1310 :u32) (if (and (boundp '*narm-ready*) *narm-ready*) *narm-ptr* 0))
")
            "  (setf (mem-ref #x1310 :u32) 0)
")
        "  (let ((n 0))
    (loop
      (let ((c (mem-ref #x10000060 :u32)))
        (loop (set-alloc-limit (get-alloc-ptr))
              (let ((probe (cons 1 2)))
                (unless (eql c (mem-ref #x10000060 :u32)) (return (car probe))))))
      (setq n (+ n 1))
      (when (or (< (mem-ref #x10000040 :u32) (mem-ref #x10000048 :u32)) (> n 4))
        (return nil))))
  (write-string-serial \"CORE-SAVE\")
  (write-char-serial 10)
  (halt))
"))
  ;; save just before the REPL, after the last boot-time setq
  (let* ((k "  (handler-case (cl-serial-repl)
    (t (c) (write-string-serial \"REPL-DIED: \")")
         (at (search k *cli-arch-kernel-epilogue*)))
    (unless at (error "arm32 core: the epilogue's REPL call moved"))
    (setq *cli-arch-kernel-epilogue*
          (concatenate 'string (subseq *cli-arch-kernel-epilogue* 0 at)
                       "  (when (%arm32-core-save-requested-p) (%arm32-core-save))
"
                       (subseq *cli-arch-kernel-epilogue* at))))
;; THE iPHONE's BOOT PAYLOAD (vessel kernel/iphone/iphone-payload.lisp): glass.wm, before a core is saved
  (when (or (%iphone-board-p) (%iphone4-board-p) (%palm-board-p))
    (let* ((k "  (when (%arm32-core-save-requested-p) (%arm32-core-save))")
           (at (search k *cli-arch-kernel-epilogue*)))
      (unless at (error "iphone3g: no core-save line in the epilogue"))
      (setq *cli-arch-kernel-epilogue*
            (concatenate 'string (subseq *cli-arch-kernel-epilogue* 0 at)
                         "  (handler-case (%iphone-boot-payload)
    (t (c) (write-string-serial \"payload died\") (write-char-serial 10)))
"
                         ;; the Palm with no payload (the device): the station clock
                         ;; (kernel/palm/palm-lcd.lisp) after the core-save line, and as a
                         ;; restored core's restart hook -- a core saved on a bigger machine is
                         ;; how the image starts in the device's 16 MB
                         (if (and (%palm-board-p) (not (%palm-desk-p)))
                             (let ((eol (1+ (position #\Newline *cli-arch-kernel-epilogue* :start at))))
                               (concatenate 'string
                                            "  (setq *core-restart-hook* (function palm-clock-desk))
"
                                            (subseq *cli-arch-kernel-epilogue* at eol)
                                            "  (handler-case (palm-clock-desk)
    (t (c) (write-string-serial \"clock died: \")
           (handler-case (write-object c) (t (c2) c2 nil)) (write-char-serial 10)))
"
                                            (subseq *cli-arch-kernel-epilogue* eol)))
                             (subseq *cli-arch-kernel-epilogue* at))))))
  (setq *cli-arch-core-resume* "    (write-string-serial \"MODUS-CORE\")
    (write-char-serial 10)
    (when (and (boundp (quote *core-restart-hook*)) *core-restart-hook*)
      (handler-case (funcall *core-restart-hook*)
        (t (c) (write-string-serial \"RESTART-HOOK-DIED: \")
               (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
               (write-char-serial 10))))
    (handler-case (cl-serial-repl)
      (t (c) (write-string-serial \"REPL-DIED: \")
             (handler-case (write-object c) (t (c2) (write-string-serial \"<unprintable>\")))
             (write-char-serial 10)))
    (halt)
"))

;;; ============================================================
;;; THE SHARED ASSEMBLY
;;; ============================================================

;;; :MAC68K: no stage-1 / stage-2 diagnostic probes (%S1-*, %S2-*, %WS1-*, ...:
;;; 106 functions build-cli-common bakes for the self-host checks, which a Mac
;;; never runs).  DEFVAR before the load keeps these values.
(when (and *cl-repl-mac68k-p* (not (%rpi-cull-p "MODUS_MAC68K_TEST_AUX")))
  (defvar cl-user::*stage1-test-source* "")   ; build-cli-common's (in CL-USER)
  (defvar cl-user::*stage2-test-source* ""))

(load (merge-pathnames "build-cli-common.lisp"
                       (directory-namestring (truename *load-truename*))))

;;; ============================================================
;;; Build the bare-metal image
;;; ============================================================

;;; DIVERGENCE 6 — the boot descriptor.
;;;
;;; :RPI.  boot-rpi.lisp arrives via lib/load-mvm.lisp already; boot-rpi-cl.lisp
;;; is loaded AFTER it and redefines `rpi-boot-descriptor' to the CL-lineage one
;;; (kernel8.img @0x80000, MMU off, identity addressing, PL011 console, Cheney
;;; heap registers).  The redefinition is process-local, so `build-rpi-ssh' /
;;; `-hid' / `-periph' are untouched.
;;;
;;; :VIRT.  boot-aarch64.lisp's FIXPOINT descriptor — MMU page tables that remap
;;; the x64-shaped runtime metadata VAs onto real DRAM (VA 0x10000000 ->
;;; PA 0x50000000 via L2[128]); without it, #x10000080 on QEMU virt targets
;;; device memory below DRAM base 0x40000000 and the kernel hangs the moment
;;; symbol-value reads the global-alist head.  QEMU -kernel loads the raw image
;;; at PA 0x40200000 (VA 0x80000).  Two descriptor knobs go with it and are
;;; NOT defaults:
;;;   *AARCH64-FIXPOINT-NIL-VALUE* = #xDEAD0001.  The compiler bakes
;;;     +nil-value+ = #xDEAD0001 into literals and interp.lisp keys truthiness
;;;     on that exact bit pattern; the legacy fixpoint default x26 = 0 splits
;;;     the NIL representation and breaks mvm-eval.  (Default 0 keeps
;;;     build-fixpoint byte-identical, which is why it is set here.)
;;;   *AARCH64-FIXPOINT-REENTRY-GUARD* = T.  A wild indirect branch to the image
;;;     base re-runs the boot preamble, which rebuilds the page tables under the
;;;     live MMU and kills the machine in a recursive fetch abort.  With the
;;;     guard it longjmps to the armed handler-case instead.
(cond
  (*cl-repl-virt-p* (mvm-load "boot/boot-aarch64.lisp"))
  (*cl-repl-x64-p*  (mvm-load "boot/boot-x64.lisp"))
  (t                (mvm-load "boot/boot-rpi-cl.lisp")))

(in-package :modus.mvm)

;; Narrow AOT string literals (compiler.lisp *NARROW-LITERALS-P*) wherever
;; *CL-REPL-RPI-CORE-SOURCE* turns %NARROW-STRINGS-P on.
(when cl-user::*cl-repl-rpi-p* (setq *narrow-literals-p* t))

;; MODUS_W32_UNSAFE_LIVE=1: the collector rung's NEGATIVE CONTROL -- raw W32
;; variables are not split around GC points (compiler.lisp *W32-UNSAFE-LIVE*,
;; test/w32-gc-live.lisp).  Never for a real image.
(setq modus.mvm::*w32-unsafe-live* (equal (sb-ext:posix-getenv "MODUS_W32_UNSAFE_LIVE") "1"))
;; i386: AOT string literals POOLED (compiler.lisp *NARROW-LITERALS-P*), each
;; evaluation a %FRESH-STRING copy of the pooled one -- wide here, i386 has no
;; narrow strings -- instead of one LI and one OBJ-SET per character: 919 KB of
;; the bare image's 8.9 MB of native code.  MODUS_I386_POOL_LITERALS=0: the old
;; way.  Mutable strings stay #x31, as on the 68k: %MAKE-STRING32 and
;; %C32-ADDRESS assume the 64-bit layout (data at +16), so with *STRING32-P* on
;; every 32-bit string wrote 12 bytes past its end -- harmless until a
;; collection, which copies only the real size (compiler.lisp *STRING32-P*).
(when (and cl-user::*cl-repl-i386-p*
           (not (equal (sb-ext:posix-getenv "MODUS_I386_POOL_LITERALS") "0")))
  (setq *narrow-literals-p* t
        *string32-p* nil))
;; bare arm32 the same (i386's reasons, the same 32-bit string layout).
;; MODUS_ARM32_POOL_LITERALS=0: the old way.
(when (and cl-user::*cl-repl-arm32-p*
           (not (equal (sb-ext:posix-getenv "MODUS_ARM32_POOL_LITERALS") "0")))
  (setq *narrow-literals-p* t
        *string32-p* nil))
;; ... and with MODUS_NARROW_STRINGS=1, the 68k Mac's narrow strings: pooled
;; literals one byte a character (they were 4: 535 K characters, 2.1 MB of the
;; resident image), every fresh string narrow (MODUS_WIDE_STRINGS=1 keeps wide
;; ones), and with MODUS_SMALL_IMAGE one pooled object per distinct string and
;; no NFN table, which nothing reads at run time.
(when (and (or cl-user::*cl-repl-i386-p* cl-user::*cl-repl-arm32-p*)
           (boundp 'cl-user::*68k-pool-narrow*) cl-user::*68k-pool-narrow*)
  (setq *pool-narrow-strings* t)
  (unless (equal (sb-ext:posix-getenv "MODUS_WIDE_STRINGS") "1")
    (setq *base-strings-only* t))
  (when cl-user::*small-image*
    (setq *pool-coalesce* t
          *nfn-table-p* nil)))
;; ... and packed u32 and double-float vectors' arms (compiler.lisp *U32-VECTORS-P*,
;; *F64-VECTORS-P*), with them -- on bare AArch64 and, since 2026-12-22, bare x64 (the
;; layout hosted x64 has, so one x64 pea layer is for hosted, Windows, the REPL and the
;; desk).  The UEFI DDC's in-image compile sets the same (build-modus-selfhost
;; --compile-uefi).
(when (or cl-user::*cl-repl-rpi-p* cl-user::*cl-repl-virt-p* cl-user::*cl-repl-x64-p*)
  (setq *u32-vectors-p* t *f64-vectors-p* t))

;;; DIVERGENCE 6/7 (:I386 arm) — the 32-bit x86 boot descriptor and console.
;;;
;;; Much shorter than the :X64 arm, and the reason is that i386 needs no mode
;;; switch: boot-i386.lisp's descriptor is a multiboot header plus one entry
;;; stub, where x86-64 has header + 32-bit boot + 64-bit entry and therefore a
;;; native-code offset to measure.  i386's *I386-NATIVE-CODE-OFFSET* stays 0.
;;;
;;; The console needs no arm at all: translate-i386's serial traps (#x0300
;;; write, #x0301 read) emit COM1 port I/O whenever *I386-LINUX-MODE* is NIL,
;;; and NIL is its default.  It is set explicitly here anyway, because the
;;; hosted i386 CLI build sets it to T in the same image-building process and a
;;; default is a poor thing to rely on across two builds in one session.
(when cl-user::*cl-repl-i386-p*
  ;; THE HOSTED PICTURE ON BARE METAL -- arm32's design (boot-arm32-cl.lisp).
  ;; boot/boot-i386-cl.lisp maps boot-linux-i386.lisp's layout (fixed block and
  ;; globals at #x10000000, heap at #x19000000 sized from the RAM the Multiboot
  ;; loader reports, stack below #x18800000, NIL's page) over the PC's RAM with
  ;; 386 paging; I386-SET-CL-BARE-MODE translates with bare traps (COM1 port
  ;; I/O, RDTSC) over that layout and the native collector with its geometry.
  ;; This replaced the old fixed bare map (two 240 MB semispaces, a 1 GB
  ;; identity map, -m 1024): the image now runs in what it is given -- QEMU
  ;; -kernel, or DOS through MODUS.COM (scripts/dos386-chain.s).
  (cl-user::mvm-load "boot/boot-linux-i386.lisp")
  (cl-user::mvm-load "boot/boot-i386-cl.lisp")
  (funcall (intern "INSTALL-I386-TRANSLATOR" "MODUS.MVM.I386"))
  ;; MODUS_SYMMAP=FILE: the image's symbol map (cross.lisp WRITE-SYMMAP), so a fault
  ;; address in the image can be named.
  (let ((sm (sb-ext:posix-getenv "MODUS_SYMMAP")))
    (when (and sm (plusp (length sm)))
      (setf (symbol-value (intern "*WRITE-SYMMAP-PATH*" "MODUS.MVM")) sm)))
  (funcall (intern "I386-SET-CL-BARE-MODE" "MODUS.MVM.I386")
           (symbol-value (intern "+LINUX-I386-GLOBALS+" "MODUS.MVM"))
           (symbol-value (intern "+LINUX-I386-HEAP-MARGIN-ADDR+" "MODUS.MVM"))
           ;; the clock: the PIT's ticks (a 486 has no RDTSC)
           (symbol-value (intern "+I386-CL-TICK-ADDR+" "MODUS.MVM")))
  ;; The native tier (*CL-REPL-I386-JIT*: on unless MODUS_I386_JIT=0), as on the
  ;; hosted CLI -- the image carries the export table and the constant root,
  ;; and the boot stub maps its code area (boot-i386-cl.lisp +I386-CL-V-JITSZ+)
  (setf (symbol-value (intern "*I386-NATIVE-TIER*" "MODUS.MVM.I386"))
        cl-user::*cl-repl-i386-jit*)
  ;; MODUS_I386_FP=x87: floats on the x87 (a 486DX has no SSE2, nor a CR4 to
  ;; enable it with), as build-i386-cli.lisp reads it
  (let ((v (sb-ext:posix-getenv "MODUS_I386_FP")))
    (setf (symbol-value (intern "*I386-X87*" "MODUS.MVM.I386"))
          (and v (string-equal v "x87"))))
  ;; A call to a fixed-arity function stores no argument count (the 68k's
  ;; pass, compiler.lisp *ELIDE-FIXED-NARGS*): what a redefinition puts in its
  ;; place may read it, so the callee's call pad notes the count and the thunk
  ;; it jumps to stores it (mvm/jit-pads.lisp).  ~88,000 sites, 10 bytes each.
  ;; MODUS_I386_FIXED_NARGS=1 keeps every store.
  (setf *elide-fixed-nargs*
        (not (equal (sb-ext:posix-getenv "MODUS_I386_FIXED_NARGS") "1")))
  ;; Live temps are not saved around a call (the 68k's *CALL-TEMPS-SURVIVE*):
  ;; on i386 V4 is EBX, which every prologue saves, and V5.. are slots in the
  ;; caller's own frame, so a callee cannot clobber them.  ~170,000 PUSH/POP
  ;; pairs.  MODUS_I386_CALL_TEMPS=save keeps them.
  (setf *call-temps-survive*
        (not (equal (sb-ext:posix-getenv "MODUS_I386_CALL_TEMPS") "save")))
  ;; and the 68k's two other compiler-side savings: a type-error arm passes its
  ;; type as a small integer, a quoted symbol's miss arm its slot index alone
  ;; (MODUS_TYPE_ERROR_CODES=0 / MODUS_STATIC_SYMBOL_SHORT_MISS=0 turn them off)
  (unless (equal (sb-ext:posix-getenv "MODUS_TYPE_ERROR_CODES") "0")
    (setf *type-error-codes* (make-hash-table :test 'equal)))
  (unless (equal (sb-ext:posix-getenv "MODUS_STATIC_SYMBOL_SHORT_MISS") "0")
    (setf *static-symbol-short-miss* t))
  ;; The functions only boot runs go last (compiler.lisp *BOOT-TAIL-LAST*),
  ;; behind the collector and shared routines (translate-i386
  ;; *I386-BOOT-TAIL*): a restored core lays its heap over them.  The range
  ;; goes to OUT.tail for scripts/dos386-core.py.  MODUS_BOOT_TAIL=0: off.
  (setf *boot-tail-last* (not (equal (sb-ext:posix-getenv "MODUS_BOOT_TAIL") "0")))
  ;; MODUS_I386_COLD_KEEP=FILE (scripts/dos386-coverage.py's output): the
  ;; functions a REPL session entered are translated first, the rest after
  ;; them (compiler.lisp *COLD-KEEP*), so a demand-paged image's working set
  ;; is a few pages (scripts/dos386-core.py, boot-i386-cl.lisp).
  (let ((f (sb-ext:posix-getenv "MODUS_I386_COLD_KEEP")))
    (when (and f (plusp (length f)))
      (let ((h (make-hash-table :test 'equal)))
        (with-open-file (in f)
          (loop for line = (read-line in nil) while line
                do (let ((n (string-trim " " line)))
                     (when (and (plusp (length n)) (char/= (char n 0) #\;))
                       (setf (gethash (string-upcase n) h) t)))))
        (format t "~&;; i386 hot functions: ~D (~A)~%" (hash-table-count h) f)
        (setf *cold-keep* h))))
  (format t "~&;; CONSOLE: COM1 via port I/O (i386, paged over the hosted picture)~@[; x87~]~%"
          (symbol-value (intern "*I386-X87*" "MODUS.MVM.I386"))))

;;; DIVERGENCE 6/7 (:ARM32 arm) — the ARMv7 QEMU-virt boot descriptor and console.
;;;
;;; boot/boot-arm32-cl.lisp needs the arm32 translator's emitters and
;;; boot-linux-arm32.lisp's heap geometry (the collector reads the same
;;; constants), so both load here rather than in lib/load-mvm.lisp.  The
;;; console is translate-arm32's bare PL011 arm, at the VA the stub maps it to.
;;; DIVERGENCE 6/7 (:MAC68K arm) — the bare 68k Mac.  boot/boot-mac68k.lisp
;;; needs the 68k translator's emitters and boot-linux-68k.lisp's heap geometry.
;;; MAC68K-CONFIGURE puts the translator in *68K-MAC-MODE* and moves NIL's page
;;; and the kind map into the Mac's RAM.  Console: the ROM's serial driver.
(when cl-user::*cl-repl-mac68k-p*
  (funcall (intern "INSTALL-68K-TRANSLATOR" "MODUS.MVM"))
  (funcall (intern "MAC68K-CONFIGURE" "MODUS.MVM"))
  (format t "~&;; CONSOLE: the Mac ROM's serial driver, port A (.AIn/.AOut)~%")
  ;; MODUS_CONV_VALUE_AUDIT=1 (host only; the image is unchanged): every integer
  ;; literal compiled in the VIRTUAL low block [#x10000000, #x10020000) -- after
  ;; the region moved, an address used as a VALUE that is not written
  ;; (%CONV-ADDR K), or a number that only looks like one.  Listed after the build.
  (when (let ((v (sb-ext:posix-getenv "MODUS_CONV_VALUE_AUDIT"))) (and v (string/= v "0")))
    (defparameter cl-user::*conv-value-hits* (make-hash-table :test 'equal))
    (modus.mvm::%gck-encapsulate (intern "COMPILE-INTEGER" "MODUS.MVM") 'conv-value-audit
      (lambda (f value dest)
        (when (and (integerp value) (<= #x10000000 value #x1001FFFF))
          (push value (gethash (symbol-value (intern "*CURRENT-FUNCTION-NAME*" "MODUS.MVM"))
                               cl-user::*conv-value-hits*)))
        (funcall f value dest))))
  ;; THE SIZE SWITCHES, as mvm/build-68k-cli.lisp sets them: each 1 = on, 0 =
  ;; off, unset follows MODUS_SMALL_IMAGE.  MODUS_68K_THREADED=1 (with
  ;; MODUS_68K_HOT=FILE) makes cold functions threaded code.  (No static heap
  ;; or saved core: those are the Linux image's.)
  (flet ((knob (name)
           (let ((v (sb-ext:posix-getenv name)))
             (cond ((null v) (and cl-user::*small-image* t))
                   ((string= v "0") nil)
                   (t t))))
         (sym (name) (intern name "MODUS.MVM")))
    (setf (symbol-value (sym "*68K-RELAX-BRANCHES*")) (knob "MODUS_68K_RELAX_BRANCHES")
          (symbol-value (sym "*68K-SHARED-SEQUENCES*"))
          (let ((v (sb-ext:posix-getenv "MODUS_68K_SHARED")))
            ;; a comma list shares only those sequences (cons,alloc-obj)
            (if (and v (find-if #'alpha-char-p v))
                (loop for start = 0 then (1+ end)
                      for end = (or (position #\, v :start start) (length v))
                      collect (intern (string-upcase (string-trim " " (subseq v start end))) "KEYWORD")
                      while (< end (length v)))
                (knob "MODUS_68K_SHARED")))
          (symbol-value (sym "*68K-LI-SHIFT*")) (and cl-user::*small-image* t)
          (symbol-value (sym "*68K-A5-GLOBALS*")) (knob "MODUS_68K_A5_GLOBALS")
          (symbol-value (sym "*68K-TAGS3*")) (knob "MODUS_68K_TAGS3")
          (symbol-value (sym "*68K-GC-STATIC*")) (and cl-user::*mac68k-gc-static* t))
    (when cl-user::*mac-init-only*
      (setf (symbol-value (sym "*POOL-INIT-ONLY*")) cl-user::*mac-init-only*))
    ;; the NFN table (name hash -> native offset, cross.lisp) is read by nothing
    ;; at run time, and was 52 KB of a Classic's resident image
    (when cl-user::*small-image*
      (setf (symbol-value (sym "*NFN-TABLE-P*")) nil
            (symbol-value (sym "*POOL-COALESCE*")) t))
    (when (symbol-value (sym "*68K-TAGS3*"))
      (setf (symbol-value (sym "*POOL-ALIGN*")) 8))
    (when (and (boundp 'cl-user::*68k-pool-narrow*) cl-user::*68k-pool-narrow*)
      (setf (symbol-value (sym "*POOL-NARROW-STRINGS*")) t)
      ;; ... and its AOT string literals narrow, as MODUS_NARROW_STRINGS does on
      ;; the x64 CLI (compiler.lisp *NARROW-LITERALS-P*): a literal is pooled
      ;; once, narrow, and each evaluation is a %FRESH-STRING of it.  Without it
      ;; every literal under 256 characters was built a character at a time in
      ;; native code, and came out a wide (#x31) string -- most of the static
      ;; heap's 155 KB of them.  The 68k collector sizes #x13 as bytes.
      ;; MODUS_68K_NARROW_LITERALS=0 is the old way.
      (let ((v (sb-ext:posix-getenv "MODUS_68K_NARROW_LITERALS")))
        (unless (and v (string= v "0"))
          (setf (symbol-value (sym "*NARROW-LITERALS-P*")) t)
          (setf (symbol-value (sym "*STRING32-P*")) nil)
          ;; no wide strings at all: a Mac's text is 8-bit (MODUS_68K_WIDE_STRINGS=1 keeps them)
          (let ((w (sb-ext:posix-getenv "MODUS_68K_WIDE_STRINGS")))
            (unless (and w (string= w "1"))
              (setf (symbol-value (sym "*BASE-STRINGS-ONLY*")) t))))))
    (let ((v (sb-ext:posix-getenv "MODUS_68K_THREADED")))
      (when (and v (string/= v "0"))
        (setf (symbol-value (sym "*68K-THREADED*")) :all
              (symbol-value (sym "*68K-A5-GLOBALS*")) nil)
        (let ((f (sb-ext:posix-getenv "MODUS_68K_HOT")))
          (when (and f (plusp (length f)))
            (let ((h (make-hash-table :test 'equal)))
              (with-open-file (in f)
                (loop for l = (read-line in nil) while l
                      do (let ((n (string-trim " " l)))
                           (when (and (plusp (length n)) (char/= (char n 0) #\;))
                             (setf (gethash n h) t)))))
              (setf (symbol-value (sym "*68K-HOT-NAMES*")) h))))))
    ;; MODUS_68K_CALL_SAVES=1: image calls save live temps as elsewhere; else,
    ;; with no threaded code, they do not (compiler.lisp *CALL-TEMPS-SURVIVE*)
    (let ((v (sb-ext:posix-getenv "MODUS_68K_CALL_SAVES")))
      (setf (symbol-value (sym "*CALL-TEMPS-SURVIVE*"))
            (and (not (symbol-value (sym "*68K-THREADED*"))) (not (and v (string= v "1"))))))
    ;; MODUS_BOOT_TAIL=0: the boot-only functions where they fall (compiler.lisp
    ;; *BOOT-TAIL-LAST*); otherwise last, past the pool, under the static heap
    (let ((v (sb-ext:posix-getenv "MODUS_BOOT_TAIL")))
      (setf (symbol-value (sym "*BOOT-TAIL-LAST*"))
            (and (not (symbol-value (sym "*68K-THREADED*"))) (not (symbol-value (sym "*68K-PAGED*")))
                 (not (and v (string= v "0"))))))
    ;; MODUS_68K_COLD_KEEP=FILE: COLD NATIVE CODE (compiler.lisp *COLD-KEEP*):
    ;; the functions FILE names (one a line, as the symbol map spells them) stay
    ;; resident, every other one is read from disk at its first call
    (let ((f (sb-ext:posix-getenv "MODUS_68K_COLD_KEEP")))
      (when (and f (plusp (length f)))
        (let ((h (make-hash-table :test 'equal)))
          (with-open-file (in f)
            (loop for l = (read-line in nil) while l
                  do (let ((n (string-trim " " (subseq l (1+ (or (position #\Tab l) -1))))))
                       (when (and (plusp (length n)) (char/= (char n 0) #\;))
                         (setf (gethash (string-upcase n) h) t)))))
          (format t "~&;; 68k cold native code: ~D functions kept resident (~A)~%"
                  (hash-table-count h) f)
          (setf (symbol-value (sym "*COLD-KEEP*")) h))))
    ;; MODUS_68K_COLD_STICKY=FILE (the same format): of the cold functions, the
    ;; ones read into the code area's sticky zone and never evicted
    ;; (compiler.lisp *COLD-STICKY*)
    (let ((f (sb-ext:posix-getenv "MODUS_68K_COLD_STICKY")))
      (when (and f (plusp (length f)))
        (let ((h (make-hash-table :test 'equal)))
          (with-open-file (in f)
            (loop for l = (read-line in nil) while l
                  do (let ((n (string-trim " " (subseq l (1+ (or (position #\Tab l) -1))))))
                       (when (and (plusp (length n)) (char/= (char n 0) #\;))
                         (setf (gethash (string-upcase n) h) t)))))
          (format t "~&;; 68k cold native code: ~D functions sticky (~A)~%" (hash-table-count h) f)
          (setf (symbol-value (sym "*COLD-STICKY*")) h))))
    ;; No threads on a 68k: the special-variable thread gate always falls
    ;; through, so emit none (compiler.lisp *SHALLOW-THREAD-GATE*)
    (setf (symbol-value (sym "*SHALLOW-THREAD-GATE*")) nil)
    ;; MODUS_68K_CALL_ISLANDS=0: no call islands (translate-68k *68K-CALL-ISLANDS*)
    (let ((v (sb-ext:posix-getenv "MODUS_68K_CALL_ISLANDS")))
      (setf (symbol-value (sym "*68K-CALL-ISLANDS*"))
            (and (not (symbol-value (sym "*68K-THREADED*"))) (not (symbol-value (sym "*68K-PAGED*")))
                 (not (and v (string= v "0"))))))
    ;; call pads of one word (mvm/mac68k-redefine.lisp)
    (setf (symbol-value (sym "*68K-CALL-PADS*")) :trap)
    ;; MODUS_68K_FIXED_NARGS=1: calls to fixed-arity functions store the count too
    (let ((v (sb-ext:posix-getenv "MODUS_68K_FIXED_NARGS")))
      (setf (symbol-value (sym "*ELIDE-FIXED-NARGS*"))
            (and (not (symbol-value (sym "*68K-THREADED*"))) (not (and v (string= v "1"))))))
    ;; MODUS_TYPE_ERROR_CODES=0: type-error arms load the quoted type as before
    (let ((v (sb-ext:posix-getenv "MODUS_TYPE_ERROR_CODES")))
      (unless (and v (string= v "0"))
        (setf (symbol-value (sym "*TYPE-ERROR-CODES*")) (make-hash-table :test 'equal))))
    ;; MODUS_STATIC_SYMBOL_SHORT_MISS=0: a quoted symbol's miss arm loads both hashes
    (let ((v (sb-ext:posix-getenv "MODUS_STATIC_SYMBOL_SHORT_MISS")))
      (unless (and v (string= v "0"))
        (setf (symbol-value (sym "*STATIC-SYMBOL-SHORT-MISS*")) t)))
    (format t "~&;; mac68k:~@[ gc-static~*~]~@[ tags3~*~]~@[ threaded~*~]~@[ a5-globals~*~]~@[ relaxed~*~]~@[ narrow-pool~*~]~@[ narrow-literals~*~]~%"
            (symbol-value (sym "*68K-GC-STATIC*"))
            (symbol-value (sym "*68K-TAGS3*")) (symbol-value (sym "*68K-THREADED*"))
            (symbol-value (sym "*68K-A5-GLOBALS*")) (symbol-value (sym "*68K-RELAX-BRANCHES*"))
            (symbol-value (sym "*POOL-NARROW-STRINGS*"))
            (symbol-value (sym "*NARROW-LITERALS-P*")))))

(when cl-user::*cl-repl-ppcmac-p*
  (cl-user::mvm-load "boot/boot-linux-ppc.lisp")
  (cl-user::mvm-load "boot/boot-ppcmac.lisp")
  (funcall (intern "INSTALL-PPC32-TRANSLATOR" "MODUS.MVM"))
  (funcall (intern "PPC-SET-MAC-MODE" "MODUS.MVM") t)
  ;; MODUS_PPC_JIT=1: the native tier's export table (build-cli-common)
  (setf (symbol-value (intern "*PPC-NATIVE-TIER*" "MODUS.MVM"))
        (equal (sb-ext:posix-getenv "MODUS_PPC_JIT") "1"))
  ;; the in-place collector, one heap (translate-ppc.lisp); MODUS_PPC_INPLACE=0: the copying one
  (setf (symbol-value (intern "*PPC-INPLACE-GC*" "MODUS.MVM"))
        (not (equal (sb-ext:posix-getenv "MODUS_PPC_INPLACE") "0")))
  ;; ... generational; MODUS_PPC_GEN=0: every collection marks everything
  (setf (symbol-value (intern "*PPC-GEN-GC*" "MODUS.MVM"))
        (not (equal (sb-ext:posix-getenv "MODUS_PPC_GEN") "0")))
  (format t "~&;; CONSOLE: ESCC channel A at #x~X (mac-io + #x13020)~%"
          (symbol-value (intern "*PPC-MAC-ESCC-A*" "MODUS.MVM"))))

(when cl-user::*cl-repl-arm32-p*
  (cl-user::mvm-load "boot/boot-linux-arm32.lisp")
  (cl-user::mvm-load "boot/boot-arm32-cl.lisp")
  (cl-user::mvm-load "boot/boot-arm32-palm-loader.lisp")
  (cl-user::mvm-load "boot/boot-arm32-palm-prc.lisp")
  ;; the crypto-only build's fixed state block (*CRYPTO-ONLY-SOURCE*): the boot
  ;; stub backs it with RAM (64 KB: crypto touches E1000-STATE-BASE + #x5D0 at
  ;; most, FE-SCRATCH-BASE is + #x900)
  (when cl-user::*crypto-only-p*
    (setf (symbol-value (intern "*ARM32-CL-EXTRA-MAPS*" "MODUS.MVM"))
          (list (cons #x0F900000 #x10000))))
  ;; the board's translator: ARMv7 on QEMU virt, ARMv5 on an ARM926
  (if (funcall (intern "ARM32-CL-V7-P" "MODUS.MVM"))
      (funcall (intern "INSTALL-ARMV7-TRANSLATOR" "MODUS.MVM"))
      (funcall (intern "INSTALL-ARM32-TRANSLATOR" "MODUS.MVM")))
  (funcall (intern "ARM32-SET-CL-BARE-MODE" "MODUS.MVM"))
  ;; MODUS_ARM32_JIT=1: the native tier's export table (build-cli-common)
  (setf (symbol-value (intern "*ARM32-NATIVE-TIER*" "MODUS.MVM"))
        (equal (sb-ext:posix-getenv "MODUS_ARM32_JIT") "1"))
  ;; ... and its code area: the board's :JIT-AREA (VA BYTES), else translate-arm32's default
  (let ((area (funcall (intern "ARM32-CL-BOARD" "MODUS.MVM") :jit-area)))
    (when area
      (setf (symbol-value (intern "*ARM32-NATIVE-AREA*" "MODUS.MVM")) area)))
  (setf (symbol-value (intern "*ARM32-UART-OVERRIDE*" "MODUS.MVM"))
        (funcall (intern "ARM32-CL-UART-VA" "MODUS.MVM")))
  (setf (symbol-value (intern "*ARM32-UART-KIND*" "MODUS.MVM"))
        (funcall (intern "ARM32-CL-UART-KIND" "MODUS.MVM")))
  ;; a board whose ARMv7 core has no divide instruction (:IDIV NIL: the Cortex-A9);
  ;; MODUS_ARM32_IDIV=0 / 1 overrides the board (=0 on virt tries the software divide on a v7 core)
  (setf (symbol-value (intern "*ARM32-HW-DIVIDE*" "MODUS.MVM"))
        (let ((env (sb-ext:posix-getenv "MODUS_ARM32_IDIV"))
              (cell (member :idiv (cdr (assoc (symbol-value (intern "*ARM32-CL-BOARD*" "MODUS.MVM"))
                                              (symbol-value (intern "*ARM32-CL-BOARDS*" "MODUS.MVM")))))))
          (cond ((and env (plusp (length env))) (not (string= env "0")))
                (cell (and (second cell) t))
                (t t))))
  (setf (symbol-value (intern "*ARM32-CL-CLOCK*" "MODUS.MVM"))
        (funcall (intern "ARM32-CL-CLOCK" "MODUS.MVM")))
  (format t "~&;; arm32 board: ~(~A~), ~:[ARMv5, soft float~;ARMv7, VFP~]~%"
          (symbol-value (intern "*ARM32-CL-BOARD*" "MODUS.MVM"))
          (funcall (intern "ARM32-CL-V7-P" "MODUS.MVM")))
  ;; The 68k's and i386's compiler-side size options (each with its off switch):
  ;; - a call to a fixed-arity function stores no argument count
  ;;   (*ELIDE-FIXED-NARGS*): a redefinition's thunk stores it from the call
  ;;   pad's note (mvm/jit-pads.lisp).
  ;;   MODUS_ARM32_FIXED_NARGS=1 keeps every store.
  ;; - live temps are not saved around a call (*CALL-TEMPS-SURVIVE*): V4-V7 are
  ;;   r4-r7, which every prologue pushes, and V8.. are spill slots in the
  ;;   caller's own frame.  MODUS_ARM32_CALL_TEMPS=save keeps them.
  ;; - a type-error arm passes its type as a small integer, a quoted symbol's
  ;;   miss arm its slot index alone (MODUS_TYPE_ERROR_CODES=0 /
  ;;   MODUS_STATIC_SYMBOL_SHORT_MISS=0).
  (setf *elide-fixed-nargs*
        (not (equal (sb-ext:posix-getenv "MODUS_ARM32_FIXED_NARGS") "1")))
  (setf *call-temps-survive*
        (not (equal (sb-ext:posix-getenv "MODUS_ARM32_CALL_TEMPS") "save")))
  (unless (equal (sb-ext:posix-getenv "MODUS_TYPE_ERROR_CODES") "0")
    (setf *type-error-codes* (make-hash-table :test 'equal)))
  (unless (equal (sb-ext:posix-getenv "MODUS_STATIC_SYMBOL_SHORT_MISS") "0")
    (setf *static-symbol-short-miss* t))
  ;; The functions only boot runs go last (compiler.lisp *BOOT-TAIL-LAST*),
  ;; behind the collector and the shared routines (translate-arm32
  ;; *ARM32-BOOT-TAIL*): a restored core gives their pages to the heap.  The
  ;; range goes to OUT.tail for scripts/arm32-core.py.  MODUS_BOOT_TAIL=0: off.
  (setf *boot-tail-last* (not (equal (sb-ext:posix-getenv "MODUS_BOOT_TAIL") "0")))
  (format t "~&;; CONSOLE: ~A at VA ~X -> PA ~X (arm32, ~(~A~))~%"
          (funcall (intern "ARM32-CL-UART-KIND" "MODUS.MVM"))
          (funcall (intern "ARM32-CL-UART-VA" "MODUS.MVM"))
          (funcall (intern "ARM32-CL-BOARD" "MODUS.MVM") :uart-pa)
          (symbol-value (intern "*ARM32-CL-BOARD*" "MODUS.MVM"))))

;;; DIVERGENCE 6/7 (:X64 arm) — the x86-64 boot descriptor and console.
;;; Verbatim from the retired standalone build-x64-cl-repl.lisp: the stack top
;;; moves to 512 MB (the 8 MB default sits inside a 60 MB image), data pages
;;; above the heap base are NX, the x64 translator is installed in BARE-METAL
;;; mode (no Linux syscalls: serial goes to COM1 port I/O), the collector is
;;; on, and the native-code offset is measured from the boot preamble the
;;; descriptor emits (multiboot header + 32-bit boot + 64-bit entry).
(when cl-user::*cl-repl-x64-p*
  (setf modus.mvm::*x64-stack-top-override* (if cl-user::*x64-big-heap-p* #x30000000 #x20000000))
  ;; MODUS_X64_GC_POISON=1: a debugging build whose collector poisons each evacuated semispace
  (when (equal (sb-ext:posix-getenv "MODUS_X64_GC_POISON") "1")
    (setf modus.mvm.x64::*x64-gc-poison* t)
    (format t "~&;; GC POISON: evacuated semispaces are filled with #xDEADDEADDEADDE01~%"))
  ;; the attested builder's layout (see %X64-CORE-ADDR): heap to *X64-BUILDER-HEAP-END*,
  ;; the stack BELOW the heap (top 0x0C000000), the archive at 0xA0000000, the JIT arena at
  ;; 0x05C00000 identity-mapped (*UEFI-ARENA-IDENTITY*: no firmware pages, no remap -- under
  ;; SNP a remapped PDE would also need the C-bit); the kind bitmap's delta covers the start
  ;; bitmap (heap/128, ~18 MB) and the free list below it.  Stage 0's entry shim leaves a memory
  ;; map in the SNP status page; the image copies the inputs into their slot itself (no file system is read).
  (when cl-user::*x64-builder-heap-p*
    (setf modus.mvm::*x64-stack-top-override* cl-user::*x64-builder-stack-top*
          modus.mvm::*x64-heap-end-override* cl-user::*x64-builder-heap-end*
          modus.mvm::*uefi-core-addr* (cl-user::%x64-core-addr)
          modus.mvm::*uefi-arena-va* (cl-user::%x64-jit-arena-lo)
          modus.mvm::*uefi-arena-identity* t
          ;; the inputs' slot: the image refuses an archive larger than this
          modus.mvm::*uefi-inputs-cap* (- cl-user::*x64-builder-results-base* (cl-user::%x64-core-addr))
          modus.mvm::*uefi-memmap-save-at* modus.mvm::+snp-memmap+
          modus.mvm.x64::*mcgc-kindbitmap-delta* #x1800000
          modus.mvm.x64::*x64-bare-hstack-big-force* t
          ;; NO stack guard here: the image that passed the measured SEV-SNP round on
          ;; VPSBG was built without one, and nothing has run this layout with it since.
          ;; MODUS_STACK_GUARD=1 puts it back (its IST1 stack turns a stack overflow
          ;; from a triple fault, invisible from the host, into a recoverable #PF).
          modus.mvm::*x64-stack-guard*
          (let ((v (sb-ext:posix-getenv "MODUS_STACK_GUARD"))) (and v (string= v "1"))))
    ;; translate-x64's bare #x0531 arm bumps through [%X64-BARE-JIT-LO, -HI); this image's
    ;; emission says the moved arena.  Host-side only: the image's own copy of the
    ;; translator keeps the default, which only a JIT page that itself maps exec pages
    ;; would read (none does).
    (let ((lo (cl-user::%x64-jit-arena-lo)) (hi (cl-user::%x64-jit-arena-hi)))
      (setf (fdefinition 'modus.mvm.x64::%x64-bare-jit-lo) (lambda () lo)
            (fdefinition 'modus.mvm.x64::%x64-bare-jit-hi) (lambda () hi)))
    (format t "~&;; BUILDER HEAP: heap to ~X, stack top ~X, archive at ~X, JIT arena ~X..~X~%"
            cl-user::*x64-builder-heap-end* cl-user::*x64-builder-stack-top*
            (cl-user::%x64-core-addr) (cl-user::%x64-jit-arena-lo) (cl-user::%x64-jit-arena-hi))
    ;; the two things a size change breaks silently: the start bitmap (and the free list after
    ;; it) running into the kind bitmap, and the metadata running past the end of RAM
    (unless (<= (- (modus.mvm::x64-mcgc-freelist-base) (modus.mvm::x64-mcgc-bitmap-base))
                (- modus.mvm.x64::*mcgc-kindbitmap-delta* #x100000))
      (error "builder layout: the kind bitmap's delta ~X is too small for this heap"
             modus.mvm.x64::*mcgc-kindbitmap-delta*))
    (unless (<= (modus.mvm::x64-mcgc-meta-end) (cl-user::%x64-core-addr))
      (error "builder layout: the collector's metadata ends at ~X, in the input archive's slot ~X"
             (modus.mvm::x64-mcgc-meta-end) (cl-user::%x64-core-addr))))
  (when (and cl-user::*x64-big-heap-p* (not cl-user::*x64-builder-heap-p*))
    (setf modus.mvm::*x64-heap-end-override* #x2C000000
          modus.mvm::*uefi-core-addr* (cl-user::%x64-core-addr)
          ;; a core the firmware will not take there is mapped there (boot-uefi-x64)
          modus.mvm::*uefi-core-remap* t
          ;; and a guard under the stack's last 32 MB, its faults on a stack of their own
          ;; (boot-x64 EMIT-X64-STACK-GUARD)
          modus.mvm::*x64-stack-guard* t)
    (format t "~&;; BIG HEAP: heap to 2C000000, stack top 30000000, core at ~X~%" (cl-user::%x64-core-addr))
    (when cl-user::*x64-dyn-heap-p*
      (setf modus.mvm::*x64-dyn-heap* t
            ;; the firmware's map, kept for a look at what the heap was sized from
            modus.mvm::*uefi-memmap-save-at* #x70000)
      (format t "~&;; DYN HEAP: sized at boot from ~X (the fixed layout when RAM there is short)~%"
              modus.mvm::*x64-dyn-heap-base*)))
  (setf modus.mvm::*x64-nx-data-enable* t)
  ;; the JIT's arena is above the heap base too, and has to stay executable when the image
  ;; boots by multiboot (UEFI keeps the firmware's page tables).  The builder's arena is
  ;; below the no-execute line: nothing to emit, and its measured bytes stay as they are.
  (when (and cl-user::*jit-on* (>= (cl-user::%x64-jit-arena-lo) #x10000000))
    (setf modus.mvm::*x64-nx-exec-range*
          (cons (cl-user::%x64-jit-arena-lo) (cl-user::%x64-jit-arena-hi))))
  (funcall (intern "INSTALL-X64-TRANSLATOR" "MODUS.MVM.X64"))
  (setf modus.mvm.x64::*x64-linux-mode* nil)
  (setf modus.mvm.x64::*x64-gc-enabled* t)
  ;; MODUS_X64_THREADS=1 (docs/x64-bare-threads.md): the per-thread window (FS) and
  ;; stop-the-world, as hosted x64 has them, with bare waits that spin; loop
  ;; back-edges of functions that hold no raw word park (and are where a thread's
  ;; slice ends).  The threads themselves are vessel's net/bare-threads-x64.lisp.
  (when cl-user::*x64-threads-p*
    (setf modus.mvm::*tls-window* t
          modus.mvm.x64::*x64-tls-window* t
          modus.mvm.x64::*x64-stw* t
          modus.mvm::*park-safepoints* t)
    (format t "~&;; X64 THREADS: per-thread window (FS), stop-the-world (spin), safepoints~%"))
  ;; GENERATIONAL GC (docs/generational-gc.md), as hosted x64 has it: the card barrier at every
  ;; heap store and the tenure / promotion / major arms, inert until (GC-TENURE) -- a desk tenures
  ;; its restored core at boot, as the Pi board does.  MODUS_X64_GEN=0 builds without it (the
  ;; control).  The JIT co-init agrees (build-cli-common's bare block), or a JIT page's stores
  ;; would hide from the card scan; modus --compile-uefi builds it on (build-modus-selfhost), so
  ;; the DDC fixpoint (test/run-uefi-ddc.sh) holds for a default build.
  (setf modus.mvm.x64::*x64-gen-gc* (not (equal (sb-ext:posix-getenv "MODUS_X64_GEN") "0")))
  ;; THE JIT CONSTANT VECTOR IS A ROOT OF THIS IMAGE'S COLLECTOR (build-generic-cli's
  ;; rule).  The in-image co-init (%INIT-X64-TRANSLATOR) sets the flag, so JIT
  ;; pages load their thunk constants through the vector at 0x10000F00 -- but
  ;; without the host-side half the collector never forwarded it, the vector
  ;; dangled at the first collection, and %JIT-CONSTVEC-COVERS-P's intactness
  ;; check then refused every page: measured on the UEFI image, no hot DEFUN
  ;; built after one collection.  The page at 0x10000000 is zeroed by the boot
  ;; stub, so the root starts out "no vector".
  (when cl-user::*jit-on*
    (setf modus.mvm.x64::*x64-jit-constvec-p* t))
  ;; THE CONS-KIND scan_word REJECT IS ON, ON BARE x64 TOO (MODUS_X64_KINDCHECK=0
  ;; turns it off for an A/B).  It used to be forced OFF here on the argument
  ;; that the kind bitmap's address, [bitmap_base]+delta, is a Linux layout
  ;; constant; on this layout that address (0x1EFEB800.., 14 MB under the 512 MB
  ;; stack top) is free RAM, the SET side was writing it all along, and boot-x64
  ;; now zeroes it.  MEASURED 2026-10-01, alexandria over the network on the
  ;; UEFI image, four instances per arm, identical source otherwise: reject OFF
  ;; 1 of 4 (TYPE-ERROR NIL / READER-ERROR mid-file, or REPL-DIED, moving
  ;; between runs); interrupts masked with reject OFF 1 of 4; reject ON 4 of 4
  ;; through 5 collections each.  Without the check a conservative stack word
  ;; aliasing a live object's base with a cons tag is COPIED AS A CONS -- 16
  ;; bytes and a forwarding word over the object's header -- which is the
  ;; wrecked-symbol / wrecked-string signature every failing run showed.
  ;; Hosted x64 never saw it because its 896 MB semispace does not collect
  ;; during a library load at all (one collection, measured).
  (setf modus.mvm.x64::*ws5-force-no-kindcheck*
        (let ((v (sb-ext:posix-getenv "MODUS_X64_KINDCHECK"))) (and v (string= v "0"))))
  (setf modus.mvm.x64::*x64-native-code-offset*
        (if cl-user::*cl-repl-uefi-p*
            ;; UEFI: at 0x100000 sits the kernel64 entry alone (the stub is
            ;; below it and is not part of the runtime image).
            (let ((n (+ 5 (modus.mvm::uefi-cl-preamble-length))))
              (format t "~%UEFI-CL boot preamble: ~D bytes (native code offset)~%" n)
              n)
            (let ((buf (make-mvm-buffer))
                  (desc (x64-boot-descriptor)))
              (funcall (getf desc :multiboot-header-fn) buf)
              (funcall (getf desc :boot32-fn) buf)
              (funcall (getf desc :kernel64-entry-fn) buf)
              (let ((n (+ 5 (length (mvm-buffer-used-bytes buf)))))
                (format t "~%Bare-metal boot preamble: ~D bytes (native code offset)~%" n)
                n))))
  (format t "~&;; CONSOLE: COM1 via port I/O (x86-64 QEMU-pc)~%"))

(defun %x64-memory-map-asserts (image)
  "Build-time memory-map asserts for the :X64 image (DIVERGENCE 9 arm)."
  (let* ((image-bytes (length (kernel-image-image-bytes image)))
         (image-lo    #x100000)
         (image-hi    (+ image-lo image-bytes))
         (net-lo      #x0C000000)
         (net-hi      #x0C113000)
         (scratch-lo  #x0FE00000)
         (heap-lo     #x10000000))
    (when (>= image-hi net-lo)
      (error "BUILD-TIME ASSERT: image [~X..~X] (~,1F MB) reaches the E1000 DMA ~
              region at ~X." image-lo image-hi (/ image-bytes 1024.0 1024.0) net-lo))
    (when (>= net-hi scratch-lo)
      (error "BUILD-TIME ASSERT: E1000 region end ~X reaches the scratch buffers ~
              at ~X." net-hi scratch-lo))
    (format t "~%QEMU pc memory map (identity, 4 GB):~%")
    (format t "  image      ~8,'0X .. ~8,'0X  (~,2F MB)~%"
            image-lo image-hi (/ image-bytes 1024.0 1024.0))
    (format t "  net/DMA    ~8,'0X .. ~8,'0X  (E1000 rings + state)~%" net-lo net-hi)
    (format t "  virtio-net 0C1A0000 .. 0C1EA000  (rings + buffers), state 0C400000~%")
    (format t "  scratch    ~8,'0X / ~8,'0X  (cstr / io-buf)~%" scratch-lo #x0FF00000)
    (format t "  heap       ~8,'0X .. ~8,'0X  (MCGC data), meta ~8,'0X~%"
            heap-lo #x1DFFF000 #x1E000000)
    (format t "  stack top  ~8,'0X            (grows down)~%" #x20000000)))

(when cl-user::*cl-repl-virt-p*
  (setf modus.mvm::*aarch64-fixpoint-nil-value* #xDEAD0001)
  (setf modus.mvm::*aarch64-fixpoint-reentry-guard* t)
  ;; MODUS_RPI_THREADS=1: DRAM behind the thread layer's VAs (needs -m 1024).
  (setf modus.mvm::*aarch64-fixpoint-threads* cl-user::*rpi-threads-p*))

;;; :VIRT JIT EXEC WINDOW — THE HOST SIDE OF IT.  (#282 residual, 2026-08-31.)
;;;
;;; *CL-REPL-JIT-REGION-SOURCE* (top of this file) redefines %JIT-EXEC-BUMP /
;;; -LO / -HI in the IMAGE, which fixes the exec pages the RUNTIME translator
;;; emits.  It does NOT fix the ones already BAKED: TRAP #x0531's bare-metal arm
;;; (translate-aarch64.lisp) calls (%jit-exec-bump) & co. AT EMIT TIME, so
;;; mvm-eval.lisp's own (%mmap-exec-page psize) — the single call the runtime
;;; JIT actually makes, inside %JIT-TRANSLATE-PAGE-1-AARCH64 — was assembled
;;; against the HOST defaults, which are the Pi's [0x14000000, 0x18000000) with
;;; its bump word at 0x13FFFFF0.
;;;
;;; On the Pi that is plain identity-mapped DRAM.  Under boot-aarch64.lisp's
;;; fixpoint tables it is NOT: step 7 fills L2[128..511] with device nGnRnE
;;; identity mappings for the QEMU virt PCI MMIO window (VA 0x10000000-
;;; 0x3FFFFFFF), and only L2[128] is restored to DRAM (step 7d).  VA 0x14000000
;;; is L2[160] — unbacked MMIO.  Every JIT page would be written into dropped
;;; stores and read back as zero, and the first %JIT-CALL would branch into a
;;; page of 0x00000000 (UDF).
;;;
;;; So override the HOST functions too, to the same window the image uses:
;;; [0x04000000, 0x05000000), VA 0x04000000 = L2[32] → PA 0x44000000, Normal-WB,
;;; no PXN/UXN, and above the AP[2] read-only band (L2[0..20], VA < 0x02A00000).
;;; FDEFINITION rather than DEFUN so this reads as the deliberate host-side
;;; override it is, and so the build log stays free of redefinition warnings.
(when cl-user::*cl-repl-virt-p*
  (setf (fdefinition 'modus.mvm::%jit-exec-bump) (lambda () #x03FFFFF0))
  (setf (fdefinition 'modus.mvm::%jit-exec-lo)   (lambda () #x04000000))
  (setf (fdefinition 'modus.mvm::%jit-exec-hi)   (lambda () #x05000000))
  (format t "~&;; JIT EXEC WINDOW (host): [0x04000000,0x05000000) bump 0x03FFFFF0~%"))

;; Install the AArch64 translator in BARE-METAL mode (*aarch64-linux-mode* is
;; NIL by default), so TRAP #x0300/#x0301 emit UART MMIO rather than Linux
;; syscalls — which is exactly what write-char-serial / read-char-serial need.
(unless cl-user::*cl-repl-x64-p*
  (install-aarch64-translator))

;;; DIVERGENCE 7 — the console.
;;;
;;; :VIRT does NOT set *AARCH64-SERIAL-BASE* at all.  cross.lisp binds it from
;;; the boot descriptor's :serial-base (= +TDK-UART-VA+ = VA 0x20000000, which
;;; the fixpoint L2[256] entry maps to PA 0x09000000, the QEMU virt PL011), and
;;; the width / tx-poll / rx-poll defaults are that same PL011.  Setting the
;;; variable here would OVERRIDE the descriptor with a raw PA the MMU does not
;;; map.  This is what build-aarch64-ansi.lisp does — i.e. it does nothing.
;;;
;;; :RPI has to choose, and the choice below is a real hardware fact:
;;
;; CONSOLE SELECTION.  Two different boards, two different UARTs:
;;
;;   QEMU raspi3b (SD-card / -kernel path)  -> PL011 UART0 at 0x3F201000,
;;     which is what QEMU wires to serial0.
;;   REAL Pi Zero 2 W (UART chain-load)     -> BCM2835 mini UART at 0x3F215040.
;;     On a Pi Zero 2 W the PL011 is routed to Bluetooth and the mini UART owns
;;     GPIO14/15, so an image that writes PL011 transmits into the Bluetooth
;;     modem and the wires stay SILENT.
;;
;; That difference is invisible under emulation and cost a full 88-minute
;; chain-load cycle to notice: the loader's own BOOT/RDY/AD:/SZ: arrive over
;; the mini UART (proving the pins), yet the image we hand control to was
;; built for PL011, so a PERFECTLY SUCCESSFUL chain-load would look exactly
;; like a dead transfer.
;;
;; The old comment here said the mini UART "could print but never read"
;; because `read-char-serial' hardcoded PL011's UARTFR+0x18/RXFE-bit-4.  That
;; is FIXED (1e84418): the RX ready-poll is now parameterized via
;; *aarch64-serial-rx-poll*, exactly mirroring the TX side.
;; :I386 and :X64 both consume no console setup here — their serial is COM1
;; port I/O emitted by their own translators.  :I386 has to be named
;; EXPLICITLY: without it the cond fell through to the :RPI arm, which set a
;; BCM2835 mini-UART base on an x86 image.  The build printed both
;; "CONSOLE: COM1 via port I/O" and "CONSOLE: PL011 UART0 0x3F201000", which is
;; how it was caught — two consoles for one image is always a fall-through.
(if (or cl-user::*cl-repl-x64-p* cl-user::*cl-repl-i386-p* cl-user::*cl-repl-arm32-p*
        cl-user::*cl-repl-mac68k-p* cl-user::*cl-repl-ppcmac-p*)
    nil
 (if cl-user::*cl-repl-virt-p*
    (format t "~&;; CONSOLE: PL011 via the fixpoint boot descriptor, VA 20000000 ~
               -> PA 09000000 (QEMU virt)~%")
    (progn
      (defvar *rpi-cl-miniuart*
        (let ((v (sb-ext:posix-getenv "MODUS_RPI_MINIUART")))
          (if (and v (plusp (length v)))
              (not (string= v "0"))
              ;; Default: follow the chain-load flag, because chain-loading is
              ;; the real-hardware path and SD/QEMU is the PL011 path.
              *rpi-cl-chainload*))
        "T => target the BCM2835 mini UART (real Pi Zero 2 W).  NIL => PL011 (QEMU).")
      (if *rpi-cl-miniuart*
          (progn
            ;; AUX mini UART: AUX_MU_IO at base+0, AUX_MU_LSR at base+0x14.
            ;; TX: wait while LSR bit 5 (transmitter empty) is CLEAR.
            ;; RX: wait while LSR bit 0 (data ready)        is CLEAR.
            ;; AUX registers require 32-bit access, hence width 2.
            (setf *aarch64-serial-base* #x3F215040)
            (setf *aarch64-serial-width* 2)
            (setf *aarch64-serial-tx-poll* '(#x14 5 :tbz))
            (setf *aarch64-serial-rx-poll* '(#x14 0 :tbz))
            (setf *aarch64-serial-ring* #x111C0000)
            (format t "~&;; CONSOLE: BCM2835 mini UART 0x3F215040 (real Pi Zero 2 W)~%"))
          (progn
            (setf *aarch64-serial-base* #x3F201000)
            (setf *aarch64-serial-width* 0)
            (setf *aarch64-serial-tx-poll* nil)
            (setf *aarch64-serial-rx-poll* '(#x18 4 :tbnz))
            (setf *aarch64-serial-ring* #x111C0000)
            (format t "~&;; CONSOLE: PL011 UART0 0x3F201000 (QEMU raspi3b)~%"))))))

;; No GICv2 on a BCM2837, and nothing here needs interrupts (the REPL polls
;; the UART), so leave *aarch64-setup-irq-enable* NIL — the QEMU-virt bare
;; image only turns it on for its per-test vtimer deadline IRQ.
;; No actor scheduler either, so no sched lock: the translator then emits no
;; load/store-exclusive, which matters because this image runs MMU-off and
;; exclusives are UNPREDICTABLE on Device memory.
;; #160: emit the object-start + cons-kind bit-set at every alloc site, so
;; %gc-is-start can reject a conservative candidate that lands mid-object
;; instead of degrading to T and copying it.  Matches build-aarch64-cli.lisp
;; and build-aarch64-linux.lisp; the RPi image was the last aarch64 target
;; still running the collector with NO bitmap.  The backing RAM is reserved and
;; zeroed by %rpi-gc-bitmap-init in kernel-main.
(setf *aarch64-gc-bitmap-enabled* t)

;; ALLOC-OVERSHOOT GUARD BAND (#277 root cause): the gc-check compares x24
;; BEFORE the alloc, so an object allocated just under the limit writes
;; header + zero-init up to its full size past it — and this image's upper
;; semispace ends at #x10000000 with the GC config page immediately after.
;; Watchpoint-proven (2026-08-25): a 64K-element a64-buffer alloc zeroed
;; space_size at #x10000050 mid-JIT-translate, and the next collection ran on
;; garbage geometry.  8 MB clears every known large alloc (512 KB JIT code
;; array, 400 KB MODUS_NET_BUFSZ) with ~48 MB/semispace left.  Applied by the
;; baked trampoline at every exit AND by boot-rpi-cl's initial x25.
;;
;; SHARED, and it applies on :virt for the same reason (same semispaces, same
;; 0x10000000 upper bound, and above that the fixpoint tables hand out identity
;; DEVICE memory rather than DRAM).  One asymmetry worth knowing: boot-rpi-cl
;; folds the guard into its INITIAL x25, boot-aarch64's fixpoint entry does not
;; (x25 = +tdk-cons-limit-va+ exactly), so on :virt the very first semispace
;; runs unguarded.  That is benign — an overshoot there lands in the mapped
;; second semispace — and every limit the trampoline computes afterwards is
;; guarded.
;; 1 MB, not the 8 MB it was (bfca1db): the guard need only exceed an allocation
;; that is NOT checked against its own size, and every variable-size one now is --
;; arrays, strings, u8 and f32 vectors get :GC-CHECK-R, in the image build AND in
;; runtime-compiled code (mvm-eval runs FUSE-GC-CHECKS too; it did not, and that is
;; what the 512 KB a64-buffer that zeroed the config page was).  What is left is a
;; constant-size :ALLOC-OBJ (an imm16 slot count: at most 512 KB) and conses.  The
;; build prints the census of variable-size allocations left unchecked.  The 7 MB
;; this returns to region 0 is what the media desk needs on a threaded image.
(setf *aarch64-gc-limit-guard* #x100000)

;; #267 step 1: use the NATIVE aarch64 Cheney collector — the same one
;; build-aarch64-cli.lisp runs — instead of falling through to gc.lisp's
;; INTERPRETED %gc-collect.  This image was the LAST target in the tree still on
;; the Lisp collector (x64 has its native trampoline, hosted aarch64 sets this
;; flag, i386 has its own arm), and it is also the only target that fails to
;; load alexandria.
;;
;; The BL flag is REQUIRED here, not cosmetic.  Native MCGC normally calls the
;; trampoline as `BLR x28`, and x28 is materialised by emit-linux-aarch64-entry
;; — the LINUX entry.  boot-rpi-cl.lisp never touches x28, so the mcgc flag
;; ALONE made every gc-check an indirect call through a garbage register:
;; measured 2026-08-20, the image branched into space on its first collection and
;; re-entered at the image start (boot banner printed twice) with ZERO logged
;; exceptions, since control never reached the EL2 vectors.  BL's ±128MB reach
;; covers this ~57MB image with room to spare.
;;
;; SHARED with :virt, and the BL flag is required there for the SAME reason:
;; boot-aarch64.lisp's fixpoint entry never materialises x28 either (it sets
;; x16/x17/x24/x25/x26 and nothing else), so BLR x28 would be an indirect call
;; through a garbage register.  NOTE that this is where :virt differs from
;; build-aarch64-ansi.lisp, which leaves both flags at their defaults and runs
;; gc.lisp's INTERPRETED %gc-collect: this is a REPL image, not a gate runner,
;; and it shares the Pi image's heap geometry exactly, so it gets the Pi
;; image's collector rather than the gate runner's.
(setf *aarch64-gc-native-mcgc* t)
(setf *aarch64-gc-trampoline-call-via-bl* t)

;; DEV/TRIAGE KNOB — MODUS_RPI_GC_SHIM=1 turns the native collector OFF, so
;; every gc-check lands in translate-aarch64's register-saving SHIM, which
;; CALLS mvm/gc.lisp's Lisp %GC-COLLECT.  That is the ONLY collector arm
;; bootable here that actually executes mvm/gc.lisp's Cheney code — x86-64
;; (hosted and bare) and i386 all run native trampolines — so it is how a
;; change to that file gets executed rather than merely compiled.  CLAUDE.md's
;; "shim behaviour" table (stage 3) was measured this way.  Default OFF, so the
;; shipping image is byte-identical.  (Arrived with the thread/region branch on
;; the pre-split mvm/build-rpi-cl-repl.lisp; it lives here now, kept :RPI-only
;; so the :virt sibling is unchanged.)
(when cl-user::*cl-repl-rpi-p*          ; CL-USER:: — this is past (in-package :modus.mvm)
  (let ((v (sb-ext:posix-getenv "MODUS_RPI_GC_SHIM")))
    (when (and v (> (length v) 0) (not (string= v "0")))
      (setf *aarch64-gc-native-mcgc* nil)
      (setf *aarch64-gc-trampoline-call-via-bl* nil)
      (format t "~%;; RPi CL REPL: NATIVE MCGC OFF — the LISP collector ~
                 (mvm/gc.lisp %GC-COLLECT) runs via the aarch64 shim~%"))))

(setf *aarch64-sched-lock-addr* nil)

;; THE POWERPC MAC'S THREADS log every special binding (net/ppcmac-threads.lisp, BINDINGS): the
;; image's own code here, the in-image compiler's through the same key (its co-init, below).
(when (and cl-user::*cl-repl-ppcmac-p* cl-user::*net-build-p*)
  (setf *hosted-layout* (list* :co-log 1 *hosted-layout*)))
;; ... and its in-place collector moves objects only when it slides the heap (prelude.lisp %HT-ADDR-EPOCH)
(when (and cl-user::*cl-repl-ppcmac-p* *ppc-inplace-gc*)
  (setf *hosted-layout* (list* :igc 1 *hosted-layout*)))

;; SMP PHASE 2 (opt-in): the per-thread window on the bare Pi image, as hosted aarch64 has it
;; (hosted-layout-env.lisp APPLY-LAYOUT-HOST), with the window delta in TPIDR_EL0.  The
;; :A64-THREADS layout key is what runtime source tests with %LAYOUT-IF; every other layout
;; lookup keeps its default, as before.  The in-image JIT gets the same flags below.
(when (or (and cl-user::*cl-repl-rpi-p* (boundp (quote *rpi-cl-threads*)) *rpi-cl-threads*)
          (and cl-user::*cl-repl-virt-p* cl-user::*rpi-threads-p*))
  (setf *a64-tls-window* t *tls-window* t *tls-window-a64* t *a64-tls-tsd-offset* nil)
  (setf *hosted-layout* (list* :a64-threads 1 *hosted-layout*))
  (format t "~%;; RPi CL: per-thread window ON (TPIDR_EL0 delta) -- SMP phase 2~%"))

;; SP alignment stays 8-byte (bare-metal EL1 with SCTLR.SA off), unlike Linux
;; EL0 which demands 16.  *aarch64-fn-align-offset* stays 0: the unified
;; buffer's alignment loop measures absolute position INCLUDING the boot
;; preamble, and the image base 0x80000 is 16-byte aligned, so fn entries land
;; on 16-byte VAs and the OR-3 fn tagging yields clean nibble-3 tags.

;; Bare-metal handler-stack helpers: the label vars stay NIL at toplevel —
;; cross.lisp's unified aarch64 emit binds fresh labels around the boot-entry
;; and translate calls (assemble-kernel-image).
(setf *aarch64-handler-pop-label* nil)
(setf *aarch64-handler-push-label* nil)
(setf *aarch64-gc-trampoline-label* nil)

(let ((sm (sb-ext:posix-getenv "MODUS_SYMMAP")))
  (when (and sm (> (length sm) 0))
    (setf modus.mvm::*write-symmap-path* sm)))

;;; PI MEMORY-MAP ASSERTS.  Verbatim from the pre-split script, moved into a
;;; DEFUN so the :virt/:rpi choice in the build tail is one IF instead of a
;;; duplicated 80-line block.  The +RPI-CL-*+ constants only exist once
;;; boot/boot-rpi-cl.lisp has been loaded, which the :virt build does not do —
;;; hence SYMBOL-VALUE rather than a direct reference, so reading this file on
;;; the :virt path raises no undefined-variable warning.
;;;
;;; The Pi map is TIGHTER than QEMU virt's in one direction and roomier in
;;; another: DRAM starts at 0 (so the runtime VAs are plain RAM, no remap),
;;; but the BCM2837 peripheral window at 0x3F000000 caps everything, and the
;;; image loads at 0x80000 rather than being handed a whole 2 MB-aligned
;;; region.  Assert the three ways a too-large image silently corrupts:
;;;   1. image end reaching the stack region  -> pushes shred native code
;;;      (this is precisely what boot-rpi.lisp's 0x00200000 stack top does
;;;      to any CL-sized image, task #47's failure class)
;;;   2. image end reaching what lies above it -> stacks / tables over code
;;;   3. a region of boot-rpi-cl.lisp's MEMORY MAP overlapping another, or the
;;;      heap running past the RAM of the smallest board
;;; and one way the map silently disagrees with itself: the image text spells its
;;; geometry as LITERALS (%GC-INIT, the bitmap call, the thread and JIT arenas), so
;;; each literal is looked for in the assembled source, computed from the map's
;;; constants.
(defun %rpi-memory-map-asserts (image)
  (flet ((c (name) (symbol-value (find-symbol name :modus.mvm)))
         (must-say (form why)
           (unless (search form cl-user::*full-source*)
             (error "BUILD-TIME ASSERT: the image source does not say ~A -- ~A.  ~
                     Keep it in step with boot-rpi-cl.lisp's memory map." form why))))
    (let* ((image-bytes (length (kernel-image-image-bytes image)))
           (image-va-start #x80000)
           (image-va-end   (+ image-va-start image-bytes))
           (stack-top      (c "+RPI-CL-STACK-TOP+"))
           (stack-headroom (* 8 1024 1024))
           (stack-va-lo    (- stack-top stack-headroom))
           (low-tables     #x05200000)  ; thread stacks, then the L3 tables at 0x06000000
           (static-lo      (c "+RPI-CL-STATIC-LO+"))
           (static-hi      (c "+RPI-CL-STATIC-HI+"))
           (board-lo       (c "+RPI-CL-BOARD-LO+"))
           (board-hi       (c "+RPI-CL-BOARD-HI+"))
           (bm-obj         (c "+RPI-CL-BITMAP-OBJ+"))
           (bm-cons        (c "+RPI-CL-BITMAP-CONS+"))
           (bm-base        (c "+RPI-CL-BITMAP-BASE+"))
           (bm-end         (c "+RPI-CL-BITMAP-END+"))
           (bm-bytes       (floor (- bm-end bm-base) 128))
           (jit-lo         (c "+RPI-CL-JIT-LO+"))
           (jit-hi         (c "+RPI-CL-JIT-HI+"))
           (jit-bump       (modus.mvm::%jit-exec-bump))
           (arena          (c "+RPI-CL-THREAD-ARENA+"))
           (arena-end      (+ arena (* 3 2 #x800000)))   ; bare-threads: 3 cores x 2 x 8 MB
           (window         #x10000000)
           (high-small-hi  #x10E00000)  ; scheduler block, SSH state, scratch pages
           (net-lo         #x11000000)
           (net-hi         #x12000000)  ; the Device window, NIC/USB rings, the I/O core
           (heap-base      (c "+RPI-CL-HEAP-BASE+"))
           (heap-mid       (c "+RPI-CL-HEAP-MID+"))
           (heap-end       (c "+RPI-CL-HEAP-END+"))
           (core-addr      #x18000000)
           ;; THE SMALLEST BOARD this image must run on: a Pi Zero 2 W at the
           ;; firmware's default gpu_mem=64, whose ARM sees 448 MiB (U-Boot prints
           ;; "DRAM: 448 MiB").  QEMU raspi3b models a 1 GiB Pi 3B, so anything
           ;; between 448 MiB and 1 GiB passes every emulated test and addresses a
           ;; hole on the real target.
           (min-board-ram  #x1C000000)
           (periph-base    #x3F000000))
      (when (>= image-va-end stack-va-lo)
        (error "BUILD-TIME ASSERT: image [~X..~X] (~,1F MB) reaches the stack ~
                region [~X..~X].  Stack pushes would overwrite native code."
               image-va-start image-va-end (/ image-bytes 1024.0 1024.0)
               stack-va-lo stack-top))
      ;; a U-Boot netboot loads the image at 0x300000, 0x280000 above the SD card's 0x80000
      (when (>= (+ image-va-end #x280000) static-lo)
        (error "BUILD-TIME ASSERT: image end ~X (~X when netbooted at 0x300000) reaches the ~
                static region at ~X." image-va-end (+ image-va-end #x280000) static-lo))
      (when (> static-hi board-lo)
        (error "BUILD-TIME ASSERT: the static region ends ~X past the board region at ~X."
               static-hi board-lo))
      (let ((form (format nil "(defun %static-region () (values #x~8,'0X #x~8,'0X))"
                          static-lo (- static-hi static-lo))))
        (must-say form "the static region")
        ;; ... and it must be the LAST definition: last defun wins, and a default
        ;; after it would leave the board with no static region at all
        (unless (eql (search form cl-user::*full-source* :from-end t)
                     (search "(defun %static-region " cl-user::*full-source* :from-end t))
          (error "BUILD-TIME ASSERT: a %STATIC-REGION definition follows the board's, so ~
                  the board's is not the one that runs.")))
      (when (> board-hi low-tables)
        (error "BUILD-TIME ASSERT: the board region ends ~X past the thread stacks at ~X."
               board-hi low-tables))
      (must-say (format nil "(defun %rpi-board-ram () (values #x~8,'0X #x~8,'0X))"
                        board-lo (- board-hi board-lo))
                "the board region")
      ;; the bitmaps: above the main stack, below the JIT arena's bump word
      (when (> (+ bm-obj bm-bytes) bm-cons)
        (error "BUILD-TIME ASSERT: the object-start bitmap ~X+~X overlaps the ~
                cons-kind bitmap at ~X." bm-obj bm-bytes bm-cons))
      (when (or (< bm-obj stack-top) (> (+ bm-cons bm-bytes) jit-bump))
        (error "BUILD-TIME ASSERT: the bitmaps ~X..~X are not inside [stack top ~X, ~
                the JIT bump word ~X)." bm-obj (+ bm-cons bm-bytes) stack-top jit-bump))
      (must-say (format nil "(%rpi-gc-bitmap-init #x~8,'0X #x~8,'0X #x~X #x~8,'0X)"
                        bm-obj bm-cons bm-bytes bm-base)
                "the bitmaps' places, size and page_base")
      ;; the JIT arena, the thread arena, region 0: in order, not overlapping
      (unless (and (= (modus.mvm::%jit-exec-lo) jit-lo) (= (modus.mvm::%jit-exec-hi) jit-hi)
                   (< jit-bump jit-lo) (= jit-lo bm-base))
        (error "BUILD-TIME ASSERT: translate-aarch64's JIT arena [~X, ~X) bump ~X is not ~
                the map's [~X, ~X) at the bitmaps' base ~X."
               (modus.mvm::%jit-exec-lo) (modus.mvm::%jit-exec-hi) jit-bump jit-lo jit-hi bm-base))
      (when (> jit-hi arena)
        (error "BUILD-TIME ASSERT: the JIT arena ends ~X past the thread arena ~X." jit-hi arena))
      (when (> arena-end window)
        (error "BUILD-TIME ASSERT: the thread arena ends ~X past the runtime window ~X."
               arena-end window))
      (when cl-user::*rpi-threads-p*
        (must-say (format nil "(defun %bt-arena () #x~8,'0X)" arena) "the thread arena"))
      (when (< heap-base net-hi)
        (error "BUILD-TIME ASSERT: the heap base ~X is below the end ~X of the I/O block."
               heap-base net-hi))
      (when (/= (- heap-mid heap-base) (- heap-end heap-mid))
        (error "BUILD-TIME ASSERT: the semispaces [~X, ~X) and [~X, ~X) differ in size."
               heap-base heap-mid heap-mid heap-end))
      (when (> heap-end min-board-ram)
        (error "BUILD-TIME ASSERT: the heap ends ~X past ~X, the RAM a Pi Zero 2 W's ARM ~
                sees at gpu_mem=64." heap-end min-board-ram))
      ;; region 0's geometry is the board's (%RPI-HEAP-END of the mailbox's answer):
      ;; the base and stack are literals, the smallest board's end is the floor and
      ;; the bitmaps' end the cap, and the limit is raised by the translator's guard
      (must-say (format nil "(%gc-init #x~8,'0X size #x~8,'0X)" heap-base stack-top)
                "region 0's base and stack")
      (must-say (format nil "(max #x~8,'0X " heap-end) "the smallest board's heap end")
      (must-say (format nil "(min top #x~8,'0X)" bm-end) "the heap's cap, the bitmaps' end")
      (must-say (format nil "(set-alloc-limit (- (+ #x~8,'0X (ash size -1)) #x~X))"
                        heap-base modus.mvm::*aarch64-gc-limit-guard*)
                "the raised limit, with the translator's guard")
      ;; the saved core is read from the upper semispace while the lower one fills
      (unless (and (>= core-addr heap-mid) (< core-addr heap-end))
        (error "BUILD-TIME ASSERT: the core load address ~X is not in the upper semispace ~
                [~X, ~X), where a restore can read it while it writes the lower one."
               core-addr heap-mid heap-end))
      (must-say (format nil "(defun %core-addr () #x~8,'0X)" core-addr) "the core's address")
      (when (> heap-end periph-base)
        (error "BUILD-TIME ASSERT: heap end ~X is inside the BCM2837 ~
                peripheral window at ~X." heap-end periph-base))
      (format t "~%Pi memory map (identity-mapped DRAM; boot-rpi-cl.lisp):~%")
      (format t "  image      ~8,'0X .. ~8,'0X  (~,2F MB)~%"
              image-va-start image-va-end (/ image-bytes 1024.0 1024.0))
      (format t "  static     ~8,'0X .. ~8,'0X  (%STATIC-REGION)~%" static-lo static-hi)
      (format t "  board      ~8,'0X .. ~8,'0X  (%RPI-BOARD-RAM)~%" board-lo board-hi)
      (format t "  stack top  ~8,'0X            (grows down, ~,1F MB clear of image)~%"
              stack-top (/ (- stack-va-lo image-va-end) 1024.0 1024.0))
      (format t "  gc bitmaps ~8,'0X .. ~8,'0X  (#160 object-start + cons-kind, cover ~8,'0X..~8,'0X)~%"
              bm-obj (+ bm-cons bm-bytes) bm-base bm-end)
      (format t "  JIT arena  ~8,'0X .. ~8,'0X~%" jit-lo jit-hi)
      (format t "  threads    ~8,'0X .. ~8,'0X  (core heaps)~%" arena arena-end)
      (format t "  scheduler, SSH, scratch  ~8,'0X .. ~8,'0X~%" #x10900000 high-small-hi)
      (format t "  net/DMA    ~8,'0X .. ~8,'0X  (Device window, rings, the I/O core)~%" net-lo net-hi)
      (format t "  heap       ~8,'0X .. RAM top - 4 MB, capped at ~8,'0X (smallest board: ..~8,'0X, 2 x ~D MB, midpoint ~8,'0X); core loads at ~8,'0X~%"
              heap-base bm-end
              heap-end (floor (- heap-mid heap-base) (* 1024 1024)) heap-mid core-addr)
      (format t "  periph     ~8,'0X ..            (PL011 UART0 at 3F201000)~%" periph-base)
      ;; The limit guard must exceed every allocation that is NOT checked
      ;; against its own size (FUSE-GC-CHECKS census).
      (format t "  gc-check census: ~D variable-size allocation~:P without a size-aware check~%"
              modus.mvm::*gc-check-unsized-var-allocs*))))

(format t "~%Compiling bare-metal ~A CL REPL image (~D chars)...~%"
        (cond (cl-user::*cl-repl-virt-p* "AArch64 QEMU-virt")
              (cl-user::*cl-repl-x64-p* "x86-64 QEMU-pc")
              (t "RPi"))
        (length cl-user::*full-source*))

;;; DIVERGENCE 8 — BUILD-IMAGE :TARGET and the default output path.
;;; MODUS_CL_REPL_OUT overrides either one.
;; DDC: CONSTANTS FORWARD BLOCK.  The MVM compiler folds a +constant+ reference
;; only if its DEFCONSTANT appeared EARLIER in the source stream; a use before
;; the definition compiles as a global-variable read (NIL at runtime).  Under
;; SBCL every constant is already known from the HOST image (lib/load-mvm), so
;; the host build never sees the problem — but the in-image compiler
;; (`modus-sh --compile-uefi`) does: 142 constants (+OP-*+ used in a table before
;; mvm.lisp, +GC-REGION-0-BASE+ used in gc.lisp before compiler.lisp) came out
;; as implicit globals and the two compilers disagreed.  So prepend every
;; integer-literal DEFCONSTANT found in the text.  DEFCONSTANT emits no code, so
;; the SBCL artifact must be byte-identical with this block (verified by
;; test/run-uefi-ddc.sh's md5 of the SBCL image before/after).
(defun %ddc-in-mvm-package-p (text p)
  "NIL when position P of TEXT is in a baked TRANSLATOR's package (MODUS.MVM.<arch>,
   by the nearest (in-package ...) before it).  The forward block hoists into
   MODUS.MVM, so the i386 translator's constants -- baked under MODUS_I386_JIT=1 --
   came out defined twice (GLOBAL-COLLISION +I386-EAX+ in MODUS.MVM.I386 and
   MODUS-INT).  Every other package hoists as it always did."
  (let ((ip (search "(in-package " text :from-end t :end2 p)))
    (or (null ip)
        (let* ((end (position #\) text :start ip))
               (name (string-downcase (string-trim " :#'" (subseq text (+ ip 12) end)))))
          (not (and (> (length name) 10) (string= "modus.mvm." name :end2 10)))))))

(defun %image-fixnum-max ()
  "MOST-POSITIVE-FIXNUM in the image, +FIXNUM-MAX+ of its target: 2^30-1 on the
   32-bit ones, as *CLI-ARCH-IO-SCRATCH-SOURCE*'s boot SETQ says, else 2^62-1.
   (It was 2^29-1 there, half the range: 2^29 was a FIXNUM above it.)"
  (if cl-user::*cl-repl-32-p* 1073741823 4611686018427387903))

(defun %ddc-constants-forward-block (text)
  (let ((out (make-string-output-stream)) (n 0) (pos 0))
    (format out "(in-package :modus.mvm)~%;; DDC constants forward block (auto)~%")
    ;; CL's own limits: the HOST folds these as SBCL constants (whose values
    ;; happen to equal Modus's 62-bit fixnum range); in-image they read as
    ;; implicit globals (NIL).  The toplevel DEFCONSTANT clause only records
    ;; them in *constants* and never redefines a host constant.  THE TARGET'S
    ;; limits, not SBCL's: on a 30-bit image the 62-bit value is a BIGNUM, and
    ;; image code that seeded a declared-fixnum MIN/MAX with it (glass's station
    ;; clock, %SC-POLYGON) compared bignum pointers as fixnums.
    (format out "(defconstant most-positive-fixnum ~D)~%" (%image-fixnum-max))
    (format out "(defconstant most-negative-fixnum ~D)~%" (- -1 (%image-fixnum-max)))
    (incf n 2)
    (loop
      (let ((p (search "(defconstant +" text :start2 pos)))
        (unless p (return))
        (let* ((close (position #\) text :start p))
               (form (and close (subseq text p (1+ close)))))
          ;; only the simple shape "(defconstant +NAME+ <integer>)" on one line
          (when (and form (not (find #\Newline form)) (%ddc-in-mvm-package-p text p))
            (let* ((sp1 (position #\Space form :start 13))
                   (name (and sp1 (subseq form 13 sp1)))
                   (rest (and sp1 (string-trim " " (subseq form (1+ sp1) (1- (length form)))))))
              (when (and name rest (plusp (length rest))
                         (every (lambda (c) (or (digit-char-p c) (find c "#xXabcdefABCDEF-"))) rest)
                         (or (digit-char-p (char rest 0)) (char= (char rest 0) #\#) (char= (char rest 0) #\-)))
                (format out "(defconstant ~A ~A)~%" name rest)
                (incf n))))
          (setq pos (if close (1+ close) (1+ p))))))
    (format t "~&;; DDC: constants forward block: ~D defconstants (most-positive-fixnum ~D)~%"
            n (%image-fixnum-max))
    (concatenate 'string (get-output-stream-string out) text)))
(setq cl-user::*full-source*
      (modus.mvm::%build-package-scoped-source (%ddc-constants-forward-block cl-user::*full-source*)))

;; DDC: MODUS_DDC_DUMP_SOURCE=path writes the EXACT text build-image is about
;; to compile AND still builds, so `modus-sh --compile-uefi path OUT` can
;; reproduce this image from inside Modus (test/run-uefi-ddc.sh compares the
;; bytes).  Not build-cli-common's MODUS_DUMP_FULL_SOURCE: that one exits
;; before this file appends its own arms, so its text is not what we compile.
(let ((p (sb-ext:posix-getenv "MODUS_DDC_DUMP_SOURCE")))
  (when (and p (plusp (length p)))
    ;; the configuration record, finalized HERE so the dump and this build's own
    ;; BUILD-IMAGE compile the same text (the wrapper finds no placeholder after)
    (setq cl-user::*full-source*
          (modus.image-config:finalize-image-configuration
           cl-user::*full-source*
           (cond (cl-user::*cl-repl-virt-p* :fixpoint) (cl-user::*cl-repl-uefi-p* :uefi-x64-cl)
                 (cl-user::*cl-repl-x64-p* :x86-64) (cl-user::*cl-repl-i386-p* :i386)
                 (cl-user::*cl-repl-arm32-p* :armv7-cl)
                 (cl-user::*cl-repl-ppcmac-p* :ppcmac-cl)
                 (cl-user::*cl-repl-mac68k-p* :mac68k) (t :rpi))))
    (with-open-file (o p :direction :output :if-exists :supersede)
      (write-string cl-user::*full-source* o))
    (format t "~&;; DDC: full source text (~D chars) written to ~A~%"
            (length cl-user::*full-source*) p)))
(let ((image (build-image :target (cond (cl-user::*cl-repl-virt-p* :fixpoint)
                                        (cl-user::*cl-repl-uefi-p* :uefi-x64-cl)
                                        (cl-user::*cl-repl-x64-p* :x86-64)
                                        (cl-user::*cl-repl-i386-p* :i386-cl)
                                        (cl-user::*cl-repl-arm32-p* :armv7-cl)
                                        (cl-user::*cl-repl-ppcmac-p* :ppcmac-cl)
                                        (cl-user::*cl-repl-mac68k-p* :mac68k)
                                        (t :rpi))
                          :source-text cl-user::*full-source*)))
  (let ((path (or (sb-ext:posix-getenv "MODUS_CL_REPL_OUT")
                  (cond (cl-user::*cl-repl-virt-p* "/tmp/modus-aarch64-cl-repl.bin")
                        (cl-user::*cl-repl-uefi-p* "/tmp/modus-uefi-cl.efi")
                        (cl-user::*cl-repl-x64-p* "/tmp/modus-x64-cl-repl.bin")
                        (cl-user::*cl-repl-i386-p* "/tmp/modus-i386-cl-repl.bin")
                        (cl-user::*cl-repl-arm32-p* "/tmp/modus-arm32-cl-repl.bin")
                        (cl-user::*cl-repl-ppcmac-p* "/tmp/modus-ppcmac.elf")
                        (cl-user::*cl-repl-mac68k-p* "/tmp/modus-mac68k-cl-repl.bin")
                        (t "/tmp/piboot/kernel8.img")))))
    (ensure-directories-exist path)
    (with-open-file (out path :direction :output
                              :element-type '(unsigned-byte 8)
                              :if-exists :supersede)
      (write-sequence (kernel-image-image-bytes image) out))
    (format t "~%Wrote ~D bytes to ~A~%"
            (length (kernel-image-image-bytes image)) path)
    ;; arm32: the entry stub places the heap after the image: word 1 is its length
    (when cl-user::*cl-repl-arm32-p*
      (format t "~&;; arm32: image end VA #x~X~%"
              (funcall (intern "ARM32-CL-PATCH-IMAGE-SIZE" "MODUS.MVM") path))
      ;; the boot-only tail's VAs, for scripts/arm32-core.py
      (let ((tail (symbol-value (intern "*ARM32-BOOT-TAIL*" "MODUS.MVM")))
            (tail-file (concatenate 'string (namestring path) ".tail")))
        (if (and tail (cdr tail))
            (let ((base (+ #x10000 (or (kernel-image-native-image-offset image) 0))))
              (with-open-file (o tail-file :direction :output :if-exists :supersede)
                (format o "~D ~D~%" (+ base (car tail)) (+ base (cdr tail))))
              (format t "~&;; arm32 boot-only tail: #x~X..#x~X (~D bytes) -> ~A~%"
                      (+ base (car tail)) (+ base (cdr tail)) (- (cdr tail) (car tail)) tail-file))
            (when (probe-file tail-file) (delete-file tail-file)))))
    ;; i386: the entry stub places its page tables after the image, which it
    ;; finds through its own Multiboot header's load_end_addr
    (when cl-user::*cl-repl-i386-p*
      (format t "~&;; i386: load_end_addr = #x~X~%"
              (funcall (intern "I386-CL-PATCH-LOAD-END" "MODUS.MVM") path))
      ;; the boot-only tail's addresses, for scripts/dos386-core.py
      (let ((tail (symbol-value (intern "*I386-BOOT-TAIL*" "MODUS.MVM.I386")))
            (tail-file (concatenate 'string (namestring path) ".tail")))
        (if (and tail (cdr tail))
            (let ((base (+ #x100000 (or (kernel-image-native-image-offset image) 0))))
              (with-open-file (o tail-file :direction :output :if-exists :supersede)
                (format o "~D ~D~%" (+ base (car tail)) (+ base (cdr tail))))
              (format t "~&;; i386 boot-only tail: #x~X..#x~X (~D bytes) -> ~A~%"
                      (+ base (car tail)) (+ base (cdr tail)) (- (cdr tail) (car tail)) tail-file))
            (when (probe-file tail-file) (delete-file tail-file))))
      ;; the code a restored image may demand-page: native byte 0 to the tail
      (let ((base (+ #x100000 (or (kernel-image-native-image-offset image) 0)))
            (tail (symbol-value (intern "*I386-BOOT-TAIL*" "MODUS.MVM.I386"))))
        (with-open-file (o (concatenate 'string (namestring path) ".paged")
                           :direction :output :if-exists :supersede)
          (format o "~D ~D~%" base
                  (+ base (if tail (car tail)
                              (length (kernel-image-native-code image))))))))
    (let ((n (length modus.mvm::*redefinition-log*)))
      (when (> n 0)
        (format t "~%REDEFINITIONS: ~D total (grep the build log for \"NOTE: redefining\")~%" n)))

    ;; ------------------------------------------------------------------
    ;; DIVERGENCE 9 — BUILD-TIME MEMORY-MAP ASSERTS.
    ;;
    ;; The VAs are the same on both platforms, but what BOUNDS them is not: the
    ;; Pi is capped by the BCM2837 peripheral window at 0x3F000000 and by the
    ;; 496 MB a Pi Zero 2 W actually gives the ARM, while QEMU virt is capped by
    ;; the fixpoint page tables and by -m 512.  Two assert blocks, therefore.
    ;; ------------------------------------------------------------------
    (cond
      ;; ---- i386 (QEMU pc, multiboot) ----------------------------------
      ;; The bound here is not a guess: the FIRST i386 CL image built (37 MB at
      ;; load address 1 MB, so 1..38 MB) had the default stack top at 4 MB and
      ;; cons base at 8 MB, i.e. BOTH inside itself.  It printed its banner over
      ;; COM1 and died before reaching the REPL.  That is a build-time fact and
      ;; belongs in a build-time assert, not in a boot log.
      (cl-user::*cl-repl-i386-p*
       ;; The stub builds the map at boot from the RAM it is given
       ;; (boot/boot-i386-cl.lisp); the image itself must end below the low
       ;; block it identity-maps under.
       (let ((image-end (+ #x100000 (length (kernel-image-image-bytes image)))))
         (format t "~&;; i386 map: image ~,1F MB (1 MB .. ~,1F MB); the rest is paged at boot~%"
                 (/ (length (kernel-image-image-bytes image)) 1048576.0) (/ image-end 1048576.0))
         (when (> image-end #x10000000)
           (error "i386 layout: the image (to #x~X) reaches the fixed block at #x10000000"
                  image-end))))
      (cl-user::*cl-repl-x64-p* (%x64-memory-map-asserts image))
      ;; ---- the 68k Mac (boot-mac68k.lisp's map) ------------------------
      ;; The image loads at #x0D000000 and must end below the stack's floor;
      ;; the stack grows down from +MAC68K-STACK-TOP+.
      (cl-user::*cl-repl-mac68k-p*
       (let ((gaps (symbol-value (intern "*68K-UNIMPL-OPCODES*" "MODUS.MVM"))))
         (format t "~&;; mac68k TRANSLATOR GAPS (ILLEGAL if run): ~{#x~X~^ ~}~%"
                 (sort (copy-list gaps) #'<)))
       (let* ((load (symbol-value (intern "+MAC68K-LOAD-ADDR+" "MODUS.MVM")))
              ;; a paged image: only the part before its stream section is in RAM
              (tail (symbol-value (intern "*68K-TAIL-MOVE*" "MODUS.MVM")))
              (end (+ load (if (and tail (cddr tail)) (cddr tail)
                               (length (kernel-image-image-bytes image)))))
              (top (symbol-value (intern "+MAC68K-STACK-TOP+" "MODUS.MVM"))))
         (format t "~&;; mac68k map: image #x~X .. #x~X (~,1F MB), stack top #x~X, ~
                    region #x~X~%"
                 load end (/ (- end load) 1048576.0) top
                 (symbol-value (intern "+MAC68K-REGION+" "MODUS.MVM")))
         (when (boundp 'cl-user::*conv-value-hits*)
           (format t "~&;; mac68k CONV VALUE AUDIT: ~D functions load a virtual low-block ~
                      literal~%" (hash-table-count cl-user::*conv-value-hits*))
           (maphash (lambda (fn vals)
                      (format t ";;   ~A~{ #x~X~}~%" fn (remove-duplicates vals)))
                    cl-user::*conv-value-hits*))
         (let ((static-lo (getf (cdr (assoc (symbol-value (intern "*MAC68K-MACHINE*" "MODUS.MVM"))
                                            (symbol-value (intern "*MAC68K-LAYOUTS*" "MODUS.MVM"))))
                                :static-lo)))
           ;; MODUS_MAC68K_SHIFT moves the whole map
           (when static-lo
             (incf static-lo (symbol-value (intern "*MAC68K-SHIFT*" "MODUS.MVM"))))
           (if static-lo
               ;; mac68k-core.lisp lays the static heap over the INIT-ONLY TEXT
               ;; (cross.lisp *POOL-INIT-ONLY*: literals only boot reads, after a
               ;; "modusINI" marker, last in the resident image), wherever it
               ;; starts -- so what must stay under the layout's static area is
               ;; the image up to that marker, not its end
               (let* ((bytes (kernel-image-image-bytes image))
                      (k (search (map '(vector (unsigned-byte 8)) #'char-code "modusINI")
                                 bytes :end2 (min (length bytes) (- end load))))
                      (live-end (if k (+ load k) end)))
                 (format t "~&;; mac68k: resident image ends at #x~X~@[ (live to #x~X, init-only text ~
                            after it)~], ~:[OVER~;under~] the static area's #x~X by ~D bytes~%"
                         end (and k live-end) (<= live-end static-lo) static-lo
                         (abs (- static-lo live-end)))
                 ;; no core can be made of it (mac68k-core.lisp refuses): say so here, where
                 ;; the build matrix sees it
                 (when (> live-end static-lo)
                   (error "mac68k layout: the image's live part ends at #x~X, over the static heap ~
                           at #x~X" live-end static-lo)))
               (when (> (+ end #x200000) top)
                 (error "mac68k layout: the image ends at #x~X, within 2 MB of the stack top ~
                         #x~X." end top))))))
      ;; ---- the PowerPC Mac (boot-ppcmac.lisp's map) --------------------
      ;; The image runs at #x10000 and grows up; the stack grows DOWN from
      ;; +PPCMAC-STACK-TOP+; Open Firmware loads the file at #x04000000.
      (cl-user::*cl-repl-ppcmac-p*
       (let ((gaps (symbol-value (intern "*PPC-UNIMPL-OPCODES*" "MODUS.MVM"))))
         (if gaps
             (format t "~&;; *** ppcmac TRANSLATOR GAPS (TW if run): ~{#x~X~^ ~} ***~%"
                     (sort (copy-list gaps) #'<))
             (format t "~&;; ppcmac: no unimplemented opcodes or traps.~%")))
       (let* ((image-end (+ (symbol-value (intern "+PPCMAC-LOAD-ADDR+" "MODUS.MVM"))
                            (length (kernel-image-image-bytes image))))
              (stack-top (symbol-value (intern "+PPCMAC-STACK-TOP+" "MODUS.MVM"))))
         (format t "~&;; ppcmac map: image #x10000 .. #x~X (~,1F MB), stack top #x~X, ~
                   heap #x10000000..~%"
                 image-end (/ image-end 1048576.0) stack-top)
         ;; with its BSS (1 MB), below the native tier's code area at #x02F00000
         (when (> (+ image-end #x100000) #x02F00000)
           (error "ppcmac layout: the image and its BSS end past #x~X, the native ~
                   tier's code area at #x02F00000." (+ image-end #x100000)))
         ;; a net build carries the cooperative threads, whose stacks start at
         ;; #x02360000 (net/ppcmac-threads.lisp %CO-STACK-LOW): the image ends below
         (when (and cl-user::*net-build-p* (> (+ image-end #x100000) #x02360000))
           (error "ppcmac layout: the image and its BSS end past #x~X, the first ~
                   thread stack at #x02360000 (net/ppcmac-threads.lisp)."
                  (+ image-end #x100000))))
       ;; the first stage, beside the image: OUT.boot (boot-ppcmac.lisp)
       (let ((boot (concatenate 'string path ".boot"))
             (elf (funcall (intern "PPCMAC-LOADER-ELF" "MODUS.MVM"))))
         (with-open-file (o boot :direction :output :element-type '(unsigned-byte 8)
                                 :if-exists :supersede)
           (write-sequence elf o))
         (format t "~&;; ppcmac first stage: ~A (~D bytes)~%" boot (length elf))
         ;; MODUS_PPCMAC_DEFAULT: one more, OUT.handover, that leaves the Mac to that boot-device
         (let ((to (sb-ext:posix-getenv "MODUS_PPCMAC_DEFAULT")))
           (when (and to (plusp (length to)))
             (let ((elf (progv (list (intern "*PPCMAC-LOADER-DEFAULT*" "MODUS.MVM")) (list to)
                          (funcall (intern "PPCMAC-LOADER-ELF" "MODUS.MVM")))))
               (with-open-file (o (concatenate 'string path ".handover") :direction :output :element-type '(unsigned-byte 8)
                                                                         :if-exists :supersede)
                 (write-sequence elf o))
               (format t "~&;; ppcmac first stage for a hand-over to ~A~%" to))))))
      ;; ---- ARMv7 QEMU virt (boot-arm32-cl.lisp's map) -----------------
      ;; The image runs at VA #x10000 and grows up; the stack grows DOWN from
      ;; +ARM32-CL-STACK-TOP+ (pages the stub maps from the RAM it finds).
      (cl-user::*cl-repl-arm32-p*
       (let ((gaps (symbol-value (intern "*ARM32-UNIMPL-OPCODES*" "MODUS.MVM"))))
         (if gaps
             (format t "~&;; *** arm32 TRANSLATOR GAPS (bare SWI, no handler): ~{#x~X~^ ~} ***~%"
                     (sort (copy-list gaps) #'<))
             (format t "~&;; arm32: no unimplemented opcodes or traps.~%")))
       (let* ((image-end (+ (symbol-value (intern "+ARM32-CL-LOAD-VA+" "MODUS.MVM"))
                            (length (kernel-image-image-bytes image))))
              (stack-top (symbol-value (intern "+ARM32-CL-STACK-TOP+" "MODUS.MVM"))))
         (format t "~&;; arm32 map: image VA #x10000 .. #x~X (~,1F MB), stack top #x~X, ~
                   heap #x10000000.. sized to the RAM at boot~%"
                 image-end (/ image-end 1048576.0) stack-top)
         (let ((area (symbol-value (intern "*ARM32-NATIVE-AREA*" "MODUS.MVM"))))
           (when (and (symbol-value (intern "*ARM32-NATIVE-TIER*" "MODUS.MVM"))
                      (> image-end (first area)))
             (error "arm32 layout: the image ends at #x~X, past the start of the native ~
                     tier's code area #x~X; its code would overwrite the image (move the ~
                     board's :JIT-AREA up)." image-end (first area))))
         (when (> (+ image-end #x1000000) stack-top)
           (error "arm32 layout: the image ends at #x~X, within 16 MB of the stack ~
                   top #x~X; the stack would grow into native code." image-end stack-top)))
       ;; the Palm's second stage, beside the image: OUT.loader (boot-arm32-palm-loader.lisp)
       (when (eq (symbol-value (intern "*ARM32-CL-BOARD*" "MODUS.MVM")) :palmte2)
         (let ((loader (concatenate 'string (namestring path) ".loader"))
               (bytes (funcall (intern "PALMTE2-SD-LOADER-BYTES" "MODUS.MVM"))))
           (with-open-file (o loader :direction :output :element-type '(unsigned-byte 8)
                                     :if-exists :supersede)
             (write-sequence (coerce bytes '(vector (unsigned-byte 8))) o))
           (format t "~&;; palmte2 second stage: ~A (~D bytes; Cocoboot's kernel, MODUS.BIN on ~
                      the card's root)~%" loader (length bytes))
           ;; ... and the Palm OS application that starts it without Cocoboot: OUT.prc, and its
           ;; ARM part under QEMU: OUT.prc-test (boot-arm32-palm-prc.lisp)
           (let* ((arm (funcall (intern "PALMTE2-PRC-ARM-BYTES" "MODUS.MVM") bytes))
                  (files (list (cons ".prc" (funcall (intern "PALMTE2-PRC-BYTES" "MODUS.MVM") arm))
                               (cons ".prc-test"
                                     (funcall (intern "PALMTE2-PRC-HARNESS-BYTES" "MODUS.MVM") arm)))))
             (loop for (suffix . data) in files
                   do (with-open-file (o (concatenate 'string (namestring path) suffix)
                                         :direction :output :element-type '(unsigned-byte 8)
                                         :if-exists :supersede)
                        (write-sequence (coerce data '(vector (unsigned-byte 8))) o)))
             (format t "~&;; palmte2 application: ~A.prc (~D bytes; install it with a HotSync)~%"
                     (namestring path) (length (cdr (first files))))))))
      (cl-user::*cl-repl-virt-p*
        ;; ---- QEMU virt (fixpoint MMU) ----------------------------------
        ;; Image loads at VA 0x80000 and grows UP; the stack grows DOWN from
        ;; +TDK-STACK-VA+ (0x08000000) and the Cheney heap starts at 0x09000000.
        ;; If the image reaches the stack, pushes shred native code through the
        ;; shared mapping (commit 8bcacc8's layout-fragility class).
        (let* ((image-bytes (length (kernel-image-image-bytes image)))
               (image-va-start #x80000)
               (image-va-end   (+ image-va-start image-bytes))
               (stack-top      (or (and (boundp 'modus.mvm::+tdk-stack-va+)
                                        (symbol-value 'modus.mvm::+tdk-stack-va+))
                                   #x08000000))
               (stack-headroom (* 8 1024 1024))
               (stack-va-lo    (- stack-top stack-headroom))
               (heap-base      #x09000000)
               (heap-end       #x10000000)
               (objmap-lo      #x05000000)
               (consmap-lo     #x05100000)
               (map-bytes      #xE0000)
               (maps-hi        (+ consmap-lo map-bytes)))
          (when (>= image-va-end stack-va-lo)
            (error "BUILD-TIME ASSERT: image [~X..~X] (~,1F MB) reaches the stack ~
                    region [~X..~X].  Stack pushes would overwrite native code."
                   image-va-start image-va-end (/ image-bytes 1024.0 1024.0)
                   stack-va-lo stack-top))
          (when (>= image-va-end heap-base)
            (error "BUILD-TIME ASSERT: image end ~X reached the heap base ~X."
                   image-va-end heap-base))
          ;; #160 bitmaps — same addresses as the Pi, and here they must ALSO
          ;; stay under VA 0x10000000, because L2[128..511] map everything above
          ;; that as identity DEVICE memory (PCI MMIO), not DRAM.
          (when (< objmap-lo image-va-end)
            (error "BUILD-TIME ASSERT: #160 object-start bitmap at ~X is inside ~
                    the image (ends ~X)." objmap-lo image-va-end))
          (when (>= maps-hi stack-va-lo)
            (error "BUILD-TIME ASSERT: #160 bitmaps end ~X reach the stack low ~
                    water ~X." maps-hi stack-va-lo))
          (when (>= maps-hi #x10000000)
            (error "BUILD-TIME ASSERT: #160 bitmaps end ~X is at/above ~X, where ~
                    the fixpoint page tables switch from DRAM to identity ~
                    DEVICE memory (PCI MMIO)." maps-hi #x10000000))
          (format t "~%QEMU virt memory map (fixpoint MMU, VA 0-0FFFFFFF -> PA +40000000):~%")
          (format t "  image      ~8,'0X .. ~8,'0X  (~,2F MB)~%"
                  image-va-start image-va-end (/ image-bytes 1024.0 1024.0))
          (format t "  gc bitmaps ~8,'0X .. ~8,'0X  (#160 object-start + cons-kind)~%"
                  objmap-lo maps-hi)
          (format t "  stack top  ~8,'0X            (grows down, ~,1F MB clear of image)~%"
                  stack-top (/ (- stack-va-lo image-va-end) 1024.0 1024.0))
          (format t "  heap       ~8,'0X .. ~8,'0X  (112 MB, midpoint ~8,'0X)~%"
                  heap-base heap-end #x0C800000)
          (format t "  metadata   10000000 .. 10200000  (-> PA 50000000, L2[128])~%")
          ;; The E1000 DMA/state block (net/arch-aarch64-cl.lisp) is PA-IDENTITY
          ;; at 0x502xxxxx: above the metadata's PA 0x50000000-0x50200000 and
          ;; below the 0x60000000 end of QEMU virt's -m 512 DRAM.  Getting this
          ;; wrong is not a hang, it is silent heap corruption — the 2026-07-11
          ;; relocation to 0x49000000 aliased the Cheney heap's own PA and sent
          ;; the reader into an infinite bucket walk.
          (when cl-user::*net-build-p*
            (let ((net-lo   #x50200000)
                  (net-hi   #x50313000)
                  (meta-end #x50200000)
                  (dram-end #x60000000))
              (when (< net-lo meta-end)
                (error "BUILD-TIME ASSERT: E1000 DMA base ~X is inside the runtime ~
                        metadata's PA window (ends ~X)." net-lo meta-end))
              (when (>= net-hi dram-end)
                (error "BUILD-TIME ASSERT: E1000 region end ~X is at/above ~X, the ~
                        end of QEMU virt -m 512 DRAM." net-hi dram-end))
              (format t "  net/DMA    ~8,'0X .. ~8,'0X  (PA-identity, E1000 rings + state)~%"
                      net-lo net-hi)))))
        ;; ---- Raspberry Pi 3B / Zero 2 W --------------------------------
      (t (%rpi-memory-map-asserts image)))
    (format t "~%Run: ~A~%"
            (cond
              (cl-user::*cl-repl-mac68k-p*
                (format nil "sbcl --script scripts/mac68k-disk.lisp ~A DISK, then Basilisk II with it (serial port A is the console)" path))
              (cl-user::*cl-repl-ppcmac-p*
                (format nil "sbcl --script scripts/ppcmac-disk.lisp ~A DISK, then qemu-system-ppc -M mac99 -m 1024 -nographic -drive file=DISK,format=raw,media=disk (the console is serial port A)" path))
              (cl-user::*cl-repl-arm32-p*
                (if (funcall (intern "ARM32-CL-V7-P" "MODUS.MVM"))
                    (format nil "qemu-system-arm -M virt,highmem=off -cpu cortex-a15 -m 1024 -kernel ~A -display none -serial stdio -no-reboot" path)
                    (format nil "qemu-system-arm -M versatilepb -cpu arm926 -m 256 -kernel ~A -display none -serial stdio -no-reboot" path)))
              (cl-user::*cl-repl-x64-p*
                (format nil "qemu-system-x86_64 -m 512 -kernel ~A -display none -serial stdio -no-reboot~A"
                        path
                        (if cl-user::*net-build-p*
                            " -device e1000,netdev=net0 -netdev user,id=net0"
                            "")))
              (cl-user::*cl-repl-virt-p*
                (format nil "qemu-system-aarch64 -machine virt -cpu cortex-a57 -m 512 -kernel ~A -nographic -no-reboot~A"
                        path
                        (if cl-user::*net-build-p*
                            " -device e1000,netdev=net0,romfile=,rombar=0 -netdev user,id=net0"
                            "")))
              (t (format nil "qemu-system-aarch64 -M raspi3b -kernel ~A -serial stdio -serial null -display none -no-reboot~A"
                        path
                        (if cl-user::*net-build-p*
                            " -device usb-net,netdev=net0 -netdev user,id=net0"
                            "")))))))
