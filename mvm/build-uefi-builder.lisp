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
;;;;     behind cl-fileio's *CAB-CALL* seam, filled from one ustar archive the UEFI
;;;;     stub reads from the boot volume (\CORE.BIN for now) before ExitBootServices;
;;;;   - at boot, before the REPL, that archive's /build/main.lisp is LOADed: the
;;;;     archive says what to build (the source tree, the knobs, the build script),
;;;;     the image only how.
;;;;
;;;; Memory: two ~1.18 GB semispaces from 0x10000000 to 0xA8000000, the stack and the
;;;; archive at 0xB4000000, the JIT arena at 0x06000000 (build-cl-repl-common
;;;; %X64-CORE-ADDR); the machine needs QEMU -M pc -m 3500M (all RAM below 4 GB).
;;;;
;;;;   sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp
;;;;   MODUS_CL_REPL_OUT  output path (default /tmp/modus-uefi-builder.efi)
;;;; Run: scripts/run-uefi-builder.sh (QEMU + OVMF, the archive as \CORE.BIN).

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
(require :sb-posix)
;; the RAM file system and the autorun, baked (build-cli-common %EXTRA-SOURCE-TEXT)
(funcall (find-symbol "SETENV" "SB-POSIX") "MODUS_EXTRA_SOURCE"
         (namestring (merge-pathnames "../lib/bare-build-host.lisp"
                                      (directory-namestring (truename *load-truename*))))
         1)
(unless (sb-ext:posix-getenv "MODUS_CL_REPL_OUT")
  (funcall (find-symbol "SETENV" "SB-POSIX") "MODUS_CL_REPL_OUT" "/tmp/modus-uefi-builder.efi" 1))
(load (merge-pathnames "build-uefi-cl-repl.lisp"
                       (directory-namestring (truename *load-truename*))))
