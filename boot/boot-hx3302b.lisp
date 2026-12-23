;;;; boot-hx3302b.lisp - bare-metal entry for the HX-Tech HX3302B (OpenRISC)
;;;;
;;;; The HX3302B is the SoC in a cheap 1080p dash cam: an OpenRISC 1000 core
;;;; running LITTLE-ENDIAN with no branch delay slot, 64 KiB of SRAM at 0,
;;;; 2 MiB of RAM at #x02000000 and SPI NOR flash mapped at #x06000000.  Code
;;;; comes from the RV32 translator in its OpenRISC mode (mvm/translate-or1k.lisp).
;;;;
;;;; This image is RAW, loaded at the start of RAM: by QEMU's `-M hx3302b
;;;; -kernel' (github.com/ynniv/qemu-hx330x) today, and by the chip's boot ROM
;;;; from the flash header's RAM-image fields on hardware.
;;;;
;;;; THE 2 MiB, as this image uses it:
;;;;   #x02000000  the image (code, constant pool, tables) -- under 1 MiB
;;;;   #x02100000  heap: VA starts here, VL is #x021A0000 (no collector yet;
;;;;               an allocation past VL takes the bare GC trap, an l.sys)
;;;;   #x021A0000  .. #x021C0000  stack, growing down from #x021C0000
;;;;   #x021E0000  convention slots (nargs, cenv, mv-count, jmpbuf, handler
;;;;               stack), +HX-GLOBALS-BASE+ in translate-or1k.lisp
;;;;   #x021F0000  free: the arch ladder's answer and magic words live here

(in-package :modus.mvm)

(defconstant +hx-load-addr+    #x02000000)
(defconstant +hx-heap-start+   #x02100000)
(defconstant +hx-heap-limit+   #x021A0000)
(defconstant +hx-stack-top+    #x021C0000)

(defun emit-hx3302b-entry (mbuf)
  "Entry stub: clear r0, set the stack and the MVM allocation registers, then
   fall through to cross.lisp's jump to kernel-main."
  ;; r0 IS NOT HARDWIRED on OpenRISC, merely zero by convention, and every
  ;; translated instruction reads it as zero.  `l.movhi r0, 0' before anything.
  (dolist (b '(#x00 #x00 #x00 #x18)) (mvm-emit-byte mbuf b))
  (let ((buf (make-rv-buffer)))
    (rv-emit-li buf +rv-sp+ +hx-stack-top+)
    (rv-emit-mv buf +rv-fp+ +rv-sp+)
    (rv-emit-li buf +rv-s8+ +hx-heap-start+)     ; VA
    (rv-emit-li buf +rv-s9+ +hx-heap-limit+)     ; VL
    (rv-emit-li buf +rv-s10+ (ct-nil-value))     ; VN = NIL
    (loop for b across (rv-buffer-to-bytes buf)
          do (mvm-emit-byte mbuf b))))

(defun hx3302b-boot-descriptor ()
  (list :arch :riscv32
        :entry-fn #'emit-hx3302b-entry
        :load-addr +hx-load-addr+
        :stack-top +hx-stack-top+
        :cons-base +hx-heap-start+
        :general-base +hx-heap-start+
        :endianness :little))
