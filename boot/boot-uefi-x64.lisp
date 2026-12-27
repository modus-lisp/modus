;;;; boot-uefi-x64.lisp - UEFI Boot for x86-64
;;;;
;;;; Produces a PE32+ EFI application that:
;;;;   1. Calls ExitBootServices to take full control
;;;;   2. Copies kernel to 0x100000
;;;;   3. Sets up page tables, GDT, serial, alloc registers
;;;;   4. Jumps to kernel-main
;;;;
;;;; Phase 2: Serial + GOP framebuffer + PS/2 keyboard.
;;;; Serial for QEMU testing, framebuffer for real hardware (ThinkPad T420).

(in-package :modus.mvm)

;;; ============================================================
;;; UEFI Constants
;;; ============================================================

(defconstant +efi-st-boot-services+ #x60)    ; SystemTable->BootServices

;; EFI_BOOT_SERVICES function pointer offsets
(defconstant +efi-bs-get-memory-map+      #x38)
(defconstant +efi-bs-exit-boot-services+  #xE8)
(defconstant +efi-bs-locate-protocol+     #x140)

;; EFI_GRAPHICS_OUTPUT_PROTOCOL GUID
;; {9042A9DE-23DC-4A38-96FB-7ADE-D080-516A}
;; As two little-endian qwords:
(defconstant +gop-guid-qw0+ #x4A3823DC9042A9DE)
(defconstant +gop-guid-qw1+ #x6A5180D0DE7AFB96)
;; EFI_UGA_DRAW_PROTOCOL {982C298B-F4FA-41CB-B838-77AA688FB839}: what Macs before late 2008 offer
;; instead of GOP (rEFIt's notes on Apple's EFI: "all earlier models only expose the UgaDraw
;; protocol").  Apple's console control {F42F7782-012E-4C12-9956-49F94304F721} puts their screen
;; in graphics mode.
(defconstant +uga-guid-qw0+ #x41CBF4FA982C298B)
(defconstant +uga-guid-qw1+ #x39B88F68AA7738B8)
(defconstant +apple-cc-guid-qw0+ #x4C12012EF42F7782)
(defconstant +apple-cc-guid-qw1+ #x21F70443F9495699)
;; THE SCREEN'S MARKER.  Before ExitBootServices the stub fills column 0 of the screen with this
;; pixel through the firmware's own Blt (GOP's or UGA's), so the desk can find where the screen
;; really is in memory and how far apart its rows are -- what UGA never says, and what the 11"
;; MacBook Air's GOP says wrongly (1366 pixels a row where there are 2048; Linux 97fb8507).
;; GRUB's efi_uga finds the framebuffer the same way.  vessel src/t420-x64.lisp reads it.
(defconstant +screen-marker+ #x121314)
(defconstant +screen-source-addr+ #x1B0B0)  ; u32: 1 GOP, 2 UGA, 0 neither
(defconstant +screen-marked-addr+ #x1B0B4)  ; u32: 1 when column 0 holds the marker
(defconstant +screen-proto-addr+  #x1B0B8)  ; u64: the protocol the marker is drawn with
(defconstant +screen-row-addr+    #x1B0D0)  ; u32: GOP's pixels a row as the marker measured them

;; Framebuffer info memory layout
;; THE FRAMEBUFFER WORDS AND THE FONT LIVE BELOW THE IMAGE, NOT AT 0x600100 /
;; 0x601000: those addresses are INSIDE a 47 MB CL image's native code (they
;; landed on USER-HOMEDIR-PATHNAME), so every UEFI boot overwrote live code.
;; 0x1B000.. is free low RAM: page tables 0x10000, IDT 0x18000, SNP status
;; 0x1A000 (one page) all end below it.
(defconstant +fb-info-base+   #x1B000)  ; fb_base (u64, pre-tagged)
(defconstant +fb-ppsl-addr+   #x1B008)  ; ppsl (u32, raw)
(defconstant +fb-pixfmt-addr+ #x1B00C)  ; pixel_format (u32)
(defconstant +fb-cx-addr+     #x1B010)  ; cursor_x (u32)
(defconstant +fb-cy-addr+     #x1B014)  ; cursor_y (u32)
(defconstant +fb-tcols-addr+  #x1B018)  ; text_cols (u32)
(defconstant +fb-trows-addr+  #x1B01C)  ; text_rows (u32)
(defconstant +fb-valid-addr+  #x1B020)  ; fb_valid (u32)
;; #x1B024 / #x1B028: the mode's width and height in pixels (u32), from the GOP query
(defconstant +font-base+      #x1B100)  ; 95 chars × 8 bytes
(defconstant +scan-normal+    #x601800)  ; 128 bytes
(defconstant +scan-shifted+   #x601880)  ; 128 bytes
(defconstant +shift-state+    #x601900)  ; u32

;;; ============================================================
;;; PE32+ Emitter
;;; ============================================================

(defun pe-align-up (n alignment)
  (logand (+ n (1- alignment)) (lognot (1- alignment))))

(defun emit-pe32plus-header (buf code-size)
  "Emit a minimal PE32+ header for an EFI application.
   The .text section starts at file offset 0x200, RVA 0x1000.
   Entry point RVA = 0x1000 (start of .text)."
  (let* ((header-size #x200)
         (section-vsize (pe-align-up code-size #x1000))
         (section-fsize (pe-align-up code-size #x200))
         (image-size (+ #x1000 section-vsize)))

    ;; DOS Header (64 bytes)
    (mvm-emit-byte buf #x4D) (mvm-emit-byte buf #x5A)   ; "MZ"
    (dotimes (i 58) (mvm-emit-byte buf 0))
    (mvm-emit-u32 buf #x40)                               ; e_lfanew -> PE sig

    ;; PE Signature at offset 0x40
    (mvm-emit-byte buf #x50) (mvm-emit-byte buf #x45)    ; "PE"
    (mvm-emit-byte buf 0) (mvm-emit-byte buf 0)

    ;; COFF File Header (20 bytes)
    (mvm-emit-u16 buf #x8664)          ; Machine = AMD64
    (mvm-emit-u16 buf 1)               ; NumberOfSections
    (mvm-emit-u32 buf 0)               ; TimeDateStamp
    (mvm-emit-u32 buf 0)               ; PointerToSymbolTable
    (mvm-emit-u32 buf 0)               ; NumberOfSymbols
    (mvm-emit-u16 buf 240)             ; SizeOfOptionalHeader
    (mvm-emit-u16 buf #x2022)          ; Characteristics: EXEC|LARGE_ADDR|DLL

    ;; PE32+ Optional Header (240 bytes)
    (mvm-emit-u16 buf #x20B)           ; PE32+ magic
    (mvm-emit-byte buf 0) (mvm-emit-byte buf 0)  ; Linker version
    (mvm-emit-u32 buf section-fsize)   ; SizeOfCode
    (mvm-emit-u32 buf 0)               ; SizeOfInitializedData
    (mvm-emit-u32 buf 0)               ; SizeOfUninitializedData
    (mvm-emit-u32 buf #x1000)          ; AddressOfEntryPoint (RVA)
    (mvm-emit-u32 buf #x1000)          ; BaseOfCode
    (mvm-emit-u32 buf 0) (mvm-emit-u32 buf 0)  ; ImageBase (u64, 0 = relocatable)
    (mvm-emit-u32 buf #x1000)          ; SectionAlignment
    (mvm-emit-u32 buf #x200)           ; FileAlignment
    (mvm-emit-u16 buf 0) (mvm-emit-u16 buf 0)  ; OS version
    (mvm-emit-u16 buf 0) (mvm-emit-u16 buf 0)  ; Image version
    (mvm-emit-u16 buf 0) (mvm-emit-u16 buf 0)  ; Subsystem version
    (mvm-emit-u32 buf 0)               ; Win32VersionValue
    (mvm-emit-u32 buf image-size)      ; SizeOfImage
    (mvm-emit-u32 buf header-size)     ; SizeOfHeaders
    (mvm-emit-u32 buf 0)               ; CheckSum
    (mvm-emit-u16 buf 10)              ; Subsystem = EFI_APPLICATION
    (mvm-emit-u16 buf 0)               ; DllCharacteristics
    (dotimes (i 4) (mvm-emit-u32 buf 0) (mvm-emit-u32 buf 0))  ; Stack/Heap sizes (4 u64s)
    (mvm-emit-u32 buf 0)               ; LoaderFlags
    (mvm-emit-u32 buf 16)              ; NumberOfRvaAndSizes
    (dotimes (i 16) (mvm-emit-u32 buf 0) (mvm-emit-u32 buf 0)) ; 16 data directories

    ;; Section Table: .text (40 bytes)
    ;; Name
    (dolist (c '(#\. #\t #\e #\x #\t #\Nul #\Nul #\Nul))
      (mvm-emit-byte buf (if (characterp c) (char-code c) 0)))
    (mvm-emit-u32 buf section-vsize)   ; VirtualSize
    (mvm-emit-u32 buf #x1000)          ; VirtualAddress (RVA)
    (mvm-emit-u32 buf section-fsize)   ; SizeOfRawData
    (mvm-emit-u32 buf header-size)     ; PointerToRawData
    (mvm-emit-u32 buf 0)               ; PointerToRelocations
    (mvm-emit-u32 buf 0)               ; PointerToLinenumbers
    (mvm-emit-u16 buf 0)               ; NumberOfRelocations
    (mvm-emit-u16 buf 0)               ; NumberOfLinenumbers
    (mvm-emit-u32 buf #xE0000060)      ; CODE|EXECUTE|READ|WRITE

    ;; Pad to 0x200
    (let ((pos (mvm-buffer-position buf)))
      (dotimes (i (- header-size pos))
        (mvm-emit-byte buf 0)))))

(defun wrap-in-pe32plus (raw-bytes)
  "Wrap raw image bytes in a PE32+ EFI application."
  (let* ((code-size (length raw-bytes))
         (hdr-buf (make-mvm-buffer)))
    (emit-pe32plus-header hdr-buf code-size)
    (let* ((hdr-bytes (mvm-buffer-used-bytes hdr-buf))
           (hdr-size (length hdr-bytes))
           (section-fsize (pe-align-up code-size #x200))
           (total (+ hdr-size section-fsize))
           (result (make-array total :element-type '(unsigned-byte 8) :initial-element 0)))
      (replace result hdr-bytes)
      (replace result raw-bytes :start1 hdr-size)
      result)))

;;; ============================================================
;;; UEFI Stub Patch Info (passed from emitter to assembler)
;;; ============================================================

(defvar *uefi-gdt-layout* :toy
  "Which GDT the entry stub installs.
   :TOY      — 0x08 = 64-bit code, 0x10 = data (the UEFI REPL; the kernel at
               0x100000 is the toy's own native code).
   :BOOT-X64 — boot-x64.lisp's layout: 0x08 = 32-bit code, 0x10 = 64-bit code,
               data selectors NULL.  Required when the stub hands over to
               emit-x64-kernel64-entry, whose IDT gates name selector 0x10.")
(defvar *uefi-console-tables* t
  "Emit the toy console's font / scancode tables and framebuffer clear.  NIL
   for the CL image: those tables sit at 0x601000, INSIDE a 40 MB kernel copied
   to 0x100000, and would overwrite it.")
(defvar *uefi-stub-pad* nil
  "When an integer, the entry stub is zero-padded to exactly this many bytes
   and the kernel data copied to 0x100000 starts there (not at the end of the
   whole boot-code buffer).  Lets a descriptor put more boot code (boot-x64's
   kernel64 entry) AFTER the stub, at a KNOWN offset, so the image's runtime
   addresses are load-addr + (image offset - pad) with load-addr = 0x100000 - pad.")
(defvar *uefi-kernel-data-start* nil
  "Set by emit-uefi-entry-stub when *uefi-stub-pad* is on: the image offset of
   the kernel data.  patch-uefi-stub prefers it over the boot-code length.")

;;; SPIN POINTS — MODUS_SNP_SPIN_AT=<name> makes the stub stop at that point in
;;; a `jmp $' loop instead of continuing, and nowhere else.  On a machine whose
;;; console nobody can see, the hypervisor's view still answers one question per
;;; boot: a guest still running at ~100% CPU got there; a guest that stopped
;;; died earlier.  Names, in boot order: entry pre-ebs post-ebs post-core-move
;;; pre-cr3 post-cr3 pre-kernel (then boot-x64's k-* inside the kernel entry).
;;; Unset (and in the in-image compiler, which has no SBCL) nothing is emitted:
;;; the image is byte-identical.
(defun %uefi-spin-at ()
  #+sbcl (let ((v (sb-ext:posix-getenv "MODUS_SNP_SPIN_AT")))
           (and v (plusp (length v)) (string-downcase v)))
  #-sbcl nil)
;;; BOOT SQUARES: where a boot that shows nothing got to, on the screen itself.  Past
;;; ExitBootServices there is no console, and a Mac has no serial port, so each of the stub's
;;; named points (EMIT-UEFI-SPIN-POINT) draws a 14-pixel square straight into GOP's framebuffer,
;;; left to right along the top: count them.  White in the stub; the image goes on in green
;;; (build-cl-repl-common's restore) and the desk in blue (vessel's %T4-PHASE).  Only with
;;; *UEFI-VERBOSE*, and only on a GOP screen (fb_valid = 1).
(defparameter *uefi-square-points*
  '(("screen-paused" . 1) ("screen-graphics" . 2) ("screen-marked" . 3) ("pre-ebs" . 4)
    ("post-ebs" . 5) ("post-core-move" . 6) ("pre-detect" . 7) ("post-detect" . 8)
    ("pre-cr3" . 9) ("post-cr3" . 10) ("post-selftest" . 11) ("pre-kernel" . 12)))

(defun emit-uefi-square (buf idx rgb)
  "A 14x14 square of RGB at column IDX (x = 8 + 20*IDX, y = 8) of GOP's screen, when there is one.
   Saves every register and the flags it touches."
  (flet ((bytes (&rest xs) (dolist (x xs) (mvm-emit-byte buf x))))
    (bytes #x9C #x50 #x51 #x52 #x57 #x41 #x50)              ; pushfq; push rax rcx rdx rdi r8
    (uefi-emit-load-eax-abs32 buf +fb-valid-addr+)
    (bytes #x83 #xF8 #x01)                                   ; cmp eax, 1
    (let ((skip (uefi-emit-jcc32 buf #x85)))
      (bytes #x48 #x8B #x3C #x25) (mvm-emit-u32 buf +fb-info-base+)   ; mov rdi, [fb base]
      (bytes #x48 #xD1 #xEF)                                 ; shr rdi, 1 (untag)
      (bytes #x44 #x8B #x04 #x25) (mvm-emit-u32 buf +fb-ppsl-addr+)   ; mov r8d, [ppsl]
      (bytes #x49 #xC1 #xE0 #x02)                            ; shl r8, 2: bytes a row
      (bytes #x4C #x89 #xC0 #x48 #xC1 #xE0 #x03 #x48 #x01 #xC7)   ; rdi += 8 rows
      (bytes #x48 #x81 #xC7) (mvm-emit-u32 buf (* 4 (+ 8 (* 20 idx))))  ; rdi += x
      (bytes #xFC)                                           ; cld
      (bytes #xBA 14 0 0 0)                                  ; mov edx, 14
      (let ((row (mvm-buffer-position buf)))
        (bytes #x57 #xB9 14 0 0 0 #xB8) (mvm-emit-u32 buf rgb)  ; push rdi; mov ecx,14; mov eax,rgb
        (bytes #xF3 #xAB #x5F #x4C #x01 #xC7 #xFF #xCA)      ; rep stosd; pop rdi; add rdi,r8; dec edx
        (bytes #x75 (ldb (byte 8 0) (- row (+ (mvm-buffer-position buf) 2)))))   ; jnz row
      (emit-x64-patch-jmp32 buf (list skip) (mvm-buffer-position buf)))
    (bytes #x41 #x58 #x5F #x5A #x59 #x58 #x9D)))             ; pop r8 rdi rdx rcx rax; popfq

(defun emit-uefi-spin-point (buf name)
  (let ((sq (and *uefi-verbose* (not *x64-snp-mode*) (cdr (assoc name *uefi-square-points* :test #'string=)))))
    (when sq (emit-uefi-square buf sq #xFFFFFF)))
  (let ((at (%uefi-spin-at)))
    (when (and at (string= at name))
      (format t "~&;; UEFI stub: SPIN POINT at ~A~%" name)
      (mvm-emit-byte buf #xEB) (mvm-emit-byte buf #xFE))))   ; jmp $

(defvar *uefi-lea-patch-pos* nil
  "Position of disp32 in LEA RSI,[RIP+disp32] for kernel data source address.")
(defvar *uefi-size-patch-pos* nil
  "Position of imm32 in MOV ECX,imm32 for kernel data size.")

(defun patch-uefi-stub (raw-bytes boot-code-len)
  "Patch the UEFI stub in RAW-BYTES with kernel data offset and size.
   BOOT-CODE-LEN is the byte offset where kernel data starts."
  (when (and *uefi-lea-patch-pos* *uefi-size-patch-pos*)
    (when *uefi-kernel-data-start* (setq boot-code-len *uefi-kernel-data-start*))
    (let* ((kernel-data-size (- (length raw-bytes) boot-code-len))
           ;; LEA RSI,[RIP+disp32]: RIP = lea-pos + 4, target = boot-code-len
           (lea-disp32 (- boot-code-len (+ *uefi-lea-patch-pos* 4))))
      ;; Patch LEA disp32 (4 bytes, little-endian)
      (setf (aref raw-bytes (+ *uefi-lea-patch-pos* 0)) (ldb (byte 8 0) lea-disp32))
      (setf (aref raw-bytes (+ *uefi-lea-patch-pos* 1)) (ldb (byte 8 8) lea-disp32))
      (setf (aref raw-bytes (+ *uefi-lea-patch-pos* 2)) (ldb (byte 8 16) lea-disp32))
      (setf (aref raw-bytes (+ *uefi-lea-patch-pos* 3)) (ldb (byte 8 24) lea-disp32))
      ;; Patch MOV ECX,imm32 (4 bytes)
      (setf (aref raw-bytes (+ *uefi-size-patch-pos* 0)) (ldb (byte 8 0) kernel-data-size))
      (setf (aref raw-bytes (+ *uefi-size-patch-pos* 1)) (ldb (byte 8 8) kernel-data-size))
      (setf (aref raw-bytes (+ *uefi-size-patch-pos* 2)) (ldb (byte 8 16) kernel-data-size))
      (setf (aref raw-bytes (+ *uefi-size-patch-pos* 3)) (ldb (byte 8 24) kernel-data-size))
      (format t "UEFI stub patched: kernel at +~D, ~D bytes~%" boot-code-len kernel-data-size))))

;;; ============================================================
;;; UEFI Entry Stub
;;; ============================================================
;;;
;;; MS x64 ABI: args in RCX, RDX, R8, R9, then stack.
;;; 32-byte shadow space before every call.
;;; Non-volatile: RBX, RBP, RSI, RDI, R12-R15.
;;;
;;; On entry: RCX=ImageHandle, RDX=SystemTable, 64-bit long mode, paging on.

;; Register constants for readability
(defconstant +rax+ 0) (defconstant +rcx+ 1) (defconstant +rdx+ 2) (defconstant +rbx+ 3)
(defconstant +rsp+ 4) (defconstant +rbp+ 5) (defconstant +rsi+ 6) (defconstant +rdi+ 7)
(defconstant +r8+ 8) (defconstant +r9+ 9) (defconstant +r10+ 10) (defconstant +r11+ 11)
(defconstant +r12+ 12) (defconstant +r13+ 13) (defconstant +r14+ 14) (defconstant +r15+ 15)

;;; Simple x64 instruction emitters (correct for all reg combos including RSP)

(defun uefi-emit-push (buf reg)
  (when (>= reg 8) (mvm-emit-byte buf #x41))
  (mvm-emit-byte buf (logior #x50 (logand reg 7))))

(defun uefi-emit-pop (buf reg)
  (when (>= reg 8) (mvm-emit-byte buf #x41))
  (mvm-emit-byte buf (logior #x58 (logand reg 7))))

(defun uefi-emit-mov-reg-imm64 (buf reg imm)
  "mov REG, imm64"
  (mvm-emit-byte buf (logior #x48 (if (>= reg 8) 1 0)))
  (mvm-emit-byte buf (logior #xB8 (logand reg 7)))
  (mvm-emit-u32 buf (ldb (byte 32 0) imm))
  (mvm-emit-u32 buf (ldb (byte 32 32) imm)))

(defun uefi-emit-mov-reg-reg (buf dst src)
  "mov DST, SRC (64-bit)"
  (mvm-emit-byte buf (logior #x48
                              (if (>= src 8) 4 0)
                              (if (>= dst 8) 1 0)))
  (mvm-emit-byte buf #x89)
  (mvm-emit-byte buf (logior #xC0 (ash (logand src 7) 3) (logand dst 7))))

(defun uefi-emit-mov-reg-mem (buf dst base disp)
  "mov DST, [BASE + disp32] (64-bit load). Handles RSP base correctly."
  (mvm-emit-byte buf (logior #x48
                              (if (>= dst 8) 4 0)
                              (if (>= base 8) 1 0)))
  (mvm-emit-byte buf #x8B)
  (if (= (logand base 7) 4)  ; RSP/R12 needs SIB
      (progn
        (mvm-emit-byte buf (logior #x84 (ash (logand dst 7) 3)))
        (mvm-emit-byte buf #x24)  ; SIB: base=RSP, index=none
        (mvm-emit-u32 buf disp))
      (progn
        (mvm-emit-byte buf (logior #x80 (ash (logand dst 7) 3) (logand base 7)))
        (mvm-emit-u32 buf disp))))

(defun uefi-emit-mov-mem-reg (buf base disp src)
  "mov [BASE + disp32], SRC (64-bit store). Handles RSP base correctly."
  (mvm-emit-byte buf (logior #x48
                              (if (>= src 8) 4 0)
                              (if (>= base 8) 1 0)))
  (mvm-emit-byte buf #x89)
  (if (= (logand base 7) 4)  ; RSP/R12 needs SIB
      (progn
        (mvm-emit-byte buf (logior #x84 (ash (logand src 7) 3)))
        (mvm-emit-byte buf #x24)
        (mvm-emit-u32 buf disp))
      (progn
        (mvm-emit-byte buf (logior #x80 (ash (logand src 7) 3) (logand base 7)))
        (mvm-emit-u32 buf disp))))

(defun uefi-emit-lea-rsp (buf dst disp)
  "lea DST, [RSP + disp32]"
  (mvm-emit-byte buf (logior #x48 (if (>= dst 8) 4 0)))
  (mvm-emit-byte buf #x8D)
  (mvm-emit-byte buf (logior #x84 (ash (logand dst 7) 3)))
  (mvm-emit-byte buf #x24)
  (mvm-emit-u32 buf disp))

(defun uefi-emit-sub-rsp (buf imm32)
  "sub rsp, imm32"
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x81) (mvm-emit-byte buf #xEC)
  (mvm-emit-u32 buf imm32))

(defun uefi-emit-add-rsp (buf imm32)
  "add rsp, imm32"
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x81) (mvm-emit-byte buf #xC4)
  (mvm-emit-u32 buf imm32))

(defun uefi-emit-call-mem (buf base disp)
  "call qword [BASE + disp32]. BASE is 0-15."
  ;; REX prefix: 0x40 + W=0(default 64 for call) + B if base>=8
  ;; Actually call through memory doesn't need REX.W
  (when (>= base 8) (mvm-emit-byte buf #x41))
  (mvm-emit-byte buf #xFF)
  ;; ModRM: mod=10 (disp32), reg=010 (/2 for CALL), rm=base
  (let ((rm (logand base 7)))
    (if (= rm 4)  ; RSP/R12 needs SIB
        (progn
          (mvm-emit-byte buf (logior #x94))  ; mod=10, reg=2, rm=4(SIB)
          (mvm-emit-byte buf #x24)            ; SIB: base=4(RSP), index=none
          (mvm-emit-u32 buf disp))
        (if (= rm 5)  ; RBP/R13 with disp=0 still needs disp32 (mod=10 is fine)
            (progn
              (mvm-emit-byte buf (logior #x90 rm))
              (mvm-emit-u32 buf disp))
            (progn
              (mvm-emit-byte buf (logior #x90 rm))
              (mvm-emit-u32 buf disp))))))

(defun uefi-emit-lea-rip-disp32 (buf dst)
  "lea DST, [RIP + disp32]. Returns position of the disp32 for patching."
  (mvm-emit-byte buf (logior #x48 (if (>= dst 8) 4 0)))
  (mvm-emit-byte buf #x8D)
  (mvm-emit-byte buf (logior (ash (logand dst 7) 3) #x05))  ; ModRM: reg,[RIP+disp32]
  (let ((pos (mvm-buffer-position buf)))
    (mvm-emit-u32 buf 0)
    pos))

;;; ============================================================
;;; Additional instruction emitters for GOP/FB setup
;;; ============================================================

(defun uefi-emit-store-imm32-abs32 (buf addr imm32)
  "mov dword [addr32], imm32 — write 32-bit immediate to absolute address."
  ;; C7 /0 ModRM=04(SIB) SIB=25(disp32) addr32 imm32
  (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf addr) (mvm-emit-u32 buf imm32))

(defun uefi-emit-load-eax-abs32 (buf addr)
  "mov eax, [addr32] — load 32-bit from absolute address."
  (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf addr))

(defun uefi-emit-store-eax-abs32 (buf addr)
  "mov [addr32], eax — store 32-bit to absolute address."
  (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf addr))

(defun uefi-emit-shr-eax-imm (buf count)
  "shr eax, imm8"
  (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE8) (mvm-emit-byte buf count))

;;; ============================================================
;;; GOP Query — get framebuffer info before ExitBootServices
;;; ============================================================

(defun emit-uefi-gop-query (buf)
  "Query GOP for framebuffer info. R14 = BootServices.
   Stores results at 0x600100..0x600120."

  ;; Pre-zero fb_valid so it stays 0 on failure
  (uefi-emit-store-imm32-abs32 buf +fb-valid-addr+ 0)
  (uefi-emit-store-imm32-abs32 buf +screen-source-addr+ 0)
  (uefi-emit-store-imm32-abs32 buf +screen-marked-addr+ 0)
  (uefi-emit-store-imm32-abs32 buf +screen-row-addr+ 0)
  (uefi-emit-store-imm32-abs32 buf +screen-proto-addr+ 0)
  (uefi-emit-store-imm32-abs32 buf (+ +screen-proto-addr+ 4) 0)

  ;; Allocate sub-frame: 104 bytes (shadow=32 + GUID=16 + Interface=8, then
  ;; EMIT-UEFI-GOP-BEST-MODE's five slots at 56..95)
  ;; After 8 pushes RSP ≡ 8 mod 16; sub 104 → RSP ≡ 0 mod 16 → correct for CALL
  (uefi-emit-sub-rsp buf 104)

  ;; Zero Interface pointer at [RSP+48]
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)  ; xor eax, eax
  (uefi-emit-mov-mem-reg buf +rsp+ 48 +rax+)

  ;; Write GOP GUID at [RSP+32..47]
  (uefi-emit-mov-reg-imm64 buf +rax+ +gop-guid-qw0+)
  (uefi-emit-mov-mem-reg buf +rsp+ 32 +rax+)
  (uefi-emit-mov-reg-imm64 buf +rax+ +gop-guid-qw1+)
  (uefi-emit-mov-mem-reg buf +rsp+ 40 +rax+)

  ;; LocateProtocol(RCX=&GUID, RDX=NULL, R8=&Interface)
  (uefi-emit-lea-rsp buf +rcx+ 32)           ; RCX = &GUID
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xD2) ; xor edx, edx (NULL)
  (uefi-emit-lea-rsp buf +r8+ 48)            ; R8 = &Interface

  (uefi-emit-call-mem buf +r14+ +efi-bs-locate-protocol+)

  ;; Test return: EAX = 0 on success
  ;; test eax, eax
  (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
  ;; JNZ rel32 — skip success block on failure
  (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85)
  (let ((jnz-patch-pos (mvm-buffer-position buf)))
    (mvm-emit-u32 buf 0)  ; placeholder disp32

    ;; ---- GOP found: a usable mode first, then extract framebuffer info ----
    (emit-uefi-gop-best-mode buf)
    ;; RAX = GOP protocol pointer
    (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 48)

    ;; RBX = GOP->Mode (offset 0x18 in protocol struct)
    ;; mov rbx, [rax+0x18]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x58)
    (mvm-emit-byte buf #x18)

    ;; FrameBufferBase = [RBX+0x18] (u64)
    ;; mov rax, [rbx+0x18]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x43)
    (mvm-emit-byte buf #x18)
    ;; Pre-tag: shl rax, 1
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xD1) (mvm-emit-byte buf #xE0)
    ;; Store at 0x600100 (u64)
    ;; mov rdi, addr; mov [rdi], rax
    (uefi-emit-mov-reg-imm64 buf +rdi+ +fb-info-base+)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)

    ;; Info pointer = [RBX+0x08]
    ;; mov rdx, [rbx+0x08]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x53)
    (mvm-emit-byte buf #x08)

    ;; PixelsPerScanLine = [RDX+0x20]
    ;; mov eax, [rdx+0x20]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x42) (mvm-emit-byte buf #x20)
    (uefi-emit-store-eax-abs32 buf +fb-ppsl-addr+)

    ;; PixelFormat = [RDX+0x0C]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x42) (mvm-emit-byte buf #x0C)
    (uefi-emit-store-eax-abs32 buf +fb-pixfmt-addr+)

    ;; text_cols = Width / 8   (Width = [RDX+0x04])
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x42) (mvm-emit-byte buf #x04)
    (uefi-emit-shr-eax-imm buf 3)
    (uefi-emit-store-eax-abs32 buf +fb-tcols-addr+)

    ;; text_rows = Height / 8  (Height = [RDX+0x08])
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x42) (mvm-emit-byte buf #x08)
    (uefi-emit-shr-eax-imm buf 3)
    (uefi-emit-store-eax-abs32 buf +fb-trows-addr+)

    ;; The mode's exact width and height (u32 at #x1B024 / #x1B028): the text geometry above
    ;; keeps them only in 8-pixel cells, which loses a 1366-wide panel's last 6 columns, and a
    ;; desk that owns the whole screen needs them (vessel src/t420-x64.lisp).
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x42) (mvm-emit-byte buf #x04)
    (uefi-emit-store-eax-abs32 buf #x1B024)
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x42) (mvm-emit-byte buf #x08)
    (uefi-emit-store-eax-abs32 buf #x1B028)

    ;; cursor_x = 0, cursor_y = 0
    (uefi-emit-store-imm32-abs32 buf +fb-cx-addr+ 0)
    (uefi-emit-store-imm32-abs32 buf +fb-cy-addr+ 0)

    ;; fb_valid = 1
    (uefi-emit-store-imm32-abs32 buf +fb-valid-addr+ 1)
    ;; the screen came from GOP, whose Blt draws the marker (EMIT-UEFI-SCREEN-MARKER)
    (uefi-emit-store-imm32-abs32 buf +screen-source-addr+ 1)
    (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 48)
    (uefi-emit-mov-reg-imm64 buf +rdi+ +screen-proto-addr+)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)  ; mov [rdi], rax

    ;; Patch JNZ to land here
    (let* ((here (mvm-buffer-position buf))
           (rel (- here (+ jnz-patch-pos 4)))
           (bytes (mvm-buffer-bytes buf)))
      (setf (aref bytes (+ jnz-patch-pos 0)) (ldb (byte 8 0) rel))
      (setf (aref bytes (+ jnz-patch-pos 1)) (ldb (byte 8 8) rel))
      (setf (aref bytes (+ jnz-patch-pos 2)) (ldb (byte 8 16) rel))
      (setf (aref bytes (+ jnz-patch-pos 3)) (ldb (byte 8 24) rel))))

  ;; Deallocate sub-frame
  (uefi-emit-add-rsp buf 104))

;;; UGA, WHERE THERE IS NO GOP: the Macs before late 2008.  UGA Draw has GetMode (width, height,
;;; depth, refresh) and Blt, and no framebuffer address: the desk finds that from the marker.
;;; The size goes where GOP's would (#x1B024/#x1B028, the text geometry, pixels a row as a first
;;; guess), fb_valid stays 0 -- nothing may draw before the desk has found the screen -- and
;;; #x1B0B0 says 2.  Then Apple's console control, where there is one, to graphics mode, as
;;; GRUB's efi_uga does before it draws.

(defun uefi-emit-jcc32 (buf cc)
  "jCC rel32 with a placeholder (CC #x84 = jz, #x85 = jnz).  (position . 6), for EMIT-X64-PATCH-JMP32."
  (let ((p (mvm-buffer-position buf)))
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf cc) (mvm-emit-u32 buf 0)
    (cons p 6)))

(defun uefi-emit-mov-rsp-qword-imm32 (buf disp imm)
  "mov qword [rsp+DISP8], IMM32 (sign-extended)."
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x44)
  (mvm-emit-byte buf #x24) (mvm-emit-byte buf disp) (mvm-emit-u32 buf imm))

(defun uefi-emit-locate (buf qw0 qw1)
  "LocateProtocol(GUID QW0:QW1) into [rsp+48] (zeroed first), the GUID at [rsp+32].  R14 =
   BootServices; EAX = the status after."
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)              ; xor eax, eax
  (uefi-emit-mov-mem-reg buf +rsp+ 48 +rax+)
  (uefi-emit-mov-reg-imm64 buf +rax+ qw0)
  (uefi-emit-mov-mem-reg buf +rsp+ 32 +rax+)
  (uefi-emit-mov-reg-imm64 buf +rax+ qw1)
  (uefi-emit-mov-mem-reg buf +rsp+ 40 +rax+)
  (uefi-emit-lea-rsp buf +rcx+ 32)
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xD2)              ; xor edx, edx
  (uefi-emit-lea-rsp buf +r8+ 48)
  (uefi-emit-call-mem buf +r14+ +efi-bs-locate-protocol+)
  (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0))             ; test eax, eax

(defun emit-uefi-uga-query (buf)
  "After EMIT-UEFI-GOP-QUERY: when it found nothing, UGA's mode (see above).  R14 = BootServices."
  (uefi-emit-load-eax-abs32 buf +fb-valid-addr+)
  (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)              ; test eax, eax
  (let ((skip (uefi-emit-jcc32 buf #x85)) (out nil))             ; GOP's screen: nothing to do
    (uefi-emit-sub-rsp buf 104)
    (uefi-emit-locate buf +uga-guid-qw0+ +uga-guid-qw1+)
    (push (uefi-emit-jcc32 buf #x85) out)
    (uefi-emit-mov-reg-mem buf +rbx+ +rsp+ 48)                   ; RBX = UGA
    ;; GetMode(This, &H [rsp+56], &V [rsp+60], &Depth [rsp+64], &Refresh [rsp+68])
    (uefi-emit-mov-reg-reg buf +rcx+ +rbx+)
    (uefi-emit-lea-rsp buf +rdx+ 56)
    (uefi-emit-lea-rsp buf +r8+ 60)
    (uefi-emit-lea-rsp buf +r9+ 64)
    (uefi-emit-lea-rsp buf +rax+ 68)
    (uefi-emit-mov-mem-reg buf +rsp+ 32 +rax+)
    (uefi-emit-call-mem buf +rbx+ 0)
    (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
    (push (uefi-emit-jcc32 buf #x85) out)
    ;; the protocol, for the marker
    (uefi-emit-mov-reg-imm64 buf +rdi+ +screen-proto-addr+)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x1F)  ; mov [rdi], rbx
    ;; width: the mode's, pixels a row (a guess the marker corrects), text columns
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x44) (mvm-emit-byte buf #x24) (mvm-emit-byte buf 56)
    (uefi-emit-store-eax-abs32 buf #x1B024)
    (uefi-emit-store-eax-abs32 buf +fb-ppsl-addr+)
    (uefi-emit-shr-eax-imm buf 3)
    (uefi-emit-store-eax-abs32 buf +fb-tcols-addr+)
    ;; height
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x44) (mvm-emit-byte buf #x24) (mvm-emit-byte buf 60)
    (uefi-emit-store-eax-abs32 buf #x1B028)
    (uefi-emit-shr-eax-imm buf 3)
    (uefi-emit-store-eax-abs32 buf +fb-trows-addr+)
    ;; UGA's pixel is GOP's PixelBlueGreenRedReserved8BitPerColor
    (uefi-emit-store-imm32-abs32 buf +fb-pixfmt-addr+ 1)
    (uefi-emit-store-imm32-abs32 buf +fb-cx-addr+ 0)
    (uefi-emit-store-imm32-abs32 buf +fb-cy-addr+ 0)
    (uefi-emit-store-imm32-abs32 buf +screen-source-addr+ 2)
    ;; Apple's console control, where there is one: SetMode(This, EfiConsoleControlScreenGraphics)
    (uefi-emit-locate buf +apple-cc-guid-qw0+ +apple-cc-guid-qw1+)
    (push (uefi-emit-jcc32 buf #x85) out)
    (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 48)
    (mvm-emit-byte buf #xBA) (mvm-emit-u32 buf 1)                ; mov edx, 1
    (uefi-emit-call-mem buf +rcx+ 8)
    (emit-x64-patch-jmp32 buf out (mvm-buffer-position buf))
    (uefi-emit-add-rsp buf 104)
    (emit-x64-patch-jmp32 buf (list skip) (mvm-buffer-position buf))))

(defun emit-uefi-screen-marker (buf)
  "Column 0 of the screen, every row, in +SCREEN-MARKER+, through the Blt of the protocol the
   screen came from (GOP's and UGA's take the same arguments: This, pixel, EfiBltVideoFill = 0,
   source x y, destination x y, width, height, delta).  #x1B0B4 = 1 when the firmware drew it."
  (uefi-emit-mov-reg-imm64 buf +rbx+ +screen-proto-addr+)
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x1B)      ; mov rbx, [rbx]
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xDB)      ; test rbx, rbx
  (let ((skip (uefi-emit-jcc32 buf #x84)) out)
    (uefi-emit-sub-rsp buf 104)
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x44) (mvm-emit-byte buf #x24) (mvm-emit-byte buf 88)
    (mvm-emit-u32 buf +screen-marker+)                           ; the pixel at [rsp+88]
    (uefi-emit-mov-reg-reg buf +rcx+ +rbx+)
    (uefi-emit-lea-rsp buf +rdx+ 88)
    (mvm-emit-byte buf #x45) (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)    ; xor r8d, r8d
    (mvm-emit-byte buf #x45) (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC9)    ; xor r9d, r9d
    (uefi-emit-mov-rsp-qword-imm32 buf 32 0)                     ; source y
    (uefi-emit-mov-rsp-qword-imm32 buf 40 0)                     ; destination x
    (uefi-emit-mov-rsp-qword-imm32 buf 48 0)                     ; destination y
    (uefi-emit-mov-rsp-qword-imm32 buf 56 1)                     ; width
    (uefi-emit-load-eax-abs32 buf #x1B028)
    (uefi-emit-mov-mem-reg buf +rsp+ 64 +rax+)                   ; height: every row
    (uefi-emit-mov-rsp-qword-imm32 buf 72 0)                     ; delta
    (uefi-emit-call-mem buf +rbx+ #x10)
    (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
    (push (uefi-emit-jcc32 buf #x85) out)
    (uefi-emit-store-imm32-abs32 buf +screen-marked-addr+ 1)
    ;; GOP's screen: measure its rows NOW.  After ExitBootServices this stub clears the screen
    ;; and its console writes at column 0, so the marker does not last until the desk looks.
    ;; From row 0's marked pixel, the next marked one at or past the width is row 1's.
    (uefi-emit-load-eax-abs32 buf +screen-source-addr+)
    (mvm-emit-byte buf #x83) (mvm-emit-byte buf #xF8) (mvm-emit-byte buf 1)        ; cmp eax, 1
    (push (uefi-emit-jcc32 buf #x85) out)
    (uefi-emit-mov-reg-imm64 buf +rsi+ +fb-info-base+)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x36)      ; mov rsi, [rsi]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xD1) (mvm-emit-byte buf #xEE)      ; shr rsi, 1 (untag)
    (uefi-emit-load-eax-abs32 buf #x1B024)
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC1)                               ; mov ecx, eax
    (let ((top (mvm-buffer-position buf)) found)
      ;; eax = [rsi + rcx*4] & #xFFFFFF; a marker, blue-green-red or red-green-blue?
      (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x8E)    ; mov eax, [rsi+rcx*4]
      (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFFFFF)                          ; and eax, imm32
      (mvm-emit-byte buf #x3D) (mvm-emit-u32 buf +screen-marker+)                   ; cmp eax, imm32
      (push (uefi-emit-jcc32 buf #x84) found)
      (mvm-emit-byte buf #x3D) (mvm-emit-u32 buf #x141312)
      (push (uefi-emit-jcc32 buf #x84) found)
      (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC1)                             ; inc ecx
      (mvm-emit-byte buf #x81) (mvm-emit-byte buf #xF9) (mvm-emit-u32 buf 8192)     ; cmp ecx, 8192
      (let ((p (mvm-buffer-position buf)))                                         ; jbe top
        (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x86) (mvm-emit-u32 buf 0)
        (emit-x64-patch-jmp32 buf (list (cons p 6)) top))
      (let ((p (mvm-buffer-position buf)))                                         ; jmp out
        (mvm-emit-byte buf #xE9) (mvm-emit-u32 buf 0)
        (push (cons p 5) out))
      (emit-x64-patch-jmp32 buf found (mvm-buffer-position buf))
      ;; only if row 0's own pixel is marked too (else ECX found something else)
      (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x06)                             ; mov eax, [rsi]
      (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFFFFF)
      (mvm-emit-byte buf #x3D) (mvm-emit-u32 buf +screen-marker+)
      (let ((ok (uefi-emit-jcc32 buf #x84)))
        (mvm-emit-byte buf #x3D) (mvm-emit-u32 buf #x141312)
        (push (uefi-emit-jcc32 buf #x85) out)
        (emit-x64-patch-jmp32 buf (list ok) (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x0C) (mvm-emit-byte buf #x25)    ; mov [abs32], ecx
      (mvm-emit-u32 buf +screen-row-addr+))
    (emit-x64-patch-jmp32 buf out (mvm-buffer-position buf))
    (uefi-emit-add-rsp buf 104)
    (emit-x64-patch-jmp32 buf (list skip) (mvm-buffer-position buf))))

;;; THE MODE THE FIRMWARE LEFT IS NOT ALWAYS THE PANEL'S.  The T420's Lenovo firmware hands an
;;; EFI application GOP in 640x480 (measured on the machine: "x64: GOP 640x480"), while OVMF
;;; sets its PcdVideo resolution (1280x800).  So when the current mode is narrower than 1024,
;;; walk the modes with QueryMode and SetMode the one with the most pixels in a 32-bit format
;;; (PixelRedGreenBlueReserved8BitPerColor 0 or PixelBlueGreenRedReserved8BitPerColor 1) --
;;; on a laptop, the panel's native mode.  A failed SetMode leaves the current mode, which the
;;; caller then reads as before.
;;;
;;; NOR IS A WIDE ENOUGH ONE THE MONITOR'S: an ASUS P8H61-I with a GTX 660 leaves 1024x768 on a
;;; 1920x1200 monitor, which stretches it (2026-12-27).  The monitor's EDID (UEFI 2.x 12.9,
;;; EFI_EDID_ACTIVE_PROTOCOL) says its own size in its first detailed timing, and a mode of just
;;; that size is taken before any other, whatever the current one.  No EDID, or no such mode: as above.
;;;
;;; Frame (EMIT-UEFI-GOP-QUERY's): [rsp+48] the protocol, [rsp+56] SizeOfInfo out, [rsp+64] Info
;;; out, [rsp+72] the mode index, [rsp+80] the best mode (-1: none), [rsp+88] the pixel count to
;;; beat, [rsp+96] the monitor's width and [rsp+100] height (0: not known).
(defconstant +edid-guid-qw0+ #x44EC9F36BD8C1056)
(defconstant +edid-guid-qw1+ #x8679817F33A6A892)

(defun emit-uefi-edid-size (buf)
  "The monitor's own size at [rsp+96], or 0.  RBX is used; [rsp+48], the GOP protocol, is kept."
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x))))
    (let ((out nil))
      (flet ((jcc (cc) (b #x0F cc) (push (mvm-buffer-position buf) out) (mvm-emit-u32 buf 0))
             (size (low high slot)
               (b #x0F #xB6 #x42 high)                ; movzx eax, byte [rdx+high]
               (b #x25) (mvm-emit-u32 buf #xF0)       ; and eax, 0xF0
               (b #xC1 #xE0 #x04)                     ; shl eax, 4
               (b #x0F #xB6 #x4A low)                 ; movzx ecx, byte [rdx+low]
               (b #x09 #xC8)                          ; or eax, ecx
               (b #x89 #x44 #x24 slot)))              ; mov [rsp+slot], eax
        (uefi-emit-mov-rsp-qword-imm32 buf 96 0)
        (uefi-emit-mov-reg-mem buf +rbx+ +rsp+ 48)
        (uefi-emit-locate buf +edid-guid-qw0+ +edid-guid-qw1+)
        (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 48)    ; the EDID protocol (MOVs keep the flags)
        (uefi-emit-mov-mem-reg buf +rsp+ 48 +rbx+)
        (jcc #x85)                                    ; not found
        (b #x81 #x39) (mvm-emit-u32 buf 128)          ; cmp dword [rcx], 128   SizeOfEdid
        (jcc #x82)
        (b #x48 #x8B #x51 #x08)                       ; mov rdx, [rcx+8]       Edid
        (b #x48 #x85 #xD2) (jcc #x84)                 ; test rdx, rdx
        (b #x66 #x83 #x7A #x36 #x00) (jcc #x84)       ; cmp word [rdx+54], 0   the pixel clock: a timing
        (size 56 58 96)
        (size 59 61 100))
      (dolist (p out) (uefi-patch-rel32 buf p)))))

(defun emit-uefi-gop-best-mode (buf)
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x))))
    (let ((to-skip nil) (to-skip4 nil) (narrow nil) (native nil) (to-done nil) (nexts nil) (to-skip2 nil) (to-skip3 nil))
      (emit-uefi-edid-size buf)
      ;; current width >= 1024: keep the firmware's mode, unless the monitor's size is known and
      ;; not this one -- then a count no other mode beats
      (uefi-emit-mov-rsp-qword-imm32 buf 88 0)
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 48)
      (b #x48 #x8B #x48 #x18)                       ; mov rcx, [rax+0x18]   Mode
      (b #x48 #x8B #x49 #x08)                       ; mov rcx, [rcx+0x08]   Info
      (b #x8B #x41 #x04)                            ; mov eax, [rcx+4]      width
      (b #x3D) (mvm-emit-u32 buf 1024)              ; cmp eax, 1024
      (b #x0F #x82) (setq narrow (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)   ; jb search
      (uefi-emit-mov-rsp-qword-imm32 buf 88 #x7FFFFFFF)
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 96)
      (b #x48 #x85 #xC0)                            ; test rax, rax
      (b #x0F #x84) (setq to-skip (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)  ; jz skip
      (b #x48 #x3B #x41 #x04)                       ; cmp rax, [rcx+4]      width and height
      (b #x0F #x84) (setq to-skip4 (mvm-buffer-position buf)) (mvm-emit-u32 buf 0) ; je skip
      (uefi-patch-rel32 buf narrow)
      (b #x31 #xC0)                                 ; xor eax, eax
      (uefi-emit-mov-mem-reg buf +rsp+ 72 +rax+)
      (b #x48 #xFF #xC8)                            ; dec rax: -1
      (uefi-emit-mov-mem-reg buf +rsp+ 80 +rax+)
      (let ((top (mvm-buffer-position buf)))
        ;; i < MaxMode?
        (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 48)
        (b #x48 #x8B #x48 #x18)                     ; mov rcx, [rax+0x18]
        (b #x8B #x09)                               ; mov ecx, [rcx]        MaxMode
        (b #x8B #x54 #x24 #x48)                     ; mov edx, [rsp+72]
        (b #x39 #xCA)                               ; cmp edx, ecx
        (b #x0F #x83) (setq to-done (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)  ; jae done
        ;; QueryMode(This, i, &SizeOfInfo, &Info)
        (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 48)
        (uefi-emit-lea-rsp buf +r8+ 56)
        (uefi-emit-lea-rsp buf +r9+ 64)
        (uefi-emit-call-mem buf +rcx+ 0)
        (b #x48 #x85 #xC0)                          ; test rax, rax
        (b #x0F #x85) (push (mvm-buffer-position buf) nexts) (mvm-emit-u32 buf 0)    ; jnz next
        (uefi-emit-mov-reg-mem buf +rdx+ +rsp+ 64)  ; Info
        (b #x8B #x42 #x0C)                          ; mov eax, [rdx+12]     PixelFormat
        (b #x83 #xF8 #x01)                          ; cmp eax, 1
        (b #x0F #x87) (push (mvm-buffer-position buf) nexts) (mvm-emit-u32 buf 0)    ; ja next
        (b #x48 #x8B #x42 #x04)                     ; mov rax, [rdx+4]      width and height
        (b #x48 #x3B #x44 #x24 #x60)                ; cmp rax, [rsp+96]
        (b #x0F #x84) (setq native (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)   ; je the monitor's
        (b #x8B #x42 #x04)                          ; mov eax, [rdx+4]      width
        (b #x8B #x4A #x08)                          ; mov ecx, [rdx+8]      height
        (b #x48 #x0F #xAF #xC1)                     ; imul rax, rcx
        (b #x48 #x3B #x44 #x24 #x58)                ; cmp rax, [rsp+88]
        (b #x0F #x86) (push (mvm-buffer-position buf) nexts) (mvm-emit-u32 buf 0)    ; jbe next
        (uefi-emit-mov-mem-reg buf +rsp+ 88 +rax+)
        (b #xEB #x09)                               ; jmp over the next
        (uefi-patch-rel32 buf native)
        (uefi-emit-mov-rsp-qword-imm32 buf 88 #x7FFFFFFF)
        (b #x8B #x4C #x24 #x48)                     ; mov ecx, [rsp+72]
        (uefi-emit-mov-mem-reg buf +rsp+ 80 +rcx+)
        (dolist (p nexts) (uefi-patch-rel32 buf p))
        (b #xFF #x44 #x24 #x48)                     ; inc dword [rsp+72]
        (b #xE9) (mvm-emit-u32 buf (ldb (byte 32 0) (- top (+ (mvm-buffer-position buf) 4)))))
      (uefi-patch-rel32 buf to-done)
      ;; a best mode, and not the current one: SetMode(This, best)
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 80)
      (b #x48 #x85 #xC0)                            ; test rax, rax
      (b #x0F #x88) (setq to-skip2 (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)   ; js skip
      (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 48)
      (b #x48 #x8B #x51 #x18)                       ; mov rdx, [rcx+0x18]   Mode
      (b #x3B #x42 #x04)                            ; cmp eax, [rdx+4]      current mode
      (b #x0F #x84) (setq to-skip3 (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)   ; je skip
      (b #x89 #xC2)                                 ; mov edx, eax
      (uefi-emit-call-mem buf +rcx+ 8)              ; SetMode
      (dolist (p (list to-skip to-skip2 to-skip3 to-skip4)) (uefi-patch-rel32 buf p)))))

;;; ============================================================
;;; The saved core — \CORE.BIN on the boot volume, read to 0x20000000
;;; ============================================================
;;; A bare x64 image restores a RAM-range core from %CORE-ADDR (0x20000000,
;;; build-cl-repl-common's x64 arm; lib/save-image.lisp) when the core magic is
;;; there.  On the Pi the firmware puts it there; on a PC this does, before
;;; ExitBootServices, through the firmware's own file system on the volume the
;;; application was loaded from: LoadedImage -> DeviceHandle -> SimpleFileSystem
;;; -> OpenVolume -> Open("\CORE.BIN") -> its size (SetPosition(-1),
;;; GetPosition) -> AllocatePages(AllocateAddress, 0x20000000) -> Read.  Any
;;; failure leaves no core (a plain boot); a short or failed read clears the
;;; magic word, so a partial core is never restored.  R12 = ImageHandle,
;;; R14 = BootServices, as the entry stub leaves them.

(defconstant +efi-bs-allocate-pages+   #x28)
(defconstant +efi-bs-handle-protocol+  #x98)
;; Where \CORE.BIN goes: 0x20000000 above the standard heap (0x10000000..0x1E000000).  A build
;; with a larger heap (*X64-HEAP-END-OVERRIDE*, MODUS_X64_BIG_HEAP) moves it above the JIT
;; arena; %CORE-ADDR in the image says the same address (build-cl-repl-common).
(defvar *uefi-core-addr* #x20000000)
;; THE CORE REMAPPED, not moved (T: the desk's layout).  Firmware on many machines reserves RAM
;; inside the core's range (Sandy/Ivy Bridge graphics pages at 0x40000000; on Macs often
;; 0x40000000-0x50000000), and moving the core there wrote over it.  Instead a core the
;; firmware will not take at *UEFI-CORE-ADDR* is read to any 2 MB-aligned RAM -- the highest
;; there is, above 4 GB when the machine has it, so not in the sized heap's run -- and the
;; page directory points the core's virtual range at it (EMIT-UEFI-CORE-REMAP), as the JIT
;; arena's is.  The image reads it at *UEFI-CORE-ADDR* as ever.  Not under SEV-SNP.
(defvar *uefi-core-remap* nil)
(defun uefi-core-remap-p () (and *uefi-core-remap* (not *x64-snp-mode*)))
;; The core's file name.
(defvar *uefi-core-name* "\\CORE.BIN")
;; The JIT arena identity-mapped where the layout put RAM for it: no firmware pages, no remap.
(defvar *uefi-arena-identity* nil)
;; After ExitBootServices: the memory map the stub passed to it, its status and sizes, copied to
;; this low address (NIL: not copied).  +0 map bytes, +8 descriptor size, +0x10 descriptor
;; version, +0x18 ExitBootServices' status, +0x20 the map (16 KB at most).
(defvar *uefi-memmap-save-at* nil)
;; {5B1B31A1-9562-11D2-8E3F-00A0C969723B}, {964E5B22-6459-11D2-8E39-00A0C969723B}
(defconstant +loaded-image-guid-qw0+ #x11D295625B1B31A1)
(defconstant +loaded-image-guid-qw1+ #x3B7269C9A0003F8E)
(defconstant +sfs-guid-qw0+ #x11D26459964E5B22)
(defconstant +sfs-guid-qw1+ #x3B7269C9A000398E)

;;; THE RECORD LIVES IN THE STUB UNTIL EXITBOOTSERVICES.  It used to be written straight to
;;; #x1B0E0, low memory the firmware still owns until ExitBootServices -- and on the T420 the
;;; image found it empty where OVMF's showed the steps (Lenovo's firmware reuses that page).  So
;;; the loader writes it into 32 bytes of this stub's own section, RIP-relative, and
;;; EMIT-UEFI-CORE-MOVE copies it to #x1B0E0..#x1B0FF once the machine is ours.  The fields keep
;;; their #x1B0xx names; *UEFI-CORE-RECORD-AT* is the block's position in the stub buffer.
(defvar *uefi-core-record-at* nil)
(defun uefi-rec-disp (buf field insn-len)
  (- (+ *uefi-core-record-at* (- field #x1B0E0)) (+ (mvm-buffer-position buf) insn-len)))
(defun uefi-rec-imm32 (buf field imm)
  "mov dword [record FIELD], IMM -- and, verbose, the step's name (field #x1B0E0)"
  (when (and (= field #x1B0E0) (plusp imm))
    (emit-uefi-say buf (format nil "loader: ~D ~A" imm (or (cdr (assoc imm *uefi-step-names*)) ""))))
  (let ((d (uefi-rec-disp buf field 10)))
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf (ldb (byte 32 0) d)) (mvm-emit-u32 buf imm)))
(defun uefi-rec-eax (buf field)
  "mov [record FIELD], eax -- and, verbose, the status (field #x1B0E8)"
  (when (= field #x1B0E8) (emit-uefi-say buf "loader:   status " t))
  (let ((d (uefi-rec-disp buf field 6)))
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x05) (mvm-emit-u32 buf (ldb (byte 32 0) d))))
(defun uefi-rec-rax (buf field)
  "mov [record FIELD], rax -- and, verbose, the value"
  (emit-uefi-say buf (format nil "loader:   [~X] " field) t)
  (let ((d (uefi-rec-disp buf field 7)))
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf (ldb (byte 32 0) d))))

(defun emit-uefi-core-load (buf)
  (let ((fails nil)
        ;; 8 pushes leave RSP = 8 mod 16; 152 makes it 0 for every call below
        (frame 152)
        (guid 48) (li 64) (sfs 72) (root 80) (file 88) (size 96) (mem 104) (pages 112) (name 120))
    (flet ((test-fail ()                  ; test rax, rax ; jnz <fail>
             (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
             (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85)
             (push (mvm-buffer-position buf) fails)
             (mvm-emit-u32 buf 0))
           (guid! (q0 q1)
             (uefi-emit-mov-reg-imm64 buf +rax+ q0) (uefi-emit-mov-mem-reg buf +rsp+ guid +rax+)
             (uefi-emit-mov-reg-imm64 buf +rax+ q1) (uefi-emit-mov-mem-reg buf +rsp+ (+ guid 8) +rax+))
           (patch (positions target)
             (dolist (p positions)
               (let ((rel (- target (+ p 4))) (bytes (mvm-buffer-bytes buf)))
                 (dotimes (k 4) (setf (aref bytes (+ p k)) (ldb (byte 8 (* 8 k)) rel)))))))
      ;; the record's home: 32 bytes of this stub's own (writable) section, jumped over
      (mvm-emit-byte buf #xE9) (mvm-emit-u32 buf 32)                ; jmp over the block
      (setq *uefi-core-record-at* (mvm-buffer-position buf))
      (dotimes (i 32) (mvm-emit-byte buf 0))
      (uefi-emit-sub-rsp buf frame)
      ;; THE RECORD, for a machine whose firmware says nothing we can see: the last step tried
      ;; (u32 at #x1B0E0: 1 LoadedImage, 2 SimpleFileSystem, 3 OpenVolume, 4 Open, 5-7 the size,
      ;; 8 AllocatePages at 0x20000000, 11 anywhere below 4 GB instead, 9 Read, 10 Close; 0 never
      ;; started) and that call's EFI status (its low
      ;; 32 bits at #x1B0E8: 0 success, 14 not found, 9 out of resources, ...), and the file's
      ;; size as the firmware reports it (u64 at #x1B0F0).  The image
      ;; prints them under its banner (%SREPL-AFTER-BANNER, build-cl-repl-common's x64 arm).
      (uefi-rec-imm32 buf #x1B0E0 0)
      (uefi-rec-imm32 buf #x1B0E8 0)
      (uefi-rec-imm32 buf #x1B0F0 0)
      (uefi-rec-imm32 buf #x1B0F4 0)
      (uefi-rec-imm32 buf #x1B0F8 0)
      (uefi-rec-imm32 buf #x1B0FC 0)
      ;; the name, UTF-16: \CORE.BIN and a NUL, padded to 3 qwords
      (let ((units (append (map 'list #'char-code *uefi-core-name*) (list 0 0 0))))
        (dotimes (q 3)
          (let ((v 0))
            (dotimes (k 4) (setq v (logior v (ash (nth (+ (* q 4) k) units) (* 16 k)))))
            (uefi-emit-mov-reg-imm64 buf +rax+ v)
            (uefi-emit-mov-mem-reg buf +rsp+ (+ name (* 8 q)) +rax+))))
      ;; HandleProtocol(ImageHandle, &LoadedImage, &li)
      (guid! +loaded-image-guid-qw0+ +loaded-image-guid-qw1+)
      (uefi-emit-mov-reg-reg buf +rcx+ +r12+)
      (uefi-emit-lea-rsp buf +rdx+ guid)
      (uefi-emit-lea-rsp buf +r8+ li)
      (uefi-rec-imm32 buf #x1B0E0 1)
      (uefi-emit-call-mem buf +r14+ +efi-bs-handle-protocol+)
      (uefi-rec-eax buf #x1B0E8)
      (test-fail)
      ;; HandleProtocol(li->DeviceHandle, &SimpleFileSystem, &sfs)
      (guid! +sfs-guid-qw0+ +sfs-guid-qw1+)
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ li)
      (uefi-emit-mov-reg-mem buf +rcx+ +rax+ #x18)
      (uefi-emit-lea-rsp buf +rdx+ guid)
      (uefi-emit-lea-rsp buf +r8+ sfs)
      (uefi-rec-imm32 buf #x1B0E0 2)
      (uefi-emit-call-mem buf +r14+ +efi-bs-handle-protocol+)
      (uefi-rec-eax buf #x1B0E8)
      (test-fail)
      ;; sfs->OpenVolume(sfs, &root)
      (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ sfs)
      (uefi-emit-lea-rsp buf +rdx+ root)
      (uefi-rec-imm32 buf #x1B0E0 3)
      (uefi-emit-call-mem buf +rcx+ #x08)
      (uefi-rec-eax buf #x1B0E8)
      (test-fail)
      ;; root->Open(root, &file, name, EFI_FILE_MODE_READ, 0)
      (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)          ; xor eax, eax
      (uefi-emit-mov-mem-reg buf +rsp+ 32 +rax+)
      (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ root)
      (uefi-emit-lea-rsp buf +rdx+ file)
      (uefi-emit-lea-rsp buf +r8+ name)
      (uefi-emit-mov-reg-imm64 buf +r9+ 1)
      (uefi-rec-imm32 buf #x1B0E0 4)
      (uefi-emit-call-mem buf +rcx+ #x08)
      (uefi-rec-eax buf #x1B0E8)
      (test-fail)
      (emit-uefi-core-read-file buf file size mem pages)
      (patch fails (mvm-buffer-position buf))
      (uefi-emit-add-rsp buf frame))))

;;; THE ATTESTED BUILDER'S INPUTS slot: [*UEFI-CORE-ADDR*, + *UEFI-INPUTS-CAP*).  The builder
;;; runs under our own SEV-SNP launch firmware (scripts/snp-stage0.lisp), never under UEFI; its
;;; own code copies the archive here from fw_cfg, refusing a larger one (lib/bare-build-host.lisp).
;;; Through a0e9422f the stub could also copy it out of a `.inputs' PE section under OVMF's
;;; measured direct boot (EMIT-UEFI-INPUTS-FROM-IMAGE); that route is gone.
(defvar *uefi-inputs-cap* #x02A00000 "The archive slot's size: a larger archive is refused.")

(defun emit-uefi-memmap-save (buf)
  "Right after ExitBootServices (RAX its status; the map, its size and descriptor size in the
   UEFI frame at RSP+80 / +48 / +64): copy them to *UEFI-MEMMAP-SAVE-AT*."
  (let ((at *uefi-memmap-save-at*))
    (labels ((b (&rest xs) (dolist (x xs) (mvm-emit-byte buf x)))
           (st (off) (b #x48 #x89 #x04 #x25) (mvm-emit-u32 buf (+ at off))))  ; mov [at+off], rax
      (st #x18)                                           ; ExitBootServices' status
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 48) (st 0)   ; map bytes
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 64) (st 8)   ; descriptor size
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 72) (st #x10) ; descriptor version
      (b #x56 #x57 #x51)                                  ; push rsi, rdi, rcx
      (b #x4C #x89 #xFE)                                  ; mov rsi, r15 (the map's buffer)
      (uefi-emit-mov-reg-imm64 buf +rdi+ (+ at #x20))
      (b #x48 #x8B #x4C #x24 (+ 48 24))                   ; mov rcx, [rsp+48+24]
      (b #x48 #x81 #xF9) (mvm-emit-u32 buf 65536)          ; cmp rcx, 65536 (to 0x80020: below 0x90000)
      (b #x76 #x05)                                        ; jbe +5
      (b #xB9) (mvm-emit-u32 buf 65536)                    ; mov ecx, 65536
      (b #xFC #xF3 #xA4)                                   ; cld ; rep movsb
      (b #x59 #x5F #x5E))))                                ; pop rcx, rdi, rsi

(defun emit-uefi-dyn-heap-layout (buf)
  "Right after ExitBootServices (the map in R15, its size and descriptor size at RSP+48 / +64):
   the heap sized to the machine (boot-x64 *X64-DYN-HEAP*).  R = *X64-DYN-HEAP-BASE*; while a
   descriptor of a free type -- conventional (7), loader code (1), boot-services code and data
   (3, 4) -- holds R, R = its end; R at most *X64-DYN-HEAP-CAP*.  The heap's end E leaves a
   thirty-second of the run for the collector's metadata (which needs ~1/59 of the data), the
   geometry is boot-linux-x64 X64-HEAP-LAYOUT's, and the block at *X64-DYN-LAYOUT-AT* gets it --
   or the fixed layout's (X64-STATIC-LAYOUT) when the run is under 64 MB, its semispaces would
   be under *X64-DYN-MIN-SEMISPACE*, or its metadata would not fit.  Registers are preserved."
  (let ((blk *x64-dyn-layout-at*) (hb *x64-dyn-heap-base*) (fixups nil) (marks nil))
    (labels ((b (&rest xs) (dolist (x xs) (mvm-emit-byte buf x)))
             (here (name) (push (cons name (mvm-buffer-position buf)) marks))
             (jcc (op name)                     ; 0F op rel32; op NIL: E9 jmp rel32
               (if op (b #x0F op) (b #xE9))
               (push (cons name (mvm-buffer-position buf)) fixups)
               (mvm-emit-u32 buf 0))
             (st (rex modrm off)                ; mov [blk+off], reg
               (b rex #x89 modrm #x25) (mvm-emit-u32 buf (+ blk off)))
             (imm64 (rex op v)
               (b rex op) (mvm-emit-u32 buf (ldb (byte 32 0) v)) (mvm-emit-u32 buf (ldb (byte 32 32) v))))
      (b #x50 #x53 #x51 #x52 #x56 #x57 #x41 #x50 #x41 #x51 #x41 #x52 #x41 #x53) ; 10 pushes
      (b #x4C #x8B #x84 #x24) (mvm-emit-u32 buf (+ 80 48))        ; mov r8, [rsp+128]: map bytes
      (b #x4C #x8B #x8C #x24) (mvm-emit-u32 buf (+ 80 64))        ; mov r9, [rsp+144]: desc size
      (b #x4D #x85 #xC9) (jcc #x84 :fixed)                        ; test r9, r9 ; jz fixed
      (imm64 #x49 #xBA hb)                                        ; mov r10, base: R
      (here :outer)
      (b #x45 #x31 #xDB)                                          ; xor r11d, r11d: changed
      (b #x4C #x89 #xFE)                                          ; mov rsi, r15
      (b #x4B #x8D #x14 #x07)                                     ; lea rdx, [r15+r8]
      (here :inner)
      (b #x48 #x39 #xD6) (jcc #x83 :inner-done)                   ; cmp rsi, rdx ; jae
      (b #x8B #x06)                                               ; mov eax, [rsi]: Type
      (dolist (ty '(7 1 3 4))
        (b #x83 #xF8 ty) (jcc #x84 :free))                        ; cmp eax, ty ; je free
      (jcc nil :next)
      (here :free)
      (b #x48 #x8B #x46 #x08)                                     ; mov rax, [rsi+8]: start
      (b #x4C #x39 #xD0) (jcc #x87 :next)                         ; cmp rax, r10 ; ja next
      (b #x48 #x8B #x4E #x18)                                     ; mov rcx, [rsi+24]: pages
      (b #x48 #xC1 #xE1 #x0C)                                     ; shl rcx, 12
      (b #x48 #x01 #xC1)                                          ; add rcx, rax: end
      (b #x4C #x39 #xD1) (jcc #x86 :next)                         ; cmp rcx, r10 ; jbe next
      (b #x49 #x89 #xCA)                                          ; mov r10, rcx
      (b #x41 #xBB) (mvm-emit-u32 buf 1)                          ; mov r11d, 1
      (here :next)
      (b #x4C #x01 #xCE)                                          ; add rsi, r9
      (jcc nil :inner)
      (here :inner-done)
      (b #x45 #x85 #xDB) (jcc #x85 :outer)                        ; test r11d, r11d ; jnz outer
      ;; R at most the cap; kept at +#x58
      (imm64 #x48 #xB8 *x64-dyn-heap-cap*)                        ; mov rax, cap
      (b #x49 #x39 #xC2 #x76 #x03 #x49 #x89 #xC2)                 ; cmp r10, rax ; jbe +3 ; mov r10, rax
      (st #x4C #x14 #x58)                                         ; mov [blk+58], r10
      ;; E = base + ((R - base) - (R - base)/32) & -2 MB, for a run of 64 MB or more
      (b #x4C #x89 #xD0)                                          ; mov rax, r10
      (imm64 #x48 #xB9 hb)                                        ; mov rcx, base
      (b #x48 #x29 #xC8) (jcc #x86 :fixed)                        ; sub rax, rcx ; jbe fixed
      (b #x48 #x3D) (mvm-emit-u32 buf #x4000000) (jcc #x82 :fixed) ; cmp rax, 64 MB ; jb fixed
      (b #x48 #x89 #xC2 #x48 #xC1 #xEA #x05 #x48 #x29 #xD0)       ; rdx = rax>>5 ; rax -= rdx
      (b #x48 #x25) (mvm-emit-u32 buf #xFFE00000)                 ; and rax, -2 MB
      (b #x48 #x01 #xC8)                                          ; add rax, rcx: E
      (st #x48 #x04 #x20)                                         ; [+20] metadata base = E
      (b #x48 #x8D #x98) (mvm-emit-u32 buf #xFFFFF000)            ; lea rbx, [rax-#x1000]: data end
      (st #x48 #x1C #x48)                                         ; [+48]
      (b #x48 #x8D #xB9) (mvm-emit-u32 buf #x1000)                ; lea rdi, [rcx+#x1000]: from
      (st #x48 #x3C #x00)                                         ; [+0]
      ;; size = ((E - 16 MB - from) / 2) & -4 KB; at least *X64-DYN-MIN-SEMISPACE* (or the fixed
      ;; layout's, if that is smaller) or fixed
      (b #x48 #x8D #x90) (mvm-emit-u32 buf #xFF000000)            ; lea rdx, [rax-16 MB]
      (b #x48 #x29 #xFA #x48 #xD1 #xEA)                           ; sub rdx, rdi ; shr rdx, 1
      (b #x48 #x81 #xE2) (mvm-emit-u32 buf #xFFFFF000)            ; and rdx, -4 KB
      (st #x48 #x14 #x10)                                         ; [+10] size
      (imm64 #x48 #xBE (- (min (third (x64-static-layout)) *x64-dyn-min-semispace*) 1)) ; mov rsi, least - 1
      (b #x48 #x39 #xF2) (jcc #x86 :fixed)                        ; cmp rdx, rsi ; jbe fixed
      (b #x48 #x8D #x34 #x17)                                     ; lea rsi, [rdi+rdx]: to
      (st #x48 #x34 #x08)                                         ; [+8]
      ;; limit = to - min(16 MB, size/16)
      (b #x49 #x89 #xD0 #x49 #xC1 #xE8 #x04)                      ; mov r8, rdx ; shr r8, 4
      (b #x41 #xB9) (mvm-emit-u32 buf #x1000000)                  ; mov r9d, 16 MB
      (b #x4D #x39 #xC8 #x76 #x03 #x4D #x89 #xC8)                 ; cmp r8, r9 ; jbe +3 ; mov r8, r9
      (b #x49 #x89 #xF1 #x4D #x29 #xC1)                           ; mov r9, rsi ; sub r9, r8
      (st #x4C #x0C #x18)                                         ; [+18] limit
      ;; pages = (data end - from) >> 12; the start bitmap's bytes = (data end - from) >> 7
      (b #x49 #x89 #xD8 #x49 #x29 #xF8)                           ; mov r8, rbx ; sub r8, rdi
      (b #x4D #x89 #xC1 #x49 #xC1 #xE9 #x0C)                      ; mov r9, r8 ; shr r9, 12
      (st #x4C #x0C #x28)                                         ; [+28] pages
      (b #x49 #xC1 #xE8 #x07)                                     ; shr r8, 7
      (b #x4A #x8D #x54 #x08 #x3F #x48 #x83 #xE2 #xC0)            ; rdx = (E + pages + 63) & -64
      (st #x48 #x14 #x30)                                         ; [+30] bitmap
      (b #x4A #x8D #x74 #x02 #x3F #x48 #x83 #xE6 #xC0)            ; rsi = (rdx + bm + 63) & -64
      (st #x48 #x34 #x38)                                         ; [+38] freelist
      (b #x4A #x8D #x7C #x8E #x3F #x48 #x83 #xE7 #xC0)            ; rdi = (rsi + 4 pages + 63) & -64
      (b #x48 #x89 #xF9 #x48 #x29 #xD1)                           ; rcx = rdi - rdx
      (st #x48 #x0C #x40)                                         ; [+40] kind delta
      (b #x4A #x8D #x8C #x07) (mvm-emit-u32 buf #xFFF)            ; lea rcx, [rdi+r8+#xFFF]
      (b #x48 #x81 #xE1) (mvm-emit-u32 buf #xFFFFF000)            ; and rcx, -4 KB
      (st #x48 #x0C #x50)                                         ; [+50] metadata end
      (b #x4C #x39 #xD1) (jcc #x87 :fixed)                        ; cmp rcx, r10 ; ja fixed
      (b #x48 #xC7 #x04 #x25) (mvm-emit-u32 buf (+ blk #x60)) (mvm-emit-u32 buf 1)  ; [+60] = 1
      (jcc nil :done)
      (here :fixed)
      (let ((off 0))
        (dolist (v (x64-static-layout))
          (imm64 #x48 #xB8 v) (st #x48 #x04 off)                  ; mov rax, v ; mov [blk+off], rax
          (setq off (+ off 8))))
      (b #x48 #xC7 #x04 #x25) (mvm-emit-u32 buf (+ blk #x60)) (mvm-emit-u32 buf 2)  ; [+60] = 2
      (here :done)
      (b #x41 #x5B #x41 #x5A #x41 #x59 #x41 #x58 #x5F #x5E #x5A #x59 #x5B #x58)
      (dolist (f fixups)
        (uefi-patch-rel32 buf (cdr f) (cdr (assoc (car f) marks)))))))

(defun emit-uefi-core-try-at (buf mem pages start step limit end-limit)
  "AllocateAddress for the core (EfiLoaderData, [rsp+PAGES] pages, the address in [rsp+MEM]) at
   START, START+STEP, ... while below LIMIT -- and, given END-LIMIT, while the core would end at
   or below it.  The positions of the rel32s to patch to where it succeeded; on falling through,
   none did.  The candidate is kept in 8 bytes of this stub's own section."
  (flet ((b (&rest xs) (dolist (x xs) (mvm-emit-byte buf x)))
         (rel-here () (prog1 (mvm-buffer-position buf) (mvm-emit-u32 buf 0)))
         (rip-disp (cell) (ldb (byte 32 0) (- cell (+ (mvm-buffer-position buf) 4)))))
    (b #xEB 8)
    (let ((cell (mvm-buffer-position buf)) (outs nil) (to-have nil) (got nil))
      (dotimes (i 8) (b 0))                                  ; the next candidate (0: START)
      (let ((top (mvm-buffer-position buf)))
        (b #x48 #x8B #x05) (mvm-emit-u32 buf (rip-disp cell))  ; mov rax, [cell]
        (b #x48 #x85 #xC0 #x0F #x85) (setq to-have (rel-here)) ; test rax, rax ; jnz have
        (uefi-emit-mov-reg-imm64 buf +rax+ start)
        (uefi-patch-rel32 buf to-have)
        (uefi-emit-mov-reg-imm64 buf +r11+ limit)
        (b #x4C #x39 #xD8 #x0F #x83) (push (rel-here) outs)     ; cmp rax, r11 ; jae out
        (when end-limit
          (uefi-emit-mov-reg-mem buf +r11+ +rsp+ pages)
          (b #x49 #xC1 #xE3 12)                                ; shl r11, 12
          (b #x49 #x01 #xC3)                                   ; add r11, rax: the end
          (uefi-emit-mov-reg-imm64 buf +r10+ end-limit)
          (b #x4D #x39 #xD3 #x0F #x87) (push (rel-here) outs))  ; cmp r11, r10 ; ja out
        (uefi-emit-mov-mem-reg buf +rsp+ mem +rax+)
        (b #x4C #x8D #x98) (mvm-emit-u32 buf step)           ; lea r11, [rax+step]
        (b #x4C #x89 #x1D) (mvm-emit-u32 buf (rip-disp cell))  ; mov [cell], r11
        (uefi-emit-mov-reg-imm64 buf +rcx+ 2)                ; AllocateAddress
        (uefi-emit-mov-reg-imm64 buf +rdx+ 2)                ; EfiLoaderData
        (uefi-emit-mov-reg-mem buf +r8+ +rsp+ pages)
        (uefi-emit-lea-rsp buf +r9+ mem)
        (uefi-rec-imm32 buf #x1B0E0 12)
        (uefi-emit-call-mem buf +r14+ +efi-bs-allocate-pages+)
        (b #x48 #x85 #xC0 #x0F #x84) (push (rel-here) got)    ; test rax, rax ; jz got
        (b #xE9) (mvm-emit-u32 buf (ldb (byte 32 0) (- top (+ (mvm-buffer-position buf) 4))))) ; jmp top
      (dolist (o outs) (uefi-patch-rel32 buf o))
      got)))

(defun emit-uefi-core-read-file (buf file size mem pages)
  "The opened file at [rsp+FILE]: its size, AllocatePages for it at *UEFI-CORE-ADDR* (else any
   pages below 4 GB, moved after ExitBootServices), Read, Close -- the record's steps 5..10.
   EMIT-UEFI-CORE-LOAD's; the frame offsets are the caller's."
  (flet ((patch (positions target)
           (dolist (p positions)
             (let ((rel (- target (+ p 4))) (bytes (mvm-buffer-bytes buf)))
               (dotimes (k 4) (setf (aref bytes (+ p k)) (ldb (byte 8 (* 8 k)) rel)))))))
      ;; the size: file->SetPosition(file, -1), GetPosition(file, &size), SetPosition(file, 0)
      (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ file)
      (uefi-emit-mov-reg-imm64 buf +rdx+ #xFFFFFFFFFFFFFFFF)
      (uefi-rec-imm32 buf #x1B0E0 5)
      (uefi-emit-call-mem buf +rcx+ #x38)
      (uefi-rec-eax buf #x1B0E8)
      (let ((close-fails nil))
        (flet ((test-close ()
                 (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
                 (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85)
                 (push (mvm-buffer-position buf) close-fails)
                 (mvm-emit-u32 buf 0)))
          (test-close)
          (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ file)
          (uefi-emit-lea-rsp buf +rdx+ size)
          (uefi-rec-imm32 buf #x1B0E0 6)
      (uefi-emit-call-mem buf +rcx+ #x30)
      (uefi-rec-eax buf #x1B0E8)
          (test-close)
          (uefi-emit-mov-reg-mem buf +rax+ +rsp+ size)                ; the size it reports:
          (uefi-rec-rax buf #x1B0F0)                                 ; mov [record size], rax
          (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)          ; xor eax, eax (status 0 stays tested)
          (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ file)
          (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xD2)       ; xor edx, edx
          (uefi-rec-imm32 buf #x1B0E0 7)
      (uefi-emit-call-mem buf +rcx+ #x38)
      (uefi-rec-eax buf #x1B0E8)
          (test-close)
          ;; AllocatePages(AllocateAddress, EfiLoaderData, (size + 4095) >> 12, &mem = 0x20000000).
          ;; The page count is kept at [rsp+pages]: a call clobbers R8.
          (uefi-emit-mov-reg-mem buf +r8+ +rsp+ size)
          (mvm-emit-byte buf #x49) (mvm-emit-byte buf #x81) (mvm-emit-byte buf #xC0)
          (mvm-emit-u32 buf 4095)                                  ; add r8, 4095
          (mvm-emit-byte buf #x49) (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE8)
          (mvm-emit-byte buf 12)                                   ; shr r8, 12
          (uefi-emit-mov-mem-reg buf +rsp+ pages +r8+)
          (uefi-emit-mov-reg-imm64 buf +rax+ *uefi-core-addr*)
          (uefi-emit-mov-mem-reg buf +rsp+ mem +rax+)
          (uefi-emit-mov-reg-imm64 buf +rcx+ 2)
          (uefi-emit-mov-reg-imm64 buf +rdx+ 2)
          (uefi-emit-lea-rsp buf +r9+ mem)
          (uefi-rec-imm32 buf #x1B0E0 8)
      (uefi-emit-call-mem buf +r14+ +efi-bs-allocate-pages+)
      (uefi-rec-eax buf #x1B0E8)
          ;; THE FIXED ADDRESS MAY BE THE FIRMWARE'S: then any pages below 4 GB
          ;; (AllocateMaxAddress), the address kept at #x1B0F8, and the entry stub moves the core
          ;; to 0x20000000 once ExitBootServices has made that memory ours (EMIT-UEFI-CORE-MOVE).
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0) ; test rax, rax
          (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x84)        ; jz rel32: the fixed address
          (let ((at-fixed (mvm-buffer-position buf)))
            (mvm-emit-u32 buf 0)
            ;; remapped: first above 4 GB, out of the sized heap's run (AllocateMaxAddress alone
            ;; is no help: OVMF hands out the top of the RAM BELOW 4 GB) -- AllocateAddress at
            ;; 4 GB, then every 256 MB to 12 GB; then between the core's own address and the
            ;; heap's base, ending at or below it (a machine with no RAM above 4 GB: firmware
            ;; that keeps only a little at 0x40000000 leaves room there) -- else any address
            (let ((to-got nil))
              (when (uefi-core-remap-p)
                (setq to-got
                      (append (emit-uefi-core-try-at buf mem pages #x100000000 #x10000000 #x300000000 nil)
                              (emit-uefi-core-try-at buf mem pages (+ *uefi-core-addr* #x1000000) #x1000000
                                                     *x64-dyn-heap-base* *x64-dyn-heap-base*))))
            ;; remapped: any address, and 2 MB more to align the start to a page-directory entry
            (uefi-emit-mov-reg-imm64 buf +rax+ (if (uefi-core-remap-p) #xFFFFFFFFFFFFF000 #xFFFFF000))
            (uefi-emit-mov-mem-reg buf +rsp+ mem +rax+)
            (uefi-emit-mov-reg-imm64 buf +rcx+ 1)                  ; AllocateMaxAddress
            (uefi-emit-mov-reg-imm64 buf +rdx+ 2)
            (uefi-emit-mov-reg-mem buf +r8+ +rsp+ pages)
            (when (uefi-core-remap-p)
              (mvm-emit-byte buf #x49) (mvm-emit-byte buf #x81) (mvm-emit-byte buf #xC0)
              (mvm-emit-u32 buf 512))                              ; add r8, 512
            (uefi-emit-lea-rsp buf +r9+ mem)
            (uefi-rec-imm32 buf #x1B0E0 11)
      (uefi-emit-call-mem buf +r14+ +efi-bs-allocate-pages+)
      (uefi-rec-eax buf #x1B0E8)
            (test-close)
            (dolist (p to-got) (uefi-patch-rel32 buf p))
            (uefi-emit-mov-reg-mem buf +rax+ +rsp+ mem)
            (when (uefi-core-remap-p)
              (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x05) (mvm-emit-u32 buf #x1FFFFF) ; add rax, 2 MB-1
              (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFE00000) ; and rax, -2 MB
              (uefi-emit-mov-mem-reg buf +rsp+ mem +rax+))
            (uefi-rec-rax buf #x1B0F8)                             ; the address to move (or map) from
            (patch (list at-fixed) (mvm-buffer-position buf))))
          ;; file->Read(file, &size, mem); a failure clears the magic and cancels the move
          (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ file)
          (uefi-emit-lea-rsp buf +rdx+ size)
          (uefi-emit-mov-reg-mem buf +r8+ +rsp+ mem)
          (uefi-rec-imm32 buf #x1B0E0 9)
      (uefi-emit-call-mem buf +rcx+ #x20)
      (uefi-rec-eax buf #x1B0E8)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
          (mvm-emit-byte buf #x74)                                 ; jz: read ok
          (let ((jz-at (mvm-buffer-position buf)))
            (mvm-emit-byte buf 0)
            (uefi-emit-mov-reg-mem buf +rdi+ +rsp+ mem)
            (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x07)
            (mvm-emit-u32 buf 0)                                   ; mov qword [rdi], 0
            (uefi-rec-imm32 buf #x1B0F8 0)
            (uefi-rec-imm32 buf #x1B0FC 0)
            (setf (aref (mvm-buffer-bytes buf) jz-at) (- (mvm-buffer-position buf) (+ jz-at 1)))))
        ;; close: file->Close(file)
        (patch close-fails (mvm-buffer-position buf))
        (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ file)
        (uefi-rec-imm32 buf #x1B0E0 10)
      (uefi-emit-call-mem buf +rcx+ #x10)
      (uefi-rec-eax buf #x1B0E8))))

(defun emit-uefi-core-move (buf)
  "After ExitBootServices: a core EMIT-UEFI-CORE-LOAD had to read elsewhere (its address at
   #x1B0F8, 0 when it read to 0x20000000 itself) is moved to 0x20000000 -- memmove, backward when
   the two ranges overlap with the source below.  Under *UEFI-CORE-REMAP* nothing moves (the
   record is still copied): EMIT-UEFI-CORE-REMAP maps the core where it was read.  Boot-services memory is ours by now; the core
   was in LoaderData pages, which the firmware no longer touches either.  Size: #x1B0F0."
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x)))
         (rel32-here () (prog1 (mvm-buffer-position buf) (mvm-emit-u32 buf 0)))
         (land (pos)
           (let ((rel (- (mvm-buffer-position buf) (+ pos 4))) (bytes (mvm-buffer-bytes buf)))
             (dotimes (k 4) (setf (aref bytes (+ pos k)) (ldb (byte 8 (* 8 k)) rel))))))
    (b #x56 #x57 #x51 #x50)                                   ; push rsi, rdi, rcx, rax
    ;; the loader's record, out of the stub to #x1B0E0..#x1B0FF (see *UEFI-CORE-RECORD-AT*)
    (dotimes (q 4)
      (let ((d (uefi-rec-disp buf (+ #x1B0E0 (* 8 q)) 7)))
        (b #x48 #x8B #x05) (mvm-emit-u32 buf (ldb (byte 32 0) d)))  ; mov rax, [rip+record+8q]
      (b #x48 #x89 #x04 #x25) (mvm-emit-u32 buf (+ #x1B0E0 (* 8 q)))) ; mov [#x1B0E0+8q], rax
    (b #x48 #x8B #x34 #x25) (mvm-emit-u32 buf #x1B0F8)        ; mov rsi, [#x1B0F8]
    (b #x48 #x85 #xF6)                                        ; test rsi, rsi
    (b #x0F #x84)                                             ; jz done
    (if (uefi-core-remap-p)
        ;; nothing to move: EMIT-UEFI-CORE-REMAP maps it where it is
        (land (rel32-here))
        (let ((to-done (rel32-here)) (to-fwd1 nil) (to-fwd2 nil) (to-done2 nil))
          (uefi-emit-mov-reg-imm64 buf +rdi+ *uefi-core-addr*)    ; rdi = where the core goes
          (b #x48 #x8B #x0C #x25) (mvm-emit-u32 buf #x1B0F0)      ; mov rcx, [#x1B0F0]
          (b #x48 #x39 #xFE)                                      ; cmp rsi, rdi
          (b #x0F #x83) (setq to-fwd1 (rel32-here))               ; jae forward
          (b #x48 #x8D #x04 #x0E)                                 ; lea rax, [rsi+rcx]
          (b #x48 #x39 #xF8)                                      ; cmp rax, rdi
          (b #x0F #x86) (setq to-fwd2 (rel32-here))               ; jbe forward
          (b #x48 #x8D #x74 #x0E #xFF)                            ; lea rsi, [rsi+rcx-1]
          (b #x48 #x8D #x7C #x0F #xFF)                            ; lea rdi, [rdi+rcx-1]
          (b #xFD #xF3 #xA4 #xFC)                                 ; std ; rep movsb ; cld
          (b #xE9) (setq to-done2 (rel32-here))                   ; jmp done
          (land to-fwd1) (land to-fwd2)
          (b #xFC #xF3 #xA4)                                      ; forward: cld ; rep movsb
          (land to-done) (land to-done2)))
    (b #x58 #x59 #x5F #x5E)))                                 ; pop rax, rcx, rdi, rsi

;;; ============================================================
;;; The JIT arena's RAM: wherever the firmware has it, 2 MB at a time
;;; ============================================================
;;; The runtime JIT's arena is the virtual range [#x30000000, #x38000000) (translate-x64
;;; %X64-BARE-JIT-LO / -HI), and a saved core puts its code back there.  Identity-mapped, that
;;; needed RAM up to 896 MB, so a smaller machine -- or firmware holding memory there -- could
;;; not run a core.  Each of the arena's 64 page-directory entries maps 2 MB on its own, so the
;;; RAM behind them need not be one block: before ExitBootServices the stub claims 2 MB pages
;;; one at a time (AllocatePages, AllocateAddress), from just below 4 GB down to the end of the
;;; core (*UEFI-CORE-ADDR* + its size; the image, heap and stack are below that), and once the
;;; identity map is built points the arena's entries at them in order.  Every address a
;;; translator, core or table holds stays the same.  Two exclusions:
;;; - no page from physical [#x30000000, #x38000000): an arena entry left identity-mapped (too
;;;   few pages) would alias it;
;;; - no remap at all when the stub's own code or stack is in that virtual range, since they
;;;   are still in use after CR3 is loaded (measured under OVMF they are near the top of RAM).
;;; Entries without a page stay identity-mapped, as before.  The pages are kept in 512 bytes of
;;; this stub's own section until the machine is ours; the number mapped is published at
;;; #x1B0D8.  %CORE-PRE-RESTORE tests that each arena page is RAM.

(defconstant +uefi-arena-va+ #x30000000)
;; The arena's virtual base for THIS build: +UEFI-ARENA-VA+ unless a layout moves it (the
;; attested builder's, build-cl-repl-common *X64-BUILDER-HEAP-P*: its heap runs through
;; 0x30000000).  It must agree with translate-x64's %X64-BARE-JIT-LO.
(defvar *uefi-arena-va* +uefi-arena-va+)
(defconstant +uefi-arena-pdes+ 64)
(defvar *uefi-arena-pa-at* nil "The stub buffer position of the arena's 64 page slots.")

(defun uefi-arena-slot-disp (buf insn-len)
  (ldb (byte 32 0) (- *uefi-arena-pa-at* (+ (mvm-buffer-position buf) insn-len))))

(defun uefi-patch-rel32 (buf at &optional (to (mvm-buffer-position buf)))
  (let ((rel (ldb (byte 32 0) (- to (+ at 4)))) (bytes (mvm-buffer-bytes buf)))
    (dotimes (k 4) (setf (aref bytes (+ at k)) (ldb (byte 8 (* 8 k)) rel)))))

(defun emit-uefi-arena-alloc (buf)
  "Before ExitBootServices, after EMIT-UEFI-CORE-LOAD (whose record says the core's size)."
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x))))
    (b #xE9) (mvm-emit-u32 buf (* 8 +uefi-arena-pdes+))  ; jmp over the slots
    (setq *uefi-arena-pa-at* (mvm-buffer-position buf))
    (dotimes (i (* 8 +uefi-arena-pdes+)) (b 0))
    ;; frame: [rsp+32] the page (in/out), [rsp+40] the candidate, [rsp+48] pages taken,
    ;; [rsp+56] the floor.  8 pushes + 72 keeps RSP 16-aligned for the calls.
    (uefi-emit-sub-rsp buf 72)
    (uefi-emit-mov-reg-imm64 buf +rax+ #xFFE00000)
    (uefi-emit-mov-mem-reg buf +rsp+ 40 +rax+)
    (b #x31 #xC0) (uefi-emit-mov-mem-reg buf +rsp+ 48 +rax+)
    ;; floor = the core's address + its size (the record's), rounded up to 2 MB
    (b #x48 #x8B #x05) (mvm-emit-u32 buf (ldb (byte 32 0) (uefi-rec-disp buf #x1B0F0 4)))
    (let ((v (+ *uefi-core-addr* #x1FFFFF)))
      (if (< v #x80000000)
          (progn (b #x48 #x05) (mvm-emit-u32 buf v))                 ; add rax, imm32
          ;; an archive above 2 GB (the attested builder's layout): ADD's imm32 is
          ;; sign-extended, which made the floor ~2^64 and the stub took no page
          (progn (b #x49 #xBB) (mvm-emit-u32 buf v) (mvm-emit-u32 buf 0)  ; movabs r11, v
                 (b #x4C #x01 #xD8))))                                  ; add rax, r11
    (b #x48 #x25) (mvm-emit-u32 buf #xFFE00000)                ; and rax, -2 MB
    (uefi-emit-mov-mem-reg buf +rsp+ 56 +rax+)
    (let ((top (mvm-buffer-position buf)) (to-done1 nil) (to-done2 nil) (to-next nil) (to-next2 nil))
      ;; candidate below the floor: done
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 40)
      (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 56)
      (b #x48 #x39 #xC8)                                        ; cmp rax, rcx
      (b #x0F #x82) (setq to-done1 (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)  ; jb done
      ;; in [#x30000000, #x38000000): skip
      (b #x48 #x8D #x88) (mvm-emit-u32 buf (ldb (byte 32 0) (- *uefi-arena-va*))) ; lea rcx,[rax-va]
      (b #x48 #x81 #xF9) (mvm-emit-u32 buf (* #x200000 +uefi-arena-pdes+))       ; cmp rcx, 128 MB
      (b #x0F #x82) (setq to-next (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)   ; jb next
      (uefi-emit-mov-mem-reg buf +rsp+ 32 +rax+)
      (uefi-emit-mov-reg-imm64 buf +rcx+ 2)               ; AllocateAddress
      (uefi-emit-mov-reg-imm64 buf +rdx+ 2)               ; EfiLoaderData
      (uefi-emit-mov-reg-imm64 buf +r8+ 512)              ; 2 MB
      (uefi-emit-lea-rsp buf +r9+ 32)
      (uefi-emit-call-mem buf +r14+ +efi-bs-allocate-pages+)
      (b #x48 #x85 #xC0)                                  ; test rax, rax
      (b #x0F #x85) (setq to-next2 (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)  ; jnz next
      ;; slots[taken] = the page; taken++; 64 taken: done
      (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 48)
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 40)
      (b #x48 #x8D #x15) (mvm-emit-u32 buf (uefi-arena-slot-disp buf 4))  ; lea rdx, [slots]
      (b #x48 #x89 #x04 #xCA)                             ; mov [rdx+rcx*8], rax
      (b #x48 #xFF #xC1)                                  ; inc rcx
      (uefi-emit-mov-mem-reg buf +rsp+ 48 +rcx+)
      (b #x48 #x83 #xF9 +uefi-arena-pdes+)                ; cmp rcx, 64
      (b #x0F #x83) (setq to-done2 (mvm-buffer-position buf)) (mvm-emit-u32 buf 0)  ; jae done
      ;; next: candidate -= 2 MB
      (uefi-patch-rel32 buf to-next) (uefi-patch-rel32 buf to-next2)
      (uefi-emit-mov-reg-mem buf +rax+ +rsp+ 40)
      (b #x48 #x2D) (mvm-emit-u32 buf #x200000)           ; sub rax, 2 MB
      (uefi-emit-mov-mem-reg buf +rsp+ 40 +rax+)
      (b #xE9) (mvm-emit-u32 buf (ldb (byte 32 0) (- top (+ (mvm-buffer-position buf) 4))))
      (uefi-patch-rel32 buf to-done1) (uefi-patch-rel32 buf to-done2))
    (uefi-emit-add-rsp buf 72)))

(defun emit-uefi-core-remap (buf)
  "After the identity map is filled, before CR3 is loaded: when the core was read elsewhere
   (its 2 MB-aligned address at #x1B0F8, its size at #x1B0F0), the page-directory entries of
   [*UEFI-CORE-ADDR*, + size) onto it -- at most up to the sized heap's base."
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x))))
    (let ((max-pdes (ash (- *x64-dyn-heap-base* *uefi-core-addr*) -21)) (to-done nil))
      (b #x48 #x8B #x34 #x25) (mvm-emit-u32 buf #x1B0F8)     ; mov rsi, [#x1B0F8]
      (b #x48 #x85 #xF6)                                     ; test rsi, rsi
      (b #x0F #x84) (setq to-done (mvm-buffer-position buf)) (mvm-emit-u32 buf 0) ; jz done
      (b #x48 #x8B #x0C #x25) (mvm-emit-u32 buf #x1B0F0)     ; mov rcx, [#x1B0F0]: bytes
      (b #x48 #x81 #xC1) (mvm-emit-u32 buf #x1FFFFF)         ; add rcx, 2 MB-1
      (b #x48 #xC1 #xE9 21)                                  ; shr rcx, 21: entries
      (b #x48 #x81 #xF9) (mvm-emit-u32 buf max-pdes)         ; cmp rcx, max
      (b #x76 #x05) (b #xB9) (mvm-emit-u32 buf max-pdes)     ; jbe +5 ; mov ecx, max
      (uefi-emit-mov-reg-imm64 buf +rdi+ (+ +x64-page-tables-addr+ #x2000
                                            (* 8 (ash *uefi-core-addr* -21))))
      (let ((top (mvm-buffer-position buf)))
        (b #x48 #x89 #xF0)                                   ; mov rax, rsi
        (b #x48 #x0D) (mvm-emit-u32 buf #x83)                ; or rax, 0x83
        (b #x48 #x89 #x07)                                   ; mov [rdi], rax
        (b #x48 #x81 #xC6) (mvm-emit-u32 buf #x200000)       ; add rsi, 2 MB
        (b #x48 #x83 #xC7 8)                                 ; add rdi, 8
        (b #x48 #xFF #xC9)                                   ; dec rcx
        (b #x0F #x85) (mvm-emit-u32 buf (ldb (byte 32 0) (- top (+ (mvm-buffer-position buf) 4)))))
      (uefi-patch-rel32 buf to-done))))

;;; ---- a framebuffer above 4 GB -----------------------------------------------------------------
;;; The identity map covers the first 4 GB.  Recent Intel laptops (11th generation on) and some AMD
;;; ones have the screen's BAR above that (#x40_0000_0000 is usual), and the stub's own console draws
;;; there next: unmapped, a page fault nobody sees, so a black screen.  The 1 GB that holds it is
;;; mapped too, in 2 MB pages, from two pages of low RAM only an SNP build uses (snp-x64.lisp).
(defconstant +fb-high-pdpt+ #x19000)
(defconstant +fb-high-pd+   #x1E000)
(defun emit-uefi-map-high-screen (buf)
  "After the identity map is filled, before CR3 is loaded: GOP's framebuffer, when it is above 4 GB."
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x))))
    (let ((outs nil) own)
      (b #x83 #x3C #x25) (mvm-emit-u32 buf +fb-valid-addr+) (b 1)     ; cmp dword [valid], 1
      (push (uefi-emit-jcc32 buf #x85) outs)
      (b #x48 #x8B #x34 #x25) (mvm-emit-u32 buf +fb-info-base+)       ; mov rsi, [base]
      (b #x48 #xD1 #xEE)                                              ; shr rsi, 1 (untag)
      (b #x48 #x89 #xF0) (b #x48 #xC1 #xE8 32)                        ; mov rax, rsi ; shr rax, 32
      (push (uefi-emit-jcc32 buf #x84) outs)                          ; jz: below 4 GB
      ;; the page directory: 512 pages of 2 MB from the 1 GB boundary below the base
      (b #x48 #x89 #xF2)                                              ; mov rdx, rsi
      (b #x48 #xC1 #xEA 30) (b #x48 #xC1 #xE2 30)                     ; shr rdx, 30 ; shl rdx, 30
      (b #x48 #x81 #xCA) (mvm-emit-u32 buf #x83)                      ; or rdx, 0x83
      (uefi-emit-mov-reg-imm64 buf +rdi+ +fb-high-pd+)
      (b #xB9) (mvm-emit-u32 buf 512)                                 ; mov ecx, 512
      (let ((top (mvm-buffer-position buf)))
        (b #x48 #x89 #x17)                                            ; mov [rdi], rdx
        (b #x48 #x81 #xC2) (mvm-emit-u32 buf #x200000)                ; add rdx, 2 MB
        (b #x48 #x83 #xC7 8)                                          ; add rdi, 8
        (b #xFF #xC9)                                                 ; dec ecx
        (b #x0F #x85) (mvm-emit-u32 buf (ldb (byte 32 0) (- top (+ (mvm-buffer-position buf) 4)))))
      ;; its table: the first 512 GB have one, any other gets its own
      (uefi-emit-mov-reg-imm64 buf +rdi+ (+ +x64-page-tables-addr+ #x1000))
      (b #x48 #x89 #xF2) (b #x48 #xC1 #xEA 39)                        ; mov rdx, rsi ; shr rdx, 39
      (b #x81 #xE2) (mvm-emit-u32 buf 511)                            ; and edx, 511
      (setq own (uefi-emit-jcc32 buf #x84))                           ; jz: the first
      (uefi-emit-mov-reg-imm64 buf +rdi+ +fb-high-pdpt+)
      (b #xB9) (mvm-emit-u32 buf 512)                                 ; mov ecx, 512
      (b #x31 #xC0) (b #xFC) (b #xF3 #x48 #xAB)                       ; xor eax, eax ; cld ; rep stosq
      (uefi-emit-mov-reg-imm64 buf +rdi+ +fb-high-pdpt+)
      (b #x48 #xC7 #x04 #xD5) (mvm-emit-u32 buf +x64-page-tables-addr+) ; mov qword [pml4 + rdx*8],
      (mvm-emit-u32 buf (logior +fb-high-pdpt+ 3))                    ;   pdpt | 3
      (emit-x64-patch-jmp32 buf (list own) (mvm-buffer-position buf))
      (b #x48 #x89 #xF1) (b #x48 #xC1 #xE9 30)                        ; mov rcx, rsi ; shr rcx, 30
      (b #x81 #xE1) (mvm-emit-u32 buf 511)                            ; and ecx, 511
      (b #x48 #xC7 #x04 #xCF) (mvm-emit-u32 buf (logior +fb-high-pd+ 3)) ; mov qword [rdi+rcx*8], pd | 3
      (emit-x64-patch-jmp32 buf outs (mvm-buffer-position buf)))))

(defun emit-uefi-arena-remap (buf)
  "After the identity map is filled, before CR3 is loaded: the arena's PDEs onto its pages."
  (flet ((b (&rest bytes) (dolist (x bytes) (mvm-emit-byte buf x))))
    (b #x31 #xC9)                                       ; ecx = 0: pages mapped
    ;; the stub's code and stack must not be in the arena's virtual range
    (let ((skips nil))
      (b #x48 #x8D #x05) (mvm-emit-u32 buf 0)           ; lea rax, [rip]
      (dolist (reg '(:rip :rsp))
        (when (eq reg :rsp) (b #x48 #x89 #xE0))         ; mov rax, rsp
        (b #x48 #x2D) (mvm-emit-u32 buf *uefi-arena-va*) ; sub rax, va
        (b #x48 #x3D) (mvm-emit-u32 buf (* #x200000 +uefi-arena-pdes+)) ; cmp rax, 128 MB
        (b #x0F #x82) (push (mvm-buffer-position buf) skips) (mvm-emit-u32 buf 0)) ; jb skip
      (b #x48 #x8D #x35) (mvm-emit-u32 buf (uefi-arena-slot-disp buf 4))  ; lea rsi, [slots]
      (uefi-emit-mov-reg-imm64 buf +rdi+ (+ +x64-page-tables-addr+ #x2000
                                            (* 8 (ash *uefi-arena-va* -21))))
      (let ((top (mvm-buffer-position buf)) (to-skip nil))
        (b #x48 #x8B #x04 #xCE)                         ; mov rax, [rsi+rcx*8]
        (b #x48 #x85 #xC0)                              ; test rax, rax
        (b #x0F #x84) (setq to-skip (mvm-buffer-position buf)) (mvm-emit-u32 buf 0) ; jz: no more
        (b #x48 #x0D) (mvm-emit-u32 buf #x83)           ; or rax, 0x83
        (b #x48 #x89 #x04 #xCF)                         ; mov [rdi+rcx*8], rax
        (b #xFF #xC1)                                   ; inc ecx
        (b #x83 #xF9 +uefi-arena-pdes+)                 ; cmp ecx, 64
        (b #x0F #x82) (mvm-emit-u32 buf (ldb (byte 32 0) (- top (+ (mvm-buffer-position buf) 4))))
        (push to-skip skips))
      (dolist (p skips) (uefi-patch-rel32 buf p)))
    (b #x89 #x0C #x25) (mvm-emit-u32 buf #x1B0D8)       ; mov [#x1B0D8], ecx: pages mapped
    (b #xC7 #x04 #x25) (mvm-emit-u32 buf #x1B0DC) (mvm-emit-u32 buf 0)))

;;; ============================================================
;;; Font Data — 8×8 bitmap font, ASCII 32–126 (95 glyphs)
;;; ============================================================

(defun font-rows-to-qword (r0 r1 r2 r3 r4 r5 r6 r7)
  "Pack 8 font row bytes into a little-endian qword for STOSQ."
  (logior r0 (ash r1 8) (ash r2 16) (ash r3 24)
          (ash r4 32) (ash r5 40) (ash r6 48) (ash r7 56)))

(defvar *font-8x8-qwords*
  (mapcar (lambda (rows) (apply #'font-rows-to-qword rows))
    '(;; 32 space
      (#x00 #x00 #x00 #x00 #x00 #x00 #x00 #x00)
      ;; 33 !
      (#x18 #x3C #x3C #x18 #x18 #x00 #x18 #x00)
      ;; 34 "
      (#x6C #x6C #x6C #x00 #x00 #x00 #x00 #x00)
      ;; 35 #
      (#x6C #x6C #xFE #x6C #xFE #x6C #x6C #x00)
      ;; 36 $
      (#x18 #x3E #x60 #x3C #x06 #x7C #x18 #x00)
      ;; 37 %
      (#x00 #xC6 #xCC #x18 #x30 #x66 #xC6 #x00)
      ;; 38 &
      (#x38 #x6C #x38 #x76 #xDC #xCC #x76 #x00)
      ;; 39 '
      (#x18 #x18 #x30 #x00 #x00 #x00 #x00 #x00)
      ;; 40 (
      (#x0C #x18 #x30 #x30 #x30 #x18 #x0C #x00)
      ;; 41 )
      (#x30 #x18 #x0C #x0C #x0C #x18 #x30 #x00)
      ;; 42 *
      (#x00 #x66 #x3C #xFF #x3C #x66 #x00 #x00)
      ;; 43 +
      (#x00 #x18 #x18 #x7E #x18 #x18 #x00 #x00)
      ;; 44 ,
      (#x00 #x00 #x00 #x00 #x00 #x18 #x18 #x30)
      ;; 45 -
      (#x00 #x00 #x00 #x7E #x00 #x00 #x00 #x00)
      ;; 46 .
      (#x00 #x00 #x00 #x00 #x00 #x18 #x18 #x00)
      ;; 47 /
      (#x06 #x0C #x18 #x30 #x60 #xC0 #x80 #x00)
      ;; 48 0
      (#x3C #x66 #x6E #x76 #x66 #x66 #x3C #x00)
      ;; 49 1
      (#x18 #x38 #x18 #x18 #x18 #x18 #x7E #x00)
      ;; 50 2
      (#x3C #x66 #x06 #x1C #x30 #x60 #x7E #x00)
      ;; 51 3
      (#x3C #x66 #x06 #x1C #x06 #x66 #x3C #x00)
      ;; 52 4
      (#x0C #x1C #x3C #x6C #xFE #x0C #x0C #x00)
      ;; 53 5
      (#x7E #x60 #x7C #x06 #x06 #x66 #x3C #x00)
      ;; 54 6
      (#x1C #x30 #x60 #x7C #x66 #x66 #x3C #x00)
      ;; 55 7
      (#x7E #x06 #x0C #x18 #x30 #x30 #x30 #x00)
      ;; 56 8
      (#x3C #x66 #x66 #x3C #x66 #x66 #x3C #x00)
      ;; 57 9
      (#x3C #x66 #x66 #x3E #x06 #x0C #x38 #x00)
      ;; 58 :
      (#x00 #x00 #x18 #x00 #x00 #x18 #x00 #x00)
      ;; 59 ;
      (#x00 #x00 #x18 #x00 #x00 #x18 #x18 #x30)
      ;; 60 <
      (#x0C #x18 #x30 #x60 #x30 #x18 #x0C #x00)
      ;; 61 =
      (#x00 #x00 #x7E #x00 #x7E #x00 #x00 #x00)
      ;; 62 >
      (#x30 #x18 #x0C #x06 #x0C #x18 #x30 #x00)
      ;; 63 ?
      (#x3C #x66 #x06 #x0C #x18 #x00 #x18 #x00)
      ;; 64 @
      (#x3C #x66 #x6E #x6A #x6E #x60 #x3C #x00)
      ;; 65 A
      (#x18 #x3C #x66 #x66 #x7E #x66 #x66 #x00)
      ;; 66 B
      (#x7C #x66 #x66 #x7C #x66 #x66 #x7C #x00)
      ;; 67 C
      (#x3C #x66 #x60 #x60 #x60 #x66 #x3C #x00)
      ;; 68 D
      (#x78 #x6C #x66 #x66 #x66 #x6C #x78 #x00)
      ;; 69 E
      (#x7E #x60 #x60 #x78 #x60 #x60 #x7E #x00)
      ;; 70 F
      (#x7E #x60 #x60 #x78 #x60 #x60 #x60 #x00)
      ;; 71 G
      (#x3C #x66 #x60 #x6E #x66 #x66 #x3E #x00)
      ;; 72 H
      (#x66 #x66 #x66 #x7E #x66 #x66 #x66 #x00)
      ;; 73 I
      (#x7E #x18 #x18 #x18 #x18 #x18 #x7E #x00)
      ;; 74 J
      (#x06 #x06 #x06 #x06 #x06 #x66 #x3C #x00)
      ;; 75 K
      (#x66 #x6C #x78 #x70 #x78 #x6C #x66 #x00)
      ;; 76 L
      (#x60 #x60 #x60 #x60 #x60 #x60 #x7E #x00)
      ;; 77 M
      (#xC6 #xEE #xFE #xD6 #xC6 #xC6 #xC6 #x00)
      ;; 78 N
      (#xC6 #xE6 #xF6 #xDE #xCE #xC6 #xC6 #x00)
      ;; 79 O
      (#x3C #x66 #x66 #x66 #x66 #x66 #x3C #x00)
      ;; 80 P
      (#x7C #x66 #x66 #x7C #x60 #x60 #x60 #x00)
      ;; 81 Q
      (#x3C #x66 #x66 #x66 #x6A #x6C #x36 #x00)
      ;; 82 R
      (#x7C #x66 #x66 #x7C #x6C #x66 #x66 #x00)
      ;; 83 S
      (#x3C #x66 #x60 #x3C #x06 #x66 #x3C #x00)
      ;; 84 T
      (#x7E #x18 #x18 #x18 #x18 #x18 #x18 #x00)
      ;; 85 U
      (#x66 #x66 #x66 #x66 #x66 #x66 #x3C #x00)
      ;; 86 V
      (#x66 #x66 #x66 #x66 #x66 #x3C #x18 #x00)
      ;; 87 W
      (#xC6 #xC6 #xC6 #xD6 #xFE #xEE #xC6 #x00)
      ;; 88 X
      (#x66 #x66 #x3C #x18 #x3C #x66 #x66 #x00)
      ;; 89 Y
      (#x66 #x66 #x66 #x3C #x18 #x18 #x18 #x00)
      ;; 90 Z
      (#x7E #x06 #x0C #x18 #x30 #x60 #x7E #x00)
      ;; 91 [
      (#x3C #x30 #x30 #x30 #x30 #x30 #x3C #x00)
      ;; 92 backslash
      (#xC0 #x60 #x30 #x18 #x0C #x06 #x02 #x00)
      ;; 93 ]
      (#x3C #x0C #x0C #x0C #x0C #x0C #x3C #x00)
      ;; 94 ^
      (#x10 #x38 #x6C #xC6 #x00 #x00 #x00 #x00)
      ;; 95 _
      (#x00 #x00 #x00 #x00 #x00 #x00 #x00 #xFE)
      ;; 96 `
      (#x30 #x18 #x0C #x00 #x00 #x00 #x00 #x00)
      ;; 97 a
      (#x00 #x00 #x3C #x06 #x3E #x66 #x3E #x00)
      ;; 98 b
      (#x60 #x60 #x7C #x66 #x66 #x66 #x7C #x00)
      ;; 99 c
      (#x00 #x00 #x3C #x66 #x60 #x66 #x3C #x00)
      ;; 100 d
      (#x06 #x06 #x3E #x66 #x66 #x66 #x3E #x00)
      ;; 101 e
      (#x00 #x00 #x3C #x66 #x7E #x60 #x3C #x00)
      ;; 102 f
      (#x1C #x30 #x7C #x30 #x30 #x30 #x30 #x00)
      ;; 103 g
      (#x00 #x00 #x3E #x66 #x66 #x3E #x06 #x3C)
      ;; 104 h
      (#x60 #x60 #x7C #x66 #x66 #x66 #x66 #x00)
      ;; 105 i
      (#x18 #x00 #x38 #x18 #x18 #x18 #x3C #x00)
      ;; 106 j
      (#x06 #x00 #x0E #x06 #x06 #x66 #x66 #x3C)
      ;; 107 k
      (#x60 #x60 #x66 #x6C #x78 #x6C #x66 #x00)
      ;; 108 l
      (#x38 #x18 #x18 #x18 #x18 #x18 #x3C #x00)
      ;; 109 m
      (#x00 #x00 #xCC #xFE #xD6 #xC6 #xC6 #x00)
      ;; 110 n
      (#x00 #x00 #x7C #x66 #x66 #x66 #x66 #x00)
      ;; 111 o
      (#x00 #x00 #x3C #x66 #x66 #x66 #x3C #x00)
      ;; 112 p
      (#x00 #x00 #x7C #x66 #x66 #x7C #x60 #x60)
      ;; 113 q
      (#x00 #x00 #x3E #x66 #x66 #x3E #x06 #x06)
      ;; 114 r
      (#x00 #x00 #x7C #x66 #x60 #x60 #x60 #x00)
      ;; 115 s
      (#x00 #x00 #x3E #x60 #x3C #x06 #x7C #x00)
      ;; 116 t
      (#x30 #x30 #x7C #x30 #x30 #x30 #x1C #x00)
      ;; 117 u
      (#x00 #x00 #x66 #x66 #x66 #x66 #x3E #x00)
      ;; 118 v
      (#x00 #x00 #x66 #x66 #x66 #x3C #x18 #x00)
      ;; 119 w
      (#x00 #x00 #xC6 #xC6 #xD6 #xFE #x6C #x00)
      ;; 120 x
      (#x00 #x00 #x66 #x3C #x18 #x3C #x66 #x00)
      ;; 121 y
      (#x00 #x00 #x66 #x66 #x66 #x3E #x06 #x3C)
      ;; 122 z
      (#x00 #x00 #x7E #x0C #x18 #x30 #x7E #x00)
      ;; 123 {
      (#x0E #x18 #x18 #x70 #x18 #x18 #x0E #x00)
      ;; 124 |
      (#x18 #x18 #x18 #x18 #x18 #x18 #x18 #x00)
      ;; 125 }
      (#x70 #x18 #x18 #x0E #x18 #x18 #x70 #x00)
      ;; 126 ~
      (#x76 #xDC #x00 #x00 #x00 #x00 #x00 #x00))))

(defun emit-data-block (buf addr data-bytes)
  "Emit code to write DATA-BYTES (a list/vector of u8) at ADDR using STOSQ.
   Sets up RDI, CLD, then emits MOV RAX,imm64; STOSQ for each 8-byte chunk."
  (uefi-emit-mov-reg-imm64 buf +rdi+ addr)
  (mvm-emit-byte buf #xFC)  ; CLD
  (let* ((len (length data-bytes))
         (nqw (ceiling len 8)))
    (loop for i from 0 below nqw
          do (let ((qw 0))
               (loop for j from 0 below 8
                     for idx = (+ (* i 8) j)
                     when (< idx len)
                     do (setf qw (logior qw (ash (elt data-bytes idx) (* j 8)))))
               (uefi-emit-mov-reg-imm64 buf +rax+ qw)
               ;; stosq = REX.W STOSQ
               (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)))))

(defun emit-uefi-font-data (buf)
  "Emit code to write 8×8 bitmap font at 0x601000."
  ;; Each qword is one glyph (8 row bytes packed little-endian).
  (uefi-emit-mov-reg-imm64 buf +rdi+ +font-base+)
  (mvm-emit-byte buf #xFC)  ; CLD
  (dolist (qw *font-8x8-qwords*)
    (uefi-emit-mov-reg-imm64 buf +rax+ qw)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)))

;;; ============================================================
;;; PS/2 Scancode Tables
;;; ============================================================

(defun build-scancode-table (entries)
  "Build 128-byte table from list of (scancode . ascii) pairs."
  (let ((table (make-array 128 :element-type '(unsigned-byte 8) :initial-element 0)))
    (dolist (e entries)
      (setf (aref table (car e)) (cdr e)))
    table))

(defvar *ps2-scancode-normal*
  (build-scancode-table
    '((#x01 . 27)                                             ; ESC
      (#x02 . 49) (#x03 . 50) (#x04 . 51) (#x05 . 52)       ; 1 2 3 4
      (#x06 . 53) (#x07 . 54) (#x08 . 55) (#x09 . 56)       ; 5 6 7 8
      (#x0A . 57) (#x0B . 48) (#x0C . 45) (#x0D . 61)       ; 9 0 - =
      (#x0E .  8) (#x0F .  9)                                 ; BS TAB
      (#x10 . 113) (#x11 . 119) (#x12 . 101) (#x13 . 114)   ; q w e r
      (#x14 . 116) (#x15 . 121) (#x16 . 117) (#x17 . 105)   ; t y u i
      (#x18 . 111) (#x19 . 112) (#x1A . 91) (#x1B . 93)     ; o p [ ]
      (#x1C . 13)                                             ; Enter
      (#x1E . 97) (#x1F . 115) (#x20 . 100) (#x21 . 102)    ; a s d f
      (#x22 . 103) (#x23 . 104) (#x24 . 106) (#x25 . 107)   ; g h j k
      (#x26 . 108) (#x27 . 59) (#x28 . 39) (#x29 . 96)      ; l ; ' `
      (#x2B . 92)                                             ; backslash
      (#x2C . 122) (#x2D . 120) (#x2E . 99) (#x2F . 118)    ; z x c v
      (#x30 . 98) (#x31 . 110) (#x32 . 109)                  ; b n m
      (#x33 . 44) (#x34 . 46) (#x35 . 47)                    ; , . /
      (#x37 . 42)                                             ; * (kp)
      (#x39 . 32))))                                          ; Space

(defvar *ps2-scancode-shifted*
  (build-scancode-table
    '((#x01 . 27)                                             ; ESC
      (#x02 . 33) (#x03 . 64) (#x04 . 35) (#x05 . 36)       ; ! @ # $
      (#x06 . 37) (#x07 . 94) (#x08 . 38) (#x09 . 42)       ; % ^ & *
      (#x0A . 40) (#x0B . 41) (#x0C . 95) (#x0D . 43)       ; ( ) _ +
      (#x0E .  8) (#x0F .  9)                                 ; BS TAB
      (#x10 . 81) (#x11 . 87) (#x12 . 69) (#x13 . 82)       ; Q W E R
      (#x14 . 84) (#x15 . 89) (#x16 . 85) (#x17 . 73)       ; T Y U I
      (#x18 . 79) (#x19 . 80) (#x1A . 123) (#x1B . 125)     ; O P { }
      (#x1C . 13)                                             ; Enter
      (#x1E . 65) (#x1F . 83) (#x20 . 68) (#x21 . 70)       ; A S D F
      (#x22 . 71) (#x23 . 72) (#x24 . 74) (#x25 . 75)       ; G H J K
      (#x26 . 76) (#x27 . 58) (#x28 . 34) (#x29 . 126)      ; L : " ~
      (#x2B . 124)                                            ; |
      (#x2C . 90) (#x2D . 88) (#x2E . 67) (#x2F . 86)       ; Z X C V
      (#x30 . 66) (#x31 . 78) (#x32 . 77)                    ; B N M
      (#x33 . 60) (#x34 . 62) (#x35 . 63)                    ; < > ?
      (#x39 . 32))))                                          ; Space

(defun emit-uefi-scancode-tables (buf)
  "Emit PS/2 scancode tables at 0x601800 (normal) and 0x601880 (shifted)."
  (emit-data-block buf +scan-normal+ *ps2-scancode-normal*)
  (emit-data-block buf +scan-shifted+ *ps2-scancode-shifted*)
  ;; Zero shift state
  (uefi-emit-store-imm32-abs32 buf +shift-state+ 0))

;;; ============================================================
;;; UEFI ConOut print (diagnostic — before ExitBootServices)
;;; ============================================================

;;; ============================================================
;;; VERBOSE BOOT: what the loader does, on the firmware's console, before ExitBootServices
;;; ============================================================
;;; A Mac shows nothing of an EFI application's console while its screen is in graphics mode,
;;; so a loader that dies there dies in silence (the 11" MacBook Air and a 2009 MacBook Pro did,
;;; right after the boot picker).  With *UEFI-VERBOSE* the stub puts Apple's console in text mode
;;; at entry (where there is Apple's console control), says each firmware call it makes and the
;;; status it got (the core load's record points: UEFI-REC-IMM32 / UEFI-REC-EAX), and on a Mac
;;; waits 3 s before the screen goes back to graphics for the marker and the desk.

(defvar *uefi-verbose* t
  "Say the loader's steps on the firmware console (and, on a Mac, show them) before
   ExitBootServices.")

(defconstant +uefi-apple-console-addr+ #x1B0D4)   ; u32: 1 when Apple's console control was found

(defparameter *uefi-step-names*
  '((1 . "LoadedImage") (2 . "SimpleFileSystem") (3 . "OpenVolume") (4 . "Open \\CORE.BIN")
    (5 . "SetPosition end") (6 . "GetPosition") (7 . "SetPosition 0") (8 . "AllocatePages at the core address")
    (9 . "Read") (10 . "Close") (11 . "AllocatePages below 4 GB") (12 . "AllocatePages by address")))

(defvar *uefi-say-at* nil
  "Buffer position of the stub's one print routine (EMIT-UEFI-SAY-ROUTINE), or NIL before it is
   emitted -- EMIT-UEFI-SAY then says nothing.")

(defun emit-uefi-say-routine (buf)
  "The print routine every EMIT-UEFI-SAY calls, jumped over where it is emitted.  RSI = a flag
   byte (1: RAX in hex after the text) then ASCII text and a NUL.  Prints it and a newline on
   ConOut (R13 = SystemTable); saves every register the code around a call may hold (RAX RCX
   RDX R8-R11, RBX RSI RDI) and aligns the stack itself.  Before ExitBootServices only."
  (setq *uefi-say-at* nil)
  (when *uefi-verbose*
    (let ((jmp (mvm-buffer-position buf)))
      (mvm-emit-byte buf #xE9) (mvm-emit-u32 buf 0)
      (setq *uefi-say-at* (mvm-buffer-position buf))
      (flet ((bytes (&rest xs) (dolist (x xs) (mvm-emit-byte buf x)))
             (here () (mvm-buffer-position buf))
             (fix8 (at) (setf (aref (mvm-buffer-bytes buf) at)
                              (ldb (byte 8 0) (- (mvm-buffer-position buf) (1+ at))))))
        (bytes #x50 #x51 #x52 #x41 #x50 #x41 #x51 #x41 #x52 #x41 #x53 #x53 #x56 #x57)
        (bytes #x48 #x89 #xE3)                       ; mov rbx, rsp
        (bytes #x48 #x83 #xE4 #xF0)                  ; and rsp, -16
        (uefi-emit-sub-rsp buf 208)
        (uefi-emit-lea-rsp buf +rdi+ 32)
        (bytes #x0F #xB6 #x06)                       ; movzx eax, byte [rsi]   the flag
        (bytes #x41 #x89 #xC2)                       ; mov r10d, eax
        (bytes #x48 #xFF #xC6)                       ; inc rsi
        (let ((copy (here)) jz)
          (bytes #x0F #xB6 #x06)                     ; movzx eax, byte [rsi]
          (bytes #x85 #xC0)                          ; test eax, eax
          (bytes #x74 0) (setq jz (1- (here)))       ; jz done
          (bytes #x66 #x89 #x07)                     ; mov [rdi], ax
          (bytes #x48 #xFF #xC6)                     ; inc rsi
          (bytes #x48 #x83 #xC7 #x02)                ; add rdi, 2
          (bytes #xEB (ldb (byte 8 0) (- copy (+ (here) 2))))    ; jmp copy
          (fix8 jz))
        (let (jz)
          (bytes #x45 #x85 #xD2)                     ; test r10d, r10d
          (bytes #x74 0) (setq jz (1- (here)))       ; jz no hex
          (bytes #x48 #x8B #x53 72)                  ; mov rdx, [rbx+72]   the caller's RAX
          (bytes #xB9 16 0 0 0)                      ; mov ecx, 16
          (let ((top (here)))
            (bytes #x48 #xC1 #xC2 #x04  #x89 #xD0  #x83 #xE0 #x0F  #x83 #xF8 #x0A  #x72 #x03
                   #x83 #xC0 #x27  #x83 #xC0 #x30  #x66 #x89 #x07  #x48 #x83 #xC7 #x02  #xFF #xC9)
            (bytes #x75 (ldb (byte 8 0) (- top (+ (here) 2)))))  ; jnz top
          (fix8 jz))
        ;; CR LF NUL at [rdi]
        (bytes #x66 #xC7 #x07 #x0D #x00  #x66 #xC7 #x47 #x02 #x0A #x00  #x66 #xC7 #x47 #x04 #x00 #x00)
        (uefi-emit-mov-reg-mem buf +rcx+ +r13+ #x40)          ; ConOut
        (uefi-emit-lea-rsp buf +rdx+ 32)
        (uefi-emit-call-mem buf +rcx+ #x08)                   ; OutputString
        (bytes #x48 #x89 #xDC)                       ; mov rsp, rbx
        (bytes #x5F #x5E #x5B #x41 #x5B #x41 #x5A #x41 #x59 #x41 #x58 #x5A #x59 #x58)
        (bytes #xC3))
      (emit-x64-patch-jmp32 buf (list (cons jmp 5)) (mvm-buffer-position buf)))))

(defun emit-uefi-say (buf string &optional hexp)
  "Print STRING (and, with HEXP, RAX in hex) and a newline through the stub's print routine.
   Anywhere before ExitBootServices with R13 = SystemTable; changes no register."
  (when *uefi-say-at*
    (let ((str (subseq string 0 (min (length string) 80))))
      (mvm-emit-byte buf #x56)                                     ; push rsi
      (mvm-emit-byte buf #xE8) (mvm-emit-u32 buf (+ (length str) 2)) ; call over the text
      (mvm-emit-byte buf (if hexp 1 0))
      (loop for ch across str do (mvm-emit-byte buf (logand (char-code ch) #x7F)))
      (mvm-emit-byte buf 0)
      (mvm-emit-byte buf #x5E)                                     ; pop rsi = the text
      (mvm-emit-byte buf #xE8)
      (mvm-emit-u32 buf (ldb (byte 32 0) (- *uefi-say-at* (+ (mvm-buffer-position buf) 4))))
      (mvm-emit-byte buf #x5E))))                                  ; pop rsi

(defun emit-uefi-apple-console (buf mode)
  "Apple's console control, where there is one: SetMode(This, MODE) -- 0 text, 1 graphics -- and
   #x1B0D4 = 1.  At the stub's top level (RSP = 8 mod 16), R14 = BootServices."
  (uefi-emit-sub-rsp buf 104)
  (uefi-emit-locate buf +apple-cc-guid-qw0+ +apple-cc-guid-qw1+)
  (let ((skip (uefi-emit-jcc32 buf #x85)))
    (uefi-emit-store-imm32-abs32 buf +uefi-apple-console-addr+ 1)
    (uefi-emit-mov-reg-mem buf +rcx+ +rsp+ 48)
    (mvm-emit-byte buf #xBA) (mvm-emit-u32 buf mode)                                     ; mov edx, MODE
    (uefi-emit-call-mem buf +rcx+ 8)
    (emit-x64-patch-jmp32 buf (list skip) (mvm-buffer-position buf)))
  (uefi-emit-add-rsp buf 104))

(defun emit-uefi-apple-pause (buf microseconds)
  "BootServices->Stall(MICROSECONDS) where Apple's console control was found (a Mac), so its
   screen can be read.  Top level (RSP = 8 mod 16)."
  (uefi-emit-load-eax-abs32 buf +uefi-apple-console-addr+)
  (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
  (let ((skip (uefi-emit-jcc32 buf #x84)))
    (uefi-emit-sub-rsp buf 40)
    (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf microseconds)                             ; mov ecx, us
    (uefi-emit-call-mem buf +r14+ #xF8)                                                  ; Stall
    (uefi-emit-add-rsp buf 40)
    (emit-x64-patch-jmp32 buf (list skip) (mvm-buffer-position buf))))

(defun emit-uefi-conout-char (buf ch)
  "Print a single ASCII character via UEFI ConOut->OutputString.
   R13 = SystemTable. Preserves all non-volatile regs."
  ;; sub rsp, 40 (32 shadow + 8 string area — gives 16-byte alignment)
  (uefi-emit-sub-rsp buf 40)
  ;; Write UTF-16LE null-terminated string at [RSP+32]: char(2 bytes) + null(2 bytes)
  ;; mov dword [rsp+32], char_code  (upper 16 bits = 0 = null terminator)
  (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x44) (mvm-emit-byte buf #x24)
  (mvm-emit-byte buf 32) (mvm-emit-u32 buf ch)
  ;; RCX = ConOut = [R13 + 0x40]
  (uefi-emit-mov-reg-mem buf +rcx+ +r13+ #x40)
  ;; RDX = &string at RSP+32
  (uefi-emit-lea-rsp buf +rdx+ 32)
  ;; call [RCX + 0x08]  (OutputString)
  (uefi-emit-call-mem buf +rcx+ #x08)
  (uefi-emit-add-rsp buf 40))

(defun emit-uefi-conout-string (buf string)
  "Print a string via UEFI ConOut. STRING is a Lisp string."
  (loop for ch across string
        do (emit-uefi-conout-char buf (char-code ch))))

;;; ============================================================
;;; Keyboard LED toggle (diagnostic — works before and after EBS)
;;; ============================================================

(defun emit-uefi-set-kbd-leds (buf led-state)
  "Set keyboard LEDs. LED-STATE: bit0=ScrollLock, bit1=NumLock, bit2=CapsLock.
   Uses ports 0x60/0x64. Timeout-protected to avoid hanging."
  ;; Wait for controller input buffer empty (bit 1 of 0x64 = 0), with timeout
  ;; mov ecx, 0x10000
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x10000)
  ;; .wait1: in al, 0x64
  (let ((wait1 (mvm-buffer-position buf)))
    (mvm-emit-byte buf #xE4) (mvm-emit-byte buf #x64)
    ;; test al, 2
    (mvm-emit-byte buf #xA8) (mvm-emit-byte buf #x02)
    ;; loopnz wait1 (dec ecx + jnz if ZF=0 — but LOOPNZ checks both ECX and ZF)
    ;; Actually use: jz .ready1; dec ecx; jnz wait1
    ;; jz +4 (skip dec+jnz)
    (mvm-emit-byte buf #x74) (mvm-emit-byte buf 4)
    ;; dec ecx
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC9)
    ;; jnz wait1
    (mvm-emit-byte buf #x75)
    (mvm-emit-byte buf (logand (- wait1 (+ (mvm-buffer-position buf) 1)) #xFF)))

  ;; Send 0xED command (set LEDs)
  (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #xED)
  (mvm-emit-byte buf #xE6) (mvm-emit-byte buf #x60)

  ;; Wait for controller output buffer full (bit 0 of 0x64 = 1) — ACK
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x10000)
  (let ((wait2 (mvm-buffer-position buf)))
    (mvm-emit-byte buf #xE4) (mvm-emit-byte buf #x64)
    (mvm-emit-byte buf #xA8) (mvm-emit-byte buf #x01)
    ;; jnz +4 (skip dec+jnz)
    (mvm-emit-byte buf #x75) (mvm-emit-byte buf 4)
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC9)
    (mvm-emit-byte buf #x75)
    (mvm-emit-byte buf (logand (- wait2 (+ (mvm-buffer-position buf) 1)) #xFF)))

  ;; Read ACK byte (discard)
  (mvm-emit-byte buf #xE4) (mvm-emit-byte buf #x60)

  ;; Wait for input buffer empty again
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x10000)
  (let ((wait3 (mvm-buffer-position buf)))
    (mvm-emit-byte buf #xE4) (mvm-emit-byte buf #x64)
    (mvm-emit-byte buf #xA8) (mvm-emit-byte buf #x02)
    (mvm-emit-byte buf #x74) (mvm-emit-byte buf 4)
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC9)
    (mvm-emit-byte buf #x75)
    (mvm-emit-byte buf (logand (- wait3 (+ (mvm-buffer-position buf) 1)) #xFF)))

  ;; Send LED state byte
  (mvm-emit-byte buf #xB0) (mvm-emit-byte buf led-state)
  (mvm-emit-byte buf #xE6) (mvm-emit-byte buf #x60))

;;; ============================================================
;;; PC speaker beep (diagnostic)
;;; ============================================================

(defun emit-uefi-beep (buf freq-divisor delay-count)
  "Emit PC speaker beep. freq-divisor = PIT divisor, delay-count = busy-wait loop count."
  ;; PIT channel 2, mode 3 (square wave), binary
  (emit-x64-out buf #x43 #xB6)
  ;; Frequency divisor
  (emit-x64-out buf #x42 (logand freq-divisor #xFF))
  (emit-x64-out buf #x42 (logand (ash freq-divisor -8) #xFF))
  ;; Enable speaker: in al, 0x61; or al, 3; out 0x61, al
  (mvm-emit-byte buf #xE4) (mvm-emit-byte buf #x61)
  (mvm-emit-byte buf #x0C) (mvm-emit-byte buf #x03)
  (mvm-emit-byte buf #xE6) (mvm-emit-byte buf #x61)
  ;; Delay: mov ecx, N; .L: dec ecx; jnz .L
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf delay-count)
  (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC9)   ; dec ecx
  (mvm-emit-byte buf #x75) (mvm-emit-byte buf #xFC)   ; jnz -4
  ;; Disable speaker: in al, 0x61; and al, 0xFC; out 0x61, al
  (mvm-emit-byte buf #xE4) (mvm-emit-byte buf #x61)
  (mvm-emit-byte buf #x24) (mvm-emit-byte buf #xFC)
  (mvm-emit-byte buf #xE6) (mvm-emit-byte buf #x61))

(defun emit-uefi-silence (buf delay-count)
  "Emit silent delay."
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf delay-count)
  (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC9)
  (mvm-emit-byte buf #x75) (mvm-emit-byte buf #xFC))

(defun emit-uefi-beep-pattern (buf)
  "Emit 2 short beeps (~1000Hz) as diagnostic: 'we're alive'."
  ;; 1193 = 1193180/1000 ≈ 1000Hz. Delay ~100ms each.
  (emit-uefi-beep buf 1193 #x8000000)
  (emit-uefi-silence buf #x4000000)
  (emit-uefi-beep buf 1193 #x8000000))

;;; ============================================================
;;; VGA text mode clear + cursor disable
;;; ============================================================

(defun emit-uefi-vga-clear (buf)
  "Clear VGA text screen (80x25) and disable hardware cursor."
  ;; Clear screen: fill 2000 cells with space (0x20) + bright white attr (0x0F)
  ;; Each STOSD writes 2 cells = 4 bytes: 0x0F200F20
  (uefi-emit-mov-reg-imm64 buf +rdi+ #xB8000)
  ;; mov eax, 0x0F200F20
  (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf #x0F200F20)
  ;; mov ecx, 1000
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf 1000)
  (mvm-emit-byte buf #xFC)   ; CLD
  (mvm-emit-byte buf #xF3)   ; REP
  (mvm-emit-byte buf #xAB)   ; STOSD

  ;; Disable VGA hardware cursor (blinking underscore)
  (emit-x64-out buf #x3D4 #x0A)   ; CRT register: cursor start
  (emit-x64-out buf #x3D5 #x20)   ; bit 5 = cursor disable

  ;; Zero VGA cursor position
  (uefi-emit-store-imm32-abs32 buf #x1B030 0)
  (uefi-emit-store-imm32-abs32 buf #x1B034 0))

;;; ============================================================
;;; The actual UEFI entry stub (rewritten cleanly)
;;; ============================================================

(defun emit-uefi-entry-stub (buf)
  "Emit UEFI entry point (MS x64 ABI).
   RCX=ImageHandle, RDX=SystemTable."

  (setf *uefi-lea-patch-pos* nil)
  (setf *uefi-size-patch-pos* nil)

  ;; ---- Save callee-saved registers (8 regs = 64 bytes, keeps RSP aligned) ----
  (dolist (r (list +rbx+ +rbp+ +rsi+ +rdi+ +r12+ +r13+ +r14+ +r15+))
    (uefi-emit-push buf r))

  ;; Save args to non-volatile regs
  (uefi-emit-mov-reg-reg buf +r12+ +rcx+)  ; R12 = ImageHandle
  (uefi-emit-mov-reg-reg buf +r13+ +rdx+)  ; R13 = SystemTable

  ;; R14 = BootServices
  (uefi-emit-mov-reg-mem buf +r14+ +r13+ +efi-st-boot-services+)

  (emit-uefi-spin-point buf "entry")
  (emit-uefi-say-routine buf)
  ;; ---- a Mac's console to text mode, so the verbose lines show ----
  (uefi-emit-store-imm32-abs32 buf +uefi-apple-console-addr+ 0)
  (when (and *uefi-verbose* (not *x64-snp-mode*))
    (emit-uefi-apple-console buf 0))
  (emit-uefi-say buf "modus: UEFI loader")
  ;; ---- Diagnostic: print "1" via ConOut (EFI app started) ----
  (emit-uefi-conout-char buf (char-code #\1))

  ;; ---- Query GOP for framebuffer info (before ExitBootServices) ----
  (emit-uefi-say buf "loader: GOP")
  (emit-uefi-gop-query buf)
  (uefi-emit-load-eax-abs32 buf +fb-valid-addr+)
  (emit-uefi-say buf "loader:   found " t)

  ;; ---- Diagnostic: print "2" via ConOut (GOP query survived) ----
  (emit-uefi-conout-char buf (char-code #\2))

  ;; ---- \CORE.BIN, if the boot volume has one, to 0x20000000 ----
  ;; (not in the attested builder: stage 0 starts its kernel, and this stub never runs)
  (unless *x64-snp-mode* (emit-uefi-core-load buf))
  ;; ---- the JIT arena's RAM, wherever the firmware has it ----
  (emit-uefi-say buf "loader: JIT arena")
  (unless (or *x64-snp-mode* *uefi-arena-identity*) (emit-uefi-arena-alloc buf))
  ;; ---- the screen, last of all the loader's work (its console writes over the marker): UGA
  ;; where there is no GOP (Macs before late 2008), a Mac's screen back to graphics, the marker.
  ;; Not under SNP.  On a Mac, the verbose lines stay up 3 s first. ----
  (unless *x64-snp-mode*
    (emit-uefi-say buf "loader: screen, memory map, ExitBootServices")
    (when *uefi-verbose* (emit-uefi-apple-pause buf 3000000))
    (emit-uefi-spin-point buf "screen-paused")
    (emit-uefi-uga-query buf)
    (when *uefi-verbose* (emit-uefi-apple-console buf 1))
    (emit-uefi-spin-point buf "screen-graphics")
    (emit-uefi-screen-marker buf)
    (emit-uefi-spin-point buf "screen-marked"))
  ;; nothing past here may print: ExitBootServices takes the console away
  (setq *uefi-say-at* nil)

  ;; ---- Allocate stack frame ----
  ;; 16384 bytes for memory map + 32 bytes for vars + 48 bytes shadow/5th-arg = 16464
  ;; Round up to 16-byte alignment: 16464 -> 16464 (already aligned: 64+16464 = 16528 = 1033*16)
  (let ((frame-size 16464))
    (uefi-emit-sub-rsp buf frame-size)

    ;; Stack layout (offsets from RSP after allocation):
    ;; [RSP+0    .. RSP+47]    = shadow space (32) + 5th arg (8) + padding (8)
    ;; [RSP+48   .. RSP+79]    = vars: MapSize(8), MapKey(8), DescSize(8), DescVer(8)
    ;; [RSP+80   .. RSP+16463] = memory map buffer (16384 bytes)
    (let ((var-base 48)          ; offset to MapSize
          (map-base 80))         ; offset to map buffer

      ;; GetMemoryMap + ExitBootServices, RETRIED: ExitBootServices fails (EFI_INVALID_PARAMETER)
      ;; when the map changed after GetMemoryMap -- a firmware event that allocates, as one did
      ;; under VPSBG's SEV firmware once the builder had read its inputs (measured: the SNP stub
      ;; then went on with boot services half-alive and died at its first PVALIDATE).  The UEFI
      ;; rule is: get the map again and call it again.  Up to 16 tries, counted in RBX, the last
      ;; GetMemoryMap status in RDI (both callee-saved across UEFI calls; the firmware still owns
      ;; low RAM), stored at 0x1B0C0 / 0x1B0C8 once it has returned, for the image to report.
      ;; THE MAP'S BUFFER: 128 KB of pages of its own (R15), not the 16 KB in this frame.  Under
      ;; SEV-SNP the firmware accepts memory lazily, and its map can grow past 341 descriptors;
      ;; a buffer too small makes every GetMemoryMap fail and so every ExitBootServices.  The
      ;; frame's buffer stays as the fallback when the allocation is refused.
      (uefi-emit-lea-rsp buf +r15+ map-base)                              ; r15 = frame buffer
      (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC9)                  ; xor ecx,ecx (AllocateAnyPages)
      (uefi-emit-mov-reg-imm64 buf +rdx+ 2)                              ; EfiLoaderData
      (uefi-emit-mov-reg-imm64 buf +r8+ 32)                              ; 32 pages
      (uefi-emit-lea-rsp buf +r9+ map-base)                              ; &addr (in the frame buffer)
      (uefi-emit-call-mem buf +r14+ +efi-bs-allocate-pages+)
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)   ; test rax,rax
      (mvm-emit-byte buf #x75) (mvm-emit-byte buf 8)                     ; jnz +8: keep the frame's
      (uefi-emit-mov-reg-mem buf +r15+ +rsp+ map-base)                   ; r15 = the pages (8 bytes)
      (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xDB)                  ; xor ebx, ebx
      (let ((retry (mvm-buffer-position buf)))
        (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC3)  ; inc rbx
        ;; MapSize = 131072 for the pages, 16384 for the frame's buffer
        (uefi-emit-mov-reg-imm64 buf +rax+ 131072)
        (uefi-emit-lea-rsp buf +rcx+ map-base)
        (mvm-emit-byte buf #x4C) (mvm-emit-byte buf #x39) (mvm-emit-byte buf #xF9)   ; cmp rcx, r15
        (mvm-emit-byte buf #x75) (mvm-emit-byte buf 10)                              ; jne +10
        (uefi-emit-mov-reg-imm64 buf +rax+ 16384)                                    ; (10 bytes)
        (uefi-emit-mov-mem-reg buf +rsp+ var-base +rax+)

        ;; ---- Call GetMemoryMap ----
        ;; RCX = &MapSize
        (uefi-emit-lea-rsp buf +rcx+ var-base)
        ;; RDX = map buffer (R15)
        (uefi-emit-mov-reg-reg buf +rdx+ +r15+)
        ;; R8 = &MapKey
        (uefi-emit-lea-rsp buf +r8+ (+ var-base 8))
        ;; R9 = &DescriptorSize
        (uefi-emit-lea-rsp buf +r9+ (+ var-base 16))
        ;; 5th arg [RSP+32] = &DescriptorVersion
        (uefi-emit-lea-rsp buf +rax+ (+ var-base 24))
        (uefi-emit-mov-mem-reg buf +rsp+ 32 +rax+)

        (uefi-emit-call-mem buf +r14+ +efi-bs-get-memory-map+)
        (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC7)  ; mov rdi, rax

        (emit-uefi-spin-point buf "pre-ebs")
        ;; ---- Diagnostic: print "3" via ConOut (about to ExitBootServices) ----
        ;; Note: ConOut call needs R13=SystemTable, which we reload from stack
        ;; Actually R13 was saved as non-volatile, and we haven't changed it
        ;; But the stack frame is different here. Use ConOut directly.
        ;; sub rsp, 40 for ConOut call (already inside frame, just need alignment)
        ;; Actually simpler: just skip ConOut here, the "12" vs "123" tells us enough.

        ;; ---- Call ExitBootServices ----
        ;; RCX = ImageHandle (R12)
        (uefi-emit-mov-reg-reg buf +rcx+ +r12+)
        ;; RDX = MapKey = [RSP + var-base + 8]
        (uefi-emit-mov-reg-mem buf +rdx+ +rsp+ (+ var-base 8))

        (uefi-emit-call-mem buf +r14+ +efi-bs-exit-boot-services+)
        ;; status kept; EBS failed and tries < 16: again
        (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)   ; test rax, rax
        (mvm-emit-byte buf #x74) (mvm-emit-byte buf 10)                              ; jz done (+10)
        (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x83) (mvm-emit-byte buf #xFB) (mvm-emit-byte buf 16) ; cmp rbx,16 (4)
        (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x82)                            ; jb retry (6)
        (mvm-emit-u32 buf (ldb (byte 32 0) (- retry (+ (mvm-buffer-position buf) 4)))))
      ;; done: the tries and the last GetMemoryMap status (boot services are gone or given up on)
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x1C) (mvm-emit-byte buf #x25)
      (mvm-emit-u32 buf #x1B0C0)                                                     ; mov [0x1B0C0], rbx
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x3C) (mvm-emit-byte buf #x25)
      (mvm-emit-u32 buf #x1B0C8)                                                     ; mov [0x1B0C8], rdi
      (when *uefi-memmap-save-at* (emit-uefi-memmap-save buf))
      (when *x64-dyn-heap* (emit-uefi-dyn-heap-layout buf))


      ;; ---- No more UEFI calls. We own the machine. ----
      (emit-uefi-spin-point buf "post-ebs")
      ;; CLI
      (mvm-emit-byte buf #xFA)
      ;; a core the firmware would not give us 0x20000000 for, moved there now
      (unless *x64-snp-mode* (emit-uefi-core-move buf))
      (emit-uefi-spin-point buf "post-core-move")

      ;; ---- Diagnostic: Caps Lock LED ON = past ExitBootServices ----
      ;; ---- Diagnostic beep: 2 short beeps = we got past ExitBootServices ----
      ;; Both are port I/O; the SNP-mode build (the attested builder) skips them.
      (unless *x64-snp-mode*
        (emit-uefi-set-kbd-leds buf 4)  ; bit 2 = Caps Lock
        (emit-uefi-beep-pattern buf))

      ;; Deallocate the UEFI frame
      (uefi-emit-add-rsp buf frame-size))

    ;; Pop callee-saved (we won't return to UEFI, but clean stack before our setup)
    (dolist (r (list +r15+ +r14+ +r13+ +r12+ +rdi+ +rsi+ +rbp+ +rbx+))
      (uefi-emit-pop buf r)))

  ;; ====== From here: no UEFI, we set up our own world ======


  ;; ---- Copy kernel data to 0x100000 ----
  ;; RSI = source (kernel data within PE image, RIP-relative)
  (setf *uefi-lea-patch-pos* (uefi-emit-lea-rip-disp32 buf +rsi+))

  ;; RDI = destination = 0x100000
  (uefi-emit-mov-reg-imm64 buf +rdi+ +x64-kernel-load-addr+)

  ;; ECX = size (patched by assembler; use 32-bit mov for up to 4GB)
  ;; mov ecx, imm32
  (mvm-emit-byte buf #xB9)
  (setf *uefi-size-patch-pos* (mvm-buffer-position buf))
  (mvm-emit-u32 buf 0)  ; placeholder

  ;; where the kernel came from and its size, for the entry's check of the copy (boot-x64.lisp
  ;; EMIT-X64-EARLY): rsi at #x1D200, ecx at +8, the magic at +C
  (unless *x64-snp-mode*
    (dolist (x '(#x48 #x89 #x34 #x25  #x00 #xD2 #x01 #x00          ; mov [0x1D200], rsi
                 #x89 #x0C #x25  #x08 #xD2 #x01 #x00               ; mov [0x1D208], ecx
                 #xC7 #x04 #x25  #x0C #xD2 #x01 #x00  #x43 #x52 #x53 #x4B)) ; mov dword [0x1D20C], magic
      (mvm-emit-byte buf x)))

  ;; rep movsb
  (mvm-emit-byte buf #xFC)   ; CLD (clear direction flag, just in case)
  (mvm-emit-byte buf #xF3)   ; REP
  (mvm-emit-byte buf #xA4)   ; MOVSB

  ;; ---- Emit font data and scancode tables to fixed addresses ----
  (when *uefi-console-tables*
    (emit-uefi-font-data buf)
    (emit-uefi-scancode-tables buf))

  ;; ---- Page tables at +x64-page-tables-addr+: identity-map first 4GB ----
  ;; Clear 28KB (7 pages: PML4 + PDPT + 4×PD)
  (uefi-emit-mov-reg-imm64 buf +rdi+ +x64-page-tables-addr+)
  (uefi-emit-mov-reg-imm64 buf +rcx+ (* 7 4096))
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)  ; xor eax, eax
  (mvm-emit-byte buf #xFC)   ; CLD
  (mvm-emit-byte buf #xF3)   ; REP
  (mvm-emit-byte buf #xAA)   ; STOSB

  ;; PML4[0] = &PDPT | 3 (present + writable)
  (uefi-emit-mov-reg-imm64 buf +rax+ (+ +x64-page-tables-addr+ #x1003))
  (uefi-emit-mov-reg-imm64 buf +rdi+ +x64-page-tables-addr+)
  ;; mov [rdi], rax
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)

  ;; PDPT[0..3] = &PD[0..3] | 3
  (dotimes (i 4)
    (uefi-emit-mov-reg-imm64 buf +rax+ (+ +x64-page-tables-addr+ #x2000 (* i #x1000) 3))
    ;; mov [rdi + 0x1000 + i*8], rax
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #x87)  ; ModRM: mod=10, reg=rax, rm=rdi
    (mvm-emit-u32 buf (+ #x1000 (* i 8))))

  ;; Fill PDs: 2048 entries, each 2MB page with flags 0x83
  (uefi-emit-mov-reg-imm64 buf +rdi+ (+ +x64-page-tables-addr+ #x2000))
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xD2)   ; xor edx, edx (phys addr = 0)
  (uefi-emit-mov-reg-imm64 buf +rcx+ 2048)

  (let ((loop-start (mvm-buffer-position buf)))
    ;; mov rax, rdx; or rax, 0x83
    (uefi-emit-mov-reg-reg buf +rax+ +rdx+)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x0D)  ; or rax, imm32
    (mvm-emit-u32 buf #x83)
    ;; mov [rdi], rax
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)
    ;; add rdi, 8
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x83) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf 8)
    ;; add rdx, 0x200000
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x81) (mvm-emit-byte buf #xC2)
    (mvm-emit-u32 buf #x200000)
    ;; dec rcx
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC9)
    ;; jnz loop_start (JNZ rel32 = 6 bytes: 0F 85 + disp32)
    ;; disp32 relative to end of instruction = pos + 6
    (let ((rel (- loop-start (+ (mvm-buffer-position buf) 6))))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85)  ; JNZ rel32
      (mvm-emit-u32 buf (logand rel #xFFFFFFFF))))

  ;; the JIT arena's page-directory entries onto the RAM the firmware gave it
  (unless (or *x64-snp-mode* *uefi-arena-identity*) (emit-uefi-arena-remap buf))
  ;; and the core's onto wherever it was read
  (when (uefi-core-remap-p) (emit-uefi-core-remap buf))
  ;; and a screen above 4 GB
  (unless *x64-snp-mode* (emit-uefi-map-high-screen buf))
  (emit-uefi-spin-point buf "pre-cr3")
  ;; Load CR3
  (uefi-emit-mov-reg-imm64 buf +rax+ +x64-page-tables-addr+)
  (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x22) (mvm-emit-byte buf #xD8) ; mov cr3, rax
  (emit-uefi-spin-point buf "post-cr3")

  ;; ---- GDT at 0x600 ----
  (uefi-emit-mov-reg-imm64 buf +rdi+ #x600)

  ;; Entry 0: null (8 zero bytes)
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)  ; xor eax, eax
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)  ; stosq

  (ecase *uefi-gdt-layout*
    (:toy
     ;; Entry 1 (sel 0x08): 64-bit code = 0x00AF9A000000FFFF
     (uefi-emit-mov-reg-imm64 buf +rax+ #x00AF9A000000FFFF)
     (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)
     ;; Entry 2 (sel 0x10): data = 0x00CF92000000FFFF
     (uefi-emit-mov-reg-imm64 buf +rax+ #x00CF92000000FFFF)
     (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB))
    (:boot-x64
     ;; Entry 1 (sel 0x08): 32-bit code (unused after this stub)
     (uefi-emit-mov-reg-imm64 buf +rax+ #x00CF9A000000FFFF)
     (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)
     ;; Entry 2 (sel 0x10): 64-bit code — boot-x64's kernel selector
     (uefi-emit-mov-reg-imm64 buf +rax+ #x00AF9A000000FFFF)
     (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)))

  ;; GDTR at 0x620: limit(2) + base(8)
  ;; mov word [0x620], 23
  (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x04)
  (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #x620) (mvm-emit-u16 buf 23)
  ;; mov qword [0x622], 0x600
  (uefi-emit-mov-reg-imm64 buf +rax+ #x600)
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x04)
  (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #x622)

  ;; lgdt [0x620]
  (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x01) (mvm-emit-byte buf #x14)
  (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #x620)

  ;; Far return to reload CS with selector 0x08
  ;; push 0x08; lea rax, [rip + N]; push rax; retfq
  ;; N = 1 (push rax) + 2 (retfq 48 CB) = 3
  (mvm-emit-byte buf #x6A) (mvm-emit-byte buf (uefi-code-selector))  ; push code selector
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8D) (mvm-emit-byte buf #x05)
  (mvm-emit-u32 buf 3)     ; skip: push(1) + lretq(2) = 3
  (uefi-emit-push buf +rax+)
  ;; retfq
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xCB)

  ;; Reload data segments: 0x10 (toy layout) or NULL (boot-x64 layout, where
  ;; 0x10 is code; null SS/DS/ES are legal at CPL0 in 64-bit mode and are
  ;; exactly what emit-x64-kernel64-entry loads itself)
  (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xB8)
  (mvm-emit-u16 buf (if (eq *uefi-gdt-layout* :toy) #x10 0))
  (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xD8)  ; mov ds, ax
  (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xC0)  ; mov es, ax
  (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xD0)  ; mov ss, ax
  ;; Zero FS/GS
  (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)   ; xor eax, eax
  (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xE0)  ; mov fs, ax
  (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xE8)  ; mov gs, ax


  ;; ---- The stack: the kernel's own ----
  ;; The kernel is at 0x100000 by now and, past 7 MB, runs through 0x800000 (+X64-STACK-TOP+):
  ;; a push there writes over its code.  The boot squares' did (2026-12-16: 56 bytes at 0x7FFFC8,
  ;; a bytecode interpreter arm, and later faults far away).  SNP keeps its measured layout.
  (uefi-emit-mov-reg-imm64 buf +rsp+ (if *x64-snp-mode* +x64-stack-top+ (x64-effective-stack-top)))

  ;; ---- Serial (COM1 0x3F8, 115200 8N1) ----
  (emit-x64-out buf #x3F9 #x00)   ; disable interrupts
  (emit-x64-out buf #x3FB #x80)   ; DLAB on
  (emit-x64-out buf #x3F8 #x01)   ; divisor low = 1 (115200)
  (emit-x64-out buf #x3F9 #x00)   ; divisor high = 0
  (emit-x64-out buf #x3FB #x03)   ; 8N1, DLAB off
  (emit-x64-out buf #x3FA #xC7)   ; enable FIFO

  ;; ---- Runtime registers ----
  ;; R15 = NIL
  (uefi-emit-mov-reg-imm64 buf +r15+ #xDEAD0001)
  ;; R12 = alloc pointer
  (uefi-emit-mov-reg-imm64 buf +r12+ #x10000000)
  ;; R14 = alloc limit
  (uefi-emit-mov-reg-imm64 buf +r14+ (x64-heap-end))
  ;; RBP = RSP
  (uefi-emit-mov-reg-reg buf +rbp+ +rsp+)

  ;; ---- Clear framebuffer (if GOP found) ----
  ;; Check fb_valid; skip if 0
  ;; mov eax, [0x600120]
  (when *uefi-console-tables*
  (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf +fb-valid-addr+)
  ;; test eax, eax
  (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
  ;; JZ rel32 — skip clear
  (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x84)
  (let ((jz-patch (mvm-buffer-position buf)))
    (mvm-emit-u32 buf 0)  ; placeholder

    ;; RDI = fb_base >> 1  (pre-tagged → raw address)
    ;; mov rdi, [0x600100]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x3C)
    (mvm-emit-byte buf #x25) (mvm-emit-u32 buf +fb-info-base+)
    ;; shr rdi, 1
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xD1) (mvm-emit-byte buf #xEF)

    ;; Compute qword count: ppsl * text_rows * 4
    ;; (ppsl * text_rows * 8 pixel_rows * 4 bytes/pixel) / 8 bytes/qword = ppsl * text_rows * 4
    ;; mov eax, [0x600108]  ; ppsl
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf +fb-ppsl-addr+)
    ;; mov edx, [0x60011C]  ; text_rows
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x14) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf +fb-trows-addr+)
    ;; imul eax, edx
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #xAF) (mvm-emit-byte buf #xC2)
    ;; shl eax, 2  (×4)
    (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE0) (mvm-emit-byte buf 2)
    ;; mov ecx, eax
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC1)

    ;; xor eax, eax; cld; rep stosq
    (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)
    (mvm-emit-byte buf #xFC)
    (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)

    ;; Patch JZ target
    (let ((target (mvm-buffer-position buf)))
      (setf (aref (mvm-buffer-bytes buf) (+ jz-patch 0)) (ldb (byte 8 0) (- target (+ jz-patch 4))))
      (setf (aref (mvm-buffer-bytes buf) (+ jz-patch 1)) (ldb (byte 8 8) (- target (+ jz-patch 4))))
      (setf (aref (mvm-buffer-bytes buf) (+ jz-patch 2)) (ldb (byte 8 16) (- target (+ jz-patch 4))))
      (setf (aref (mvm-buffer-bytes buf) (+ jz-patch 3)) (ldb (byte 8 24) (- target (+ jz-patch 4))))))

  ;; ---- Clear VGA text screen + disable hardware cursor ----
  (emit-uefi-vga-clear buf))

  ;; ---- Diagnostic: all LEDs ON = about to jump to kernel ----
  (unless *x64-snp-mode*
    (emit-uefi-set-kbd-leds buf 7))  ; bits 0+1+2 = Scroll+Num+Caps

  (emit-uefi-spin-point buf "pre-kernel")
  ;; ---- Jump to kernel at 0x100000 (absolute) ----
  ;; Kernel data was copied to 0x100000 by rep movsb above.
  ;; Must use absolute jump — we're running at UEFI-chosen address.
  ;; mov rax, 0x100000
  (uefi-emit-mov-reg-imm64 buf +rax+ #x100000)
  ;; jmp rax
  (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xE0)
  ;; ---- Optional fixed-size pad (see *uefi-stub-pad*) ----
  (setf *uefi-kernel-data-start* nil)
  (when *uefi-stub-pad*
    (let ((n (mvm-buffer-position buf)))
      (when (> n *uefi-stub-pad*)
        (error "UEFI entry stub is ~D bytes, larger than *uefi-stub-pad* ~D" n *uefi-stub-pad*))
      (dotimes (i (- *uefi-stub-pad* n)) (mvm-emit-byte buf 0))
      (setf *uefi-kernel-data-start* *uefi-stub-pad*)))
  )

(defun uefi-code-selector ()
  (ecase *uefi-gdt-layout* (:toy #x08) (:boot-x64 #x10)))

;;; ============================================================
;;; Boot Descriptor
;;; ============================================================

(defun uefi-x64-boot-descriptor ()
  "Return the UEFI x86-64 boot descriptor for image building."
  (list :arch :x86-64
        :uefi t
        :entry-fn #'emit-uefi-entry-stub
        :load-addr +x64-kernel-load-addr+
        :stack-top +x64-stack-top+
        :cons-base +x64-cons-base+
        :general-base +x64-general-base+))

;;; ============================================================
;;; UEFI + the REAL CL image (build-x64-cl-repl via OVMF)
;;; ============================================================
;;; The stub above, then boot-x64's 64-bit kernel entry (serial, GC metadata,
;;; MCGC config, IDT/PIC/PIT), then cross.lisp's JMP + native code — i.e. the
;;; multiboot image's layout from its 64-bit entry onward, so the CL image
;;; boots via OVMF (and, later, is MEASURED by a measured-boot firmware's -kernel path).
;;;
;;; Address arithmetic: the stub is padded to +UEFI-CL-STUB-PAD+ bytes and
;;; copies everything after itself to 0x100000, so runtime VA = 0x100000 +
;;; (image offset - pad).  cross.lisp computes VAs as load-addr + offset, hence
;;; :load-addr = 0x100000 - pad (the "wrap header" is the stub).

(defconstant +uefi-cl-stub-pad+ #x3000
  "Stub slot size.  Multiple of 16 (constant-pool alignment) and generous:
   it is ~8.3 KB when it says each step on the serial line.")

(defun emit-uefi-cl-entry (buf)
  ;; SETQ + restore, not LET: this file is also baked into modus-sh for
  ;; --compile-uefi, and the in-image compiler binds a LET of a special
  ;; LEXICALLY unless it is registered (build-checks LET-OF-UNREGISTERED-
  ;; SPECIAL) — the callee would then read the old values.
  (let ((old-layout *uefi-gdt-layout*)
        (old-tables *uefi-console-tables*)
        (old-pad *uefi-stub-pad*))
    (setq *uefi-gdt-layout* :boot-x64)
    (setq *uefi-console-tables* nil)
    (setq *uefi-stub-pad* +uefi-cl-stub-pad+)
    (emit-uefi-entry-stub buf)
    (setq *uefi-gdt-layout* old-layout)
    (setq *uefi-console-tables* old-tables)
    (setq *uefi-stub-pad* old-pad))
  ;; boot-x64's 64-bit entry, at runtime VA 0x100000.  Its own NOP padding
  ;; aligns (buffer length + 5) to 16; the stub pad is a multiple of 16, so
  ;; the alignment it computes on the whole buffer holds at runtime too.
  (emit-x64-kernel64-entry buf))

(defun uefi-cl-preamble-length ()
  "Bytes from 0x100000 to the JMP cross.lisp emits: the kernel64 entry alone.
   Build scripts set *x64-native-code-offset* to this + 5."
  (let ((buf (make-mvm-buffer)))
    (emit-uefi-cl-entry buf)
    (- (mvm-buffer-position buf) +uefi-cl-stub-pad+)))

(defun uefi-x64-cl-boot-descriptor ()
  (list :arch :x86-64
        :uefi t
        :entry-fn #'emit-uefi-cl-entry
        :ap-trampoline-fn #'emit-x64-ap-trampoline
        :serial-init-fn #'x64-init-serial
        :smp-sequence-fn #'x64-init-smp-sequence
        :percpu-layout-fn #'x64-percpu-layout
        :load-addr (- +x64-kernel-load-addr+ +uefi-cl-stub-pad+)
        :stack-top (x64-effective-stack-top)
        :cons-base +x64-cons-base+
        :general-base +x64-general-base+))

;;; ============================================================
;;; Multiboot + Console Boot Descriptor
;;; ============================================================
;;; For GRUB-booted x86-64 with VGA text mode + PS/2 keyboard.
;;; Reuses the standard multiboot boot (boot-x64.lisp) but adds
;;; font data, scancode tables, and VGA/framebuffer init.
;;; Detects GRUB framebuffer from multiboot info (essential for
;;; UEFI-booted GRUB where VGA text mode is unavailable).

(defun emit-x64-patch-jmp32 (buf positions target-pos)
  "Patch a list of (jmp-instruction-start . instruction-length) pairs to jump to target-pos."
  (let ((bytes (mvm-buffer-bytes buf)))
    (dolist (entry positions)
      (let* ((insn-start (car entry))
             (insn-len (cdr entry))
             (disp32-offset (- insn-len 4))
             (rel (- target-pos (+ insn-start insn-len))))
        (setf (aref bytes (+ insn-start disp32-offset 0)) (ldb (byte 8  0) rel))
        (setf (aref bytes (+ insn-start disp32-offset 1)) (ldb (byte 8  8) rel))
        (setf (aref bytes (+ insn-start disp32-offset 2)) (ldb (byte 8 16) rel))
        (setf (aref bytes (+ insn-start disp32-offset 3)) (ldb (byte 8 24) rel))))))

(defun emit-x64-multiboot-fb-detect (buf)
  "Detect framebuffer from multiboot info structure.
   If GRUB provides a 32bpp RGB framebuffer, populate fb_* memory.
   Otherwise set fb_valid=0.  Boot32 saved multiboot info pointer at [0x500]."
  (let (no-fb-jumps)
    ;; mov eax, [0x500]  — multiboot info pointer
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf #x500)
    ;; test eax, eax
    (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
    ;; jz no_fb
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x84) (mvm-emit-u32 buf 0)
      (push (cons p 6) no-fb-jumps))

    ;; Read flags: mov ecx, [rax]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x08)
    ;; bt ecx, 12 (test framebuffer info bit)
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #xBA)
    (mvm-emit-byte buf #xE1) (mvm-emit-byte buf 12)
    ;; jnc no_fb
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x83) (mvm-emit-u32 buf 0)
      (push (cons p 6) no-fb-jumps))

    ;; Check framebuffer_type == 1 (RGB direct color)
    ;; movzx edx, byte [rax+109]
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #xB6)
    (mvm-emit-byte buf #x50) (mvm-emit-byte buf 109)
    ;; cmp edx, 1
    (mvm-emit-byte buf #x83) (mvm-emit-byte buf #xFA) (mvm-emit-byte buf 1)
    ;; jne no_fb
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85) (mvm-emit-u32 buf 0)
      (push (cons p 6) no-fb-jumps))

    ;; Check framebuffer_bpp == 32
    ;; movzx edx, byte [rax+108]
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #xB6)
    (mvm-emit-byte buf #x50) (mvm-emit-byte buf 108)
    ;; cmp edx, 32
    (mvm-emit-byte buf #x83) (mvm-emit-byte buf #xFA) (mvm-emit-byte buf 32)
    ;; jne no_fb
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85) (mvm-emit-u32 buf 0)
      (push (cons p 6) no-fb-jumps))

    ;; === Valid 32bpp RGB framebuffer ===
    ;; fb_base = framebuffer_addr << 1 (pre-tagged for :u64 load)
    ;; mov rdi, [rax+88]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B)
    (mvm-emit-byte buf #x78) (mvm-emit-byte buf 88)
    ;; shl rdi, 1
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xD1) (mvm-emit-byte buf #xE7)
    ;; mov [0x600100], rdi
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #x3C) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf #x1B000)

    ;; ppsl = framebuffer_pitch / 4  (bytes → pixels)
    ;; mov esi, [rax+96]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x70) (mvm-emit-byte buf 96)
    ;; shr esi, 2
    (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xEE) (mvm-emit-byte buf 2)
    ;; mov [0x600108], esi
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x34) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf #x1B008)

    ;; text_cols = width / 8
    ;; mov edx, [rax+100]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x50) (mvm-emit-byte buf 100)
    ;; shr edx, 3
    (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xEA) (mvm-emit-byte buf 3)
    ;; mov [0x600118], edx
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x14) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf #x1B018)

    ;; text_rows = height / 8
    ;; mov ecx, [rax+104]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x48) (mvm-emit-byte buf 104)
    ;; shr ecx, 3
    (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE9) (mvm-emit-byte buf 3)
    ;; mov [0x60011C], ecx
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x0C) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf #x1B01C)

    ;; cursor_x = 0, cursor_y = 0
    (uefi-emit-store-imm32-abs32 buf #x1B010 0)
    (uefi-emit-store-imm32-abs32 buf #x1B014 0)
    ;; fb_valid = 1
    (uefi-emit-store-imm32-abs32 buf +fb-valid-addr+ 1)

    ;; Clear framebuffer: zero all pixels
    ;; mov rdi, [rax+88]  (raw fb addr)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8B)
    (mvm-emit-byte buf #x78) (mvm-emit-byte buf 88)
    ;; pitch * height = total bytes; mov esi, [rax+96]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x70) (mvm-emit-byte buf 96)
    ;; mov ecx, [rax+104]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x48) (mvm-emit-byte buf 104)
    ;; imul ecx, esi
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #xAF) (mvm-emit-byte buf #xCE)
    ;; shr ecx, 3  (bytes → qwords)
    (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE9) (mvm-emit-byte buf 3)
    ;; xor eax, eax
    (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)
    ;; CLD; rep stosq
    (mvm-emit-byte buf #xFC)
    (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)

    ;; jmp after_fb
    (let ((jmp-pos (mvm-buffer-position buf)))
      (mvm-emit-byte buf #xE9) (mvm-emit-u32 buf 0)

      ;; no_fb: set fb_valid = 0
      (let ((no-fb-pos (mvm-buffer-position buf)))
        (uefi-emit-store-imm32-abs32 buf +fb-valid-addr+ 0)

        ;; after_fb:
        (let ((after-fb-pos (mvm-buffer-position buf)))
          ;; Patch all conditional jumps → no_fb
          (emit-x64-patch-jmp32 buf no-fb-jumps no-fb-pos)
          ;; Patch jmp → after_fb
          (emit-x64-patch-jmp32 buf (list (cons jmp-pos 5)) after-fb-pos))))))

(defun emit-pci-config-read32 (buf config-addr)
  "Emit code to read 32-bit PCI config register. Result in EAX.
   config-addr = 0x80000000 | (bus<<16) | (dev<<11) | (fn<<8) | offset."
  ;; mov eax, config-addr
  (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf config-addr)
  ;; mov dx, 0x0CF8; out dx, eax (32-bit)
  (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x0CF8)
  (mvm-emit-byte buf #xEF)
  ;; mov dx, 0x0CFC; in eax, dx (32-bit)
  (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x0CFC)
  (mvm-emit-byte buf #xED))

(defun emit-x64-pci-fb-detect (buf)
  "Detect Intel HD Graphics and set up framebuffer.
   v31e: Fixed BDSM offset (0xB0, was 0xB8=TSEGMB).
   Writes white to: BDSM+DSPASURF, BAR2+DSPASURF, BDSM+0, BAR2+0.
   Does NOT reprogram display registers — GRUB's pipeline stays intact.
   Diagnostic: step beeps at 1000Hz, DSPASURF[31:28]+1 beeps at 2000Hz."
  (let (skip-jumps)
    ;; Init step counter = 0
    (uefi-emit-store-imm32-abs32 buf #x1B050 0)

    ;; Skip if framebuffer already detected (from multiboot info)
    (uefi-emit-load-eax-abs32 buf #x1B020)
    (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)    ; test eax, eax
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85) (mvm-emit-u32 buf 0)
      (push (cons p 6) skip-jumps))                        ; jnz skip
    ;; Step 1: fb_valid was 0 (good, proceeding)
    (uefi-emit-store-imm32-abs32 buf #x1B050 1)

    ;; Check Intel GPU exists at bus 0, dev 2, fn 0
    (emit-pci-config-read32 buf #x80001000)
    (uefi-emit-store-eax-abs32 buf #x1B054)               ; save vendor/device
    (mvm-emit-byte buf #x66) (mvm-emit-byte buf #x3D) (mvm-emit-u16 buf #x8086)
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x85) (mvm-emit-u32 buf 0)
      (push (cons p 6) skip-jumps))
    ;; Step 2: vendor is Intel
    (uefi-emit-store-imm32-abs32 buf #x1B050 2)

    ;; Read BAR0 (MMIO) at GPU bus 0/dev 2/fn 0/offset 0x10
    (emit-pci-config-read32 buf #x80001010)
    (uefi-emit-store-eax-abs32 buf #x1B058)
    (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFFFFFF0)
    (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x84) (mvm-emit-u32 buf 0)
      (push (cons p 6) skip-jumps))
    ;; r10 = MMIO base
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC2)
    ;; Step 3: BAR0 non-zero
    (uefi-emit-store-imm32-abs32 buf #x1B050 3)

    ;; Read BAR2 (GTT aperture) at offset 0x18
    (emit-pci-config-read32 buf #x80001018)
    (uefi-emit-store-eax-abs32 buf #x1B05C)               ; save raw BAR2
    (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFFFFFF0)
    ;; r11 = aperture base (may be 0 if not assigned)
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC3)

    ;; Read BDSM from MCH (bus 0/dev 0/fn 0/offset 0xB0) — FIXED! was 0xB8 (TSEGMB)
    (emit-pci-config-read32 buf #x800000B0)
    (uefi-emit-store-eax-abs32 buf #x1B060)               ; save raw BDSM
    (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFF00000)
    (mvm-emit-byte buf #x85) (mvm-emit-byte buf #xC0)
    (let ((p (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x84) (mvm-emit-u32 buf 0)
      (push (cons p 6) skip-jumps))
    ;; r13 = BDSM (physical stolen memory base)
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC5)
    ;; Step 4: BDSM non-zero (now reading correct register!)
    (uefi-emit-store-imm32-abs32 buf #x1B050 4)

    ;; Save current display registers for diagnostics
    ;; DSPASURF at MMIO + 0x7019C
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x7019C)
    (uefi-emit-store-eax-abs32 buf #x1B064)               ; save DSPASURF
    ;; DSPACNTR at MMIO + 0x70180
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x70180)
    (uefi-emit-store-eax-abs32 buf #x1B068)               ; save DSPACNTR
    ;; DSPALINOFF at MMIO + 0x70184
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x70184)
    (uefi-emit-store-eax-abs32 buf #x1B06C)               ; save DSPALINOFF
    ;; DSPASTRIDE at MMIO + 0x70188
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x70188)
    (uefi-emit-store-eax-abs32 buf #x1B070)               ; save DSPASTRIDE
    ;; PIPEASRC at MMIO + 0x6001C
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x6001C)
    (uefi-emit-store-eax-abs32 buf #x1B074)               ; save PIPEASRC
    ;; DSPASURFLIVE at MMIO + 0x701AC (actual surface address GPU is reading NOW)
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x701AC)
    (uefi-emit-store-eax-abs32 buf #x1B078)               ; save DSPASURFLIVE
    ;; Step 5: registers saved
    (uefi-emit-store-imm32-abs32 buf #x1B050 5)

    ;; === PHASE 1: Fill 8MB white at BDSM + DSPASURF ===
    ;; DSPASURF is a GGTT offset. With identity mapping in stolen memory,
    ;; the physical address is BDSM + DSPASURF.
    (uefi-emit-load-eax-abs32 buf #x1B064)                ; eax = DSPASURF
    ;; mov edi, eax  (DSPASURF)
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC7)
    ;; add rdi, r13  (BDSM + DSPASURF)
    (mvm-emit-byte buf #x4C) (mvm-emit-byte buf #x01) (mvm-emit-byte buf #xEF)
    (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf #xFFFFFFFF)  ; mov eax, white
    (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x200000)    ; mov ecx, 2M dwords (8MB)
    (mvm-emit-byte buf #xFC)                                 ; cld
    (mvm-emit-byte buf #xF3)
    (mvm-emit-byte buf #xAB)                                 ; rep stosd
    ;; Step 6: BDSM+DSPASURF fill done
    (uefi-emit-store-imm32-abs32 buf #x1B050 6)

    ;; === PHASE 2: Fill 8MB white at BAR2 + DSPASURF (through GTT aperture) ===
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x85)
    (mvm-emit-byte buf #xDB)                                 ; test r11d, r11d
    (let ((skip-bar2a-pos (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x74) (mvm-emit-byte buf 0)        ; jz skip_bar2a
      (uefi-emit-load-eax-abs32 buf #x1B064)               ; eax = DSPASURF
      ;; mov edi, eax
      (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC7)
      ;; add rdi, r11  (BAR2 + DSPASURF)
      (mvm-emit-byte buf #x4C) (mvm-emit-byte buf #x01) (mvm-emit-byte buf #xDF)
      (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf #xFFFFFFFF)
      (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x200000)
      (mvm-emit-byte buf #xFC)
      (mvm-emit-byte buf #xF3)
      (mvm-emit-byte buf #xAB)                               ; rep stosd
      ;; Patch jz skip_bar2a
      (let ((bytes (mvm-buffer-bytes buf)))
        (setf (aref bytes (1+ skip-bar2a-pos))
              (logand #xFF (- (mvm-buffer-position buf) skip-bar2a-pos 2)))))
    ;; Step 7: BAR2+DSPASURF fill done
    (uefi-emit-store-imm32-abs32 buf #x1B050 7)

    ;; === PHASE 3: Fill 4MB white at BDSM+0 (start of stolen memory) ===
    ;; In case DSPASURF=0 (this overlaps with phase 1, that's fine)
    (mvm-emit-byte buf #x4C) (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #xEF)                                 ; mov rdi, r13 (BDSM)
    (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf #xFFFFFFFF)  ; mov eax, white
    (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x100000)    ; mov ecx, 1M dwords (4MB)
    (mvm-emit-byte buf #xFC)                                 ; cld
    (mvm-emit-byte buf #xF3)
    (mvm-emit-byte buf #xAB)                                 ; rep stosd

    ;; === PHASE 4: Fill 4MB white at BAR2+0 (aperture start) ===
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x85)
    (mvm-emit-byte buf #xDB)                                 ; test r11d, r11d
    (let ((skip-bar2b-pos (mvm-buffer-position buf)))
      (mvm-emit-byte buf #x74) (mvm-emit-byte buf 0)        ; jz skip_bar2b
      (mvm-emit-byte buf #x4C) (mvm-emit-byte buf #x89)
      (mvm-emit-byte buf #xDF)                               ; mov rdi, r11 (BAR2)
      (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf #xFFFFFFFF)
      (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf #x100000)  ; 4MB
      (mvm-emit-byte buf #xFC)
      (mvm-emit-byte buf #xF3)
      (mvm-emit-byte buf #xAB)                               ; rep stosd
      ;; Patch jz skip_bar2b
      (let ((bytes (mvm-buffer-bytes buf)))
        (setf (aref bytes (1+ skip-bar2b-pos))
              (logand #xFF (- (mvm-buffer-position buf) skip-bar2b-pos 2)))))

    ;; WBINVD: flush all caches so GPU sees our writes
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x09)
    ;; Step 8: all fills + flush done
    (uefi-emit-store-imm32-abs32 buf #x1B050 8)

    ;; === Set up fb_info for kernel ===
    ;; fb_base = (BDSM + DSPASURF) << 1 (pre-tagged for MVM)
    ;; Kernel will write characters to where the display pipeline reads from
    (uefi-emit-load-eax-abs32 buf #x1B064)                ; eax = DSPASURF
    ;; mov edi, eax
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC7)
    ;; add rdi, r13  (rdi = BDSM + DSPASURF)
    (mvm-emit-byte buf #x4C) (mvm-emit-byte buf #x01) (mvm-emit-byte buf #xEF)
    ;; shl rdi, 1  (pre-tag for MVM :u64 load)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xD1) (mvm-emit-byte buf #xE7)
    ;; mov [0x600100], rdi
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #x3C) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf #x1B000)
    ;; Read stride from DSPASTRIDE at MMIO + 0x70188
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x70188)
    ;; ppsl = stride / 4
    (uefi-emit-shr-eax-imm buf 2)
    (uefi-emit-store-eax-abs32 buf #x1B008)
    ;; Read resolution from PIPEASRC at MMIO + 0x6001C
    (mvm-emit-byte buf #x41) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x82)
    (mvm-emit-u32 buf #x6001C)
    ;; width = (PIPEASRC >> 16) + 1, height = (PIPEASRC & 0xFFFF) + 1
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC1)      ; mov ecx, eax
    (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFFF)     ; and eax, 0xFFFF
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC0)      ; inc eax (height)
    (uefi-emit-shr-eax-imm buf 3)                           ; / 8 = text_rows
    (uefi-emit-store-eax-abs32 buf #x1B01C)
    (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE9) (mvm-emit-byte buf 16) ; shr ecx, 16
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC1)      ; inc ecx (width)
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC8)      ; mov eax, ecx
    (uefi-emit-shr-eax-imm buf 3)                           ; / 8 = text_cols
    (uefi-emit-store-eax-abs32 buf #x1B018)
    ;; cursor = 0, fb_valid = 1
    (uefi-emit-store-imm32-abs32 buf #x1B010 0)
    (uefi-emit-store-imm32-abs32 buf #x1B014 0)
    (uefi-emit-store-imm32-abs32 buf +fb-valid-addr+ 1)

    ;; All skip jumps land here
    (let ((skip-pos (mvm-buffer-position buf)))
      (emit-x64-patch-jmp32 buf skip-jumps skip-pos))))

(defun emit-x64-zero-globals (buf)
  "Zero critical memory regions that may contain garbage on real hardware.
   QEMU zeroes memory, real hardware does not."
  ;; Zero globals alist head at 0x600000 (8 bytes)
  ;; Same bug as Pi Zero 2W: uninitialized → crash on first defvar/lookup
  ;; mov qword [0x600000], 0
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7)
  (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf #x600000) (mvm-emit-u32 buf 0)
  ;; Zero the entire fb info region 0x600100-0x600140 (64 bytes = 8 qwords)
  (uefi-emit-mov-reg-imm64 buf +rdi+ #x1B000)
  ;; xor rax, rax
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)
  ;; mov ecx, 8
  (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf 8)
  ;; CLD; rep stosq
  (mvm-emit-byte buf #xFC)
  (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB))

(defun emit-x64-exc-isr (buf addr freq-lo freq-hi)
  "Write a minimal exception ISR at ADDR that beeps at given frequency and halts.
   ISR code: cli, set PIT ch2 frequency, enable speaker, hlt loop.
   22 bytes per ISR."
  (uefi-emit-mov-reg-imm64 buf +rdi+ addr)
  (dolist (b (list #xFA                        ; cli
              #xB0 #xB6 #xE6 #x43             ; PIT ch2 setup
              #xB0 freq-lo #xE6 #x42          ; freq low byte
              #xB0 freq-hi #xE6 #x42          ; freq high byte
              #xE4 #x61                        ; in al, 0x61
              #x0C #x03                        ; or al, 3
              #xE6 #x61                        ; out 0x61, al
              #xF4                             ; hlt
              #xEB #xFD))                      ; jmp -3
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x07) (mvm-emit-byte buf b)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC7)))

(defun emit-x64-idt-entry (buf idt-base vec isr-addr)
  "Install one IDT entry for vector VEC pointing to ISR-ADDR."
  (let* ((selector #x10)
         (type-attr #x8E)
         (entry-addr (+ idt-base (* vec 16)))
         (word0 (logior (logand isr-addr #xFFFF) (ash selector 16)))
         (word1 (logior (ash type-attr 8) (ash (logand (ash isr-addr -16) #xFFFF) 16))))
    (uefi-emit-mov-reg-imm64 buf +rdi+ entry-addr)
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x07) (mvm-emit-u32 buf word0)
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x04)
    (mvm-emit-u32 buf word1)
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x08)
    (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x0C)
    (mvm-emit-u32 buf 0)))

(defun emit-x64-exception-handlers (buf)
  "Install CPU exception handlers — unique frequency per vector for spectrograph.
   Vector N gets frequency = 200 + N*50 Hz (range: 200Hz to 1750Hz).
   Each ISR is 22 bytes, placed at 0x4F0900 + N*32."
  (let ((idt-base #x4F0000))
    ;; Emit 32 ISRs, each at a unique address with a unique frequency
    (dotimes (vec 32)
      (let* ((isr-addr (+ #x4F0900 (* vec 32)))
             ;; freq = 200 + vec*50 Hz; PIT divisor = 1193182 / freq
             (freq (+ 200 (* vec 50)))
             (divisor (round 1193182 freq))
             (div-lo (logand divisor #xFF))
             (div-hi (logand (ash divisor -8) #xFF)))
        (emit-x64-exc-isr buf isr-addr div-lo div-hi)
        (emit-x64-idt-entry buf idt-base vec isr-addr)))))

(defun emit-x64-disable-mce (buf)
  "Disable Machine Check Exceptions by clearing CR4.MCE (bit 6).
   UEFI firmware on real hardware (ThinkPad T420) leaves MCE enabled with
   pending errors in MC banks, causing spurious #MC (vector 18) exceptions."
  ;; mov rax, cr4
  (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x20) (mvm-emit-byte buf #xE0)
  ;; and eax, ~(1<<6) = 0xFFFFFFBF — clear MCE bit
  (mvm-emit-byte buf #x25) (mvm-emit-u32 buf #xFFFFFFBF)
  ;; mov cr4, rax
  (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x22) (mvm-emit-byte buf #xE0))

(defun emit-x64-console-multiboot-header (buf)
  "Multiboot1 header requesting 32bpp framebuffer for console display.
   48 bytes: standard 32-byte header + 16-byte video mode request."
  (let* ((magic #x1BADB002)
         (flags (logior #x00000007   ; page-align + memory info + video mode
                        #x00010000)) ; aout-kludge (address fields)
         (load-addr +x64-kernel-load-addr+)
         (entry-addr (+ load-addr 48)))  ; boot32 starts after 48-byte header
    (mvm-emit-u32 buf magic)
    (mvm-emit-u32 buf flags)
    ;; Checksum: -(magic + flags) mod 2^32
    (let ((neg-sum (- (+ magic flags))))
      (mvm-emit-byte buf (logand neg-sum 255))
      (mvm-emit-byte buf (logand (ash neg-sum -8) 255))
      (mvm-emit-byte buf (logand (ash neg-sum -16) 255))
      (mvm-emit-byte buf (logand (ash neg-sum -24) 255)))
    ;; Address fields
    (mvm-emit-u32 buf load-addr)     ; header_addr
    (mvm-emit-u32 buf load-addr)     ; load_addr
    (mvm-emit-u32 buf 0)            ; load_end_addr (0 = whole file)
    (mvm-emit-u32 buf 0)            ; bss_end_addr
    (mvm-emit-u32 buf entry-addr)   ; entry_addr → boot32 code
    ;; Video mode fields (bit 2 in flags)
    (mvm-emit-u32 buf 1)            ; mode_type = 1 (EGA text)
    (mvm-emit-u32 buf 80)           ; width = 80 columns
    (mvm-emit-u32 buf 25)           ; height = 25 rows
    (mvm-emit-u32 buf 0)))          ; depth = 0 (ignored for text)

(defun emit-x64-console-init (buf)
  "Initialize console: zero globals, detect framebuffer, set up VGA, font, scancodes.
   Called after the standard x64 kernel64 entry (serial, alloc, interrupts)."
  ;; Disable MCE — UEFI firmware leaves it enabled with pending errors
  (emit-x64-disable-mce buf)
  ;; Zero globals and fb info (real hardware has garbage in RAM)
  (emit-x64-zero-globals buf)
  ;; Install exception handlers so CPU exceptions beep instead of triple-faulting
  (emit-x64-exception-handlers buf)
  ;; Detect GRUB framebuffer from multiboot info (sets fb_valid + fb_base etc.)
  (emit-x64-multiboot-fb-detect buf)
  ;; PCI fallback: read Intel GPU registers for framebuffer if multiboot had none
  (emit-x64-pci-fb-detect buf)
  ;; Clear VGA text screen + disable cursor + zero VGA cursor pos
  (emit-uefi-vga-clear buf)
  ;; Write 8×8 bitmap font at 0x601000
  (emit-uefi-font-data buf)
  ;; Write PS/2 scancode tables at 0x601800/0x601880 + zero shift state
  (emit-uefi-scancode-tables buf)
  ;; === Diagnostic beep group 1: step count at 1000Hz ===
  ;; [0x600150]+1 beeps: tells user how far PCI detection got (1-9)
  (uefi-emit-load-eax-abs32 buf #x1B050)              ; eax = step counter
  (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC0)    ; inc eax
  (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC3)    ; mov ebx, eax (loop counter)
  (let ((loop-top (mvm-buffer-position buf)))
    (mvm-emit-byte buf #x53)                              ; push rbx
    (emit-uefi-beep buf 1193 #x4000000)                   ; 1000Hz beep ~100ms
    (emit-uefi-silence buf #x2000000)                      ; silence ~50ms
    (mvm-emit-byte buf #x5B)                              ; pop rbx
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xCB)    ; dec ebx
    (let ((off (- loop-top (+ (mvm-buffer-position buf) 2))))
      (mvm-emit-byte buf #x75) (mvm-emit-byte buf (logand off #xFF))))
  ;; Long pause between groups
  (emit-uefi-silence buf #x8000000)                        ; ~200ms silence
  ;; === Diagnostic beep group 2: DSPASURF top nibble at 2000Hz ===
  ;; Beeps = (DSPASURF >> 28) + 1.  Tells user the address range:
  ;; 1 beep = 0x0_______, 2 = 0x1_______, ..., 16 = 0xF_______
  ;; Helps diagnose whether DSPASURF is a small GTT offset or large physical addr
  (uefi-emit-load-eax-abs32 buf #x1B064)              ; eax = DSPASURF
  (uefi-emit-shr-eax-imm buf 28)                        ; eax = top nibble (0-15)
  (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xC0)    ; inc eax (1-16)
  (mvm-emit-byte buf #x89) (mvm-emit-byte buf #xC3)    ; mov ebx, eax
  (let ((loop-top2 (mvm-buffer-position buf)))
    (mvm-emit-byte buf #x53)                              ; push rbx
    (emit-uefi-beep buf 597 #x4000000)                    ; 2000Hz beep ~100ms
    (emit-uefi-silence buf #x2000000)                      ; silence ~50ms
    (mvm-emit-byte buf #x5B)                              ; pop rbx
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xCB)    ; dec ebx
    (let ((off (- loop-top2 (+ (mvm-buffer-position buf) 2))))
      (mvm-emit-byte buf #x75) (mvm-emit-byte buf (logand off #xFF)))))

(defun emit32-store-dword (buf addr value)
  "Emit 32-bit mode: mov dword [addr], imm32.  10 bytes."
  (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x05)
  (mvm-emit-u32 buf addr) (mvm-emit-u32 buf value))

(defun emit-x64-console-boot32 (buf)
  "32-bit boot stub that switches to VGA text mode via BIOS INT 10h,
   then falls through to the standard boot32 (page tables, long mode, etc.).
   Multiboot enters here in 32-bit protected mode."
  (let* ((base-addr +x64-kernel-load-addr+)
         (preamble-start (mvm-buffer-position buf))
         ;; Preamble size: save-ebx(6) + gdt(12*10=120) + stub(15*10=150) + lgdt(7) + jmp(7) = 290
         (return-addr (+ base-addr preamble-start 290))
         (ra0 (logand return-addr #xFF))
         (ra1 (logand (ash return-addr -8) #xFF))
         (ra2 (logand (ash return-addr -16) #xFF))
         (ra3 (logand (ash return-addr -24) #xFF)))

    ;; Save EBX (multiboot info pointer) to [0x500]
    ;; mov [0x500], ebx  (89 1D disp32)
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x1D) (mvm-emit-u32 buf #x500)

    ;; === Write GDT at 0x7E00 (5 entries = 40 bytes) ===
    ;; Null descriptor (selector 0x00)
    (emit32-store-dword buf #x7E00 0)
    (emit32-store-dword buf #x7E04 0)
    ;; 32-bit code (selector 0x08): base=0, limit=4GB, code r/x, 32-bit
    (emit32-store-dword buf #x7E08 #x0000FFFF)
    (emit32-store-dword buf #x7E0C #x00CF9A00)
    ;; 32-bit data (selector 0x10): base=0, limit=4GB, data r/w, 32-bit
    (emit32-store-dword buf #x7E10 #x0000FFFF)
    (emit32-store-dword buf #x7E14 #x00CF9200)
    ;; 16-bit code (selector 0x18): base=0, limit=64KB, code r/x, 16-bit
    (emit32-store-dword buf #x7E18 #x0000FFFF)
    (emit32-store-dword buf #x7E1C #x000F9A00)
    ;; 16-bit data (selector 0x20): base=0, limit=64KB, data r/w, 16-bit
    (emit32-store-dword buf #x7E20 #x0000FFFF)
    (emit32-store-dword buf #x7E24 #x000F9200)
    ;; GDTR at 0x7E28: limit=39, base=0x7E00 (packed as two dwords)
    (emit32-store-dword buf #x7E28 #x7E000027)  ; limit=0x0027, base_lo=0x7E00
    (emit32-store-dword buf #x7E2C #x00000000)  ; base_hi=0x0000

    ;; === Write real-mode stub at 0x7C00 (60 bytes = 15 dwords) ===
    ;; Stub: 16-bit PM → real mode → INT 10h AX=3 → PM → jmp back
    (emit32-store-dword buf #x7C00 #x8E0020B8) ; mov ax,0x20; mov ds,ax (partial)
    (emit32-store-dword buf #x7C04 #x8EC08ED8) ; mov ds,ax(rest); mov es,ax; mov ss(partial)
    (emit32-store-dword buf #x7C08 #xC0200FD0) ; mov ss,ax(rest); mov eax,cr0
    (emit32-store-dword buf #x7C0C #x220FFE24) ; and al,0xFE; mov cr0,eax (partial)
    (emit32-store-dword buf #x7C10 #x7C16EAC0) ; mov cr0(rest); jmp far 0:0x7C16 (partial)
    (emit32-store-dword buf #x7C14 #xC0310000) ; jmp(rest); xor ax,ax
    (emit32-store-dword buf #x7C18 #xC08ED88E) ; mov ds,ax; mov es,ax
    (emit32-store-dword buf #x7C1C #xF0BCD08E) ; mov ss,ax; mov sp,0x7BF0 (partial)
    (emit32-store-dword buf #x7C20 #x0003B87B) ; sp(rest); mov ax,0x0003
    (emit32-store-dword buf #x7C24 #x0FFA10CD) ; int 0x10; cli; lgdt(partial)
    (emit32-store-dword buf #x7C28 #x7E281601) ; lgdt [0x7E28] (rest)
    (emit32-store-dword buf #x7C2C #x0CC0200F) ; mov eax,cr0; or al,1 (partial)
    (emit32-store-dword buf #x7C30 #xC0220F01) ; or(rest); mov cr0,eax
    ;; jmp far 0x0008:return_addr (66 EA addr32 08 00)
    (emit32-store-dword buf #x7C34
                        (logior #xEA66 (ash ra0 16) (ash ra1 24)))
    (emit32-store-dword buf #x7C38
                        (logior ra2 (ash ra3 8) (ash #x08 16)))

    ;; === Load GDT and jump to 16-bit stub ===
    ;; lgdt [0x7E28]  (0F 01 15 disp32)
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x01) (mvm-emit-byte buf #x15)
    (mvm-emit-u32 buf #x7E28)
    ;; jmp far 0x0018:0x00007C00  (EA off32 seg16)
    (mvm-emit-byte buf #xEA) (mvm-emit-u32 buf #x7C00) (mvm-emit-u16 buf #x0018)

    ;; === Return from real mode (32-bit protected mode) ===
    (let ((actual-return (+ base-addr (mvm-buffer-position buf))))
      (assert (= actual-return return-addr) ()
              "INT10h preamble size mismatch: expected ~X, got ~X" return-addr actual-return))
    ;; Reload 32-bit data segments
    ;; mov eax, 0x10
    (mvm-emit-byte buf #xB8) (mvm-emit-u32 buf #x10)
    ;; mov ds, ax
    (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xD8)
    ;; mov es, ax
    (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xC0)
    ;; mov ss, ax
    (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xD0)
    ;; Restore EBX from [0x500]: mov ebx, [0x500]
    (mvm-emit-byte buf #x8B) (mvm-emit-byte buf #x1D) (mvm-emit-u32 buf #x500)

    ;; (no diagnostic beep here — counted beep in console-init is sufficient)
    )

  ;; Fall through to standard boot32 (cli, page tables, long mode, etc.)
  (emit-x64-boot32 buf))

(defun emit-x64-console-kernel64-entry (buf)
  "64-bit kernel entry with VGA + PS/2 console initialization.
   Wraps the standard x64 kernel64 entry and adds console init."
  (emit-x64-kernel64-entry buf)
  (emit-x64-console-init buf))

(defun x64-console-boot-descriptor ()
  "Boot descriptor for multiboot x86-64 with VGA text + PS/2 keyboard console.
   For GRUB boot on real hardware (ThinkPad T420 etc.)."
  (list :arch :x86-64
        :multiboot-header-fn #'emit-x64-multiboot-header
        :boot32-fn #'emit-x64-boot32
        :kernel64-entry-fn #'emit-x64-console-kernel64-entry
        :serial-init-fn #'x64-init-serial
        :smp-sequence-fn #'x64-init-smp-sequence
        :percpu-layout-fn #'x64-percpu-layout
        :load-addr +x64-kernel-load-addr+
        :stack-top +x64-stack-top+
        :cons-base +x64-cons-base+
        :general-base +x64-general-base+))
