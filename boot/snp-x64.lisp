;;;; snp-x64.lisp — the attested builder's SEV-SNP pieces on x86-64
;;;;
;;;; The attested builder (mvm/build-uefi-builder.lisp) is an SEV-SNP guest started by our own
;;;; launch firmware, stage 0 (scripts/snp-stage0.lisp), through the entry shim
;;;; scripts/snp-stage0-builder.lisp (docs/snp-stage0.md).  What is here is what those two share
;;;; with the builder's kernel:
;;;;   - *X64-SNP-MODE*, NIL or :SNP: the builder's build sets :SNP, which the kernel's own code
;;;;     tests (boot-x64's IDT, build-cl-repl-common's sources, translate-x64);
;;;;   - the fixed addresses: the shared region, the IDT, the #VC handler, the VMGEXIT routine,
;;;;     the SNP status block the kernel reads, the secrets-page copy;
;;;;   - the #VC handler (ASSEMBLE-VC-HANDLER), which the shim installs byte for byte;
;;;;   - EMIT-SNP-READD-VECTOR29, the kernel entry's re-install of the #VC gate;
;;;;   - EMIT-SNP-STATUS-CLEAR, the UEFI stub's only SNP code: a builder booted from UEFI is not
;;;;     an SNP guest, and says so.
;;;; NIL emits nothing anywhere: every other image is byte-identical to a build without it.
;;;;
;;;; Through a0e9422f this file was boot/boot-uefi-snp.lisp, and the UEFI stub itself made the
;;;; image an SNP guest under OVMF (detect, C-bit page tables, page-state change, GHCB, the EFI
;;;; CC-blob secrets page) for the measured-direct-boot route; a :TEST mode ran the handler on a
;;;; plain machine.  Both are gone with that route (docs/attested-release.md).
;;;;
;;;; References: AMD GHCB spec (56421) rev 2.03 — MSR protocol §2.3.1,
;;;; IOIO/CPUID/MSR NAE events §4; AMD APM vol 2 §15.36 (SEV-SNP), PVALIDATE.
;;;; GHCB field offsets are those of struct ghcb in Linux arch/x86/include/asm/svm.h.

(in-package :modus.mvm)

(defvar *x64-snp-mode* nil
  "NIL or :SNP — see the file header.")

;;; ---- Fixed addresses -----------------------------------------------------
(defvar *snp-shared-base* #x05000000
  "The ONE 2 MB identity-map page mapped without the C-bit.  Holds the E1000
   RX/TX rings and buffers and the GHCB, so the whole shared set fits in a
   single PD entry and the 2 MB tables never need a 4 KB split.  Per image:
   the toy UEFI REPL's NIC adapter (net/arch-x86.lisp) puts the rings at
   0x05000000; the CL image's (net/arch-x86-cl.lisp) at 0x0C000000..0x0C113000.
   Set by the build script BEFORE build-image.")
(defconstant +snp-shared-size+  #x200000)
(defun snp-ghcb-addr ()
  "GHCB: the last 4 KB page of the shared region."
  (+ *snp-shared-base* +snp-shared-size+ (- #x1000)))
(defconstant +snp-idt-addr+     #x18000  "32 entries x 16 bytes, below 0x18200.")
(defconstant +snp-idtr-addr+    #x18800  "10-byte IDTR scratch.")
(defconstant +snp-vc-addr+      #x19000  "#VC handler code, copied here by the stage-0 entry shim.")

;;; Scratch words (the SNP status block; see +snp-status-base+ below)
;; The SNP status block.  ONE page below the #VC handler's, safe for every x64
;; image: it used to be 0x600180.., which is inside the 42 MB CL image's own
;; native code (%RESOLVE-OUTPUT-STREAM) -- the toy image is small enough not to
;; reach it, the CL image is not, and the stub was overwriting live code.
(defconstant +snp-status-base+    #x1A000)
(defconstant +snp-active-addr+    (+ +snp-status-base+ #x00) "u32: 1 if SNP detected and the shared region + GHCB are set up")
(defconstant +snp-cbit-mask-addr+ (+ +snp-status-base+ #x08) "u64: 1 << C-bit, or 0")
(defconstant +snp-cbit-pos-addr+  (+ +snp-status-base+ #x10) "u32: C-bit position")
(defconstant +snp-vc-count-addr+  (+ +snp-status-base+ #x18) "u64: number of #VC entries taken")
(defconstant +snp-vc-last-addr+   (+ +snp-status-base+ #x20) "u64: last exit code seen")
;; Published for net/snp-attest.lisp (Lisp reads them with mem-ref):
(defconstant +snp-secrets-addr+   (+ +snp-status-base+ #x28) "u64: the secrets page (its copy at +SNP-SECRETS-COPY-ADDR+), or 0")
(defconstant +snp-vmgexit-fn-addr+ (+ +snp-status-base+ #x30) "u64: TAGGED (|3) pointer to the VMGEXIT routine at +snp-vmgexit-addr+")
(defconstant +snp-ghcb-word-addr+ (+ +snp-status-base+ #x38) "u64: GPA of the GHCB")
(defconstant +snp-shared-word-addr+ (+ +snp-status-base+ #x40) "u64: base of the shared (C=0) region")
(defconstant +snp-vmgexit-addr+  #x19E80 "the VMGEXIT routine: `rep vmmcall; mov eax,NIL; ret'")
;;; GHCB layout (struct ghcb)
(defconstant +ghcb-rax+        #x1F8)
(defconstant +ghcb-rcx+        #x308)
(defconstant +ghcb-rdx+        #x310)
(defconstant +ghcb-rbx+        #x318)
(defconstant +ghcb-exit-code+  #x390)
(defconstant +ghcb-exit-info1+ #x398)
(defconstant +ghcb-exit-info2+ #x3A0)
(defconstant +ghcb-valid-bitmap+ #x3F0)
(defconstant +ghcb-version+    #xFFA)  ; u16
(defconstant +ghcb-usage+      #xFFC)  ; u32

;;; valid_bitmap bit for a save-area field: index = offset/8, LSB-first bytes
(defun ghcb-valid-byte (field) (+ +ghcb-valid-bitmap+ (floor (floor field 8) 8)))
(defun ghcb-valid-bit  (field) (ash 1 (mod (floor field 8) 8)))

;;; MSRs and MSR-protocol codes
(defconstant +msr-ghcb+       #xC0010130)
(defconstant +msr-sev-status+ #xC0010131)
(defconstant +ghcb-msr-sev-info-req+ #x002)
(defconstant +ghcb-msr-sev-info-resp+ #x001)
(defconstant +ghcb-msr-reg-gpa-req+  #x012)
(defconstant +ghcb-msr-reg-gpa-resp+ #x013)
(defconstant +ghcb-msr-psc-req+      #x014)
(defconstant +ghcb-msr-psc-resp+     #x015)
(defconstant +ghcb-msr-terminate+    #x100)
(defconstant +psc-op-shared+ 2)   ; bits 55:52 of the PSC request

;;; NAE exit codes
(defconstant +vc-exit-rdtsc+  #x6E)
(defconstant +vc-exit-cpuid+  #x72)
(defconstant +vc-exit-ioio+   #x7B)
(defconstant +vc-exit-msr+    #x7C)
(defconstant +vc-exit-rdtscp+ #x87)

;;; ---- A tiny labelled byte assembler ---------------------------------------
;;; The handler is assembled into its own buffer (position 0 = +snp-vc-addr+)
;;; and copied into place by the stage-0 entry shim, so it can use absolute addresses.

(defstruct snp-asm
  (buf (make-mvm-buffer))
  (labels (make-hash-table))
  (fixups nil))   ; (pos label kind)  kind = :rel32

(defun sa-pos (a) (mvm-buffer-position (snp-asm-buf a)))
(defun sa (a &rest bytes) (dolist (b bytes) (mvm-emit-byte (snp-asm-buf a) b)))
(defun sa-u32 (a v) (mvm-emit-u32 (snp-asm-buf a) v))
(defun sa-u64 (a v) (mvm-emit-u64 (snp-asm-buf a) v))
(defun sa-label (a name) (setf (gethash name (snp-asm-labels a)) (sa-pos a)))
(defun sa-rel32 (a label)
  "Emit a rel32 placeholder to LABEL (resolved by SA-FINISH)."
  (push (list (sa-pos a) label) (snp-asm-fixups a))
  (sa-u32 a 0))
(defun sa-jmp (a label) (sa a #xE9) (sa-rel32 a label))
(defun sa-call (a label) (sa a #xE8) (sa-rel32 a label))
(defun sa-jcc (a cc label)
  "CC: :e :ne :z :nz :b :ae"
  (sa a #x0F (ecase cc ((:e :z) #x84) ((:ne :nz) #x85) (:b #x82) (:ae #x83)))
  (sa-rel32 a label))
(defun sa-finish (a)
  (dolist (f (snp-asm-fixups a))
    (destructuring-bind (pos label) f
      (let ((target (gethash label (snp-asm-labels a))))
        (unless target (error "snp-asm: undefined label ~S" label))
        (let ((rel (logand (- target (+ pos 4)) #xFFFFFFFF))
              (bytes (mvm-buffer-bytes (snp-asm-buf a))))
          (dotimes (i 4) (setf (aref bytes (+ pos i)) (ldb (byte 8 (* 8 i)) rel)))))))
  (mvm-buffer-used-bytes (snp-asm-buf a)))

;;; Handy encodings (all with RBX = GHCB base)
(defun sa-mov-rax-rsp (a disp)  (sa a #x48 #x8B #x44 #x24 disp))     ; mov rax,[rsp+disp8]
(defun sa-mov-rsp-rax (a disp)  (sa a #x48 #x89 #x44 #x24 disp))     ; mov [rsp+disp8],rax
(defun sa-mov-ghcb-rax (a off)  (sa a #x48 #x89 #x83) (sa-u32 a off)) ; mov [rbx+off],rax
(defun sa-mov-rax-ghcb (a off)  (sa a #x48 #x8B #x83) (sa-u32 a off)) ; mov rax,[rbx+off]
(defun sa-mov-ghcb-imm (a off imm32) (sa a #x48 #xC7 #x83) (sa-u32 a off) (sa-u32 a imm32)) ; mov qword [rbx+off],imm32
(defun sa-set-valid (a field)                                          ; or byte [rbx+valid],bit
  (sa a #x80 #x8B) (sa-u32 a (ghcb-valid-byte field)) (sa a (ghcb-valid-bit field)))
(defun sa-cmp-rax-imm (a imm32) (sa a #x48 #x3D) (sa-u32 a imm32))
(defun sa-rax-field-to-slot (a field slot)
  "saved-register slot <- GHCB field"
  (sa-mov-rax-ghcb a field) (sa-mov-rsp-rax a slot))
(defun sa-slot-to-field (a slot field)
  "GHCB field <- saved-register slot, and mark it valid"
  (sa-mov-rax-rsp a slot) (sa-mov-ghcb-rax a field) (sa-set-valid a field))

;;; Saved-register frame inside the handler (after 6 pushes):
(defconstant +vcf-rdi+ 0) (defconstant +vcf-rsi+ 8) (defconstant +vcf-rbx+ 16)
(defconstant +vcf-rdx+ 24) (defconstant +vcf-rcx+ 32) (defconstant +vcf-rax+ 40)
(defconstant +vcf-err+ 48) (defconstant +vcf-rip+ 56)

(defun assemble-vc-handler (mode)
  "Return the #VC handler as a byte vector to be placed at +snp-vc-addr+.
   Entry: CPU frame with error code (= NAE exit code) on top of stack.
   MODE is :SNP (the only mode left: the exit is a real VMGEXIT)."
  (let ((a (make-snp-asm)))
    ;; ---- prologue: save the registers we use; RBX = GHCB
    (sa a #x50 #x51 #x52 #x53 #x56 #x57)                ; push rax rcx rdx rbx rsi rdi
    (sa a #x48 #xBB) (sa-u64 a (snp-ghcb-addr))         ; mov rbx, GHCB
    (sa-mov-rax-rsp a +vcf-err+)                        ; rax = exit code
    (sa a #x48 #x8B #x74 #x24 +vcf-rip+)                ; rsi = faulting RIP
    (sa a #x48 #xFF #x04 #x25) (sa-u32 a +snp-vc-count-addr+)   ; inc qword [count]
    (sa a #x48 #x89 #x04 #x25) (sa-u32 a +snp-vc-last-addr+)    ; mov [last], rax
    ;; ---- common GHCB header: clear valid bitmap, exit code/info, version/usage
    (sa-mov-ghcb-imm a +ghcb-valid-bitmap+ 0)
    (sa-mov-ghcb-imm a (+ +ghcb-valid-bitmap+ 8) 0)
    (sa-mov-ghcb-rax a +ghcb-exit-code+) (sa-set-valid a +ghcb-exit-code+)
    (sa-mov-ghcb-imm a +ghcb-exit-info1+ 0) (sa-set-valid a +ghcb-exit-info1+)
    (sa-mov-ghcb-imm a +ghcb-exit-info2+ 0) (sa-set-valid a +ghcb-exit-info2+)
    (sa a #xC7 #x83) (sa-u32 a +ghcb-usage+) (sa-u32 a 0)          ; mov dword [rbx+usage],0
    (sa a #x66 #xC7 #x83) (sa-u32 a +ghcb-version+) (sa a 1 0)     ; mov word [rbx+version],1
    ;; ---- dispatch on exit code
    (sa-cmp-rax-imm a +vc-exit-ioio+)   (sa-jcc a :e :ioio)
    (sa-cmp-rax-imm a +vc-exit-cpuid+)  (sa-jcc a :e :cpuid)
    (sa-cmp-rax-imm a +vc-exit-msr+)    (sa-jcc a :e :msr)
    (sa-cmp-rax-imm a +vc-exit-rdtsc+)  (sa-jcc a :e :rdtsc)
    (sa-cmp-rax-imm a +vc-exit-rdtscp+) (sa-jcc a :e :rdtscp)
    (sa-jmp a :fatal)

    ;; ================= IOIO =================
    ;; Decode IN/OUT at RSI.  Forms: [66] E4/E5/E6/E7 imm8 | [66] EC/ED/EE/EF (DX)
    ;;   opcode bit1 set = OUT; bit0 set = word/dword (word iff 66 prefix); bit3 set = DX form
    ;; EDI = instruction length, ECX = 66-prefix flag, EDX = SW_EXITINFO1
    (sa-label a :ioio)
    (sa a #x31 #xFF)                                    ; xor edi,edi
    (sa a #x31 #xC9)                                    ; xor ecx,ecx
    (sa a #x0F #xB6 #x06)                               ; movzx eax, byte [rsi]
    (sa a #x3C #x66) (sa-jcc a :ne :no66)               ; cmp al,0x66 ; jne
    (sa a #x48 #xFF #xC6)                               ; inc rsi
    (sa a #xFF #xC7)                                    ; inc edi
    (sa a #xB9) (sa-u32 a 1)                            ; mov ecx,1
    (sa a #x0F #xB6 #x06)                               ; movzx eax, byte [rsi]
    (sa-label a :no66)
    (sa a #xFF #xC7)                                    ; inc edi (opcode byte)
    (sa a #xA8 #x08) (sa-jcc a :ne :dxform)             ; test al,8 ; jne
    (sa a #x0F #xB6 #x56 #x01)                          ; movzx edx, byte [rsi+1]  (imm8 port)
    (sa a #xFF #xC7)                                    ; inc edi
    (sa-jmp a :haveport)
    (sa-label a :dxform)
    (sa a #x0F #xB7 #x54 #x24 +vcf-rdx+)                ; movzx edx, word [rsp+rdx]
    (sa-label a :haveport)
    (sa a #xC1 #xE2 #x10)                               ; shl edx,16
    (sa a #xA8 #x02) (sa-jcc a :ne :isout)              ; test al,2 ; jne
    (sa a #x83 #xCA #x01)                               ; or edx,1  (TYPE = IN)
    (sa-label a :isout)
    (sa a #xA8 #x01) (sa-jcc a :ne :notbyte)            ; test al,1
    (sa a #x83 #xCA #x10) (sa-jmp a :sized)             ; or edx,SZ8
    (sa-label a :notbyte)
    (sa a #x85 #xC9) (sa-jcc a :e :isdword)             ; test ecx,ecx
    (sa a #x83 #xCA #x20) (sa-jmp a :sized)             ; or edx,SZ16
    (sa-label a :isdword)
    (sa a #x83 #xCA #x40)                               ; or edx,SZ32
    (sa-label a :sized)
    (sa a #x48 #x89 #x93) (sa-u32 a +ghcb-exit-info1+)  ; mov [rbx+info1], rdx
    (sa a #x89 #xD1)                                    ; mov ecx,edx (keep decode)
    (sa a #xF6 #xC1 #x01) (sa-jcc a :ne :io-exit)       ; test cl,1 ; jne (IN: no rax in)
    (sa-slot-to-field a +vcf-rax+ +ghcb-rax+)           ; OUT: GHCB.rax = saved rax
    (sa-label a :io-exit)
    (sa a #x51) (sa-call a :vmgexit) (sa a #x59)        ; push rcx; call; pop rcx
    (sa a #x8B #x83) (sa-u32 a +ghcb-exit-info1+)       ; mov eax,[rbx+info1]
    (sa a #x85 #xC0) (sa-jcc a :ne :fatal)              ; test eax,eax ; jne fatal
    (sa a #xF6 #xC1 #x01) (sa-jcc a :e :advance)        ; OUT: done
    (sa-mov-rax-ghcb a +ghcb-rax+)
    (sa a #xF6 #xC1 #x10) (sa-jcc a :e :in-notbyte)     ; test cl,SZ8
    (sa a #x88 #x44 #x24 +vcf-rax+) (sa-jmp a :advance) ; mov [rsp+rax], al
    (sa-label a :in-notbyte)
    (sa a #xF6 #xC1 #x20) (sa-jcc a :e :in-dword)       ; test cl,SZ16
    (sa a #x66 #x89 #x44 #x24 +vcf-rax+) (sa-jmp a :advance) ; mov [rsp+rax], ax
    (sa-label a :in-dword)
    (sa a #x89 #xC0) (sa-mov-rsp-rax a +vcf-rax+)       ; mov eax,eax (zero-extend) ; store
    (sa-label a :advance)
    (sa a #x48 #x01 #x7C #x24 +vcf-rip+)                ; add [rsp+rip], rdi
    (sa-jmp a :done)

    ;; ================= CPUID =================
    (sa-label a :cpuid)
    (sa-slot-to-field a +vcf-rax+ +ghcb-rax+)
    (sa-slot-to-field a +vcf-rcx+ +ghcb-rcx+)
    (sa-call a :vmgexit)
    (sa a #x8B #x83) (sa-u32 a +ghcb-exit-info1+) (sa a #x85 #xC0) (sa-jcc a :ne :fatal)
    (sa-rax-field-to-slot a +ghcb-rax+ +vcf-rax+)
    (sa-rax-field-to-slot a +ghcb-rbx+ +vcf-rbx+)
    (sa-rax-field-to-slot a +ghcb-rcx+ +vcf-rcx+)
    (sa-rax-field-to-slot a +ghcb-rdx+ +vcf-rdx+)
    (sa a #xBF) (sa-u32 a 2) (sa-jmp a :advance)        ; mov edi,2

    ;; ================= MSR =================
    (sa-label a :msr)
    (sa-slot-to-field a +vcf-rcx+ +ghcb-rcx+)
    (sa a #x0F #xB6 #x46 #x01)                          ; movzx eax, byte [rsi+1]
    (sa a #x3C #x30) (sa-jcc a :ne :rdmsr)              ; 0F 30 = WRMSR
    (sa-mov-ghcb-imm a +ghcb-exit-info1+ 1)             ; WRMSR
    (sa-slot-to-field a +vcf-rax+ +ghcb-rax+)
    (sa-slot-to-field a +vcf-rdx+ +ghcb-rdx+)
    (sa-call a :vmgexit)
    (sa a #x8B #x83) (sa-u32 a +ghcb-exit-info1+) (sa a #x85 #xC0) (sa-jcc a :ne :fatal)
    (sa a #xBF) (sa-u32 a 2) (sa-jmp a :advance)
    (sa-label a :rdmsr)
    (sa-call a :vmgexit)
    (sa a #x8B #x83) (sa-u32 a +ghcb-exit-info1+) (sa a #x85 #xC0) (sa-jcc a :ne :fatal)
    (sa-rax-field-to-slot a +ghcb-rax+ +vcf-rax+)
    (sa-rax-field-to-slot a +ghcb-rdx+ +vcf-rdx+)
    (sa a #xBF) (sa-u32 a 2) (sa-jmp a :advance)

    ;; ================= RDTSC / RDTSCP =================
    (sa-label a :rdtsc)
    (sa-call a :vmgexit)
    (sa a #x8B #x83) (sa-u32 a +ghcb-exit-info1+) (sa a #x85 #xC0) (sa-jcc a :ne :fatal)
    (sa-rax-field-to-slot a +ghcb-rax+ +vcf-rax+)
    (sa-rax-field-to-slot a +ghcb-rdx+ +vcf-rdx+)
    (sa a #xBF) (sa-u32 a 2) (sa-jmp a :advance)
    (sa-label a :rdtscp)
    (sa-call a :vmgexit)
    (sa a #x8B #x83) (sa-u32 a +ghcb-exit-info1+) (sa a #x85 #xC0) (sa-jcc a :ne :fatal)
    (sa-rax-field-to-slot a +ghcb-rax+ +vcf-rax+)
    (sa-rax-field-to-slot a +ghcb-rdx+ +vcf-rdx+)
    (sa-rax-field-to-slot a +ghcb-rcx+ +vcf-rcx+)
    (sa a #xBF) (sa-u32 a 3) (sa-jmp a :advance)

    ;; ================= epilogue =================
    (sa-label a :done)
    (sa a #x5F #x5E #x5B #x5A #x59 #x58)                ; pop rdi rsi rbx rdx rcx rax
    (sa a #x48 #x83 #xC4 #x08)                          ; add rsp,8 (error code)
    (sa a #x48 #xCF)                                    ; iretq

    ;; ================= fatal =================
    (sa-label a :fatal)
    ;; MODUS_SNP_VC_FATAL=spin (diagnostic): spin here instead, so a host that
    ;; can only see CPU load tells an unhandled #VC (100%) from any other halt.
    (when (equal #+sbcl (sb-ext:posix-getenv "MODUS_SNP_VC_FATAL") #-sbcl nil "spin")
      (format t "~&;; SNP #VC handler: fatal path SPINS~%")
      (sa a #xEB #xFE))
    (ecase mode
      (:snp  ;; GHCB MSR terminate request, then halt
       (sa a #xB9) (sa-u32 a +msr-ghcb+)
       (sa a #xB8) (sa-u32 a +ghcb-msr-terminate+)
       (sa a #x31 #xD2) (sa a #x0F #x30)                ; xor edx,edx ; wrmsr
       (sa a #xF3 #x0F #x01 #xD9)))                     ; rep vmmcall
    (sa-label a :halt)
    (sa a #xF4) (sa-jmp a :halt)                        ; hlt ; jmp halt

    ;; ================= the exit =================
    (sa-label a :vmgexit)
    (ecase mode
      (:snp
       (sa a #xB9) (sa-u32 a +msr-ghcb+)                ; mov ecx, GHCB MSR
       (sa a #xB8) (sa-u32 a (snp-ghcb-addr))           ; mov eax, GHCB GPA
       (sa a #x31 #xD2) (sa a #x0F #x30)                ; xor edx,edx ; wrmsr
       (sa a #xF3 #x0F #x01 #xD9)                       ; rep vmmcall = VMGEXIT
       (sa a #xC3)))
    (sa-finish a)))

;;; ---- Low-RAM words the kernel reads ----------------------------------------

(defconstant +snp-secrets-copy-addr+ #x1C000
  "Where the secrets page is copied before the kernel runs (the stage-0 entry shim does it):
   free low RAM above the fb words/font page (0x1B000) and below the image, so the VMPCK keys
   survive the kernel's copy to 0x100000.")

(defun emit-snp-status-clear (buf)
  "The UEFI stub of an SNP-mode image (the attested builder): zero the SNP status block, so a
   builder booted from UEFI reads `not an SNP guest' and never calls the VMGEXIT routine (no
   #VC handler or GHCB is installed on that path; stage 0's entry shim installs both and
   writes the block itself)."
  (loop for addr from +snp-status-base+ below (+ +snp-shared-word-addr+ 8) by 4
        do (uefi-emit-store-imm32-abs32 buf addr 0)))

(defun emit-snp-idt-vector29 (a idt-base code-selector)
  "Into the SNP-ASM A: write IDT entry 29 of the table at IDT-BASE -> the #VC handler at
   +SNP-VC-ADDR+.  Type 0x8E = present, DPL0, interrupt gate.  CODE-SELECTOR is the 64-bit
   code segment of whatever GDT is live when the entry fires (boot-x64's is 0x10)."
  (let* ((target +snp-vc-addr+)
         (entry (+ idt-base (* 29 16)))
         (w0 (logior (logand target #xFFFF) (ash code-selector 16)))
         (w1 (logior (ash #x8E 8) (ash (logand (ash target -16) #xFFFF) 16))))
    (sa a #x48 #xC7 #xC7) (sa-u32 a entry)                   ; mov rdi, entry
    (sa a #xC7 #x07) (sa-u32 a w0)                           ; mov dword [rdi],w0
    (sa a #xC7 #x47 #x04) (sa-u32 a w1)                      ; mov dword [rdi+4],w1
    (sa a #xC7 #x47 #x08) (sa-u32 a (ash target -32))        ; [rdi+8] = offset hi
    (sa a #xC7 #x47 #x0C) (sa-u32 a 0)))

(defun emit-snp-readd-vector29 (buf idt-base code-selector)
  "Into the boot buffer BUF: re-write IDT entry 29 into a table some later boot
   stage has just loaded over ours (boot-x64's emit-x64-interrupt-setup loads
   its own 48-entry IDT at +x64-idt-addr+; without this the first port
   instruction after its LIDT would be a #VC with no gate).  Clobbers RDI."
  (when *x64-snp-mode*
    (let ((a (make-snp-asm)))
      (emit-snp-idt-vector29 a idt-base code-selector)
      (let ((bytes (sa-finish a)))
        (loop for b across bytes do (mvm-emit-byte buf b))))))
