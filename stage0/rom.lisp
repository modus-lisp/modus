;;;; rom.lisp -- stage 0: the 64 KB SEV-SNP launch firmware that runs one blob, the one whose SHA-256 is
;;;; in it.  Every byte of the ROM comes from this file and fwl.lisp, in portable Common Lisp.
;;;;
;;;;   (load "stage0/rom.lisp")  (stage0-rom:write-rom "OUT.rom" "SHA-256 of the blob, 64 hex digits")
;;;;   stage0/build.sh BLOB OUT.rom does that with SBCL, CCL, ABCL or modus.  proof/stage0/README.md has the claim.
;;;;
;;;; The ROM is cut down from snpfw (github.com/modus-lisp/snpfw), which boots Linux.  It has three parts:
;;;;   START   assembly, below: from the reset vector to 64-bit mode.  It refuses to go on unless the CPU
;;;;           says SEV-SNP, takes the C-bit from the CPUID page, and maps the low 4 GB
;;;;   the program, stage0.fw, compiled by fwl.lisp, with the few instructions of *ROUTINES*
;;;;           (validate.fw and sha256.fw, which it imports, are snpfw's; in validate.fw, two reads are new)
;;;;   the tables QEMU and the PSP read (what to launch besides the ROM), the hash, the reset vector
;;;;
;;;; THERE ARE NO EXCEPTION HANDLERS.  The interrupt table is empty (its limit is 0), so any exception, and
;;;; anything the host injects, finds no gate, nor does the double fault after it, and the CPU shuts down.
;;;; If the host runs it again after that, it goes on where it was.  The host can bring a shutdown about whatever
;;;; the guest does (it can take away the page the handlers are on), so this gives it nothing, and leaves it no
;;;; handler to enter.  The blob gets the empty table too, until it loads its own.

(defpackage #:stage0-rom (:use #:cl) (:export #:write-rom))
(in-package #:stage0-rom)

(defparameter *here* (or *load-truename* *default-pathname-defaults*))
(load (merge-pathnames "fwl.lisp" *here*))

(defconstant +base+ #xFFFF0000)           ; the ROM's first address
(defconstant +start+ #xF000)              ; offsets in it
(defconstant +metadata+ #xFE00)
(defconstant +hash+ #xFF00)               ; stage0.fw's ROM-HASH

;;; ------------------------------------------------------------------ a small assembler
;;; An instruction is (OP ARG ...), destination first; a symbol alone is a label.  A memory operand is
;;; (mem REG DISP), or (mem ADDRESS).  Each clause gives the encoding GNU as gives, except that a jump is
;;; always short; stage0/test/listing.sh compares them.

(defvar *labels*)                         ; an alist; in the first pass, NIL
(defvar *address*)                        ; of the instruction being assembled
(defvar *16-bit*)

(defparameter *registers* '(eax ecx edx ebx esp ebp esi edi))
(defparameter *control* '(cr0 cr1 cr2 cr3 cr4))
(defun reg (x) (position x *registers*))
(defun num (x)
  (cond ((integerp x) x)
        ((null *labels*) *address*)
        ((symbolp x) (or (cdr (assoc x *labels*)) (error "no label ~A" x)))
        (t (apply (ecase (first x) (+ #'+) (- #'-)) (mapcar #'num (rest x))))))
(defun le (k n) (loop for i below k collect (ldb (byte 8 (* 8 i)) n)))
(defun imm8-p (n) (typep n '(signed-byte 8)))

(defun modrm (reg rm)
  "The ModRM byte, and what follows it, for the register or opcode digit REG and the operand RM."
  (flet ((b (mod r) (+ (* 64 mod) (* 8 reg) r)))
    (cond ((reg rm) (list (b 3 (reg rm))))
          ((reg (second rm))
           (let ((disp (or (third rm) 0)))
             (if (zerop disp) (list (b 0 (reg (second rm)))) (list (b 1 (reg (second rm))) disp))))
          (t (list* (b 0 5) (le 4 (num (second rm))))))))

(defun mov (to from)
  (cond ((eq to 'ax) `(#x66 #xB8 ,@(le 2 from)))
        ((eq to 'ds) (list #x8E #xD8))    ; from AX
        ((position from *control*) (list #x0F #x20 (+ #xC0 (* 8 (position from *control*)) (reg to))))
        ((position to *control*) (list #x0F #x22 (+ #xC0 (* 8 (position to *control*)) (reg from))))
        ((reg from) `(#x89 ,@(modrm (reg from) to)))
        ((and (consp from) (eq (first from) 'mem)) `(#x8B ,@(modrm (reg to) from)))
        ((reg to) `(,(+ #xB8 (reg to)) ,@(le 4 (num from))))
        (t `(#xC7 ,@(modrm 0 to) ,@(le 4 (num from))))))

(defun alu (digit to n)
  (let ((n (num n)))
    (cond ((imm8-p n) `(,@(when *16-bit* '(#x66)) #x83 ,@(modrm digit to) ,(ldb (byte 8 0) n)))
          ((eq to 'eax) `(,(+ 5 (* 8 digit)) ,@(le 4 n)))
          (t `(#x81 ,@(modrm digit to) ,@(le 4 n))))))

(defun short (opcode label)
  (let ((d (- (num label) (+ *address* 2))))
    (unless (imm8-p d) (error "~A is too far" label))
    (list opcode (ldb (byte 8 0) d))))

(defun assemble-1 (op a b)
  (ecase op
    (mov (mov a b))
    (add (alu 0 a b)) (or (alu 1 a b)) (and (alu 4 a b)) (cmp (alu 7 a b))
    (shl (list #xD3 (+ #xE0 (reg a))))    ; by CL, the only count there is
    (jb (short #x72 a)) (jae (short #x73 a)) (je (short #x74 a)) (jne (short #x75 a))
    (loop (short #xE2 a)) (jmp (short #xEB a))
    (hlt (list #xF4)) (rdmsr (list #x0F #x32)) (wrmsr (list #x0F #x30))
    (lidt `(#x0F #x01 ,@(modrm 3 a)))
    (ljmp `(#xEA ,@(le 4 (num b)) ,@(le 2 a)))
    ;; 16-bit code, where an address is an offset in the ROM
    (lgdt16 `(#x2E #x66 #x0F #x01 #x16 ,@(le 2 (num a))))
    (ljmp16 `(#x66 #xEA ,@(le 4 (num b)) ,@(le 2 a)))
    (dw (le 2 a)) (dd (le 4 (num a))) (dq (le 8 a))
    (align (make-list (mod (- *address*) a) :initial-element 0))))

(defun assemble (forms address externals)
  "The bytes of FORMS at ADDRESS; second value: (ADDRESS FORM . BYTES) for each; third: the labels."
  (let ((labels nil) (listing '()))
    (dotimes (pass 2)                     ; no instruction's size depends on a label, so the second is final
      (let ((*labels* labels) (*address* address) (*16-bit* t) (found externals))
        (setf listing '())
        (dolist (f forms)
          (cond ((eq f 'code32) (setf *16-bit* nil))
                ((symbolp f) (push (cons f *address*) found))
                (t (let ((bytes (assemble-1 (first f) (second f) (third f))))
                     (push (list* *address* f bytes) listing)
                     (incf *address* (length bytes))))))
        (setf labels found)))
    (setf listing (nreverse listing))
    (values (loop for (nil nil . bytes) in listing append bytes) listing labels)))

;;; ------------------------------------------------------------------ from reset to 64-bit mode
;;; Memory the PSP adds to the launch (*METADATA*): 64 KB of zeros at 0x800000, the CPUID page, which the
;;; host fills and the PSP checks, and the secrets page.  stage0.fw's comment has the whole map.

(defparameter *start*
  '(start16                               ; real mode, CS's base the ROM's
    (lgdt16 (- gdt-pointer #xFFFF0000))
    (mov eax cr0)
    (or eax 1)                            ; protected mode
    (mov cr0 eax)
    (ljmp16 #x08 start32)
    code32
    start32
    (mov ax #x18)
    (mov ds ax)
    (lidt (mem gdt))                      ; the GDT's null descriptor is zeros: a table with limit 0
    enter32
    ;; SEV_STATUS, which the host cannot answer for the CPU, must be SEV, SEV-ES and SNP, and nothing else.
    ;; There is no other way on: whatever says "no SEV" could be the host's doing
    (mov ecx #xC0010131)
    (rdmsr)
    (cmp eax 7)
    (jne halt)
    ;; The C-bit, from the CPUID page's entry for leaf 8000_001F (EBX, bits 0-5).  The host fills the page; the
    ;; PSP refuses to launch it if one of the entries its count covers is not the CPU's, but a count of 0 passes
    (mov ecx (mem #x810000))
    (cmp ecx 65)
    (jae halt)
    (cmp ecx 0)
    (je halt)
    (mov edi #x810010)
    leaf
    (cmp (mem edi) #x8000001F)
    (jne not-this)
    (mov eax (mem edi 28))
    (jmp found)
    not-this
    (add edi 48)
    (loop leaf)
    halt                                  ; for good: no interrupt can be delivered.  Another CPU would start here
    (hlt)
    (jmp halt)
    found
    (and eax 63)
    (cmp eax 32)
    (jb halt)
    (cmp eax 52)
    (jae halt)
    (mov ecx eax)
    (mov esi 1)
    (shl esi cl)                          ; ESI: the C-bit in an entry's high half (the shift is mod 32)
    (mov (mem #x806010) 0)                ; the hand-off's C-bit mask
    (mov (mem #x806014) esi)
    ;; The page tables: the low 4 GB onto itself, in 2 MB pages, encrypted.  Accessed and dirty bits are set,
    ;; so that the CPU has none to write
    (mov (mem #x800000) #x801023)         ; PML4: one entry
    (mov (mem #x800004) esi)
    (mov edi #x801000)                    ; PDPT: four
    (mov eax #x802023)
    pdpt
    (mov (mem edi) eax)
    (mov (mem edi 4) esi)
    (add eax #x1000)
    (add edi 8)
    (cmp edi #x801020)
    (jb pdpt)
    (mov edi #x802000)                    ; the four page directories
    (mov eax #xE3)
    pd
    (mov (mem edi) eax)
    (mov (mem edi 4) esi)
    (add eax #x200000)
    (add edi 8)
    (cmp edi #x806000)
    (jb pd)
    (mov (mem #x80201C) 0)                ; but the 2 MB at 0x600000, which the host is to read and write
    ;; 64-bit mode
    (mov eax cr4)
    (or eax #x20)                         ; PAE
    (mov cr4 eax)
    (mov eax #x800000)
    (mov cr3 eax)
    (mov ecx #xC0000080)
    (rdmsr)
    (or eax #x100)                        ; EFER.LME
    (wrmsr)
    (mov eax cr0)
    (or eax #x80000000)                   ; paging
    (mov cr0 eax)
    (ljmp #x10 entry)                     ; the program
    (align 8)
    gdt
    (dq 0)
    (dq #x00CF9B000000FFFF)               ; 0x08: 32-bit code
    (dq #x00AF9B000000FFFF)               ; 0x10: 64-bit code
    (dq #x00CF93000000FFFF)               ; 0x18: data
    gdt-pointer
    (dw 31)
    (dd gdt)))

;;; ------------------------------------------------------------------ the program's own few instructions
;;; Each is called with its arguments in RDI, RSI, RDX and answers in RAX; only RAX, RCX, RDX and the flags
;;; change.  The GHCB's MSR is C001_0130.  Each line has GNU as's text for its bytes, which the tests check.

(defparameter *routines*
  '(("fw_prim_vmgexit_msr"                ; a request to the host through the GHCB's MSR, and its answer
     ("mov %rdi,%rax" #x48 #x89 #xF8) ("mov %rdi,%rdx" #x48 #x89 #xFA) ("shr $32,%rdx" #x48 #xC1 #xEA 32)
     ("mov $0xC0010130,%ecx" #xB9 #x30 #x01 #x01 #xC0)
     ("wrmsr" #x0F #x30) ("vmgexit" #xF3 #x0F #x01 #xD9) ("rdmsr" #x0F #x32)
     ("mov %rax,%rcx" #x48 #x89 #xC1) ("mov %rdx,%rax" #x48 #x89 #xD0) ("shl $32,%rax" #x48 #xC1 #xE0 32)
     ("or %rcx,%rax" #x48 #x09 #xC8) ("ret" #xC3))
    ("fw_prim_pvalidate"                  ; page, size, validate: 0 done, 0x100 nothing changed, else a failure
     ("mov %rdi,%rax" #x48 #x89 #xF8) ("mov %esi,%ecx" #x89 #xF1)
     ("pvalidate" #xF2 #x0F #x01 #xFF)
     ("mov %eax,%eax" #x89 #xC0) ("jb .+3" #x72 1) ("ret" #xC3)
     ("test %eax,%eax" #x85 #xC0) ("{disp32} jnz .+11" #x0F #x85 5 0 0 0)
     ("mov $0x100,%eax" #xB8 0 1 0 0) ("ret" #xC3))
    ("fw_prim_load8" ("movzbq (%rdi),%rax" #x48 #x0F #xB6 #x07) ("ret" #xC3))
    ("fw_prim_store8" ("mov %sil,(%rdi)" #x40 #x88 #x37) ("ret" #xC3))
    ("fw_prim_store64" ("mov %rsi,(%rdi)" #x48 #x89 #x37) ("ret" #xC3))
    ("fw_prim_handover" ("jmp *%rsi" #xFF #xE6)) ; with the hand-off's address in RDI
    ("fw_prim_fail"                       ; ask the host to end the guest: reason set 0xA, the code
     ("mov %rdi,%rax" #x48 #x89 #xF8) ("shl $16,%rax" #x48 #xC1 #xE0 16) ("mov $0xA100,%ecx" #xB9 0 #xA1 0 0)
     ("or %rcx,%rax" #x48 #x09 #xC8) ("mov $0,%edx" #xBA 0 0 0 0) ("mov $0xC0010130,%ecx" #xB9 #x30 #x01 #x01 #xC0)
     ("wrmsr" #x0F #x30) ("vmgexit" #xF3 #x0F #x01 #xD9) ("hlt" #xF4) ("jmp .-1" #xEB #xFD))))

(defun compiled-program ()
  "The program's bytes and every name's address."
  (let ((fwl::*stack-top* #x810000))
    (multiple-value-bind (code starts) (fwl:program-code (fwl:load-unit (merge-pathnames "stage0.fw" *here*)) 'fwl::stage0)
      (fwl:image code starts
                 (loop for (name . lines) in *routines* collect (cons name (loop for l in lines append (rest l))))
                 +base+))))

;;; ------------------------------------------------------------------ what QEMU reads
;;; From the end of the ROM, OVMF's way (hw/i386/pc_sysfw_ovmf.c, target/i386/sev.c): a table of entries, each
;;; its data, its length and its GUID; one says where the SEV metadata is, one where other CPUs would start.

(defparameter *metadata*                  ; address, length, type: 1 zeros, 3 the CPUID page, 2 the secrets page
  '((#x800000 #x10000 1) (#x810000 #x1000 3) (#x811000 #x1000 2)))

(defun metadata ()
  `(,@(map 'list #'char-code "ASEV") ,@(le 4 (+ 16 (* 12 (length *metadata*)))) ,@(le 4 1) ,@(le 4 (length *metadata*))
    ,@(loop for d in *metadata* append (loop for n in d append (le 4 n)))))

(defun guid (a b c d e)                   ; its five fields; the first three are stored little-endian
  `(,@(le 4 a) ,@(le 2 b) ,@(le 2 c) ,@(reverse (le 2 d)) ,@(reverse (le 6 e))))

(defun qemu-table (halt)
  (let ((entries `(,@(le 4 (- #x10000 +metadata+)) ,@(le 2 22) ,@(guid #xdc886566 #x984a #x4798 #xa75e #x5585a7bf67cc)
                   ,@(le 4 halt) ,@(le 2 22) ,@(guid #x00f771de #x1a7e #x4fcb #x890e #x68c77e2fb44e))))
    `(,@entries ,@(le 2 (+ (length entries) 18)) ,@(guid #x96b582de #x1fb2 #x45f7 #xbaea #xa366c55a082d))))

;;; ------------------------------------------------------------------ the ROM

(defun hash-bytes (hex)
  (unless (and (= (length hex) 64) (every (lambda (c) (digit-char-p c 16)) hex)) (error "not a SHA-256: ~S" hex))
  (loop for i below 64 by 2 collect (parse-integer hex :start i :end (+ i 2) :radix 16)))

(defun parts (hash)
  "(OFFSET NAME . BYTES) for each part of the ROM; second value: START's listing; third: every label's address."
  (multiple-value-bind (program names) (compiled-program)
    (multiple-value-bind (start listing labels)
        (assemble *start* (+ +base+ +start+) (list (cons 'entry (cdr (assoc 'fwl::entry names)))))
      (flet ((label (n) (cdr (assoc n labels))))
        (let ((table (qemu-table (label 'halt))))
          (values `((0 "program" ,@program)
                    (,+start+ "start" ,@start)
                    (,+metadata+ "metadata" ,@(metadata))
                    (,+hash+ "hash" ,@(hash-bytes hash))
                    (,(+ +hash+ 32) "tag" ,@(map 'list #'char-code "snp-stage0 release"))
                    (,(- #x10000 32 (length table)) "qemu-table" ,@table)
                    ;; the reset vector: jmp start16
                    (#xFFF0 "reset" #xE9 ,@(le 2 (- (label 'start16) +base+ #xFFF3))))
                  listing (append names labels)))))))

(defun rom (hash)
  (let ((rom (make-array #x10000 :element-type '(unsigned-byte 8) :initial-element 0)) (end 0))
    (loop for (offset name . bytes) in (parts hash)
          do (when (< offset end) (error "~A overlaps what is before it" name))
             (replace rom bytes :start1 offset)
             (setf end (+ offset (length bytes))))
    (when (> end #x10000) (error "too long"))
    rom))

(defun write-rom (path hash)
  (with-open-file (out path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence (rom hash) out)))
