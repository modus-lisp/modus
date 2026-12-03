;;;; x86-forms.lisp -- a small x86 assembler whose source is Lisp forms.
;;;;
;;;; A program is a list.  In it a non-keyword SYMBOL defines a label (as in TAGBODY), and a list
;;;; is a directive or an instruction, written Intel-order (destination first):
;;;;
;;;;   (equ NAME EXPR)            a constant: NAME may then stand anywhere an expression may
;;;;   (bits 16|32|64)            the mode the following code runs in
;;;;   (org OFFSET)               pad with zeros to OFFSET from the start of the image
;;;;   (align N)                  pad with zeros to a multiple of N
;;;;   (db X ...) (dw ..) (dd ..) (dq ..)   data; a string in DB is its ASCII bytes
;;;;   (mov :eax (:d :rsi 8))     an instruction
;;;;
;;;; Operands: a register keyword (:rax :eax :ax :al :r8d :cr0 :ds ...); a memory reference
;;;; (SIZE BASE DISP [INDEX SCALE]) with SIZE one of :b :w :d :q (or :m, unsized, for LEA, LGDT),
;;;; BASE a register, NIL, or :RIP (DISP is then a label or label+constant, RIP-relative), and
;;;; (:cs MEM) for a CS override; anything else is an expression: an integer, a label (its
;;;; absolute address: BASE-ADDRESS + its offset), or (+ - * logand logior logxor ash) of those.
;;;; Jumps and calls take a label.
;;;;
;;;; ASSEMBLE returns the bytes.  It also returns the same program as GNU-as (AT&T) source, which
;;;; GNU as and LLVM's assembler assemble to the same bytes or the build fails: an encoding this
;;;; file gets wrong cannot pass that check unnoticed, since neither of them shares code with it.
;;;; Jumps are relaxed as both of them do it (start short, lengthen what does not reach, repeat);
;;;; an immediate or displacement that depends on a label always takes its long form, as theirs do
;;;; for a forward reference.  In the GNU-as source a label's address stays symbolic, so they
;;;; compute every address from their own layout, not from ours.
;;;;
;;;; Only what the SEV-SNP stage 0 needs is here; an operand combination outside it is an error,
;;;; never a guess.  Portable Common Lisp: SBCL runs it, and so can modus.

(defpackage #:x86-forms
  (:use #:cl)
  (:export #:assemble #:write-file-bytes #:sha256-hex-of-file))
(in-package #:x86-forms)

;;; ------------------------------------------------------------------ registers

(defparameter *gprs*
  ;; name code size
  '((:rax 0 64) (:rcx 1 64) (:rdx 2 64) (:rbx 3 64) (:rsp 4 64) (:rbp 5 64) (:rsi 6 64) (:rdi 7 64)
    (:r8 8 64) (:r9 9 64) (:r10 10 64) (:r11 11 64) (:r12 12 64) (:r13 13 64) (:r14 14 64) (:r15 15 64)
    (:eax 0 32) (:ecx 1 32) (:edx 2 32) (:ebx 3 32) (:esp 4 32) (:ebp 5 32) (:esi 6 32) (:edi 7 32)
    (:r8d 8 32) (:r9d 9 32) (:r10d 10 32) (:r11d 11 32) (:r12d 12 32) (:r13d 13 32) (:r14d 14 32) (:r15d 15 32)
    (:ax 0 16) (:cx 1 16) (:dx 2 16) (:bx 3 16) (:sp 4 16) (:bp 5 16) (:si 6 16) (:di 7 16)
    (:al 0 8) (:cl 1 8) (:dl 2 8) (:bl 3 8)))
(defparameter *crs* '((:cr0 0) (:cr2 2) (:cr3 3) (:cr4 4)))
(defparameter *segs* '((:es 0) (:cs 1) (:ss 2) (:ds 3) (:fs 4) (:gs 5)))

(defun gpr (x) (and (keywordp x) (assoc x *gprs*)))
(defun gpr-code (x) (second (gpr x)))
(defun gpr-size (x) (third (gpr x)))
(defun cr (x) (and (keywordp x) (assoc x *crs*)))
(defun seg (x) (and (keywordp x) (assoc x *segs*)))
(defun regname (x) (format nil "%~(~A~)" x))

(defun mem-p (x) (and (consp x) (member (car x) '(:b :w :d :q :m :cs))))
(defun mem-seg (m) (if (eq (car m) :cs) :cs nil))
(defun mem-core (m) (if (eq (car m) :cs) (second m) m))
(defun mem-size (m) (ecase (car (mem-core m)) (:b 8) (:w 16) (:d 32) (:q 64) (:m nil)))
(defun mem-base (m) (second (mem-core m)))
(defun mem-disp (m) (or (third (mem-core m)) 0))
(defun mem-index (m) (fourth (mem-core m)))
(defun mem-scale (m) (or (fifth (mem-core m)) 1))

;;; ------------------------------------------------------------------ expressions

(defvar *labels*)          ; label -> offset in the image (current estimate)
(defvar *equs* (make-hash-table))   ; EQU name -> value
(defvar *base*)            ; the image's load address
(defvar *unresolved*)      ; set when an expression read a label not yet placed

(defun label-p (x) (and (symbolp x) x (not (keywordp x))))

(defun expr-has-label (e)
  (cond ((and (symbolp e) (nth-value 1 (gethash e *equs*))) nil)
        ((label-p e) t)
        ((consp e) (some #'expr-has-label (cdr e)))
        (t nil)))

(defun ev (e)
  "Value of expression E; a label is its absolute address."
  (cond ((integerp e) e)
        ((and (symbolp e) (nth-value 1 (gethash e *equs*))) (gethash e *equs*))
        ((label-p e)
         (multiple-value-bind (off found) (gethash e *labels*)
           (unless found (setf *unresolved* t))
           (+ *base* (or off 0))))
        ((characterp e) (char-code e))
        ((consp e)
         (let ((args (mapcar #'ev (cdr e))))
           (ecase (car e)
             (+ (apply #'+ args)) (- (apply #'- args)) (* (apply #'* args))
             (logand (apply #'logand args)) (logior (apply #'logior args))
             (logxor (apply #'logxor args)) (ash (ash (first args) (second args))))))
        (t (error "x86-forms: not an expression: ~S" e))))

(defun gas-expr (e)
  "AT&T spelling of expression E.  A label stays symbolic -- (BASE + (L - __x86f_start)) -- so
   the other assemblers compute its address from their own layout; an EQU is its value."
  (cond ((integerp e) (gas-num e))
        ((characterp e) (gas-num (char-code e)))
        ((and (symbolp e) (nth-value 1 (gethash e *equs*))) (gas-num (gethash e *equs*)))
        ((label-p e) (format nil "(~A + (~A - __x86f_start))" (gas-num *base*) (gas-label e)))
        ((not (expr-has-label e)) (gas-num (ev e)))
        (t (let ((args (mapcar #'gas-expr (cdr e))))
             (ecase (car e)
               (+ (format nil "(~{~A~^ + ~})" args))
               (- (format nil "(~{~A~^ - ~})" args))
               (* (format nil "(~{~A~^ * ~})" args))
               (logand (format nil "(~{~A~^ & ~})" args))
               (logior (format nil "(~{~A~^ | ~})" args))
               (logxor (format nil "(~{~A~^ ^ ~})" args))
               (ash (let ((n (ev (third e))))
                      (if (minusp n)
                          (format nil "(~A >> ~D)" (first args) (- n))
                          (format nil "(~A << ~D)" (first args) n)))))))))

(defun gas-num (n) (if (minusp n) (format nil "-0x~(~X~)" (- n)) (format nil "0x~(~X~)" n)))

(defun fits-s8 (n) (<= -128 n 127))
(defun fits-s32 (n) (<= (- (expt 2 31)) n (1- (expt 2 31))))
(defun le-bytes (n count) (loop for i below count collect (ldb (byte 8 (* 8 i)) n)))

;;; ------------------------------------------------------------------ an instruction's parts

(defstruct insn
  (prefixes nil) (rex 0) (rex-force nil) (opcode nil) (modrm nil) (sib nil)
  (disp nil) (disp-size 0) (rip-target nil)
  (imm nil) (imm-size 0)
  (gas ""))

(defvar *mode*)

(defun opsize-prefix (size)
  "0x66 when SIZE differs from the mode's default operand size (16 vs 32)."
  (cond ((and (= size 16) (/= *mode* 16)) '(#x66))
        ((and (= size 32) (= *mode* 16)) '(#x66))
        (t nil)))

(defun set-rm (in regfield rm)
  "Fill IN's ModRM (and SIB, displacement, REX.R/X/B) for REGFIELD and operand RM."
  (setf (insn-rex in) (logior (insn-rex in) (if (>= regfield 8) 4 0)))
  (cond
    ((gpr rm)
     (let ((c (gpr-code rm)))
       (when (>= c 8) (setf (insn-rex in) (logior (insn-rex in) 1)))
       (setf (insn-modrm in) (logior #xC0 (ash (logand regfield 7) 3) (logand c 7)))))
    ((mem-p rm)
     (when (eq (mem-seg rm) :cs) (push #x2E (insn-prefixes in)))
     (let* ((base (mem-base rm)) (index (mem-index rm)) (de (mem-disp rm))
            (disp (ev de)) (lab (expr-has-label de)) (r (ash (logand regfield 7) 3)))
       (cond
         ((eq base :rip)
          (setf (insn-modrm in) (logior r 5) (insn-rip-target in) disp (insn-disp-size in) 4))
         ((= *mode* 16)
          (when (or base index) (error "x86-forms: 16-bit code takes only [disp16]"))
          (setf (insn-modrm in) (logior r 6) (insn-disp in) disp (insn-disp-size in) 2))
         ((and (null base) (null index))
          (if (= *mode* 64)
              (setf (insn-modrm in) (logior r 4) (insn-sib in) #x25)
              (setf (insn-modrm in) (logior r 5)))
          (setf (insn-disp in) disp (insn-disp-size in) 4))
         (t
          (unless base (error "x86-forms: an index needs a base here"))
          (let* ((bc (gpr-code base))
                 (asz (gpr-size base))
                 (mod (cond ((and (zerop disp) (not lab) (/= (logand bc 7) 5)) 0)
                            ((and (fits-s8 disp) (not lab)) 1)
                            (t 2))))
            (unless (= asz (if (= *mode* 64) 64 32))
              (error "x86-forms: base ~S is not a ~D-bit register" base *mode*))
            (when (>= bc 8) (setf (insn-rex in) (logior (insn-rex in) 1)))
            (if (or index (= (logand bc 7) 4))
                (let ((ic (if index (gpr-code index) 4))
                      (ss (ecase (mem-scale rm) (1 0) (2 1) (4 2) (8 3))))
                  (when (and index (= ic 4)) (error "x86-forms: no %rsp index"))
                  (when (and index (>= ic 8)) (setf (insn-rex in) (logior (insn-rex in) 2)))
                  (setf (insn-modrm in) (logior (ash mod 6) r 4)
                        (insn-sib in) (logior (ash ss 6) (ash (logand ic 7) 3) (logand bc 7))))
                (setf (insn-modrm in) (logior (ash mod 6) r (logand bc 7))))
            (setf (insn-disp in) disp (insn-disp-size in) (ecase mod (0 0) (1 1) (2 4))))))))
    (t (error "x86-forms: not a register or memory operand: ~S" rm))))

(defun gas-op (x)
  "AT&T spelling of operand X (immediates with $)."
  (cond ((gpr x) (regname x))
        ((cr x) (regname x))
        ((seg x) (regname x))
        ((mem-p x)
         (let* ((base (mem-base x)) (index (mem-index x)) (de (mem-disp x))
                (pre (if (eq (mem-seg x) :cs) "%cs:" "")))
           (cond ((eq base :rip)
                  ;; rip-relative: the label by name, so the assemblers compute the displacement
                  (format nil "~A~A(%rip)" pre (gas-rip-expr de)))
                 ((and (null base) (null index)) (format nil "~A~A" pre (gas-expr de)))
                 (t (format nil "~A~A(~A~@[,~A~]~@[,~D~])" pre
                            (if (and (not (expr-has-label de)) (zerop (ev de))) "" (gas-expr de))
                            (regname base) (and index (regname index))
                            (and index (mem-scale x)))))))
        (t (format nil "$~A" (gas-expr x)))))

(defun gas-rip-expr (e)
  (cond ((label-p e) (gas-label e))
        ((and (consp e) (eq (car e) '+) (label-p (second e)) (integerp (third e)) (null (cdddr e)))
         (format nil "~A+~D" (gas-label (second e)) (third e)))
        (t (error "x86-forms: a RIP-relative operand is LABEL or (+ LABEL N): ~S" e))))

(defun gas-label (s) (substitute #\_ #\- (string-downcase (symbol-name s))))

(defun suffix (size) (ecase size (8 "b") (16 "w") (32 "l") (64 "q")))

(defun want-rex-w (in size) (when (= size 64) (setf (insn-rex in) (logior (insn-rex in) 8))))

(defun operand-size (&rest ops)
  "The size of the first register or sized memory operand."
  (dolist (o ops (error "x86-forms: no operand size in ~S" ops))
    (cond ((gpr o) (return (gpr-size o)))
          ((and (mem-p o) (mem-size o)) (return (mem-size o))))))

;;; ------------------------------------------------------------------ the instructions

(defparameter *alu* '((add . 0) (or . 1) (adc . 2) (sbb . 3) (and . 4) (sub . 5) (xor . 6) (cmp . 7)))
(defparameter *shift* '((rol . 0) (ror . 1) (shl . 4) (shr . 5) (sar . 7)))
(defparameter *unary* '((not . 2) (neg . 3)))
(defparameter *cc* '((jo . 0) (jno . 1) (jb . 2) (jc . 2) (jae . 3) (jnc . 3) (je . 4) (jz . 4)
                     (jne . 5) (jnz . 5) (jbe . 6) (ja . 7) (js . 8) (jns . 9)
                     (jl . 12) (jge . 13) (jle . 14) (jg . 15)))
(defparameter *simple*
  ;; mnemonic bytes gas
  '((ret (#xC3) "ret") (hlt (#xF4) "hlt") (cli (#xFA) "cli") (sti (#xFB) "sti") (cld (#xFC) "cld")
    (rdmsr (#x0F #x32) "rdmsr") (wrmsr (#x0F #x30) "wrmsr") (cpuid (#x0F #xA2) "cpuid")
    (pause (#xF3 #x90) "pause")
    (rep-movsb (#xF3 #xA4) "rep movsb") (rep-stosb (#xF3 #xAA) "rep stosb")
    (rep-stosd (#xF3 #xAB) "rep stosl") (repe-cmpsb (#xF3 #xA6) "repe cmpsb")))
(defparameter *raw*
  ;; instructions spelled as bytes in the GNU-as source too: not every assembler knows them
  '((vmgexit (#xF3 #x0F #x01 #xD9))     ; rep vmmcall: the GHCB exit (GHCB spec 56421)
    (pvalidate (#xF2 #x0F #x01 #xFF)))) ; rAX = page VA, ECX = size (0: 4K), EDX = validate

(defvar *jump-long*)       ; jump index -> T when it must be the long form (sticky)
(defvar *jump-counter*)

(defun encode (form addr)
  "FORM -> (values insn-or-bytes gas-text).  ADDR is its offset in the image."
  (let ((op (car form)) (args (cdr form)) (in (make-insn)))
    (flet ((done (gas) (setf (insn-gas in) gas) in))
      (cond
        ((assoc op *simple*)
         (destructuring-bind (bytes gas) (cdr (assoc op *simple*))
           (setf (insn-opcode in) bytes) (done gas)))
        ((eq op 'rep-movsq) (setf (insn-opcode in) '(#xF3 #xA5)) (want-rex-w in 64) (done "rep movsq"))
        ((eq op 'rep-stosq) (setf (insn-opcode in) '(#xF3 #xAB)) (want-rex-w in 64) (done "rep stosq"))
        ((eq op 'iret)
         (setf (insn-opcode in) '(#xCF))
         (when (= *mode* 64) (want-rex-w in 64))
         (done (if (= *mode* 64) "iretq" "iret")))
        ((assoc op *raw*)
         (let ((bytes (second (assoc op *raw*))))
           (setf (insn-opcode in) bytes)
           (done (format nil ".byte ~{0x~(~2,'0X~)~^,~}  # ~(~A~)" bytes op))))
        ((assoc op *alu*) (encode-alu in (cdr (assoc op *alu*)) op args))
        ((eq op 'mov) (encode-mov in args))
        ((eq op 'test) (encode-test in args))
        ((member op '(inc dec))
         (let* ((x (first args)) (size (operand-size x)) (n (if (eq op 'inc) 0 1)))
           (setf (insn-prefixes in) (opsize-prefix size))
           (if (and (gpr x) (/= *mode* 64) (/= size 8))
               (setf (insn-opcode in) (list (+ #x40 (* 8 n) (gpr-code x))))  ; 40+r / 48+r
               (progn (want-rex-w in size)
                      (setf (insn-opcode in) (list (if (= size 8) #xFE #xFF)))
                      (set-rm in n x)))
           (done (format nil "~(~A~)~A ~A" op (suffix size) (gas-op x)))))
        ((assoc op *unary*)
         (let* ((x (first args)) (size (operand-size x)))
           (setf (insn-prefixes in) (opsize-prefix size))
           (want-rex-w in size)
           (setf (insn-opcode in) (list (if (= size 8) #xF6 #xF7)))
           (set-rm in (cdr (assoc op *unary*)) x)
           (done (format nil "~(~A~)~A ~A" op (suffix size) (gas-op x)))))
        ((assoc op *shift*)
         (destructuring-bind (x n) args
           (let ((size (operand-size x)) (ext (cdr (assoc op *shift*))))
             (setf (insn-prefixes in) (opsize-prefix size))
             (want-rex-w in size)
             (cond ((eq n :cl) (setf (insn-opcode in) (list (if (= size 8) #xD2 #xD3))))
                   ((eql (ev n) 1) (setf (insn-opcode in) (list (if (= size 8) #xD0 #xD1))))
                   (t (setf (insn-opcode in) (list (if (= size 8) #xC0 #xC1))
                            (insn-imm in) (ev n) (insn-imm-size in) 1)))
             (set-rm in ext x)
             (done (format nil "~(~A~)~A ~A,~A" op (suffix size)
                           (if (eq n :cl) "%cl" (gas-op n)) (gas-op x))))))
        ((eq op 'lea)
         (destructuring-bind (r m) args
           (let ((size (gpr-size r)))
             (setf (insn-prefixes in) (opsize-prefix size))
             (want-rex-w in size)
             (setf (insn-opcode in) '(#x8D))
             (set-rm in (gpr-code r) m)
             (done (format nil "lea~A ~A,~A" (suffix size) (gas-op m) (regname r))))))
        ((member op '(movzx movsx))
         (destructuring-bind (r m) args
           (let* ((size (gpr-size r)) (from (operand-size m)))
             (setf (insn-prefixes in) (opsize-prefix size))
             (want-rex-w in size)
             (setf (insn-opcode in) (list #x0F (+ (if (eq op 'movzx) #xB6 #xBE) (if (= from 8) 0 1))))
             (set-rm in (gpr-code r) m)
             (done (format nil "mov~A~A~A ~A,~A" (if (eq op 'movzx) "z" "s")
                           (suffix from) (suffix size) (gas-op m) (regname r))))))
        ((eq op 'bswap)
         (let* ((r (first args)) (size (gpr-size r)) (c (gpr-code r)))
           (want-rex-w in size)
           (when (>= c 8) (setf (insn-rex in) (logior (insn-rex in) 1)))
           (setf (insn-opcode in) (list #x0F (+ #xC8 (logand c 7))))
           (done (format nil "bswap~A ~A" (suffix size) (regname r)))))
        ((member op '(push pop))
         (let* ((r (first args)) (c (gpr-code r)))
           (unless (= (gpr-size r) (if (= *mode* 64) 64 *mode*)) (error "x86-forms: push/pop ~S" r))
           (when (>= c 8) (setf (insn-rex in) 1))
           (setf (insn-opcode in) (list (+ (if (eq op 'push) #x50 #x58) (logand c 7))))
           (done (format nil "~(~A~)~A ~A" op (if (= *mode* 64) "q" "l") (regname r)))))
        ((member op '(out in))
         ;; (out :dx :al) / (in :al :dx): port in DX only
         (let* ((r (if (eq op 'out) (second args) (first args)))
                (port (if (eq op 'out) (first args) (second args)))
                (size (gpr-size r)))
           (unless (and (eq port :dx) (= (gpr-code r) 0)) (error "x86-forms: ~S ~S" op args))
           (setf (insn-prefixes in) (opsize-prefix size)
                 (insn-opcode in) (list (+ (if (eq op 'out) #xEE #xEC) (if (= size 8) 0 1))))
           (done (if (eq op 'out)
                     (format nil "out~A ~A,%dx" (suffix size) (regname r))
                     (format nil "in~A %dx,~A" (suffix size) (regname r))))))
        ((member op '(lgdt lidt))
         (let ((m (first args)))
           (when (= *mode* 16) (setf (insn-prefixes in) (list #x66)))   ; lgdtl: a 32-bit base
           (setf (insn-opcode in) '(#x0F #x01))
           (set-rm in (if (eq op 'lgdt) 2 3) m)
           (done (format nil "~(~A~)~A ~A" op (if (= *mode* 16) "l" "") (gas-op m)))))
        ((eq op 'ljmp)
         ;; (ljmp SELECTOR TARGET): far jump, 32-bit offset
         (destructuring-bind (sel target) args
           (setf (insn-prefixes in) (opsize-prefix 32)
                 (insn-opcode in) (append '(#xEA) (le-bytes (ev target) 4) (le-bytes (ev sel) 2)))
           (done (format nil "ljmp~A $~A,$~A" (if (= *mode* 16) "l" "")
                         (gas-expr sel) (gas-expr target)))))
        ((member op '(jmp call))
         (let ((x (first args)))
           (if (label-p x)
               (encode-branch in op x addr)
               (progn (setf (insn-opcode in) '(#xFF))
                      (set-rm in (if (eq op 'jmp) 4 2) x)
                      (done (format nil "~(~A~) *~A" op (gas-op x)))))))
        ((assoc op *cc*) (encode-branch in op (first args) addr))
        (t (error "x86-forms: unknown instruction ~S" form))))))

(defun encode-alu (in n op args)
  (destructuring-bind (dst src) args
    (let ((size (operand-size dst src)))
      (setf (insn-prefixes in) (opsize-prefix size))
      (want-rex-w in size)
      (cond
        ((gpr src)                                  ; r/m, reg
         (setf (insn-opcode in) (list (+ (* 8 n) (if (= size 8) 0 1))))
         (set-rm in (gpr-code src) dst))
        ((mem-p src)                                ; reg, r/m
         (setf (insn-opcode in) (list (+ (* 8 n) (if (= size 8) 2 3))))
         (set-rm in (gpr-code dst) src))
        (t                                          ; r/m, imm
         (let ((v (ev src)) (lab (expr-has-label src)))
           (cond ((= size 8)
                  (if (and (gpr dst) (= (gpr-code dst) 0))
                      (setf (insn-opcode in) (list (+ (* 8 n) 4)))
                      (progn (setf (insn-opcode in) '(#x80)) (set-rm in n dst)))
                  (setf (insn-imm in) v (insn-imm-size in) 1))
                 ((and (fits-s8 v) (not lab))
                  (setf (insn-opcode in) '(#x83) (insn-imm in) v (insn-imm-size in) 1)
                  (set-rm in n dst))
                 ((and (gpr dst) (= (gpr-code dst) 0))
                  (setf (insn-opcode in) (list (+ (* 8 n) 5)) (insn-imm in) v
                        (insn-imm-size in) (min 4 (/ size 8))))
                 (t (setf (insn-opcode in) '(#x81) (insn-imm in) v (insn-imm-size in) (min 4 (/ size 8)))
                    (set-rm in n dst))))))
      (setf (insn-gas in) (format nil "~(~A~)~A ~A,~A" op (suffix size) (gas-op src) (gas-op dst)))
      in)))

(defun encode-mov (in args)
  (destructuring-bind (dst src) args
    (cond
      ((cr dst)                                     ; mov %eax,%cr0
       (setf (insn-opcode in) '(#x0F #x22)) (set-rm in (second (cr dst)) src)
       (setf (insn-gas in) (format nil "mov ~A,~A" (regname src) (regname dst))))
      ((cr src)
       (setf (insn-opcode in) '(#x0F #x20)) (set-rm in (second (cr src)) dst)
       (setf (insn-gas in) (format nil "mov ~A,~A" (regname src) (regname dst))))
      ((seg dst)
       (setf (insn-opcode in) '(#x8E)) (set-rm in (second (seg dst)) src)
       (setf (insn-gas in) (format nil "mov ~A,~A" (regname src) (regname dst))))
      (t
       (let ((size (operand-size dst src)))
         (setf (insn-prefixes in) (opsize-prefix size))
         (cond
           ;; 16/32-bit code: the accumulator to or from an absolute address is A0..A3 (moffs)
           ((and (/= *mode* 64) (or (and (gpr src) (= (gpr-code src) 0) (mem-p dst) (moffs-p dst))
                                    (and (gpr dst) (= (gpr-code dst) 0) (mem-p src) (moffs-p src))))
            (let ((m (if (mem-p dst) dst src)))
              (when (eq (mem-seg m) :cs) (push #x2E (insn-prefixes in)))
              (setf (insn-opcode in) (list (+ (if (mem-p dst) #xA2 #xA0) (if (= size 8) 0 1)))
                    (insn-disp in) (ev (mem-disp m)) (insn-disp-size in) (if (= *mode* 16) 2 4))))
           ((gpr src)
            (want-rex-w in size)
            (setf (insn-opcode in) (list (if (= size 8) #x88 #x89)))
            (set-rm in (gpr-code src) dst))
           ((mem-p src)
            (want-rex-w in size)
            (setf (insn-opcode in) (list (if (= size 8) #x8A #x8B)))
            (set-rm in (gpr-code dst) src))
           ((gpr dst)                               ; reg, imm
            (let ((v (ev src)) (c (gpr-code dst)))
              (when (>= c 8) (setf (insn-rex in) 1))
              (cond ((= size 64)
                     (unless (fits-s32 v) (error "x86-forms: 64-bit immediate ~X" v))
                     (want-rex-w in 64)
                     (setf (insn-opcode in) '(#xC7) (insn-imm in) v (insn-imm-size in) 4)
                     (set-rm in 0 dst))
                    (t (setf (insn-opcode in) (list (+ (if (= size 8) #xB0 #xB8) (logand c 7)))
                             (insn-imm in) v (insn-imm-size in) (/ size 8))))))
           (t                                       ; mem, imm
            (want-rex-w in size)
            (setf (insn-opcode in) (list (if (= size 8) #xC6 #xC7))
                  (insn-imm in) (ev src) (insn-imm-size in) (min 4 (/ size 8)))
            (set-rm in 0 dst)))
         (setf (insn-gas in) (format nil "mov~A ~A,~A" (suffix size) (gas-op src) (gas-op dst))))))
    in))

(defun moffs-p (m) (and (null (mem-base m)) (null (mem-index m))))

(defun encode-test (in args)
  (destructuring-bind (dst src) args
    (let ((size (operand-size dst src)))
      (setf (insn-prefixes in) (opsize-prefix size))
      (want-rex-w in size)
      (cond ((gpr src)
             (setf (insn-opcode in) (list (if (= size 8) #x84 #x85)))
             (set-rm in (gpr-code src) dst))
            ((and (gpr dst) (= (gpr-code dst) 0))
             (setf (insn-opcode in) (list (if (= size 8) #xA8 #xA9))
                   (insn-imm in) (ev src) (insn-imm-size in) (min 4 (/ size 8))))
            (t (setf (insn-opcode in) (list (if (= size 8) #xF6 #xF7))
                     (insn-imm in) (ev src) (insn-imm-size in) (min 4 (/ size 8)))
               (set-rm in 0 dst)))
      (setf (insn-gas in) (format nil "test~A ~A,~A" (suffix size) (gas-op src) (gas-op dst)))
      in)))

(defun encode-branch (in op target addr)
  "Relative jump/call/jcc.  The jump is short unless it has ever failed to reach."
  (let* ((k (incf *jump-counter*))
         (known (nth-value 1 (gethash target *labels*)))
         (dest (if known (gethash target *labels*) (+ addr 2)))   ; not placed yet: assume near
         (cc (cdr (assoc op *cc*)))
         (long (or (eq op 'call) (gethash k *jump-long*)))
         (w (if (= *mode* 16) 2 4)))
    (unless known (setf *unresolved* t))
    (flet ((rel (len) (- dest (+ addr len))))
      (unless long
        (let ((r (rel 2)))
          (if (fits-s8 r)
              (setf (insn-opcode in) (list (if cc (+ #x70 cc) #xEB) (ldb (byte 8 0) r)))
              (setf long t (gethash k *jump-long*) t))))
      (when long
        (let* ((ops (cond (cc (list #x0F (+ #x80 cc))) ((eq op 'call) '(#xE8)) (t '(#xE9))))
               (r (rel (+ (length ops) w))))
          (setf (insn-opcode in) (append ops (le-bytes r w)))))
      (setf (insn-gas in) (format nil "~(~A~) ~A" op (gas-label target)))
      in)))

(defun insn-bytes (in addr)
  (let* ((rex (insn-rex in))
         (pre (insn-prefixes in))         ; segment override first, as GNU as orders them
         (head (append pre
                       ;; REX goes after the legacy prefixes and the mandatory F3/F2 of an opcode
                       (if (and (plusp rex) (member (first (insn-opcode in)) '(#xF3 #xF2)))
                           (list (first (insn-opcode in)) (logior #x40 rex))
                           (when (plusp rex) (list (logior #x40 rex))))
                       (if (and (plusp rex) (member (first (insn-opcode in)) '(#xF3 #xF2)))
                           (rest (insn-opcode in))
                           (insn-opcode in))
                       (when (insn-modrm in) (list (insn-modrm in)))
                       (when (insn-sib in) (list (insn-sib in)))))
         (len (+ (length head) (insn-disp-size in) (insn-imm-size in)))
         (disp (if (insn-rip-target in)
                   (- (insn-rip-target in) (+ *base* addr len))
                   (or (insn-disp in) 0))))
    (append head (le-bytes disp (insn-disp-size in)) (le-bytes (or (insn-imm in) 0) (insn-imm-size in)))))

;;; ------------------------------------------------------------------ the passes

(defun data-bytes (op args)
  (let ((w (ecase op (db 1) (dw 2) (dd 4) (dq 8))))
    (loop for a in args
          append (if (stringp a)
                     (if (= w 1) (map 'list #'char-code a) (error "x86-forms: string in ~S" op))
                     (le-bytes (ev a) w)))))

(defun gas-data (op args)
  (let ((d (ecase op (db ".byte") (dw ".short") (dd ".long") (dq ".quad")))
        (mask (1- (expt 2 (* 8 (ecase op (db 1) (dw 2) (dd 4) (dq 8)))))))
    (format nil "~{~A~^~%        ~}"
            (loop for a in args
                  collect (if (stringp a)
                              (format nil ".ascii \"~A\"" (gas-escape a))
                              (if (expr-has-label a)
                                  (format nil "~A ~A" d (gas-expr a))
                                  (format nil "~A ~A" d (gas-num (logand (ev a) mask)))))))))

(defun gas-escape (s)
  (with-output-to-string (o)
    (loop for c across s
          do (cond ((char= c #\") (write-string "\\\"" o))
                   ((char= c #\\) (write-string "\\\\" o))
                   ((< (char-code c) 32) (format o "\\~3,'0O" (char-code c)))
                   (t (write-char c o))))))

(defun form-text (x)
  "X as source text without package prefixes (for the listing)."
  (cond ((keywordp x) (format nil ":~A" (symbol-name x)))
        ((symbolp x) (symbol-name x))
        ((stringp x) (prin1-to-string x))
        ((integerp x) (if (> (abs x) 9) (format nil "#x~X" x) (format nil "~D" x)))
        ((consp x) (format nil "(~{~A~^ ~})" (mapcar #'form-text x)))
        (t (prin1-to-string x))))

(defun one-pass (program base)
  "Lay PROGRAM out once with the current label estimates.  Returns (values bytes gas listing changed)."
  (let ((*base* base) (*mode* 64) (*jump-counter* 0) (*unresolved* nil)
        (out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
        (gas (make-string-output-stream)) (lst (make-string-output-stream))
        (changed nil))
    (flet ((emit (bytes) (dolist (b bytes) (vector-push-extend b out)))
           (pos () (fill-pointer out)))
      (format gas "# Generated by scripts/x86-forms.lisp: GNU as and llvm-mc must assemble this~%")
      (format gas "# to the bytes x86-forms produced (scripts/snp-stage0.sh checks it).~%")
      (format gas "        .text~%__x86f_start:~%")
      (dolist (item program)
        (cond
          ((label-p item)
           (unless (eql (gethash item *labels*) (pos))
             (setf changed t (gethash item *labels*) (pos)))
           (format gas "~A:~%" (gas-label item))
           (format lst "~&~6,'0X                      ~(~A~):~%" (pos) (symbol-name item)))
          ((eq (car item) 'equ))
          ((eq (car item) 'bits)
           (setf *mode* (second item))
           (format gas "        .code~D~%" *mode*))
          ((eq (car item) 'org)
           (let ((to (ev (second item))))
             (when (> (pos) to) (error "x86-forms: (org ~X) is behind 0x~X" to (pos)))
             (format gas "        .org 0x~(~X~), 0~%" to)
             (emit (make-list (- to (pos)) :initial-element 0))))
          ((eq (car item) 'align)
           (let* ((n (second item)) (pad (mod (- (pos)) n)))
             (format gas "        .balign ~D, 0~%" n)
             (emit (make-list pad :initial-element 0))))
          ((member (car item) '(db dw dd dq))
           (let ((at (pos)) (bytes (data-bytes (car item) (cdr item))))
             (format gas "        ~A~%" (gas-data (car item) (cdr item)))
             (emit bytes)
             (format lst "~6,'0X ~{~2,'0X~}~@[...~]~%" at
                     (subseq bytes 0 (min 10 (length bytes))) (> (length bytes) 10))))
          (t
           (let* ((at (pos)) (in (encode item at)) (bytes (insn-bytes in at)))
             (emit bytes)
             (format gas "        ~A~%" (insn-gas in))
             (format lst "~6,'0X ~20A ~(~A~)~%" at (format nil "~{~2,'0X~}" bytes) (form-text item)))))))
    (values out (get-output-stream-string gas) (get-output-stream-string lst)
            (or changed *unresolved*))))

(defun assemble (program &key (base 0))
  "Assemble PROGRAM for load address BASE.  Returns (values bytes gas-source listing)."
  (let ((*labels* (make-hash-table)) (*jump-long* (make-hash-table)) (*equs* (make-hash-table))
        (*base* base) (*unresolved* nil))
    ;; the mnemonics and directives are this package's symbols, whatever package wrote them
    (setf program (mapcar (lambda (it)
                            (if (consp it)
                                (cons (intern (symbol-name (car it)) '#:x86-forms) (cdr it))
                                it))
                          program))
    (dolist (item program)
      (when (and (consp item) (eq (car item) 'equ))
        (setf (gethash (second item) *equs*) (ev (third item)))))
    (loop repeat 50
          do (multiple-value-bind (bytes gas lst changed) (one-pass program base)
               (unless changed (return-from assemble (values bytes gas lst)))))
    (error "x86-forms: the layout did not settle")))

;;; ------------------------------------------------------------------ files

(defun write-file-bytes (path bytes)
  (with-open-file (s path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence bytes s)))
