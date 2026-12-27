;;;; snp-stage0-forms.lisp -- lay out a program of instruction forms with the tree's own
;;;; encoders, and print it as GNU-as source for the cross-check (scripts/snp-stage0.sh).
;;;;
;;;; No instruction is encoded here.  Each instruction form names one call into an encoder
;;;; already in the tree -- MODUS.ASM (mvm/x64-asm.lisp, mvm/x64-asm-host.lisp) for 64-bit
;;;; code, translate-i386.lisp's I386-EMIT-* for 32-bit code -- and the tables below say
;;;; which, and how GNU as spells the same instruction.  16-bit code is literal bytes in the
;;;; program, each with its AT&T text.  What is here: labels and EQUs, data directives,
;;;; laying out the image (passes until every label stays put), and printing the source and
;;;; a listing.
;;;;
;;;; A form:
;;;;   SYMBOL                    a label
;;;;   (equ NAME EXPR)           a constant
;;;;   (code64) (code32) (code16) (data)   what follows
;;;;   (org OFFSET) (align N) (space N) (db ...) (dw ...) (dd ...) (dq ...)
;;;;   (lit16 "AT&T text" BYTE...)   16-bit code; a BYTE may be (u16 EXPR) or (u32 EXPR)
;;;;   (OP ARG...)               an instruction: INSN64 / INSN32 list the OPs
;;;; An EXPR is an integer, a character, an EQU, a label (its address) or (+ - * logand
;;;; logior logxor ash) of EXPRs.  A memory operand is (mem BASE DISP [INDEX SCALE]): BASE a
;;;; register, NIL (absolute) or RIP (DISP a label).

(defpackage #:snp-stage0-forms (:use #:cl) (:export #:assemble))
(in-package #:snp-stage0-forms)

(defvar *labels* "label name -> address, from the last pass")
(defvar *new-labels*)
(defvar *equs*)
(defvar *base*)
(defvar *buf*)                          ; the MODUS.ASM code buffer: the whole image
(defvar *labels64*)                     ; label name -> MODUS.ASM label, this pass
(defvar *i386*)                         ; the I386 buffer of the 32-bit run in progress, or NIL
(defvar *section*)
(defvar *referenced*)

(defun name (x) (string-upcase (symbol-name x)))
(defun kw (x) (intern (name x) :keyword))
(defun label-form-p (x) (and x (symbolp x) (not (keywordp x))))
(defun asm (s) (or (find-symbol (string-upcase s) :modus.asm) (error "no MODUS.ASM::~A" s)))
(defun i386 (s) (or (find-symbol (string-upcase s) :modus.mvm.i386) (error "no I386 ~A" s)))

;;; ------------------------------------------------------------------ expressions

(defun equ-p (x) (and (symbolp x) (nth-value 1 (gethash (name x) *equs*))))
(defun label-ref-p (x) (and (label-form-p x) (not (equ-p x))))

(defun ev (x)
  (cond ((integerp x) x)
        ((characterp x) (char-code x))
        ((equ-p x) (gethash (name x) *equs*))
        ((label-ref-p x)
         (push (name x) *referenced*)
         (multiple-value-bind (v found) (gethash (name x) *labels*)
           (if found v (+ *base* #x8000))))   ; first pass: an address-sized guess
        ((consp x)
         (let ((a (mapcar #'ev (cdr x))))
           (ecase (kw (car x))
             (:+ (apply #'+ a)) (:- (apply #'- a)) (:* (apply #'* a))
             (:logand (apply #'logand a)) (:logior (apply #'logior a)) (:logxor (apply #'logxor a))
             (:ash (ash (first a) (second a))))))
        (t (error "cannot evaluate ~S" x))))

(defun has-label (x) (if (consp x) (some #'has-label (cdr x)) (label-ref-p x)))
(defun gas-label (x) (substitute #\_ #\- (string-downcase (symbol-name x))))
(defun gas-num (n) (if (minusp n) (format nil "-0x~(~X~)" (- n)) (format nil "0x~(~X~)" n)))

(defun gas-expr (x)
  "X in GNU-as syntax.  A label stays symbolic, (BASE + (L - __rom)), so the assemblers
   compute its address from their own layout of the program."
  (cond ((not (has-label x)) (gas-num (ev x)))
        ((label-ref-p x) (format nil "(~A + (~A - __rom))" (gas-num *base*) (gas-label x)))
        (t (let ((a (mapcar #'gas-expr (cdr x))))
             (ecase (kw (car x))
               (:+ (format nil "(~{~A~^ + ~})" a)) (:- (format nil "(~{~A~^ - ~})" a))
               (:* (format nil "(~{~A~^ * ~})" a)) (:logand (format nil "(~{~A~^ & ~})" a))
               (:logior (format nil "(~{~A~^ | ~})" a)) (:logxor (format nil "(~{~A~^ ^ ~})" a))
               (:ash (let ((n (ev (third x))))
                       (format nil "(~A ~A ~D)" (first a) (if (minusp n) ">>" "<<") (abs n)))))))))

;;; ------------------------------------------------------------------ operands

(defun reg64 (x)
  (let ((s (asm (name x))))
    (unless (assoc s modus.asm::*registers*) (error "not a register: ~S" x))
    s))
(defparameter *i386-regs* '("EAX" "ECX" "EDX" "EBX" "ESP" "EBP" "ESI" "EDI"))
(defun reg32 (x) (or (position (name x) *i386-regs* :test #'string=) (error "not a 32-bit register: ~S" x)))
(defun gas-reg (x) (format nil "%~(~A~)" (name x)))
(defun mem-p (x) (and (consp x) (symbolp (car x)) (string= (name (car x)) "MEM")))
(defun rip-p (x) (and x (string= (name x) "RIP")))

(defun label64 (sym)
  (or (gethash (name sym) *labels64*)
      (setf (gethash (name sym) *labels64*) (modus.asm::make-label :name (name sym)))))

(defun mem64 (m)
  "(mem BASE DISP [INDEX SCALE]) as MODUS.ASM's (:MEM ...)."
  (destructuring-bind (base &optional (disp 0) index scale) (cdr m)
    (if (rip-p base)
        (progn (push (name disp) *referenced*) (list :mem :rip (label64 disp)))
        (list :mem (and base (reg64 base)) (ev disp) (and index (reg64 index)) scale))))

(defun gas-mem (m)
  (destructuring-bind (base &optional (disp 0) index scale) (cdr m)
    (if (rip-p base)
        (format nil "~A(%rip)" (gas-label disp))
        (format nil "~A~@[(~A~@[,~A~]~@[,~D~])~]"
                (if (and (or base index) (not (has-label disp)) (zerop (ev disp))) "" (gas-expr disp))
                (cond (base (gas-reg base)) (index ""))
                (and index (gas-reg index)) (and index scale)))))

(defun suffix (size) (ecase size (8 "b") (16 "w") (32 "l") (64 "q")))
(defun op-name (op) (string-downcase (symbol-name op)))
(defun size64 (r) (modus.asm::reg-size (reg64 r)))

;;; ------------------------------------------------------------------ 64-bit instructions
;;; Each arm emits through MODUS.ASM and returns GNU as's text for the same instruction.

(defun insn64 (op args)
  (let ((b *buf*))
    (macrolet ((call (fn &rest a) `(funcall (asm ,fn) b ,@a)))
      (flet ((jt (l) (push (name l) *referenced*) (label64 l))
             (1st () (first args)))
        (ecase (kw op)
          (:mov-ri (destructuring-bind (r imm) args
                     (call "emit-mov-reg-imm" (reg64 r) (ev imm))
                     (format nil "~A $~A,~A" (if (= 64 (size64 r)) "movabs" "mov") (gas-expr imm) (gas-reg r))))
          (:mov-rr (destructuring-bind (d s) args
                     (if (= 8 (size64 d))
                         (call "emit-mov8-reg-reg" (reg64 d) (reg64 s))
                         (call "emit-mov-reg-reg" (reg64 d) (reg64 s)))
                     (format nil "mov ~A,~A" (gas-reg s) (gas-reg d))))
          (:load (destructuring-bind (r m) args
                   (call "emit-mov-load" (reg64 r) (mem64 m))
                   (format nil "mov ~A,~A" (gas-mem m) (gas-reg r))))
          (:store (destructuring-bind (m r) args
                    (call "emit-mov-store" (mem64 m) (reg64 r))
                    (format nil "mov ~A,~A" (gas-reg r) (gas-mem m))))
          (:store-imm (destructuring-bind (size m imm) args
                        (call "emit-mov-mem-imm" size (mem64 m) (ev imm))
                        (format nil "mov~A $~A,~A" (suffix size) (gas-expr imm) (gas-mem m))))
          (:sreg (destructuring-bind (sr r) args
                   (call "emit-mov-sreg-reg" (name sr) (reg64 r))
                   (format nil "mov ~A,%~(~A~)" (gas-reg r) (name sr))))
          (:lea (destructuring-bind (r m) args
                  (call "emit-lea-mem" (reg64 r) (mem64 m))
                  (format nil "lea ~A,~A" (gas-mem m) (gas-reg r))))
          (:movzx (destructuring-bind (r s) args
                    (call "emit-movzx-byte" (reg64 r) (if (mem-p s) (mem64 s) (reg64 s)))
                    (format nil "movzb~A ~A,~A" (suffix (size64 r))
                            (if (mem-p s) (gas-mem s) (gas-reg s)) (gas-reg r))))
          (:bswap (call "emit-bswap" (reg64 (1st))) (format nil "bswap ~A" (gas-reg (1st))))
          (:alu (destructuring-bind (o r imm) args
                  (call "emit-alu-reg-imm*" (kw o) (reg64 r) (ev imm))
                  (format nil "~A $~A,~A" (op-name o) (gas-expr imm) (gas-reg r))))
          (:alu-rr (destructuring-bind (o d s) args   ; x64-asm.lisp's EMIT-op-REG-REG
                     (call (format nil "emit-~A-reg-reg" (name o)) (reg64 d) (reg64 s))
                     (format nil "~A ~A,~A" (op-name o) (gas-reg s) (gas-reg d))))
          (:alu-rm (destructuring-bind (o r m) args
                     (call "emit-alu-reg-mem" (kw o) (reg64 r) (mem64 m))
                     (format nil "~A ~A,~A" (op-name o) (gas-mem m) (gas-reg r))))
          (:alu-mr (destructuring-bind (o m r) args
                     (call "emit-alu-mem-reg" (kw o) (mem64 m) (reg64 r))
                     (format nil "~A ~A,~A" (op-name o) (gas-reg r) (gas-mem m))))
          (:alu-mi (destructuring-bind (o size m imm) args
                     (call "emit-alu-mem-imm" (kw o) size (mem64 m) (ev imm))
                     (format nil "~A~A $~A,~A" (op-name o) (suffix size) (gas-expr imm) (gas-mem m))))
          (:test-ri (destructuring-bind (r imm) args
                      (call "emit-test-reg-imm*" (reg64 r) (ev imm))
                      (format nil "test $~A,~A" (gas-expr imm) (gas-reg r))))
          (:unary-m (destructuring-bind (o size m) args
                      (call "emit-unary" (kw o) (mem64 m) size)
                      (format nil "~A~A ~A" (op-name o) (suffix size) (gas-mem m))))
          (:test-mi (destructuring-bind (size m imm) args
                      (call "emit-test-mem-imm" size (mem64 m) (ev imm))
                      (format nil "test~A $~A,~A" (suffix size) (gas-expr imm) (gas-mem m))))
          (:shift (destructuring-bind (o r n) args
                    (let ((cl (and (symbolp n) (eq (kw n) :cl))))
                      (call "emit-shift" (kw o) (reg64 r) (if cl :cl (ev n)))
                      (format nil "~A ~A,~A" (op-name o) (if cl "%cl" (format nil "$~D" (ev n))) (gas-reg r)))))
          (:unary (destructuring-bind (o r) args
                    (call "emit-unary" (kw o) (reg64 r))
                    (format nil "~A ~A" (op-name o) (gas-reg r))))
          (:push (call "emit-push" (reg64 (1st))) (format nil "push ~A" (gas-reg (1st))))
          (:pop (call "emit-pop" (reg64 (1st))) (format nil "pop ~A" (gas-reg (1st))))
          (:call (call "emit-call" (jt (1st))) (format nil "call ~A" (gas-label (1st))))
          (:jmp (call "emit-jmp" (jt (1st))) (format nil "{disp32} jmp ~A" (gas-label (1st))))
          (:jcc (destructuring-bind (cc l) args
                  (call "emit-jcc" (kw cc) (jt l))
                  (format nil "{disp32} j~(~A~) ~A" (name cc) (gas-label l))))
          (:jmp-reg (call "emit-jmp-reg" (reg64 (1st))) (format nil "jmp *~A" (gas-reg (1st))))
          (:ret (call "emit-ret") "ret")
          (:out (call "emit-out-dx" (1st))
           (format nil "out %~A,(%dx)" (ecase (1st) (8 "al") (16 "ax") (32 "eax"))))
          (:in (call "emit-in-dx" (1st))
           (format nil "in (%dx),%~A" (ecase (1st) (8 "al") (16 "ax") (32 "eax"))))
          (:lidt (call "emit-lidt" (mem64 (1st))) (format nil "lidt ~A" (gas-mem (1st))))
          (:lgdt (call "emit-lgdt" (mem64 (1st))) (format nil "lgdt ~A" (gas-mem (1st))))
          (:ltr-ax (call "emit-ltr-ax") "ltr %ax")
          (:lretq (call "emit-lretq") "lretq")
          (:cld (call "emit-cld") "cld")
          (:std (call "emit-std") "std")
          (:cli (call "emit-cli") "cli")
          (:hlt (call "emit-hlt") "hlt")
          (:rdmsr (call "emit-rdmsr") "rdmsr")
          (:wrmsr (call "emit-wrmsr") "wrmsr")
          (:iretq (call "emit-iretq") "iretq")
          (:rep-movsb (call "emit-rep-movsb") "rep movsb")
          (:rep-stosb (call "emit-rep-stosb") "rep stosb")
          (:rep-stosd (call "emit-rep-stosd") "rep stosl")
          (:rep-movsq (call "emit-rep-movsq") "rep movsq")
          (:rep-stosq (call "emit-rep-stosq") "rep stosq")
          (:repe-cmpsb (call "emit-repe-cmpsb") "repe cmpsb")
          ;; llvm-mc 14 has no VMGEXIT mnemonic and spells it REP VMMCALL, which GNU as
          ;; refuses: snp-stage0.sh defines LLVM for each.
          (:vmgexit (call "emit-vmgexit")
           (format nil ".if LLVM~%        rep vmmcall~%        .else~%        vmgexit~%        .endif"))
          (:pvalidate (call "emit-pvalidate") "pvalidate")
          (:cpuid (call "emit-cpuid") "cpuid")
          (:mov-rc (destructuring-bind (r cr) args
                     (call "emit-mov-reg-cr" (reg64 r) (parse-integer (name cr) :start 2))
                     (format nil "mov %~(~A~),~A" (name cr) (gas-reg r))))
          (:mov-cr (destructuring-bind (cr r) args
                     (call "emit-mov-cr-reg" (parse-integer (name cr) :start 2) (reg64 r))
                     (format nil "mov ~A,%~(~A~)" (gas-reg r) (name cr))))
          ;; SSE / AES-NI: XMM registers are the symbols XMM0..XMM15; an r/m operand may
          ;; also be (mem ...)
          (:movdqu (destructuring-bind (d s) args
                     (if (mem-p d)
                         (call "emit-movdqu-store" (mem64 d) (xmm s))
                         (call "emit-movdqu-load" (xmm d) (mem64 s)))
                     (format nil "movdqu ~A,~A" (xmm-or-mem s) (xmm-or-mem d))))
          ((:movdqa :pxor :aesenc :aesenclast)
           (destructuring-bind (d s) args
             (call (ecase (kw op) (:movdqa "emit-movdqa-reg-reg") (:pxor "emit-pxor")
                     (:aesenc "emit-aesenc") (:aesenclast "emit-aesenclast"))
                   (xmm d) (if (mem-p s) (mem64 s) (xmm s)))
             (format nil "~A ~A,~A" (op-name op) (xmm-or-mem s) (gas-reg d))))
          ((:pshufd :aeskeygenassist :pclmulqdq)
           (destructuring-bind (d s imm) args
             (call (format nil "emit-~A" (name op)) (xmm d) (if (mem-p s) (mem64 s) (xmm s)) (ev imm))
             (format nil "~A $~A,~A,~A" (op-name op) (gas-expr imm) (xmm-or-mem s) (gas-reg d))))
          (:pslldq (destructuring-bind (x imm) args
                     (call "emit-pslldq" (xmm x) (ev imm))
                     (format nil "pslldq $~A,~A" (gas-expr imm) (gas-reg x)))))))))

(defun xmm (x)
  (unless (modus.asm::xmm-reg-p x) (error "not an XMM register: ~S" x))
  x)
(defun xmm-or-mem (x) (if (mem-p x) (gas-mem x) (gas-reg (xmm x))))

;;; ------------------------------------------------------------------ 32-bit instructions
;;; Through translate-i386.lisp's encoder, into the I386 buffer of the run.

(defun gas-mem32 (m)
  (destructuring-bind (base &optional (disp 0)) (cdr m)
    (if base
        (format nil "~A(~A)" (if (and (not (has-label disp)) (zerop (ev disp))) "" (gas-expr disp)) (gas-reg base))
        (gas-expr disp))))

(defun insn32 (op args)
  (let ((b *i386*))
    (macrolet ((call (fn &rest a) `(funcall (i386 ,fn) b ,@a)))
      (flet ((target (l) (push (name l) *referenced*) (kw l))
             (no-moffs (r m)
               ;; GNU as would take the moffs form (A1/A3) here, which the i386 encoder
               ;; does not have: name a base register instead.
               (when (and (null (second m)) (= (reg32 r) 0))
                 (error "32-bit absolute load/store of EAX: use a base register"))))
        (ecase (kw op)
          (:mov-ri (destructuring-bind (r imm) args
                     (call "i386-emit-mov-reg-imm" (reg32 r) (ev imm))
                     (format nil "mov $~A,~A" (gas-expr imm) (gas-reg r))))
          (:mov-rr (destructuring-bind (d s) args
                     (call "i386-emit-mov-reg-reg" (reg32 d) (reg32 s))
                     (format nil "mov ~A,~A" (gas-reg s) (gas-reg d))))
          (:load (destructuring-bind (r m) args
                   (no-moffs r m)
                   (if (second m)
                       (call "i386-emit-mov-reg-mem" (reg32 r) (reg32 (second m)) (ev (third m)))
                       (call "i386-emit-mov-reg-abs" (reg32 r) (ev (third m))))
                   (format nil "mov ~A,~A" (gas-mem32 m) (gas-reg r))))
          (:store (destructuring-bind (m r) args
                    (no-moffs r m)
                    (if (second m)
                        (call "i386-emit-mov-mem-reg" (reg32 (second m)) (ev (third m)) (reg32 r))
                        (call "i386-emit-mov-abs-reg" (ev (third m)) (reg32 r)))
                    (format nil "mov ~A,~A" (gas-reg r) (gas-mem32 m))))
          (:store-imm (destructuring-bind (size m imm) args
                        (assert (= size 32))
                        (if (second m)
                            (call "i386-emit-mov-mem-imm" (reg32 (second m)) (ev (third m)) (ev imm))
                            (call "i386-emit-mov-abs-imm" (ev (third m)) (ev imm)))
                        (format nil "movl $~A,~A" (gas-expr imm) (gas-mem32 m))))
          (:sreg (destructuring-bind (sr r) args
                   (call "i386-emit-mov-sreg-reg"
                         (position (name sr) '("ES" "CS" "SS" "DS" "FS" "GS") :test #'string=) (reg32 r))
                   (format nil "mov ~A,%~(~A~)" (gas-reg r) (name sr))))
          (:lidt (let ((m (first args)))
                   (assert (null (second m)))
                   (call "i386-emit-lidt-abs" (ev (third m)))
                   (format nil "lidt ~A" (gas-mem32 m))))
          (:alu (destructuring-bind (o r imm) args
                  (call (format nil "i386-emit-~A-reg-imm" (name o)) (reg32 r) (ev imm))
                  (format nil "~A $~A,~A" (op-name o) (gas-expr imm) (gas-reg r))))
          (:alu-rr (destructuring-bind (o d s) args
                     (call (format nil "i386-emit-~A-reg-reg" (name o)) (reg32 d) (reg32 s))
                     (format nil "~A ~A,~A" (op-name o) (gas-reg s) (gas-reg d))))
          (:test-ri (destructuring-bind (r imm) args
                      (call "i386-emit-test-reg-imm" (reg32 r) (ev imm))
                      (format nil "test $~A,~A" (gas-expr imm) (gas-reg r))))
          (:alu-mi (destructuring-bind (o size m imm) args
                     (assert (and (= size 32) (second m)))
                     (call "i386-emit-alu-mem-imm" (getf '(:add 0 :or 1 :and 4 :sub 5 :xor 6 :cmp 7) (kw o))
                           (reg32 (second m)) (ev (third m)) (ev imm))
                     (format nil "~Al $~A,~A" (op-name o) (gas-expr imm) (gas-mem32 m))))
          (:shift (destructuring-bind (o r n) args
                    (assert (and (eq (kw o) :shl) (eq (kw n) :cl)))
                    (call "i386-emit-shl-reg-cl" (reg32 r))
                    (format nil "shl %cl,~A" (gas-reg r))))
          (:unary (destructuring-bind (o r) args
                    (assert (eq (kw o) :dec))
                    (call "i386-emit-dec-reg" (reg32 r))
                    (format nil "dec ~A" (gas-reg r))))
          (:jmp (call "i386-emit-jmp-rel32" (target (first args)))
           (format nil "{disp32} jmp ~A" (gas-label (first args))))
          (:jcc (destructuring-bind (cc l) args
                  (call "i386-emit-jcc" (kw cc) (target l))
                  (format nil "{disp32} j~(~A~) ~A" (name cc) (gas-label l))))
          (:mov-rc (destructuring-bind (r cr) args
                     (call "i386-emit-mov-reg-cr" (reg32 r) (parse-integer (name cr) :start 2))
                     (format nil "mov %~(~A~),~A" (name cr) (gas-reg r))))
          (:mov-cr (destructuring-bind (cr r) args
                     (call "i386-emit-mov-cr-reg" (parse-integer (name cr) :start 2) (reg32 r))
                     (format nil "mov ~A,%~(~A~)" (gas-reg r) (name cr))))
          (:ljmp (destructuring-bind (sel target) args
                   (call "i386-emit-ljmp" (ev sel) (ev target))
                   (format nil "ljmp $~A,$~A" (gas-expr sel) (gas-expr target))))
          (:cli (call "i386-emit-cli") "cli")
          (:hlt (call "i386-emit-hlt") "hlt")
          (:rdmsr (call "i386-emit-rdmsr") "rdmsr")
          (:rdrand (call "i386-emit-rdrand" (reg32 (first args))) (format nil "rdrand ~A" (gas-reg (first args))))
          (:wrmsr (call "i386-emit-wrmsr") "wrmsr")
          (:iret (call "i386-emit-iret") "iret")
          (:rep-stosd (call "i386-emit-rep-stosd") "rep stosl"))))))

;;; ------------------------------------------------------------------ one pass

(defun pos () (+ (modus.asm:code-buffer-position *buf*)
                 (if *i386* (modus.mvm.i386::i386-buffer-position *i386*) 0)))

(defun end-run ()
  "Close a 32-bit run: resolve its branches and copy it into the image."
  (when *i386*
    (let ((run *i386*))
      (modus.mvm.i386::i386-fixup-labels run)
      (setf *i386* nil)
      (dotimes (i (modus.mvm.i386::i386-buffer-position run))
        (modus.asm:emit-byte *buf* (aref (modus.mvm.i386::i386-buffer-bytes run) i))))))

(defun emit-data (width values)
  (dolist (v values)
    (if (stringp v)
        (loop for c across v do (modus.asm:emit-byte *buf* (char-code c)))
        (let ((n (ev v)))
          (ecase width
            (1 (modus.asm:emit-byte *buf* (logand n #xFF)))
            (2 (modus.asm:emit-u16 *buf* (logand n #xFFFF)))
            (4 (modus.asm:emit-u32 *buf* (logand n #xFFFFFFFF)))
            (8 (modus.asm:emit-u64 *buf* (logand n #xFFFFFFFFFFFFFFFF))))))))

(defun gas-data (width values)
  (format nil "~{~A~^~%        ~}"
          (mapcar (lambda (v)
                    (if (stringp v)
                        (format nil ".byte ~{0x~(~2,'0X~)~^, ~}" (map 'list #'char-code v))
                        (format nil "~A ~A" (ecase width (1 ".byte") (2 ".short") (4 ".long") (8 ".quad"))
                                (gas-expr v))))
                  values)))

(defun form-text (x)
  (cond ((keywordp x) (format nil ":~(~A~)" (symbol-name x)))
        ((symbolp x) (string-downcase (symbol-name x)))
        ((stringp x) (prin1-to-string x))
        ((integerp x) (if (> (abs x) 9) (format nil "#x~X" x) (format nil "~D" x)))
        ((consp x) (format nil "(~{~A~^ ~})" (mapcar #'form-text x)))
        (t (prin1-to-string x))))

(defun one-pass (program)
  "Lay PROGRAM out once.  Returns the bytes, the GNU-as source and the listing entries
   ((offset label-p text) ...)."
  (setf *new-labels* (make-hash-table :test 'equal)
        *labels64* (make-hash-table :test 'equal)
        *equs* (make-hash-table :test 'equal)
        *referenced* nil
        *buf* (modus.asm:make-code-buffer :bytes (make-array 65536 :element-type '(unsigned-byte 8)))
        *i386* nil
        *section* :code64)
  ;; EQUs first, so one may be used above its definition (the test-only routines define
  ;; theirs at the end)
  (dolist (item program)
    (when (and (consp item) (eq (kw (car item)) :equ))
      (setf (gethash (name (second item)) *equs*) (ev (third item)))))
  (let ((gas (make-string-output-stream)) (entries nil)
        (modus.mvm.i386::*i386-jump-index* nil))   ; every 32-bit branch rel32
    (format gas "# Generated from the forms by scripts/snp-stage0-forms.lisp, for GNU as and~%")
    (format gas "# llvm-mc to assemble and scripts/snp-stage0.sh to compare.  Do not edit.~%")
    (format gas "        .text~%__rom:~%        .code64~%")
    (dolist (item program)
      (let ((at (pos)))
        (if (label-form-p item)
            (progn
              (setf (gethash (name item) *new-labels*) (+ *base* at))
              (if *i386*
                  (modus.mvm.i386::i386-emit-label *i386* (kw item))   ; an EQL table: keywords
                  (modus.asm::emit-label *buf* (label64 item)))
              (format gas "~A:~%" (gas-label item))
              (push (list at t (string-downcase (symbol-name item))) entries))
            (let* ((op (kw (car item))) (args (cdr item))
                   (text
                     (case op
                       (:equ (setf (gethash (name (first args)) *equs*) (ev (second args))) nil)
                       ((:code64 :code32 :code16 :data)
                        (end-run)
                        (setf *section* op)
                        (when (eq op :code32)
                          (setf *i386* (modus.mvm.i386::make-i386-buffer :bytes (make-array 65536 :element-type '(unsigned-byte 8)))))
                        (case op (:code32 ".code32") (:code16 ".code16") (t ".code64")))
                       (:org (end-run)
                        (let ((to (ev (first args))) (at (pos)))
                          (when (< to at) (error "org #x~X is behind #x~X" to at))
                          (loop repeat (- to at) do (modus.asm:emit-byte *buf* 0))
                          (format nil ".org 0x~(~X~), 0" to)))
                       (:space (end-run)     ; N zero bytes
                        (loop repeat (ev (first args)) do (modus.asm:emit-byte *buf* 0))
                        (format nil ".skip ~D, 0" (ev (first args))))
                       (:align (end-run)
                        (loop until (zerop (mod (pos) (first args))) do (modus.asm:emit-byte *buf* 0))
                        (format nil ".balign ~D, 0" (first args)))
                       ((:db :dw :dd :dq)
                        (end-run)
                        (let ((w (ecase op (:db 1) (:dw 2) (:dd 4) (:dq 8))))
                          (emit-data w args) (gas-data w args)))
                       (:lit16
                        (assert (eq *section* :code16))
                        (dolist (b (cdr args))
                          (if (consp b)
                              (ecase (kw (car b))
                                (:u16 (modus.asm:emit-u16 *buf* (logand (ev (second b)) #xFFFF)))
                                (:u32 (modus.asm:emit-u32 *buf* (logand (ev (second b)) #xFFFFFFFF))))
                              (modus.asm:emit-byte *buf* b)))
                        (first args))
                       (t (ecase *section*
                            (:code64 (insn64 (car item) args))
                            (:code32 (insn32 (car item) args)))))))
              (when text (format gas "        ~A~%" text))
              (unless (member op '(:equ :code64 :code32 :code16 :data))
                (push (list (if (member op '(:org :align)) (pos) at) nil
                            (if (eq op :lit16) (format nil "~A    ; ~A" (form-text (cons 'lit16 (cddr item))) (first args))
                                (form-text item)))
                      entries))))))
    (end-run)
    (modus.asm::fixup-labels *buf*)
    (dolist (r *referenced*)
      (unless (nth-value 1 (gethash r *new-labels*)) (error "undefined label ~A" r)))
    (values (subseq (modus.asm:code-buffer-bytes *buf*) 0 (pos))
            (get-output-stream-string gas)
            (nreverse entries))))

(defun listing (entries bytes)
  (with-output-to-string (o)
    (loop for (e . rest) on entries
          do (destructuring-bind (at label-p text) e
               (if label-p
                   (format o "~6,'0X                      ~A:~%" at text)
                   (let ((end (or (loop for (a lp) in rest unless lp return a) (length bytes))))
                     (format o "~6,'0X ~20A ~A~%" at
                             (format nil "~{~2,'0X~}" (coerce (subseq bytes at (min end (+ at 10))) 'list))
                             text)))))))

(defun assemble (program base)
  "PROGRAM laid out at address BASE, in passes until no label moves.  Returns the bytes,
   the GNU-as source and a listing."
  (let ((*base* base) (*labels* (make-hash-table :test 'equal)))
    (loop repeat 20
          do (multiple-value-bind (bytes gas entries) (one-pass program)
               (when (and (= (hash-table-count *labels*) (hash-table-count *new-labels*))
                          (loop for k being the hash-keys of *new-labels* using (hash-value v)
                                always (eql v (gethash k *labels*))))
                 (return-from assemble (values bytes gas (listing entries bytes))))
               (setf *labels* *new-labels*)))
    (error "labels never settled")))
