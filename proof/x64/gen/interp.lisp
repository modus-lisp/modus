;;;; interp.lisp -- test vectors from modus's MVM interpreter (mvm/interp.lisp), to check
;;;; the Lean spec against.  Runs INSIDE a modus CLI (the interpreter is image code):
;;;;   (echo '(defvar *out* "v.txt") (defvar *n* 2000) (defvar *seed* 1)'; cat interp.lisp) > r.lisp
;;;;   modus r.lisp           (the CLI takes no arguments, so a header sets them)
;;;; Each case is a small program: LI every operand register, the op, then a read-out
;;;; (MOV VR, Vd; HALT), or for a compare the six conditional branches, one program each.
;;;; Lines (words are unsigned decimal, mod 2^64):
;;;;   bin OP d a b wa wb wd       add sub band bor bxor
;;;;   un  OP d s n ws wd          mov neg shl shr sar (n = count), inc dec (s = d)
;;;;   li  d imm wd
;;;;   cc  OP a b wa wb BITS       cmp test; BITS = beq bne blt bge ble bgt taken (0/1)
;;;;   cci OP a imm wa BITS        cmpimm testimm (imm = the u32 field)
;;;;   nl  OP r wr wnil T          bnull bnnull; T = taken
;;;; A case whose program signals is written as "err DOMAIN BYTECODE-HEX CONDITION".

(defun sym (name)
  (dolist (p '("MODUS-INT" "MODUS.RUNTIME" "MODUS" "COMMON-LISP-USER"))
    (let ((pk (find-package p)))
      (when pk
        (multiple-value-bind (s st) (find-symbol name pk)
          (when (and s st (fboundp s)) (return-from sym (symbol-function s)))))))
  (error "no function ~a" name))

(defvar *out* "interp-vectors.txt")
(defvar *n* 200)
(defvar *seed* 1)

(defvar *buf-new* (sym "MAKE-MVM-BUFFER-SIZED"))
(defvar *buf-used* (sym "MVM-BUFFER-USED-BYTES"))   ; the struct accessors are inlined away
(defvar *interp* (sym "MVM-INTERPRET"))
(defvar *word* (sym "%MVM-WORD"))
(defun e (name &rest args) (apply (sym name) args))

(defconstant +vr+ 16)
(defconstant +vn+ 19)
(defconstant +m64+ 18446744073709551616)

;;; xorshift64 on exact integers: same vectors for the same seed everywhere
(defvar *s* (logior 1 (mod (* *seed* 2862933555777941757) +m64+)))
(defun rnd64 ()
  (let ((x *s*))
    (setq x (logxor x (mod (* x 8192) +m64+)))
    (setq x (logxor x (floor x 128)))
    (setq x (logxor x (mod (* x 131072) +m64+)))
    (setq *s* x)))
(defun rnd (n) (mod (rnd64) n))

(defvar *edge*
  (list 0 2 (- +m64+ 2) 4 (- (expt 2 62) 2) (expt 2 62) (- (expt 2 63) 2) (expt 2 63)
        (+ (expt 2 63) 2) 1 3 (- +m64+ 1) #xDEAD0001 #x80000000 #xFFFFFFFE #x100000000))

(defun word (domain)
  "A register word.  :fix = an even word (a fixnum's), :any = any word."
  (let ((w (if (< (rnd 4) 1) (nth (rnd (length *edge*)) *edge*)
               (case (rnd 3) (0 (rnd 64)) (1 (- +m64+ 1 (rnd 64))) (t (rnd64))))))
    (if (eq domain :fix) (logand w (- +m64+ 2)) w)))

(defun bytes (b) (funcall *buf-used* b))

(defvar *prog* nil "the bytecode being run, for the error line")

(defun run (emit)
  "Run the program EMIT writes; the word VR ends with."
  (let ((b (funcall *buf-new* 512)))
    (funcall emit b)
    (e "MVM-HALT" b)
    (setq *prog* (bytes b))
    (mod (funcall *word* (funcall *interp* *prog* :return-raw nil)) +m64+)))

(defun load-regs (b alist)
  (dolist (p alist) (unless (= (car p) +vn+) (e "MVM-LI" b (car p) (cdr p)))))

(defun taken-p (alist op-emit br)
  "Run LIs, OP, then branch BR over (LI VR 0; HALT) to (LI VR 2): 1 if taken."
  (let* ((tail (funcall *buf-new* 64)))
    (e "MVM-LI" tail +vr+ 0) (e "MVM-HALT" tail)
    (let ((skip (length (bytes tail))))
      (if (= 2 (run (lambda (b) (load-regs b alist) (funcall op-emit b) (e br b skip)
                      (e "MVM-LI" b +vr+ 0) (e "MVM-HALT" b) (e "MVM-LI" b +vr+ 2))))
          1 0))))

(defvar *brs* '("MVM-BEQ" "MVM-BNE" "MVM-BLT" "MVM-BGE" "MVM-BLE" "MVM-BGT"))
(defun reg () (rnd 19))
(defun bind2 (a wa b wb) (if (= a b) (list (cons a wa)) (list (cons a wa) (cons b wb))))

(defun case-line (dom)
  (let ((k (rnd 15)))
    (cond
      ((< k 5)
       (let* ((op (nth k '("add" "sub" "band" "bor" "bxor")))
              (fn (nth k '("MVM-ADD" "MVM-SUB" "MVM-AND" "MVM-OR" "MVM-XOR")))
              (d (reg)) (a (reg)) (b (reg)) (wa (word dom)) (wb (if (= a b) wa (word dom))))
         (format nil "bin ~a ~d ~d ~d ~d ~d ~d" op d a b wa wb
                 (run (lambda (bf) (load-regs bf (bind2 a wa b wb)) (e fn bf d a b)
                        (e "MVM-MOV" bf +vr+ d))))))
      ((< k 10)
       (let* ((i (- k 5))
              (op (nth i '("mov" "neg" "shl" "shr" "sar")))
              (d (reg)) (s (reg)) (ws (word dom))
              (n (if (< i 2) 0 (nth (rnd 12) '(0 1 2 3 31 32 62 63 64 65 127 255)))))
         (format nil "un ~a ~d ~d ~d ~d ~d" op d s n ws
                 (run (lambda (bf) (load-regs bf (list (cons s ws)))
                        (case i (0 (e "MVM-MOV" bf d s)) (1 (e "MVM-NEG" bf d s))
                              (2 (e "MVM-SHL" bf d s n)) (3 (e "MVM-SHR" bf d s n))
                              (t (e "MVM-SAR" bf d s n)))
                        (e "MVM-MOV" bf +vr+ d))))))
      ((< k 11)
       (let* ((op (if (zerop (rnd 2)) "inc" "dec")) (d (reg)) (ws (word dom)))
         (format nil "un ~a ~d ~d 0 ~d ~d" op d d ws
                 (run (lambda (bf) (load-regs bf (list (cons d ws)))
                        (e (if (string= op "inc") "MVM-INC" "MVM-DEC") bf d)
                        (e "MVM-MOV" bf +vr+ d))))))
      ((< k 12)
       (let ((d (reg)) (imm (word dom)))
         (format nil "li ~d ~d ~d" d imm
                 (run (lambda (bf) (e "MVM-LI" bf d imm) (e "MVM-MOV" bf +vr+ d))))))
      ((< k 13)
       (let* ((op (if (zerop (rnd 2)) "cmp" "test")) (a (reg)) (b (reg))
              (wa (word dom)) (wb (if (= a b) wa (word dom)))
              (al (bind2 a wa b wb)))
         (format nil "cc ~a ~d ~d ~d ~d ~{~d~}" op a b wa wb
                 (mapcar (lambda (br) (taken-p al (lambda (bf) (e (if (string= op "cmp") "MVM-CMP" "MVM-TEST") bf a b)) br))
                         *brs*))))
      ((< k 14)
       (let* ((op (if (zerop (rnd 2)) "cmpimm" "testimm")) (a (reg)) (wa (word dom))
              (imm (if (zerop (rnd 2)) (rnd 256) (mod (rnd64) 4294967296)))
              (imm (if (eq dom :fix) (logand imm #xFFFFFFFE) imm))
              (simm (if (>= imm #x80000000) (- imm 4294967296) imm)))
         (format nil "cci ~a ~d ~d ~d ~{~d~}" op a imm wa
                 (mapcar (lambda (br) (taken-p (list (cons a wa))
                                               (lambda (bf) (e (if (string= op "cmpimm") "MVM-CMP-IMM" "MVM-TEST-IMM") bf a simm)) br))
                         *brs*))))
      (t
       (let* ((op (if (zerop (rnd 2)) "bnull" "bnnull"))
              (r (if (zerop (rnd 3)) +vn+ (reg)))
              (wr (if (zerop (rnd 3)) :nil (word dom)))
              (tail (funcall *buf-new* 64)))
         (e "MVM-LI" tail +vr+ 0) (e "MVM-HALT" tail)
         (let* ((skip (length (bytes tail)))
                (nilw (mod (funcall *word* nil) +m64+))
                (t? (run (lambda (bf)
                           (cond ((= r +vn+))
                                 ((eq wr :nil) (e "MVM-MOV" bf r +vn+))
                                 (t (e "MVM-LI" bf r wr)))
                           (e (if (string= op "bnull") "MVM-BNULL" "MVM-BNNULL") bf r skip)
                           (e "MVM-LI" bf +vr+ 0) (e "MVM-HALT" bf) (e "MVM-LI" bf +vr+ 2)))))
           (format nil "nl ~a ~d ~d ~d ~d" op r (if (or (= r +vn+) (eq wr :nil)) nilw wr) nilw
                   (if (= t? 2) 1 0))))))))

(with-open-file (o *out* :direction :output :if-exists :supersede)
  (dotimes (i *n*)
    (let ((dom (if (evenp i) :fix :any)))
      (format o "~a~%"
              (handler-case (case-line dom)
                (error (c) (format nil "err ~a ~{~2,'0x~} ~a" dom (coerce *prog* 'list)
                                   (remove #\Newline (princ-to-string c)))))))))
