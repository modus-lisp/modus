;;;; translate-riscv-threads.lisp -- native threads on hosted RV64: the routines
;;;;
;;;; HOST ONLY.  translate-riscv.lisp emits the code at each site (window addresses, gc-check,
;;;; loop polls, the store guard's call); this file emits the routines those sites reach, once,
;;;; after the image's code, and the traps only image code uses (clone, the signal stub).  Used
;;;; when *RV-TLS-WINDOW* is on, which is hosted riscv64 unless MODUS_NO_THREADS=1; riscv32, the
;;;; bare images and an image without threads keep translate-riscv.lisp's own collector.
;;;;
;;;; The protocol -- the per-thread window, stop-the-world for region 0, the lock arena's
;;;; evacuation, the shared-store guard, the per-thread fault record -- is translate-aarch64's,
;;;; word for word: net/hosted-sync.lisp and net/hosted-actors.lisp are written against it, and
;;;; its long comments there are the explanation.  What differs here:
;;;;
;;;;   THE DELTA is the register tp: 0 on the main thread, a worker's window block - 0x10000000.
;;;;
;;;;   THE BITMAPS (START, CONS) are at fixed addresses chosen so that the byte for address A is
;;;;   at (A >> 7) + K with K one LUI (RV-THREAD-BITMAP-K).
;;;;
;;;;   TO-SPACE IS NOT SPLIT.  translate-riscv's collector copies conses down from the top; the
;;;;   region carving assumes one upward frontier, so here everything goes up, and the walk of
;;;;   to-space (and of the other threads' regions and the lock arena) asks the CONS bitmap what
;;;;   is at the cursor.
;;;;
;;;; Registers in the collector: s1/s2 from-space, s3/s4 to-space, s5 the free pointer, s6/s8 the
;;;; evacuated lock arena (0/0: none), s7 the slot cursor, s9 a window delta, s11 a scan's end,
;;;; a5 the object cursor, a3/a4/a7 its next object, end and count, a6 a block.  SCAN uses t0-t6,
;;;; a1 and a2.

(in-package :modus.mvm)

;;; ------------------------------------------------------------------
;;; A small assembler: a list of instructions and labels
;;; ------------------------------------------------------------------

(defvar *rvt-buf*)
(defvar *rvt-labels*)
(defvar *rvt-fixups*)

(defun rvt-reg (r)
  (or (cdr (assoc r '((zero . 0) (ra . 1) (sp . 2) (gp . 3) (tp . 4) (t0 . 5) (t1 . 6) (t2 . 7)
                      (fp . 8) (s1 . 9) (a0 . 10) (a1 . 11) (a2 . 12) (a3 . 13) (a4 . 14)
                      (a5 . 15) (a6 . 16) (a7 . 17) (s2 . 18) (s3 . 19) (s4 . 20) (s5 . 21)
                      (s6 . 22) (s7 . 23) (s8 . 24) (s9 . 25) (s10 . 26) (s11 . 27) (t3 . 28)
                      (t4 . 29) (t5 . 30) (t6 . 31))))
      (and (integerp r) (<= 0 r 31) r)
      (error "riscv threads: no register ~S" r)))

(defun rvt-imm (v)
  (unless (<= -2048 v 2047) (error "riscv threads: ~D does not fit a 12-bit immediate" v))
  v)

(defun rvt-word (w) (rv-emit-u32 *rvt-buf* w))
(defun rvt-here () (rv-current-offset *rvt-buf*))

(defun rvt-amo (funct5 funct3 aqrl rd rs2 rs1)
  (rvt-word (logior (ash funct5 27) (ash aqrl 25) (ash (rvt-reg rs2) 20) (ash (rvt-reg rs1) 15)
                    (ash funct3 12) (ash (rvt-reg rd) 7) #x2F)))

(defun rvt-insn (insn)
  (destructuring-bind (op &optional a b c) insn
    (flet ((r (funct7 funct3)
             (rvt-word (rv-encode-r-type funct7 (rvt-reg c) (rvt-reg b) funct3 (rvt-reg a) #x33)))
           (i (funct3) (rvt-word (rv-encode-i-type (rvt-imm c) (rvt-reg b) funct3 (rvt-reg a) #x13)))
           (shift (bits funct3)
             (rvt-word (rv-encode-i-type (logior bits c) (rvt-reg b) funct3 (rvt-reg a) #x13)))
           (l (funct3) (rvt-word (rv-encode-i-type (rvt-imm b) (rvt-reg c) funct3 (rvt-reg a) #x03)))
           (s (funct3) (rvt-word (rv-encode-s-type (rvt-imm b) (rvt-reg a) (rvt-reg c) funct3 #x23)))
           ;; the inverted condition over a JAL: any distance the routines have
           (br (funct3 rs1 rs2 label)
             (rvt-word (rv-encode-b-type 8 (rvt-reg rs2) (rvt-reg rs1) (logxor funct3 1) #x63))
             (push (list (rvt-here) label :jal 0) *rvt-fixups*)
             (rvt-word 0))
           ;; one instruction, for the hot loops (the resolver checks the reach)
           (brs (funct3 rs1 rs2 label)
             (push (list (rvt-here) label :br (rv-encode-b-type 0 (rvt-reg rs2) (rvt-reg rs1) funct3 #x63))
                   *rvt-fixups*)
             (rvt-word 0)))
      (ecase op
        (add (r 0 0)) (sub (r #x20 0)) (and (r 0 7)) (or (r 0 6)) (sll (r 0 1))
        (srl (r 0 5)) (mul (r 1 0)) (divu (r 1 5)) (remu (r 1 7))
        (addi (i 0)) (andi (i 7)) (ori (i 6))
        (slli (shift 0 1)) (srli (shift 0 5)) (srai (shift #x400 5))
        (ld (l 3)) (lw (l 2)) (lwu (l 6)) (lbu (l 4))
        (sd (s 3)) (sw (s 2)) (sb (s 0))
        (beq (br 0 a b c)) (bne (br 1 a b c)) (blt (br 4 a b c)) (bge (br 5 a b c))
        (bltu (br 6 a b c)) (bgeu (br 7 a b c))
        (beqz (br 0 a 'zero b)) (bnez (br 1 a 'zero b))
        (beq.s (brs 0 a b c)) (bne.s (brs 1 a b c)) (bltu.s (brs 6 a b c)) (bgeu.s (brs 7 a b c))
        (beqz.s (brs 0 a 'zero b)) (bnez.s (brs 1 a 'zero b))
        (j (push (list (rvt-here) a :jal 0) *rvt-fixups*) (rvt-word 0))
        (jal (push (list (rvt-here) b :jal (rvt-reg a)) *rvt-fixups*) (rvt-word 0))
        ;; a = label b's address, AUIPC+ADDI
        (la (push (list (rvt-here) b :la (rvt-reg a)) *rvt-fixups*) (rvt-word 0) (rvt-word 0))
        (jr (rv-emit-jalr *rvt-buf* 0 (rvt-reg a) 0))
        (jalr (rv-emit-jalr *rvt-buf* (rvt-reg a) (rvt-reg b) 0))
        (mv (rv-emit-mv *rvt-buf* (rvt-reg a) (rvt-reg b)))
        (li (rv-emit-li *rvt-buf* (rvt-reg a) b))
        (lui (rv-emit-lui *rvt-buf* (rvt-reg a) b))
        ;; a = this thread's window address b
        (win (rv-emit-window-addr *rvt-buf* (rvt-reg a) b))
        (fence (rv-emit-fence *rvt-buf* #xF #xF))
        (ecall (rv-emit-ecall *rvt-buf*))
        (illegal (rvt-word 0))
        (lr (rvt-word (logior (ash 2 27) (ash 3 25) (ash (rvt-reg b) 15) (ash 3 12)
                              (ash (rvt-reg a) 7) #x2F)))
        (sc (rvt-amo 3 3 3 a b c))
        (amoadd (rvt-amo 0 3 3 a b c))
        (amoswap (rvt-amo 1 3 3 a b c))
        ;; a = the address of the bytes of string b, which are skipped
        (text (let* ((bytes (map 'list #'char-code b))
                     (padded (append bytes (make-list (mod (- (length bytes)) 4) :initial-element 0))))
                (rv-emit-auipc *rvt-buf* (rvt-reg a) 0)
                (rv-emit-addi *rvt-buf* (rvt-reg a) (rvt-reg a) 12)
                (rv-emit-jal *rvt-buf* 0 (+ 4 (length padded)))
                (loop for (b0 b1 b2 b3) on padded by #'cddddr
                      do (rvt-word (logior b0 (ash b1 8) (ash b2 16) (ash b3 24))))))))))

(defun rvt-asm (code)
  "Emit CODE: an instruction (a list starting with an operation), a label (a symbol), or a list
   of these, spliced."
  (dolist (x code)
    (cond ((null x) nil)
          ((symbolp x)
           (when (gethash x *rvt-labels*) (error "riscv threads: label ~S twice" x))
           (setf (gethash x *rvt-labels*) (rvt-here)))
          ((functionp x) (funcall x *rvt-buf*))
          ((and (consp x) (symbolp (car x)) (not (null (car x))) (rvt-op-p (car x))) (rvt-insn x))
          (t (rvt-asm x)))))

(defun rvt-op-p (s)
  (member s '(add sub and or sll srl mul divu remu addi andi ori slli srli srai ld lw lwu lbu sd sw sb
              beq bne blt bge bltu bgeu beqz bnez beq.s bne.s bltu.s bgeu.s beqz.s bnez.s
              j jal jr jalr la mv li lui win fence ecall illegal lr sc amoadd amoswap text)))

(defun rvt-assemble (buf code)
  "Emit CODE at BUF's position; returns the labels' table (offsets in BUF)."
  (let ((*rvt-buf* buf) (*rvt-labels* (make-hash-table :test 'eq)) (*rvt-fixups* nil))
    (rvt-asm code)
    (dolist (f *rvt-fixups*)
      (destructuring-bind (pos label kind x) f
        (let ((off (- (or (gethash label *rvt-labels*) (error "riscv threads: no label ~S" label))
                      pos)))
          (rv-patch-u32 buf pos
                        (ecase kind
                          (:jal (rv-encode-j-type off x #x6F))
                          (:br (logior x (rv-encode-b-type off 0 0 0 0)))
                          (:la (let ((lo (- (logand (+ off #x800) #xFFF) #x800)))
                                 (rv-patch-u32 buf (+ pos 4) (rv-encode-i-type lo x 0 x #x13))
                                 (logior (logand (- off lo) #xFFFFF000) (ash x 7) #x17))))))))
    *rvt-labels*))

(defmacro rvt-with-labels (names &body body)
  `(let ,(mapcar (lambda (n) `(,n (gensym ,(symbol-name n)))) names) ,@body))

;;; ------------------------------------------------------------------
;;; Addresses
;;; ------------------------------------------------------------------

(defconstant +rvt-frame+ 384)
(defconstant +rvt-table-off+ 256)       ; the thread table (stop-the-world collection)
(defconstant +rvt-token-off+ 264)       ; this collector's token, 2*cpu+2
(defconstant +rvt-mode-off+ 272)        ; 1 = this collection stopped the world
(defconstant +rvt-index-off+ 280)
(defconstant +rvt-bound-off+ 288)
(defconstant +rvt-size-off+ 304)        ; bytes the allocation that brought us here wants
(defconstant +rvt-region-off+ 312)
(defconstant +rvt-stop-flag+ #x10000FC8)
(defconstant +rvt-region-0+ #x10000040)
(defconstant +rvt-low-roots-end+ #x10020000
  "The low block's roots end where the main thread's binding stack begins; that one is scanned
   entry by entry (its tail holds byte counters, which are not values).")

(defun rvt-slot (reg) (* 8 (rvt-reg reg)))

;;; ------------------------------------------------------------------
;;; Pieces
;;; ------------------------------------------------------------------

(defun rvt-region (rd tmp)
  "RD = the active region's control block (translate-aarch64, A64-LOAD-GC-REGION)."
  (rvt-with-labels (single have done)
    `((li ,tmp #x10000FF8) (lwu ,tmp 0 ,tmp) (beqz.s ,tmp ,single)
      (win ,rd #x1000FFE8) (ld ,rd 0 ,rd) (ld ,rd 16 ,rd) (slli ,rd ,rd 2)
      (li ,tmp #x10000F08) (add ,rd ,rd ,tmp) (j ,have)
      ,single (li ,rd #x10000F08)
      ,have (ld ,rd 0 ,rd) (bnez.s ,rd ,done) (li ,rd ,+rvt-region-0+) ,done)))

(defun rvt-table (rd skip)
  "RD = the thread table when stop-the-world is armed, else go to SKIP.  Uses t0."
  `((li t0 #x10000DA8) (ld ,rd 0 t0) (beqz ,rd ,skip) (li t0 #x13000) (add ,rd ,rd t0)
    (ld t0 #x50 ,rd) (beqz t0 ,skip)))

(defun rvt-token-and-rec ()
  "s2 = this thread's token (2*cpu+2), s3 = its record, in table s1."
  '((win t0 #x1000FFE8) (ld t0 0 t0) (ld s2 16 t0)
    (slli s3 s2 6) (add s3 s3 s1) (addi s3 s3 #x100) (addi s2 s2 2)))

(defun rvt-publish (state sp-adjust)
  "Record s3: this thread is STATE (1 parked, 2 safe), its SP and its region's frontier first.
   SAFE: SP-ADJUST NIL, and not SP but the calling function's save area, FP - 112
   (RV-EMIT-PROLOGUE).  A safe thread runs, and stores in its own frame, while the collector
   rewrites what is published (translate-x64, EMIT-X64-GC-SAFE-TRAP)."
  `(,(if sp-adjust `(addi t1 sp ,sp-adjust) '(addi t1 fp -112)) (sd t1 #x70 s3)
    ,(rvt-region 't3 't4) (slli t4 s8 1) (sd t4 #x30 t3)
    (li t4 ,state) (fence) (sd t4 #x68 s3)))

(defun rvt-count (off &optional (delta 1))
  "Add DELTA to the thread table's word OFF, atomically.  Uses t3, t4."
  `((addi t3 s1 ,off) (li t4 ,delta) (amoadd zero t4 t3)))

(defun rvt-futex-wait (addr val ns)
  "FUTEX_WAIT_PRIVATE on ADDR while it holds VAL, at most NS; result in a0.  Uses t5."
  `((mv a0 ,addr) (li a1 128) (mv a2 ,val)
    (addi sp sp -16) (sd zero 0 sp) (li t5 ,ns) (sd t5 8 sp) (mv a3 sp)
    (li a7 98) (ecall) (addi sp sp 16)))

(defun rvt-wake-collector ()
  "After this thread's state left RUNNING: wake the collector if it sleeps waiting for that."
  (rvt-with-labels (skip)
    `((fence) (li t0 ,+rvt-stop-flag+) (ld t1 0 t0) (beqz t1 ,skip)
      (addi t3 s1 #xC0) (amoswap t1 zero t3) (beqz t1 ,skip)
      (mv a0 t3) (li a1 129) (li a2 1) (li a3 0) (li a7 98) (ecall)
      ,skip)))

(defun rvt-wait-release ()
  "Sleep until the stop flag is clear."
  (rvt-with-labels (again out)
    `(,(rvt-count #xC8) (fence)
      ,again (li t0 ,+rvt-stop-flag+) (ld t1 0 t0) (fence) (beqz t1 ,out)
      ,(rvt-count #xE0)
      ,(rvt-futex-wait 't0 't1 20000000)
      ;; timed out with the flag already clear: a wake went missing
      (li t3 -110) (bne a0 t3 ,again) (ld t1 0 t0) (bnez t1 ,again)
      ,(rvt-count #xE8) (j ,again)
      ,out ,(rvt-count #xC8 -1))))

(defun rvt-r0-snapshot ()
  "This window's copy of region 0's collection count, taken as the thread stops."
  `((li t0 ,+rvt-region-0+) (ld t1 #x20 t0) (win t3 #x10005010) (sd t1 0 t3)))

(defun rvt-refresh (changed)
  "Region 0 active, and collected by another thread since this one stopped: take its new
   frontier and limit, and go to CHANGED."
  (rvt-with-labels (same)
    `(,(rvt-region 't3 't4) (li t0 ,+rvt-region-0+) (bne t3 t0 ,same)
      (ld t1 #x20 t3) (win t4 #x10005010) (ld t5 0 t4) (beq t1 t5 ,same) (sd t1 0 t4)
      (ld s8 #x30 t3) (srai s8 s8 1) (ld s9 #x38 t3) (srai s9 s9 1) (j ,changed)
      ,same)))

(defun rvt-scan-range (lo hi step)
  "SCAN every STEP bytes of [LO, HI); the cursor is s7."
  (rvt-with-labels (top out)
    `((mv s7 ,lo) ,top (bgeu.s s7 ,hi ,out) (mv a0 s7) (jal ra scan) (addi s7 s7 ,step) (j ,top)
      ,out)))

(defun rvt-size (subtag count out)
  "OUT = an object's bytes, 16-aligned, from its header's SUBTAG and COUNT (translate-riscv's
   SIZE-RULE).  Uses t3."
  (rvt-with-labels (end)
    (flet ((rule (st shift header)
             (rvt-with-labels (no)
               `((li t3 ,st) (bne.s ,subtag t3 ,no) (slli ,out ,count ,shift)
                 (addi ,out ,out ,header) (j ,end) ,no))))
      `(,(rule #x12 2 8) ,(rule #x11 0 8) ,(rule #x17 2 16) ,(rule #x18 3 16)
        (addi ,out ,count 1) (slli ,out ,out 3)
        ,end (addi ,out ,out 15) (andi ,out ,out -16)))))

(defun rvt-bit (kind op addr r1 r2 r3)
  "RV-EMIT-BITMAP-BIT as a piece."
  (lambda (buf) (rv-emit-bitmap-bit buf (rvt-reg addr) kind op (rvt-reg r1) (rvt-reg r2) (rvt-reg r3))))

(defun rvt-walk (bound)
  "Scan every pointer slot of the objects from a5 up to BOUND: :FREE (s5, which moves as the
   scan copies) or :FRAME (the frame's bound word)."
  (rvt-with-labels (top done obj next)
    `(,top ,(if (eq bound :free) '(mv t0 s5) `(ld t0 ,+rvt-bound-off+ sp)) (bgeu a5 t0 ,done)
      ,(rvt-bit :cons :test 'a5 't3 't5 't6) (beqz.s t3 ,obj)
      (mv a0 a5) (jal ra scan) (addi a0 a5 8) (jal ra scan) (addi a5 a5 16) (j ,top)
      ,obj (ld t0 0 a5) (srli a7 t0 8) (andi a4 t0 255)
      ,(rvt-size 'a4 'a7 't4) (add a3 a5 t4)
      ;; leaves: their words are data
      ,@(loop for st in '(#x10 #x11 #x12 #x14 #x16 #x17 #x18 #x60 #x64 #x65 #x66)
              collect `(li t3 ,st) collect `(beq.s a4 t3 ,next))
      (addi a4 a7 1) (slli a4 a4 3) (add a4 a4 a5) (addi t2 a5 8)
      ,(rvt-scan-range 't2 'a4 8)
      ,next (mv a5 a3) (j ,top)
      ,done)))

(defun rvt-zero (lo hi)
  "Zero [LO, HI): words, then the last bytes.  LO moves; uses t0."
  (rvt-with-labels (words bytes done)
    `(,words (addi t0 ,lo 8) (bltu.s ,hi t0 ,bytes) (sd zero 0 ,lo) (mv ,lo t0) (j ,words)
      ,bytes (bgeu.s ,lo ,hi ,done) (sb zero 0 ,lo) (addi ,lo ,lo 1) (j ,bytes)
      ,done)))

(defun rvt-clear-bitmaps (lo hi)
  "Clear both bitmaps' bits for [LO, HI), LO 128-aligned.  Uses t0, t3-t5."
  (mapcar (lambda (kind)
            `((li t3 ,(rv-thread-bitmap-k kind))
              (srli t4 ,lo 7) (add t4 t4 t3)
              (addi t5 ,hi 127) (srli t5 t5 7) (add t5 t5 t3)
              ,(rvt-zero 't4 't5)))
          '(:start :cons)))

(defun rvt-save-regs (op)
  (loop for r from 1 to 31 unless (= r 2) collect `(,op ,r ,(* 8 r) sp)))

(defun rvt-fatal (text status)
  `((text a1 ,text) (li a0 2) (li a2 ,(length text)) (li a7 64) (ecall)
    (li a0 ,status) (li a7 94) (ecall)))

;;; ------------------------------------------------------------------
;;; The routines after the image's code
;;; ------------------------------------------------------------------

(defun rvt-guard-code ()
  "THE SHARED-STORE GUARD (translate-aarch64): a4 = a value about to be stored, a5 = the tagged
   object it goes into; entered from a worker (tp is not 0) by a call through ra.  A heap object
   of this thread's region pair stored outside that pair traps.  Clobbers t3-t6, a4-a6."
  '(guard
    (li t3 #x10000DB8) (lwu t3 0 t3) (beqz.s t3 guard-ret)
    (andi t3 a4 5) (li t4 1) (bne.s t3 t4 guard-ret)
    (win t3 #x10005040) (ld t4 0 t3) (ld t5 8 t3) (ld t6 16 t3)
    (andi a4 a4 -16)
    (sub a6 a4 t4) (bltu.s a6 t6 guard-mine)
    (sub a6 a4 t5) (bgeu.s a6 t6 guard-ret)
    guard-mine
    (andi a5 a5 -16)
    (sub a6 a5 t4) (bltu.s a6 t6 guard-ret)
    (sub a6 a5 t5) (bltu.s a6 t6 guard-ret)
    (sd ra 32 t3) (li t4 1) (sd t4 24 t3)
    (illegal)
    guard-ret (jr ra)))

(defun rvt-clamp-body (out)
  `((beqz s9 ,out) ,(rvt-region 't3 't4) (slli t4 s9 1) (sd t4 #x38 t3) (li s9 0) ,out))

(defun rvt-poll-code ()
  "A loop's back-edge found the stop flag set (link: t0).  YIELD clamps the limit, so the next
   allocation parks; SAFEPOINT, in a function that holds no raw word, parks now."
  `(clamp ,(rvt-clamp-body 'clamp-out) (jr t0)
    safepoint ,(rvt-clamp-body 'safepoint-out) (mv t1 t0) (mv t2 s8) (j collector)))

(defun rvt-safe-code ()
  "%GC-SAFE-ENTER and -LEAVE (traps #x0542, #x0543; link: t0): the thread blocks holding no heap
   pointer in a register.  Everything but a0 (NIL) and the t registers is kept."
  (let ((save (loop for r in '(t0 a1 a2 a3 s1 s2 s3 ra a4 a5 a7) for k from 0 collect (list r (* 8 k)))))
    (flet ((in () `((addi sp sp -96) ,@(loop for (r o) in save collect `(sd ,r ,o sp))))
           (out () `(,@(loop for (r o) in save collect `(ld ,r ,o sp)) (addi sp sp 96)
                     (mv a0 s10) (jr t0))))
      `(safe-enter ,(in) ,(rvt-table 's1 'safe-enter-out) ,(rvt-token-and-rec)
        ,(rvt-r0-snapshot) ,(rvt-publish 2 nil) ,(rvt-wake-collector)
        safe-enter-out ,(out)
        safe-leave ,(in) ,(rvt-table 's1 'safe-leave-out) ,(rvt-token-and-rec)
        safe-leave-again
        (li t1 3) (sd t1 #x68 s3) (fence)
        (li t0 ,+rvt-stop-flag+) (ld t1 0 t0) (fence) (beqz t1 safe-leave-running)
        ;; a collection is on: safe again (this stack has not changed), until it is over
        (li t1 2) (fence) (sd t1 #x68 s3)
        ,(rvt-wake-collector) ,(rvt-wait-release)
        ;; region 0's block is read below, RUNNING: from here the next collection could be
        ;; half done (translate-x64, EMIT-X64-GC-SAFE-TRAP)
        (j safe-leave-again)
        safe-leave-running
        ;; a whole collection may have come and gone meanwhile
        ,(rvt-refresh 'safe-leave-out)
        safe-leave-out ,(out)))))

(defun rvt-slice-refill ()
  "A full LOCK-ARENA SLICE takes a fresh chunk of the arena and is never collected: see
   translate-x64's EMIT-X64-SLICE-REFILL."
  `(,(rvt-table 's1 'slice-no) ,(rvt-region 't3 't4)
    (ld t1 0 t3) (ld t2 8 t3) (bne t1 t2 slice-no) (srai t1 t1 1)
    (ld t4 #x58 s1) (beqz t4 slice-no) (li t5 #xBC00) (add t4 t4 t5)
    (ld t5 0 t4) (bltu t1 t5 slice-no) (ld t5 16 t4) (bgeu t1 t5 slice-no)
    (ld t0 ,+rvt-size-off+ sp) (li t2 #x100000) (li t6 #xE0000) (bltu t0 t6 slice-small)
    (srli t2 t0 3) (add t2 t2 t0) (li t6 #x2FFFF) (add t2 t2 t6) (srli t2 t2 16) (slli t2 t2 16)
    slice-small (ld t1 8 t4) (add t6 t1 t2) (bgeu t5 t6 slice-room)
    ,(rvt-fatal (format nil "~%Modus: heap exhausted -- a section under the runtime lock allocated more than the lock arena holds~%") 137)
    slice-room (sd t6 8 t4) (mv s8 t1) (srli t5 t2 4) (sub s9 t6 t5)
    (slli t1 t1 1) (sd t1 0 t3) (sd t1 8 t3) (sd t1 #x30 t3) (slli t2 t2 1) (sd t2 16 t3)
    (slli t1 s9 1) (sd t1 #x38 t3) (j early-return)
    slice-no))

(defun rvt-stw-entry-code ()
  "Park if another thread's collection holds the flag; and a thread that came only because a poll
   clamped its limit takes the real one back, and returns when its allocation fits."
  `(,(rvt-table 's1 'entered) ,(rvt-token-and-rec)
    (li t0 ,+rvt-stop-flag+) (ld t1 0 t0) (fence)
    (beqz t1 no-park) (beq t1 s2 no-park)
    ,(rvt-r0-snapshot) (jal ra park) ,(rvt-refresh 'fits)
    no-park (bnez s9 entered)
    ,(rvt-region 't3 't4) (ld s9 #x38 t3) (srai s9 s9 1)
    fits (ld t0 ,+rvt-size-off+ sp) (add t0 t0 s8) (bltu t0 s9 early-return)
    entered
    ,(rvt-slice-refill)))

(defun rvt-conc-code ()
  "The collector's concurrency words (net/hosted-actors.lisp): collections running now, times
   two were seen at once, a spin budget for a test that wants them to meet, and meetings."
  '((li t0 #x10000EE0) (li t3 1) (amoadd t1 t3 t0) (beqz.s t1 conc-alone)
    (addi t4 t0 8) (amoadd zero t3 t4)
    conc-alone (ld t4 16 t0) (beqz.s t4 conc-done)
    conc-spin (ld t1 0 t0) (li t5 2) (bgeu.s t1 t5 conc-met) (addi t4 t4 -1) (bnez.s t4 conc-spin)
    (j conc-done)
    conc-met (addi t4 t0 24) (amoadd zero t3 t4)
    conc-done))

(defun rvt-collector-begin ()
  "Region 0 with threads armed: take the stop flag, wait until every other thread is parked or
   safe, and arm the lock arena's evacuation unless somebody holds the runtime lock."
  `((sd zero ,+rvt-mode-off+ sp)
    ,(rvt-table 's1 'begun)
    (ld t0 ,+rvt-region-off+ sp) (li t1 ,+rvt-region-0+) (bne t0 t1 begun)
    ,(rvt-token-and-rec)
    acquire (li t0 ,+rvt-stop-flag+) (lr t1 t0) (bnez.s t1 busy) (sc t3 s2 t0) (bnez.s t3 acquire)
    (j acquired)
    busy (jal ra park) (j acquire)
    acquired (fence)
    (li t0 1) (sd t0 ,+rvt-mode-off+ sp) (sd s1 ,+rvt-table-off+ sp) (sd s2 ,+rvt-token-off+ sp)
    (li s4 0)
    each (li t0 16) (bgeu s4 t0 stopped)
    (slli s5 s4 7) (add s5 s5 s1) (addi s5 s5 #x100) (addi s4 s4 1)
    (slli t0 s4 1) (beq t0 s2 each)
    wait (ld t0 #x68 s5) (fence) (li t1 3) (bne t0 t1 each)
    ;; asleep until it stops: say so, look again, and wait on the word that says it
    (addi t6 s1 #xC0) (li t2 1) (sd t2 0 t6) (fence)
    (ld t0 #x68 s5) (bne t0 t1 each)
    ,(rvt-count #xD0) ,(rvt-futex-wait 't6 't2 10000000)
    (li t3 -110) (bne a0 t3 wait) (ld t0 #x68 s5) (beq t0 t1 wait)
    ,(rvt-count #xD8) (j wait)
    stopped (sd zero #xC0 s1)
    (sd zero #x88 s1)
    (li t0 #x10000DC0) (lwu t0 0 t0) (bnez t0 begun)
    (ld t0 #x58 s1) (beqz t0 begun) (li t1 #xBC00) (add t0 t0 t1)
    (ld t1 0 t0) (ld t3 8 t0) (beqz t1 begun) (bgeu t1 t3 begun)
    (sd t1 #x80 s1) (sd t3 #x88 s1)
    begun))

(defun rvt-extra-roots ()
  "A stop-the-world collection's: every other thread's stack and window, the carved regions up to
   their parked frontiers, and the lock arena when it is not being evacuated."
  `((ld t0 ,+rvt-mode-off+ sp) (beqz t0 extra-done)
    (sd zero ,+rvt-index-off+ sp)
    each-thread (ld t0 ,+rvt-index-off+ sp) (li t1 16) (bgeu t0 t1 regions)
    (slli t3 t0 7) (ld t4 ,+rvt-table-off+ sp) (add t3 t3 t4) (addi t3 t3 #x100)
    (addi t0 t0 1) (sd t0 ,+rvt-index-off+ sp)
    (slli t0 t0 1) (ld t1 ,+rvt-token-off+ sp) (beq t0 t1 each-thread)
    ;; RUNNING too: one that wakes now says so before it looks at the flag (translate-x64,
    ;; EMIT-X64-STW-EXTRA-ROOTS); no stack published: a thread being born
    (ld t0 #x68 t3) (beqz t0 each-thread) (ld t2 #x70 t3) (beqz t2 each-thread)
    (ld s11 #x78 t3) (ld s9 #x38 t3)
    ,(rvt-scan-range 't2 's11 8)
    (jal gp window) (j each-thread)
    regions (sd zero ,+rvt-index-off+ sp)
    each-region (ld t0 ,+rvt-index-off+ sp) (ld t4 ,+rvt-table-off+ sp) (ld t1 #x60 t4)
    (bgeu t0 t1 regions-done)
    (ld t3 #x58 t4) (li t5 #xA000) (add t3 t3 t5) (slli t5 t0 6) (add t3 t3 t5)
    (addi t0 t0 1) (sd t0 ,+rvt-index-off+ sp)
    (ld a5 0 t3) (srai a5 a5 1) (beqz a5 each-region)
    (ld t1 #x30 t3) (srai t1 t1 1) (sd t1 ,+rvt-bound-off+ sp)
    ,(rvt-walk :frame) (j each-region)
    regions-done
    (bnez s8 extra-done)
    (ld t4 ,+rvt-table-off+ sp) (ld t3 #x58 t4) (beqz t3 extra-done)
    (li t5 #xBC00) (add t3 t3 t5) (ld a5 0 t3) (beqz a5 extra-done)
    (ld t1 8 t3) (sd t1 ,+rvt-bound-off+ sp)
    ,(rvt-walk :frame)
    extra-done))

(defun rvt-window-code ()
  "WINDOW (link: gp): the roots of the window whose delta is s9 -- a worker's block (the main
   thread's is the low block), its live handler frames past the block, its dynamic bindings."
  `(window
    (li a6 #x10000000) (add a6 a6 s9)
    (beqz s9 window-frames)
    (li s11 #x11000) (add s11 s11 a6) ,(rvt-scan-range 'a6 's11 8)
    window-frames
    (li t0 #x10000) (add t0 t0 a6) (ld t3 0 t0) (addi t3 t3 ,(- *rv-hstack-max-depth*))
    (bge zero t3 window-bindings)
    (li t0 #x5600) (add t0 t0 a6) (ld t2 0 t0) (beqz t2 window-bindings)
    (slli t4 t3 6) (slli t5 t3 5) (add s11 t2 t4) (add s11 s11 t5)
    ,(rvt-scan-range 't2 's11 8)
    window-bindings
    (bnez s9 window-has)
    (li t0 #x10000D60) (ld t0 0 t0) (andi t0 t0 -256) (beqz t0 window-out)
    (li a6 #x10000000) (add a6 a6 t0)
    window-has
    (li t0 #xC50) (add t0 t0 a6)
    (ld t3 8 t0) (srai t3 t3 1) (bge zero t3 window-out)
    (ld t2 16 t0) (srai t2 t2 1) (bnez.s t2 window-ext) (addi t2 t0 32)
    window-ext
    (slli t3 t3 4) (add s11 t2 t3) (addi t2 t2 8)
    ,(rvt-scan-range 't2 's11 16)
    window-out (jr gp)))

(defun rvt-scan-code ()
  "SCAN (link: ra): forward the word at a0 if it is a cons or object pointer into from-space (or
   the evacuated arena) whose bitmap says one starts there."
  `(scan
    (ld t0 0 a0) (andi t3 t0 7) (li t4 1) (bne.s t3 t4 scan-ret)
    (andi t4 t0 -16) (andi t2 t0 15)
    (bltu.s t4 s1 scan-arena) (mv t1 s2) (bltu.s t4 s2 scan-in)
    scan-arena
    (bltu.s t4 s6 scan-ret) (bgeu.s t4 s8 scan-ret) (mv t1 s8)
    scan-in
    (li t3 1) (beq.s t2 t3 scan-cons-bit)
    ,(rvt-bit :start :test 't4 't3 't5 't6) (j scan-bit)
    scan-cons-bit ,(rvt-bit :cons :test 't4 't3 't5 't6)
    scan-bit (beqz.s t3 scan-ret)
    ;; forwarded: the nibble, and a copy made this collection (a car can be any raw word)
    (ld t5 0 t4) (andi t6 t5 15) (li t3 15) (bne.s t6 t3 scan-copy)
    (andi t6 t5 -16) (bltu.s t6 s3 scan-copy) (bgeu.s t6 s5 scan-copy)
    (or t6 t6 t2) (sd t6 0 a0)
    scan-ret (jr ra)
    scan-copy
    (li t3 1) (beq.s t2 t3 scan-cons)
    (srli a1 t5 8) (andi a2 t5 255) ,(rvt-size 'a2 'a1 'a1)
    ;; not inside from-space, whole: not an object
    (add t3 t4 a1) (bltu.s t1 t3 scan-ret) (bltu.s t3 t4 scan-ret)
    (add t0 s5 a1) (bltu s4 t0 overflow)
    (mv a2 t4) (mv t6 s5)
    scan-copy-loop (bgeu.s a2 t3 scan-copied)
    (ld t5 0 a2) (sd t5 0 t6) (ld t5 8 a2) (sd t5 8 t6) (addi a2 a2 16) (addi t6 t6 16) (j scan-copy-loop)
    scan-copied
    ,(rvt-bit :start :set 's5 't3 't5 't6)
    (j scan-done)
    scan-cons
    (addi t0 s5 16) (bltu s4 t0 overflow)
    (sd t5 0 s5) (ld t5 8 t4) (sd t5 8 s5)
    ,(rvt-bit :cons :set 's5 't3 't5 't6)
    scan-done
    (ori t5 s5 15) (sd t5 0 t4) (or t5 s5 t2) (sd t5 0 a0) (mv s5 t0) (jr ra)
    overflow
    ,(rvt-fatal (format nil "~%Modus: collector to-space overflow~%") 137)))

(defun rvt-release ()
  "End of a stop-the-world collection: the evacuated arena is empty again, region 0's block has
   the new frontier and limit (t2) for a thread that has it active, and the world runs."
  `((ld t1 ,+rvt-mode-off+ sp) (beqz t1 released)
    (ld s1 ,+rvt-table-off+ sp)
    (beqz s8 arena-done)
    ,(rvt-clear-bitmaps 's6 's8)
    (mv t4 s6) ,(rvt-zero 't4 's8)
    (ld t3 #x58 s1) (li t4 #xB800) (add t3 t3 t4)
    (sd s6 #x408 t3) (li t4 16)
    slices (sd zero #x30 t3) (sd zero #x38 t3) (addi t3 t3 #x40) (addi t4 t4 -1) (bnez.s t4 slices)
    (sd zero #x88 s1)
    arena-done
    (li t0 ,+rvt-region-0+) (slli t4 s5 1) (sd t4 #x30 t0) (slli t4 t2 1) (sd t4 #x38 t0)
    ,(rvt-r0-snapshot)
    (li t0 ,+rvt-stop-flag+) (fence) (sd zero 0 t0) (fence)
    (ld t4 #xC8 s1) (beqz t4 released)
    (mv a0 t0) (li a1 129) (li a2 #x7FFFFFFF) (li a3 0) (li a7 98) (ecall)
    released))

(defun rvt-collector-code ()
  "THE COLLECTOR (link: t1; t2 = the end the allocation wants, s8 + its size)."
  `(collector
    (addi sp sp ,(- +rvt-frame+)) ,(rvt-save-regs 'sd)
    (sub t0 t2 s8) (sd t0 ,+rvt-size-off+ sp)
    ,(rvt-stw-entry-code)
    ;; a fault from here on is one inside a collection
    (win t0 #x10005628) (li t1 1) (sd t1 0 t0)
    ,(rvt-conc-code)
    ,(rvt-region 't0 't1) (sd t0 ,+rvt-region-off+ sp)
    ,(rvt-collector-begin)
    ;; test only (test/fault-in-gc.lisp): fault here, once
    (win t0 #x10005630) (ld t1 0 t0) (beqz t1 no-test-fault) (sd zero 0 t0) (li t0 8) (ld t0 0 t0)
    no-test-fault
    ;; ---- geometry ----
    (li s6 0) (li s8 0) (ld t0 ,+rvt-region-off+ sp)
    (ld s1 0 t0) (srai s1 s1 1) (ld s3 8 t0) (srai s3 s3 1) (ld t3 16 t0) (srai t3 t3 1)
    (add s2 s1 t3) (add s4 s3 t3) (mv s5 s3)
    (ld s11 #x18 t0) (srai s11 s11 1)
    (ld t1 ,+rvt-mode-off+ sp) (beqz t1 geometry)
    ;; this thread's own stack top: a worker collecting region 0 is not on region 0's stack
    (ld t3 ,+rvt-table-off+ sp) (ld t4 ,+rvt-token-off+ sp) (addi t4 t4 -2) (slli t4 t4 6)
    (add t4 t4 t3) (ld s11 #x178 t4)
    (ld t4 #x88 t3) (beqz t4 geometry) (mv s8 t4) (ld s6 #x80 t3)
    geometry
    ;; ---- this thread's stack: from SP, or a parked region's saved SP (capped) ----
    (ld t2 #x28 t0) (srai t2 t2 1) (bnez t2 stack-parked) (mv t2 sp) (j stack-low)
    stack-parked (sub t3 s11 t2) (li t4 ,+gc-max-parked-window+) (bgeu t4 t3 stack-low) (mv t2 s11)
    stack-low ,(rvt-scan-range 't2 's11 8)
    ;; ---- the low block: the process's roots, and the main thread's window ----
    (beqz tp low-block) (ld t0 ,+rvt-mode-off+ sp) (beqz t0 low-done)
    low-block (li t2 #x10000000) (li s11 ,+rvt-low-roots-end+) ,(rvt-scan-range 't2 's11 8)
    low-done
    (mv s9 tp) (jal gp window)
    ,(rvt-extra-roots)
    ;; ---- Cheney ----
    (mv a5 s3) ,(rvt-walk :free)
    ;; ---- the old space is empty: its bits go, the spaces swap ----
    ,(rvt-clear-bitmaps 's1 's2)
    (ld t0 ,+rvt-region-off+ sp)
    (slli t1 s3 1) (sd t1 0 t0) (slli t1 s1 1) (sd t1 8 t0)
    (ld t1 #x20 t0) (addi t1 t1 2) (sd t1 #x20 t0)
    ;; the limit stops min(16 MB, size/16) short: an allocation is not always checked by size
    (sub t2 s4 s3) (srli t2 t2 4) (li t3 #x1000000) (bgeu t3 t2 headroom) (mv t2 t3)
    headroom (sub t2 s4 t2)
    (ld t0 ,+rvt-size-off+ sp) (add t0 t0 s5) (bgeu t0 t2 exhausted)
    (sd s5 ,(rvt-slot 's8) sp) (sd t2 ,(rvt-slot 's9) sp)
    (win t0 #x10005628) (sd zero 0 t0)
    ,(rvt-release)
    (li t0 #x10000EE0) (li t1 -1) (amoadd zero t1 t0)
    (j restore)
    early-return (sd s8 ,(rvt-slot 's8) sp) (sd s9 ,(rvt-slot 's9) sp)
    restore ,(rvt-save-regs 'ld) (addi sp sp ,+rvt-frame+) (jr t1)
    exhausted
    ,(rvt-fatal (format nil "~%Modus: heap exhausted -- the live data does not fit the heap after a full collection~%") 137)
    ;; PARK (link: ra; s1 table, s3 record): stopped until the flag clears.  Every mutator
    ;; register is in the frame above SP.
    ;; RUNNING, then the flag once more: another collector may have taken it since, and
    ;; counted this thread as parked.
    park ,(rvt-publish 1 0)
    park-wait ,(rvt-wake-collector) ,(rvt-wait-release)
    (li t4 3) (sd t4 #x68 s3) (fence)
    (li t0 ,+rvt-stop-flag+) (ld t1 0 t0) (fence) (beqz t1 park-out)
    (li t4 1) (fence) (sd t4 #x68 s3) (j park-wait)
    park-out (jr ra)))

(defparameter +rvt-routine-names+ '(collector guard clamp safepoint safe-enter safe-leave))

(defun rv-emit-thread-routines (buf)
  "Emit every routine at BUF's position; returns their offsets in BUF, in the order of
   +RVT-ROUTINE-NAMES+."
  (let ((labels (rvt-assemble buf (list (rvt-guard-code) (rvt-poll-code) (rvt-safe-code)
                                        (rvt-collector-code) (rvt-window-code) (rvt-scan-code)))))
    (mapcar (lambda (n) (gethash n labels)) +rvt-routine-names+)))

;;; ------------------------------------------------------------------
;;; Traps only image code has
;;; ------------------------------------------------------------------

(defun rvt-report (where suffix status)
  "One line on stderr about this thread's recorded fault, then exit_group(STATUS).  s2 = the end
   of the line so far, in a buffer at SP; s3 = the number DEC and HEX print."
  (labels ((lit (text)
             (rvt-with-labels (top)
               `((text t5 ,text) (li t6 ,(length text))
                 ,top (lbu t4 0 t5) (sb t4 0 s2) (addi t5 t5 1) (addi s2 s2 1) (addi t6 t6 -1)
                 (bnez.s t6 ,top))))
           (dec ()
             (rvt-with-labels (digits copy)
               `((li t3 10) (addi t5 sp 500) (mv t6 t5)
                 ,digits (remu t4 s3 t3) (divu s3 s3 t3) (addi t4 t4 48) (addi t5 t5 -1) (sb t4 0 t5)
                 (bnez.s s3 ,digits)
                 ,copy (lbu t4 0 t5) (sb t4 0 s2) (addi t5 t5 1) (addi s2 s2 1) (bltu.s t5 t6 ,copy))))
           (hex ()
             (rvt-with-labels (top show digit next)
               `(,(lit "#x") (li t3 60) (li t5 0)
                 ,top (srl t4 s3 t3) (andi t4 t4 15)
                 (bnez.s t5 ,show) (bnez.s t4 ,show) (bnez.s t3 ,next)
                 ,show (li t5 1) (li t6 10) (bltu.s t4 t6 ,digit) (addi t4 t4 7)
                 ,digit (addi t4 t4 48) (sb t4 0 s2) (addi s2 s2 1)
                 ,next (addi t3 t3 -4) (bge t3 zero ,top))))
           (record (off) `((win s3 #x10005610) (ld s3 ,off s3))))
    (rvt-with-labels (what worker anon who)
      `((addi sp sp -512) (mv s2 sp)
        ,(lit (format nil "~%modus: "))
        ,@(mapcar (lambda (k)
                    (rvt-with-labels (next)
                      `(,(record 0) (li t3 ,(car k)) (bne s3 t3 ,next) ,(lit (cdr k)) (j ,what) ,next)))
                  '((#x0B0B . "stack exhausted (the control stack overflowed)")
                    (#x0F0F . "handler-frame stack exhausted")
                    (11 . "memory fault (SIGSEGV)") (7 . "bus error (SIGBUS)")
                    (8 . "arithmetic fault (SIGFPE)") (4 . "illegal instruction (SIGILL)")))
        ,(lit "hardware fault (signal ") ,(record 0) ,(dec) ,(lit ")")
        ,what ,(lit (format nil " ~A on " where))
        (bnez tp ,worker) ,(lit "the main thread") (j ,who)
        ;; the slot whose window block this is (net/hosted-sync.lisp %THR-TLS-BLOCK)
        ,worker (li s3 #x10000000) (add s3 s3 tp) (li t3 #x10000DA8) (ld t3 0 t3) (sub s3 s3 t3)
        (li t3 #x94000) (sub s3 s3 t3) (li t3 #x11000) (divu s3 s3 t3) (li t3 16) (bgeu s3 t3 ,anon)
        ,(lit "worker ") ,(dec) (j ,who)
        ,anon ,(lit "a worker thread")
        ,who ,(lit " (tid ") (li a7 178) (ecall) (mv s3 a0) ,(dec)
        ,(lit "): address ") ,(record 8) ,(hex) ,(lit ", pc ") ,(record 16) ,(hex)
        ,(lit (format nil "; ~A~%" suffix))
        (li a0 2) (mv a1 sp) (sub a2 s2 sp) (li a7 64) (ecall)
        (li a0 ,status) (li a7 94) (ecall)))))

(defun rvt-emit-install-signal-handlers (buf)
  "#x0520, with threads.  The stub records the fault in THIS thread's window (code, address, pc),
   calls one at the end of the stack a stack overflow (#x0B0B), stops the process for one inside
   a collection, and otherwise unwinds to the armed handler-case -- or, with none, says what
   happened and exits 70.  It runs on the thread's alternate stack (SA_ONSTACK): the main
   thread's is mapped here, a worker's by %THR-TRAMPOLINE."
  (rvt-assemble buf
   `((j install)
     stub
     (win t3 #x10005610) (slli a0 a0 32) (srli a0 a0 32) (sd a0 0 t3)
     (ld t0 16 a1) (sd t0 8 t3)                     ; si_addr
     (ld t1 176 a2) (sd t1 16 t3)                   ; the interrupted pc
     (ld t1 192 a2)                                 ; and sp
     (sub t0 t0 t1) (li t4 #x10000) (add t0 t0 t4) (li t4 #x20000) (bgeu t0 t4 recorded)
     (li t4 #x0B0B) (sd t4 0 t3)
     recorded
     (win t4 #x10005628) (ld t4 0 t4) (beqz t4 not-in-gc)
     ,(rvt-report "inside a garbage collection"
                  "the heap is half-copied and cannot be trusted; stopping." 71)
     not-in-gc
     ;; unblock SEGV/BUS/FPE/ILL: this never returns through sigreturn
     (addi sp sp -16) (li t0 #x4C8) (sd t0 0 sp)
     (li a0 1) (mv a1 sp) (li a2 0) (li a3 8) (li a7 135) (ecall) (addi sp sp 16)
     (win t0 ,*rv-jmpbuf-addr*) (ld t0 0 t0) (bnez t0 armed)
     ,(rvt-report "with no handler armed" "stopping." 70)
     armed
     (li t0 #x10000CA0) (li t1 1) (amoadd zero t1 t0)   ; recovered faults (%HC-FAULT-FIXUP)
     ,(lambda (b) (rv-emit-longjmp-to-armed b (lambda () (rv-emit-u32 b 0))))
     install
     (addi sp sp -96) (sd a0 32 sp) (sd a1 40 sp) (sd a2 48 sp) (sd a3 56 sp) (sd a4 64 sp)
     (sd a5 72 sp) (sd a7 80 sp)
     (la t1 stub)
     (sd t1 0 sp) (li t1 #x48000004) (sd t1 8 sp) (sd zero 16 sp)
     ,@(loop for sig in '(11 7 8 4)
             collect `((li a0 ,sig) (mv a1 sp) (li a2 0) (li a3 8) (li a7 134) (ecall)))
     (li a0 0) (li a1 #x10000) (li a2 3) (li a3 #x22) (li a4 -1) (li a5 0) (li a7 222) (ecall)
     (blt a0 zero no-stack)
     (sd a0 0 sp) (sd zero 8 sp) (li t0 #x10000) (sd t0 16 sp)
     (mv a0 sp) (li a1 0) (li a7 132) (ecall)       ; sigaltstack
     no-stack
     (ld a0 32 sp) (ld a1 40 sp) (ld a2 48 sp) (ld a3 56 sp) (ld a4 64 sp) (ld a5 72 sp)
     (ld a7 80 sp) (addi sp sp 96))))
