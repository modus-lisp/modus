;;;; translate-68k-inplace.lisp -- hosted 68k's IN-PLACE collector (*68K-INPLACE-GC*)
;;;;
;;;; HOST ONLY, as translate-i386-inplace.lisp: the build emits the collector once, with the
;;;; image's shared routines.  The allocators are in translate-68k.lisp.
;;;;
;;;; translate-ppc.lisp's design, whose header says how it works: one undivided heap; allocation
;;;; in GAPS, each exactly sized; marking in bit #x80 of the kind byte, a lazy sweep from a
;;;; cursor, big requests off the top of a run ahead of it, a bounded mark stack whose overflow
;;;; is deferred (#x40), and sliding compaction (#x20, a table of one address per 512 bytes in
;;;; the mark stack's memory) when no run fits or on request.  The same words, at
;;;; +68K-IGC-BLOCK+, and i386's few more.
;;;;
;;;;   THROUGHOUT: a6 the words, a2 VA, a3 VL, d4 the heap's start, d5 its size, d6 the kind
;;;;     bias: address A's kind byte is at (A >> 4) + d6.
;;;;   MARKING: a5 the mark stack pointer, a4/d7 the slots being scanned, d0 the value, a1/d1/a0
;;;;     the address, kind and kind byte of what CHECK found.  The stack's first word is 0:
;;;;     popping it ends the scan.
;;;;   A RANGE OF ROOTS: cursor RCUR, end REND; the slot's address goes to the callee in a4.
;;;;   COMPACTION: a4/d7 the slots being fixed, a5 the kind bytes' cursor.
;;;;
;;;; Roots are the copying collector's: the stack from the saved registers, the whole low block
;;;; (every fixed-address root is in it) and the handler frames in the extension.

(in-package :modus.mvm)

(defconstant +68k-igc-want+   12)       ; the bytes this call is for
(defconstant +68k-igc-need+   13)       ; the bytes the finder is to find
(defconstant +68k-igc-frame+  14)       ; a7 at the saved registers
(defconstant +68k-igc-rcur+   15)       ; a range of roots, or of kind bytes
(defconstant +68k-igc-rend+   16)
(defconstant +68k-igc-forced+ 18)

;;; ------------------------------------------------------------------
;;; The assembler
;;; ------------------------------------------------------------------
;;; An instruction is (OP SRC DST), Motorola's order: (CMP.L S D) then BCS is D < S.  A register is
;;; its name, a number an immediate, (@ AN [DISP [DN]]), (@+ AN), (-@ AN) and (ABS N) are memory.  A
;;; symbol alone is a label; a list of instructions is spliced; NIL is nothing.

(defvar *m6a-buf*)
(defvar *m6a-labels*)

(defparameter *m6a-regs*
  '((d0 . 0) (d1 . 1) (d2 . 2) (d3 . 3) (d4 . 4) (d5 . 5) (d6 . 6) (d7 . 7)
    (a0 . 8) (a1 . 9) (a2 . 10) (a3 . 11) (a4 . 12) (a5 . 13) (a6 . 14) (a7 . 15)))
(defparameter *m6a-bcc* `((bhi . 2) (bls . 3) (bcc . 4) (bcs . 5) (bne . 6) (beq . 7) (bpl . 10) (bmi . 11)))
(defparameter *m6a-ops* '(move lea add sub cmp and or lsr lsl tst clr btst mulu bra bsr rts))
;;; op -> (register form, immediate form)
(defparameter *m6a-alu* '((or #x8000 #x0000) (and #xC000 #x0200) (sub #x9000 #x0400)
                          (add #xD000 #x0600) (cmp #xB000 #x0C00)))

(defun m6a-w (x) (m68k-emit-word *m6a-buf* (logand x #xFFFF)))
(defun m6a-l (x) (m6a-w (ash x -16)) (m6a-w x))
(defun m6a-label (name)
  (or (gethash name *m6a-labels*) (setf (gethash name *m6a-labels*) (mvm-make-label))))
(defun m6a-reg (x) (or (cdr (assoc x *m6a-regs*)) (error "68k in-place: no register ~S" x)))

(defun m6a-ea (x bytep)
  "The six bits of operand X, and a function that emits its extension words."
  (cond ((integerp x) (values #o74 (lambda () (if bytep (m6a-w (logand x #xFF)) (m6a-l x)))))
        ((symbolp x) (values (m6a-reg x) (lambda ())))
        ((eq (car x) 'abs) (values #o71 (lambda () (m6a-l (second x)))))
        (t (let ((n (- (m6a-reg (second x)) 8)) (disp (or (third x) 0)))
             (assert (<= 0 n 7))
             (ecase (car x)
               (@+ (values (+ #o30 n) (lambda ())))
               (-@ (values (+ #o40 n) (lambda ())))
               (@ (cond ((fourth x)
                         (assert (<= -128 disp 127))
                         (values (+ #o60 n) (lambda () (m6a-w (logior (ash (m6a-reg (fourth x)) 12) #x800
                                                                      (logand disp #xFF))))))
                        ((= disp 0) (values (+ #o20 n) (lambda ())))
                        (t (assert (<= -32768 disp 32767))
                           (values (+ #o50 n) (lambda () (m6a-w disp)))))))))))

(defun m6a-ins (name &optional a b)
  (let* ((s (symbol-name name)) (dot (position #\. s)) (bytep (and dot (string= ".B" (subseq s dot))))
         (op (if dot (find (subseq s 0 dot) *m6a-ops* :key #'symbol-name :test #'string=) name))
         (cc (cdr (assoc op *m6a-bcc*))) (alu (cdr (assoc op *m6a-alu*))) (size (if bytep 0 #x80)))
    (flet ((unary (base x) (multiple-value-bind (ea ext) (m6a-ea x bytep) (m6a-w (+ base ea)) (funcall ext)))
           (an-p (x) (and (symbolp x) (>= (m6a-reg x) 8)))
           (dn-p (x) (and (symbolp x) (< (m6a-reg x) 8))))
      (cond
        (cc (m68k-emit-bcc-word *m6a-buf* cc (m6a-label a)))
        (alu
         (cond ((and (integerp a) (member op '(add sub)) (<= 1 a 8))
                (unary (logior #x5000 (ash (logand a 7) 9) (if (eq op 'sub) #x100 0) size) b))
               ((an-p b)
                (assert (not (member op '(and or))))
                (unary (logior (first alu) (ash (- (m6a-reg b) 8) 9) #x1C0) a))
               ((integerp a)
                (multiple-value-bind (ea ext) (m6a-ea b bytep)
                  (m6a-w (+ (second alu) size ea)) (if bytep (m6a-w (logand a #xFF)) (m6a-l a)) (funcall ext)))
               ((dn-p b) (assert (not (and bytep (an-p a))))
                (unary (logior (first alu) (ash (m6a-reg b) 9) size) a))
               (t (assert (and (dn-p a) (not (eq op 'cmp))))
                  (unary (logior (first alu) (ash (m6a-reg a) 9) #x100 size) b))))
        (t (ecase op
             (move (if (and (integerp a) (dn-p b) (<= -128 a 127))
                       (m6a-w (logior #x7000 (ash (m6a-reg b) 9) (logand a #xFF)))        ; MOVEQ
                       (multiple-value-bind (sea sext) (m6a-ea a bytep)
                         (multiple-value-bind (dea dext) (m6a-ea b bytep)
                           (m6a-w (logior (if bytep #x1000 #x2000) (ash (logand dea 7) 9)
                                          (ash (ash dea -3) 6) sea))
                           (funcall sext) (funcall dext)))))
             (lea (unary (logior #x41C0 (ash (- (m6a-reg b) 8) 9)) a))
             ((lsr lsl) (assert (dn-p b))
              (let ((left (if (eq op 'lsl) #x100 0)))
                (m6a-w (if (integerp a)
                           (progn (assert (<= 1 a 8)) (logior #xE088 left (ash (logand a 7) 9) (m6a-reg b)))
                           (logior #xE0A8 left (ash (m6a-reg a) 9) (m6a-reg b))))))
             (tst (assert (not (an-p a))) (unary (+ #x4A00 size) a))
             (clr (unary (+ #x4200 size) a))
             (btst (m6a-w (logior #x0800 (m6a-reg b))) (m6a-w a))
             (mulu (m6a-w #x4C3C) (m6a-w (ash (m6a-reg b) 12)) (m6a-l a))                 ; MULU.L #imm,Dn
             (bra (m68k-emit-bra *m6a-buf* (m6a-label a)))
             (bsr (m68k-emit-bsr *m6a-buf* (m6a-label a)))
             (rts (m68k-emit-rts *m6a-buf*))))))))

(defun m6a-op-p (s)
  (or (assoc s *m6a-bcc*) (member s *m6a-ops*) (position #\. (symbol-name s))))

(defun m6a-asm (x)
  (cond ((null x))
        ((functionp x) (funcall x *m6a-buf*))
        ((symbolp x) (m68k-emit-label *m6a-buf* (m6a-label x)))
        ((and (car x) (symbolp (car x)) (m6a-op-p (car x))) (apply #'m6a-ins x))
        (t (mapc #'m6a-asm x))))

(defmacro m6a-with-labels (names &body body)
  `(let ,(mapcar (lambda (n) `(,n (gensym ,(symbol-name n)))) names) ,@body))

;;; ------------------------------------------------------------------
;;; Pieces
;;; ------------------------------------------------------------------

(defun m6g@ (i) `(@ a6 ,(* 4 i)))
(defun m6g-meta (offset) `(abs ,(+ (conv-real +68k-gc-meta+) offset)))
(defun m6g-put (x &rest is) (mapcar (lambda (i) `(move.l ,x ,(m6g@ i))) is))

(defun m6g-kind-pointer (d &optional a) ; an address in D -> its kind byte's, in A too
  `((lsr.l 4 ,d) (add.l d6 ,d) ,(and a `(move.l ,d ,a))))
(defun m6g-granule (d)                  ; and back
  `((sub.l d6 ,d) (lsl.l 4 ,d)))

(defun m6g-object-size (dst header)
  "DST = the bytes of the object whose header is in HEADER: the header word, then COUNT bytes
   (#x11, the narrow string #x13) or COUNT words (all others)."
  (m6a-with-labels (bytes)
    `((move.l ,header ,dst) (lsr.l 8 ,dst)
      (cmp.b #x11 ,header) (beq ,bytes) (cmp.b #x13 ,header) (beq ,bytes)
      (lsl.l 2 ,dst)
      ,bytes (add.l 19 ,dst) (and.l -16 ,dst))))

(defun m6g-leaf (h target)
  "To TARGET if the header in H is a leaf's."
  (assert (equal *68k-gc-leaf-subtags* '(#x10 #x11 #x12 #x13 #x14 #x16 #x60 #x64 #x65 #x66)))
  (m6a-with-labels (no hi)
    `((cmp.b #x17 ,h) (bcc ,hi) (cmp.b #x10 ,h) (bcs ,no) (cmp.b #x15 ,h) (bne ,target) (bra ,no)
      ,hi (cmp.b #x60 ,h) (bcs ,no) (beq ,target) (cmp.b #x64 ,h) (bcs ,no) (cmp.b #x66 ,h) (bls ,target)
      ,no)))

(defun m6g-pointer-p (d temp no)        ; is D tagged 1 or 9?  or to NO
  `((move.l ,d ,temp) (sub.b 1 ,temp) (and.b 7 ,temp) (bne ,no)))

(defun m6g-check (fail)
  "D0 names an unmarked start of its own tag's kind -> a1 its address, d1 the kind, a0 the kind
   byte's address; or to FAIL.  Clobbers d2."
  (m6a-with-labels (cons ok)
    `(,(m6g-pointer-p 'd0 'd1 fail)
      (move.l -16 d2) (and.l d0 d2) (move.l d2 a1)
      (move.l d2 d1) (sub.l d4 d1) (cmp.l d5 d1) (bcc ,fail)
      ,(m6g-kind-pointer 'd2 'a0) (move.b (@ a0) d1)
      (btst 3 d0) (beq ,cons)
      (cmp.b 1 d1) (bne ,fail) (bra ,ok)
      ,cons (cmp.b 2 d1) (bne ,fail)
      ,ok)))

(defun m6g-mark () '(or.b #x80 (@ a0)))
(defun m6g-defer () `((or.b #xC0 (@ a0)) ,(m6g-put 1 +68k-igc-deferred+)))

(defun m6g-range (f)
  "For each word of [RCUR, REND): F with a4 its address."
  (m6a-with-labels (top out)
    `(,top (move.l ,(m6g@ +68k-igc-rcur+) a4) (cmp.l ,(m6g@ +68k-igc-rend+) a4) (bcc ,out)
      (bsr ,f) (add.l 4 ,(m6g@ +68k-igc-rcur+)) (bra ,top) ,out)))

(defun m6g-roots (f)
  "F on every root ONCE: compaction would move a pointer fixed twice twice."
  (m6a-with-labels (none)
    `(;; the stack, the saved registers first
      (move.l ,(m6g@ +68k-igc-frame+) ,(m6g@ +68k-igc-rcur+))
      (move.l ,(m6g-meta #x18) ,(m6g@ +68k-igc-rend+))
      ,(m6g-range f)
      ;; the low block.  This collector's own words in it are multiples of 4, or 1 and 2
      ,(m6g-put (conv-real #x10000000) +68k-igc-rcur+)
      ;; hosted, not the file code's pages (cstr, I/O, directory): bytes, and four of them can
      ;; name an object, which was kept, and moved -- the bytes rewritten
      ,@(when *68k-linux-mode*
          `(,(m6g-put #x10001000 +68k-igc-rend+) ,(m6g-range f) ,(m6g-put #x10004000 +68k-igc-rcur+)))
      ,(m6g-put 'd4 +68k-igc-rend+)
      ,(m6g-range f)
      ;; the live handler frames in the extension, 32 bytes each
      (move.l (abs ,(m68k-hdepth-addr)) d0) (cmp.l ,*68k-hstack-max-depth* d0) (bls ,none)
      (sub.l ,*68k-hstack-max-depth* d0)
      (move.l (abs ,(conv-real +68k-hstack-ext-addr+)) d1) (beq ,none)
      ,(m6g-put 'd1 +68k-igc-rcur+) (lsl.l 5 d0) (add.l d1 d0) ,(m6g-put 'd0 +68k-igc-rend+)
      ,(m6g-range f)
      ,none)))

(defun m6g-next-marked (r over)
  "R, a kind byte's address, to the next marked one, D0 = that byte; or to OVER at the end.
   Clobbers d1."
  (m6a-with-labels (top byte hit)
    `(,top (cmp.l ,(m6g@ +68k-igc-ms-base+) ,r) (bcc ,over) (move.l ,r d1) (and.b 3 d1) (bne ,byte)
      (move.l (@ ,r) d1) (and.l #x80808080 d1) (bne ,byte) (add.l 4 ,r) (bra ,top)
      ,byte (move.b (@ ,r) d0) (bmi ,hit) (add.l 1 ,r) (bra ,top)
      ,hit)))

(defun m6g-finder (entry destructive)
  "From d0: the next run of NEED bytes or more -> a1 and d1 its start (0 none; the flags say so),
   d0 its end.  DESTRUCTIVE sweeps as it goes.  Clobbers d2, a0, a4."
  (m6a-with-labels (top run cons none rl byte rend)
    `(,entry (move.l ,(m6g@ +68k-igc-ms-base+) a4)
      ,top (move.l d0 d1) (sub.l d4 d1) (cmp.l d5 d1) (bcc ,none)
      (move.l d0 d1) ,(m6g-kind-pointer 'd1 'a0)
      (move.b (@ a0) d1) (bpl ,run)
      (and.b 3 d1) ,(and destructive '(move.b d1 (@ a0)))
      (cmp.b 2 d1) (beq ,cons)
      (move.l d0 a1) (move.l (@ a1) d1) ,(m6g-object-size 'd2 'd1) (add.l d2 d0) (bra ,top)
      ,cons (add.l 16 d0) (bra ,top)
      ,run (move.l d0 a1)
      ,rl (cmp.l a4 a0) (bcc ,rend) (move.l a0 d1) (and.b 3 d1) (bne ,byte)
      (move.l (@ a0) d1) (and.l #x80808080 d1) (bne ,byte)
      ,(if destructive '(clr.l (@+ a0)) '(add.l 4 a0)) (bra ,rl)
      ,byte (tst.b (@ a0)) (bmi ,rend)
      ,(if destructive '(clr.b (@+ a0)) '(add.l 1 a0)) (bra ,rl)
      ,rend (move.l a0 d0) ,(m6g-granule 'd0)
      (move.l d0 d1) (sub.l a1 d1) (cmp.l ,(m6g@ +68k-igc-need+) d1) (bcs ,top)
      (move.l a1 d1) (rts)
      ,none (sub.l a1 a1) (move.l 0 d1) (rts))))

;;; ------------------------------------------------------------------
;;; The collector's parts
;;; ------------------------------------------------------------------

(defun m6g-entry-code ()
  "Called with VA + the bytes wanted in a0; returns with [VA, VL) at least that, every register as
   it was -- but for pointers to what moved -- or does not return."
  `(,(lambda (buf) (m68k-emit-movem-to-predec buf #xFFFE))              ; d0-d7/a0-a6
    (move.l ,(conv-real +68k-igc-block+) a6) ,(m6g-put 'a7 +68k-igc-frame+)
    (move.l a0 d0) (sub.l a2 d0) ,(m6g-put 'd0 +68k-igc-want+) (clr.l ,(m6g@ +68k-igc-done+))
    (move.l ,(m6g-meta 0) d4) (move.l ,(m6g-meta #x10) d5) (move.l ,(m68k-kind-bias) d6)
    (move.l a3 d0) (sub.l ,(m6g@ +68k-igc-gap-end+) d0)
    ,(m6g-put 'd0 +68k-igc-forced+)                      ; not 0: a forced collection
    ;; ---- the small gap set aside for a big object comes back ----
    (tst.l ,(m6g@ +68k-igc-stash-va+)) (beq unstashed)
    (move.l ,(m6g@ +68k-igc-stash-obj+) d0) (cmp.l ,(m6g@ +68k-igc-cursor+) d0) (bcs below)
    ,(m6g-kind-pointer 'd0 'a0) (tst.b (@ a0)) (beq below)          ; never made (a fault unwound it)
    (or.b #x80 (@ a0))                                   ; the sweep is to pass it by
    below
    (move.l ,(m6g@ +68k-igc-stash-va+) a2) (move.l ,(m6g@ +68k-igc-stash-vl+) a3)
    ,(m6g-put 'a3 +68k-igc-gap-end+) (clr.l ,(m6g@ +68k-igc-stash-va+))
    unstashed
    (tst.l ,(m6g@ +68k-igc-forced+)) (bne collect)
    ;; ---- room? ----
    retry
    (move.l ,(m6g@ +68k-igc-want+) d2) ,(m6g-put 'd2 +68k-igc-need+)
    (move.l a3 d0) (sub.l a2 d0) (cmp.l d2 d0) (bcc done)
    (cmp.l 512 d2) (bhi big)
    ;; ---- small: sweep to the next gap that fits ----
    (move.l ,(m6g@ +68k-igc-cursor+) d0) (bsr sweep) ,(m6g-put 'd0 +68k-igc-cursor+)
    (tst.l d1) (beq none)
    (move.l a1 a2) (move.l d0 a3) ,(m6g-put 'd0 +68k-igc-gap-end+)
    done
    (move.l a2 (@ a7 40)) (move.l a3 (@ a7 44))          ; into the saved a2 and a3
    ,(lambda (buf) (m68k-emit-movem-from-postinc buf #x7FFF)) (rts)
    ;; ---- big: a run ahead of the cursor, from the hint, then from the cursor; its top becomes
    ;; the gap ----
    big
    (move.l ,(m6g@ +68k-igc-hint+) d0) (cmp.l ,(m6g@ +68k-igc-cursor+) d0) (bcc ahead)
    (move.l ,(m6g@ +68k-igc-cursor+) d0)
    ahead
    ;; what is left of the run the last one came off, [d0, RUN-END), without walking it
    (move.l ,(m6g@ +68k-igc-run-end+) d1) (cmp.l d1 d0) (bcc walk)
    (sub.l d0 d1) (cmp.l d2 d1) (bcs walk)
    (move.l d0 a1) (move.l ,(m6g@ +68k-igc-run-end+) d0) (bra take)
    walk
    (bsr measure) (tst.l d1) (bne take)
    (move.l ,(m6g@ +68k-igc-cursor+) d0) (bsr measure) (tst.l d1) (beq none)
    take
    ,(m6g-put 'a1 +68k-igc-hint+)
    ,(m6g-put 'a2 +68k-igc-stash-va+) ,(m6g-put 'a3 +68k-igc-stash-vl+)
    (move.l d0 a3) ,(m6g-put 'd0 +68k-igc-gap-end+)
    (move.l ,(m6g@ +68k-igc-want+) d1) (sub.l d1 d0) (move.l d0 a2)
    ,(m6g-put 'd0 +68k-igc-stash-obj+ +68k-igc-run-end+)
    ,(m6g-kind-pointer 'd0 'a0) (lsr.l 4 d1)             ; dead starts under it
    unstart (clr.b (@+ a0)) (sub.l 1 d1) (bne unstart)
    (bra done)
    none
    (cmp.l 1 ,(m6g@ +68k-igc-done+)) (beq compact) (bhi exhausted)
    collect
    (bsr mark-all)
    ;; ---- a new cycle: nothing swept, no gap ----
    (move.l d4 a2) (move.l d4 a3)
    ,(m6g-put 'd4 +68k-igc-cursor+ +68k-igc-hint+ +68k-igc-run-end+ +68k-igc-gap-end+)
    ,(m6g-put 1 +68k-igc-done+)
    ;; under min(1 MB, a sixteenth) free is exhausted: it would collect at every other allocation
    (move.l d5 d1) (lsr.l 4 d1) (cmp.l #x100000 d1) (bls least) (move.l #x100000 d1)
    least
    (move.l d5 d0) (sub.l ,(m6g@ +68k-igc-live+) d0) (cmp.l d1 d0) (bcs exhausted)
    (tst.l ,(m6g@ +68k-igc-request+)) (beq retry) (bra compact)
    exhausted
    ,(lambda (buf) (m68k-emit-bsr-long buf *68k-exhausted-label*))))

(defun m6g-compact-code ()
  `(compact
    (bsr mark-all)
    ;; ---- 1. every live granule gets #x20, every dead start 0, and the table each block's
    ;; destination: d0 the granule, a0 its kind byte's address, a1 the destination, d7 the
    ;; object's end, a4 the table, d3 the heap's end
    ,(flet ((block-start ()             ; the table entry, if a block starts at d0
              (m6a-with-labels (no)
                `((move.l d0 d1) (sub.l d4 d1) (move.l d1 d2) (and.l #x1F0 d2) (bne ,no)
                  (lsr.l 7 d1) (move.l a1 (@ a4 0 d1)) ,no))))
       `((move.l ,(m6g@ +68k-igc-ms-base+) a4) (move.l d4 d0) (move.l d4 a1)
         (move.l d4 d3) (add.l d5 d3) (move.l d0 d1) ,(m6g-kind-pointer 'd1 'a0)
         plan (cmp.l d3 d0) (bcc planned)
         (move.b (@ a0) d1) (bpl plan-free)
         (move.l 16 d7) (and.b 3 d1) (cmp.b 2 d1) (beq plan-sized)
         (move.l d0 a5) (move.l (@ a5) d1) ,(m6g-object-size 'd7 'd1)
         plan-sized (add.l d0 d7)
         plan-granule ,(block-start) (or.b #x20 (@+ a0))
         (add.l 16 d0) (add.l 16 a1) (cmp.l d7 d0) (bcs plan-granule) (bra plan)
         plan-free ,(block-start) (clr.b (@+ a0)) (add.l 16 d0) (bra plan)
         planned))
    ;; ---- 2. every pointer: the roots', then the live objects' ----
    ,(m6g-roots 'moved)
    (move.l d4 d0) ,(m6g-kind-pointer 'd0 'a5)
    fix ,(m6g-next-marked 'a5 'fixed)
    (move.l a5 d1) ,(m6g-granule 'd1) (move.l d1 a4) (add.l 1 a5)
    (move.l 8 d7) (and.b 3 d0) (cmp.b 2 d0) (beq fix-sized)
    (move.l (@+ a4) d7) ,(m6g-leaf 'd7 'fix) (lsr.l 8 d7) (lsl.l 2 d7)
    fix-sized (add.l a4 d7)
    fix-slot (cmp.l d7 a4) (bcc fix) (bsr moved) (add.l 4 a4) (bra fix-slot)
    fixed
    ;; ---- 3. the objects, upwards: each lands at or below itself, over granules already done
    ;; with.  a1 the destination
    (move.l d4 a1) (move.l d4 d0) ,(m6g-kind-pointer 'd0 'a5)
    move-next ,(m6g-next-marked 'a5 'all-moved)
    (move.l a5 d1) ,(m6g-granule 'd1) (move.l d1 a0)
    (move.l 16 d2) (and.b 3 d0) (cmp.b 2 d0) (beq move-sized)
    (move.l (@ a0) d1) ,(m6g-object-size 'd2 'd1)
    move-sized (move.l d2 d3) (lsr.l 4 d3)
    move-clear (clr.b (@+ a5)) (sub.l 1 d3) (bne move-clear)
    (move.l a1 d1) ,(m6g-kind-pointer 'd1 'a4) (move.b d0 (@ a4))
    (lsr.l 4 d2)
    move-words (move.l (@+ a0) (@+ a1)) (move.l (@+ a0) (@+ a1)) (move.l (@+ a0) (@+ a1)) (move.l (@+ a0) (@+ a1))
    (sub.l 1 d2) (bne move-words)
    (bra move-next)
    all-moved
    ;; ---- one gap, as at the start ----
    (move.l a1 a2) (move.l d4 a3) (add.l d5 a3)
    ,(m6g-put 'a3 +68k-igc-gap-end+ +68k-igc-cursor+ +68k-igc-hint+ +68k-igc-run-end+)
    (clr.l ,(m6g@ +68k-igc-request+)) ,(m6g-put 2 +68k-igc-done+)
    (bra retry)))

(defun m6g-mark-all-code ()
  "Everything reachable: marked, and counted in LIVE."
  `(mark-all
    ,(m6g-put -1 +68k-igc-need+)                         ; the sweep's rest: no marks left
    (move.l ,(m6g@ +68k-igc-cursor+) d0) (bsr sweep)
    (move.l ,(m6g@ +68k-igc-ms-base+) a5) (clr.l (@+ a5))
    (clr.l ,(m6g@ +68k-igc-deferred+)) (clr.l ,(m6g@ +68k-igc-live+))
    ,(m6g-roots 'scan)
    ;; ---- the deferred children, until a pass defers none ----
    again (tst.l ,(m6g@ +68k-igc-deferred+)) (beq marked) (clr.l ,(m6g@ +68k-igc-deferred+))
    (move.l d4 d0) ,(m6g-kind-pointer 'd0 'a0)
    def-word (cmp.l ,(m6g@ +68k-igc-ms-base+) a0) (bcc again)
    (move.l (@ a0) d1) (and.l #x40404040 d1) (bne def-byte) (add.l 4 a0) (bra def-word)
    def-byte (move.b (@ a0) d1) (btst 6 d1) (bne def-hit) (add.l 1 a0) (bra def-byte)
    def-hit (and.b #xBF (@ a0))
    (move.l a0 d0) (and.l -4 d0) ,(m6g-put 'd0 +68k-igc-rcur+)      ; this word again after the trace
    (move.l a0 d0) ,(m6g-granule 'd0) (move.l d0 a1) (bsr trace)
    (move.l ,(m6g@ +68k-igc-rcur+) a0) (bra def-word)
    marked (add.l 1 ,(m6g-meta #x20)) (rts)))

(defun m6g-scan-code ()
  "SCAN: a4 = a slot's address; mark what it reaches.  TRACE: the same from the object a1,
   already marked, with its kind in d1.  Keeps a5; clobbers d0-d3, d7, a0, a1, a4."
  `(scan (move.l (@ a4) d0)
    value ,(m6g-check 'pop) ,(m6g-mark)
    trace (and.b 3 d1) (cmp.b 2 d1) (bne object)
    (add.l 16 ,(m6g@ +68k-igc-live+)) (move.l (@ a1 4) d3) (move.l (@ a1) d0)
    ,(m6g-check 'cdr)
    ,(m6g-pointer-p 'd3 'd2 'car-go)                      ; the cdr is no pointer
    (cmp.l ,(m6g@ +68k-igc-ms-end+) a5) (bcc cdr-full) (move.l d3 (@+ a5))
    car-go ,(m6g-mark) (bra trace)
    cdr-full ,(m6g-defer)
    cdr (move.l d3 d0) (bra value)
    object (move.l (@ a1) d0) ,(m6g-object-size 'd2 'd0) (add.l d2 ,(m6g@ +68k-igc-live+))
    ,(m6g-leaf 'd0 'pop)
    (lsr.l 8 d0) (lsl.l 2 d0) (lea (@ a1 4) a4) (move.l a4 d7) (add.l d0 d7)
    slots (cmp.l d7 a4) (bcc pop) (move.l (@+ a4) d0) ,(m6g-check 'slots)
    (cmp.l d7 a4) (bcc slot-go)                           ; its last slot
    (move.l a5 d2) (add.l 8 d2) (cmp.l ,(m6g@ +68k-igc-ms-end+) d2) (bhi slot-full)
    (move.l a4 (@+ a5)) (move.l d7 (@+ a5))
    slot-go ,(m6g-mark) (bra trace)
    slot-full ,(m6g-defer) (bra slots)
    pop (move.l (-@ a5) d0) (beq scanned)
    ,(m6g-pointer-p 'd0 'd1 'range) (bra value)
    range (move.l d0 d7) (move.l (-@ a5) a4) (bra slots)
    scanned (add.l 4 a5) (rts)))

(defun m6g-moved-code ()
  "MOVED: the slot at a4 names an object's new place: the block's, and 16 bytes for each live
   granule (#x20) before it in the block.  Clobbers d0-d3, a0, a1."
  `(moved (move.l (@ a4) d0) ,(m6g-pointer-p 'd0 'd1 'unmoved)
    (move.l -16 d2) (and.l d0 d2)
    (move.l d2 d1) (sub.l d4 d1) (cmp.l d5 d1) (bcc unmoved)
    ,(m6g-kind-pointer 'd2 'a0) (move.b (@ a0) d3)
    (btst 3 d0) (beq moved-cons)
    (cmp.b #xA1 d3) (bne unmoved) (bra moved-ok)
    moved-cons (cmp.b #xA2 d3) (bne unmoved)
    moved-ok
    (and.l -512 d1) (move.l d1 d2) (lsr.l 7 d2) (add.l ,(m6g@ +68k-igc-ms-base+) d2) (move.l d2 a1)
    (move.l 15 d3) (and.l d3 d0) (add.l (@ a1) d0)        ; the block's place, and the tag
    (add.l d4 d1) ,(m6g-kind-pointer 'd1 'a1)             ; the block's first kind byte
    (move.l 0 d1) (move.l a0 d2) (sub.l 4 d2)             ; four byte sums
    sum-word (cmp.l d2 a1) (bhi sum-byte)
    (move.l (@+ a1) d3) (lsr.l 5 d3) (and.l #x01010101 d3) (add.l d3 d1) (bra sum-word)
    sum-byte (cmp.l a0 a1) (bcc summed)
    (move.l 0 d3) (move.b (@+ a1) d3) (lsr.l 5 d3) (and.l 1 d3) (add.l d3 d1) (bra sum-byte)
    summed (mulu.l #x01010101 d1) (move.l 24 d2) (lsr.l d2 d1) (lsl.l 4 d1) (add.l d1 d0)
    (move.l d0 (@ a4))
    unmoved (rts)))

(defun m68k-emit-inplace-collector (buf entry)
  "Emit the collector, whose entry is the label ENTRY."
  (m68k-emit-label buf entry)
  (let ((*m6a-buf* buf) (*m6a-labels* (make-hash-table :test 'eq)))
    (m6a-asm (list (m6g-entry-code) (m6g-compact-code) (m6g-mark-all-code)
                   (m6g-finder 'sweep t) (m6g-finder 'measure nil)
                   (m6g-scan-code) (m6g-moved-code)))))
