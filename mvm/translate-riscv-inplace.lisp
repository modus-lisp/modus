;;;; translate-riscv-inplace.lisp -- hosted riscv32's IN-PLACE collector (*RV-INPLACE-GC*)
;;;;
;;;; HOST ONLY, as translate-riscv-threads.lisp, whose assembler this uses: the build emits the
;;;; collector once, after the image's code.  The allocation sites (RV-EMIT-ALLOC-ROOM) are in
;;;; translate-riscv.lisp, because code compiled at run time has them too.
;;;;
;;;; translate-ppc.lisp's design, whose header says how it works: one undivided heap; allocation
;;;; in GAPS, each exactly sized; marking in bit #x80 of the kind byte, a lazy sweep from a
;;;; cursor, big requests off the top of a run ahead of it, a bounded mark stack whose overflow
;;;; is deferred (#x40), and sliding compaction (#x20, a table of one address per 512 bytes in
;;;; the mark stack's memory) when no run fits or on request.  The same words, at +RV-IGC-BLOCK+.
;;;; What differs is the registers, which are plenty:
;;;;
;;;;   s1/s2 the heap's start and end, s5 its bytes; s3 the kind bytes' bias; s4 the words;
;;;;   s6 #x80808080; s8/s9 VA/VL; a6 the bytes wanted.
;;;;   MARKING: s7 the mark stack pointer, s10 its end, s11 live bytes, a0 the value, a2/a3/a4
;;;;     the address, kind and kind byte's address of what CHECK found, a5/a7 the slots being
;;;;     scanned.  The stack's first word is 0: popping it ends the scan.
;;;;   A RANGE OF ROOTS, and every walk of the kind bytes that calls out: cursor s8, end s9 --
;;;;     free, because a collection ends with a new gap.
;;;;   COMPACTION: s7 the table, s11 the end of the slots being scanned.
;;;;
;;;; tp and gp are the image's and stay as they are.

(in-package :modus.mvm)

(defun rv-emit-inplace-stack-bytes (buf dst size)
  "DST = the mark stack's bytes for a heap of SIZE (another register): heap / 128, in 64 KB
   steps, up."
  (rv-emit-li buf dst #x7FFFFF)
  (rv-emit-add buf dst dst size)
  (rv-emit-srli buf dst dst 23)
  (rv-emit-slli buf dst dst 16))

(defun rvi-get (reg i) `(lw ,reg ,(* 4 i) s4))
(defun rvi-put (reg &rest is) (mapcar (lambda (i) `(sw ,reg ,(* 4 i) s4)) is))

(defun rv-emit-inplace-init (buf size)
  "The entry stub's part: the first gap is the whole heap [VA, VL), so the sweep is over.
   SIZE: the register with the heap's bytes.  Clobbers t0-t2; s4 is kept."
  (flet ((put (r i) (rv-emit-sw buf r +rv-t1+ (* 4 i))))
    (rv-emit-li buf +rv-t1+ +rv-igc-block+)
    (dolist (i (list +rv-igc-gap-end+ +rv-igc-cursor+ +rv-igc-hint+ +rv-igc-run-end+))
      (put +rv-s9+ i))
    (dolist (i (list +rv-igc-stash-va+ +rv-igc-live+ +rv-igc-request+))
      (put +rv-x0+ i))
    (multiple-value-bind (base max guard) (rv-hosted-heap-geometry)
      (rv-emit-li buf +rv-t0+ (+ base max guard)))
    (rv-emit-srli buf +rv-t2+ size 4)
    (rv-emit-add buf +rv-t0+ +rv-t0+ +rv-t2+)
    (put +rv-t0+ +rv-igc-ms-base+)
    (rv-emit-inplace-stack-bytes buf +rv-t2+ size)
    (rv-emit-add buf +rv-t0+ +rv-t0+ +rv-t2+)
    (put +rv-t0+ +rv-igc-ms-end+)))

;;; ------------------------------------------------------------------
;;; Pieces
;;; ------------------------------------------------------------------

(defun rvi-kind (d a)
  "D = the kind byte's address of A (another register)."
  `((srli ,d ,a 4) (add ,d ,d s3)))

(defun rvi-granule (d k)
  "And back."
  `((sub ,d ,k s3) (slli ,d ,d 4)))

(defun rvi-size (dst header)
  "DST = the bytes of the object with HEADER; T6 = its subtag.  Clobbers t5.  The header word,
   then COUNT bytes (#x11, the narrow string #x13) or COUNT words (all others)."
  (rvt-with-labels (bytes)
    `((srli ,dst ,header 8) (andi t6 ,header 255)
      (li t5 #x11) (beq.s t6 t5 ,bytes) (li t5 #x13) (beq.s t6 t5 ,bytes)
      (slli ,dst ,dst 2)
      ,bytes (addi ,dst ,dst 19) (andi ,dst ,dst -16))))

(defun rvi-leaf (target)
  "To TARGET if the subtag in T6 is a leaf's.  Clobbers t4, t5.  Most are not: those are told
   by one comparison."
  (rvt-with-labels (no)
    `((addi t5 t6 -23) (li t4 73) (bltu.s t5 t4 ,no)          ; #x17..#x5F
      ,(loop for st in '(#x10 #x11 #x12 #x13 #x14 #x16 #x60 #x64 #x65 #x66)
             collect `((li t5 ,st) (beq.s t6 t5 ,target)))
      ,no)))

(defun rvi-check (x fail)
  "X names an unmarked start of its own tag's kind -> a2 its address, a3 the kind, a4 the kind
   byte's address; or to FAIL.  Clobbers t0, t1.  Tag 9 wants kind 1 and tag 1 kind 2, so the
   tag's bit 3 plus the kind is 2."
  `((andi t0 ,x 7) (li t1 1) (bne.s t0 t1 ,fail)
    (andi a2 ,x -16) (sub t0 a2 s1) (bgeu.s t0 s5 ,fail)
    ,(rvi-kind 'a4 'a2) (lbu a3 0 a4)
    (andi t0 ,x 8) (srli t0 t0 3) (add t0 t0 a3) (li t1 2) (bne.s t0 t1 ,fail)))

(defun rvi-mark (bits) `((ori t0 a3 ,bits) (sb t0 0 a4)))

(defun rvi-defer () `(,(rvi-mark #xC0) (li t0 1) ,(rvi-put 't0 +rv-igc-deferred+)))

(defun rvi-range (f)
  "For each word of [s8, s9): F with a0 its address."
  (rvt-with-labels (top out)
    `(,top (bgeu.s s8 s9 ,out) (mv a0 s8) (jal ra ,f) (addi s8 s8 4) (j ,top) ,out)))

(defun rvi-roots (f)
  "F on every root once.  The registers are roots: the frame at SP."
  (rvt-with-labels (none)
    `((mv s8 sp) (li t0 ,+rv-hosted-gc-meta+) (lw s9 24 t0) ,(rvi-range f)
      ;; the low block, but the file code's pages (cstr, I/O, directory): bytes, and four of
      ;; them can name an object, which was kept, and moved -- the bytes rewritten
      (li s8 ,+rv-hosted-convention-base+) (li s9 #x10001000) ,(rvi-range f)
      (li s8 #x10004000) (mv s9 s1) ,(rvi-range f)
      (li t0 ,*rv-hstack-depth-addr*) (lw t1 0 t0)        ; the handler extension's live frames
      (addi t1 t1 ,(- *rv-hstack-max-depth*)) (bge zero t1 ,none)
      (li t0 ,+rv-hstack-ext-addr+) (lw s8 0 t0) (beqz s8 ,none)
      (slli t2 t1 6) (slli t1 t1 5) (add s9 s8 t2) (add s9 s9 t1)      ; 96 bytes each
      ,(rvi-range f)
      ,none)))

(defun rvi-next-marked (over)
  "S8 to the next marked kind byte, T0 = that byte; or to OVER at the end, s9."
  (rvt-with-labels (top byte hit)
    `(,top (bgeu.s s8 s9 ,over) (andi t0 s8 3) (bnez.s t0 ,byte)
      (lw t0 0 s8) (and t0 t0 s6) (bnez.s t0 ,byte) (addi s8 s8 4) (j ,top)
      ,byte (lbu t0 0 s8) (andi t1 t0 #x80) (bnez.s t1 ,hit) (addi s8 s8 1) (j ,top)
      ,hit)))

(defun rvi-finder (entry destructive)
  "From a0: the next run of a1 bytes or more -> a3 its start (0 none), a0 its end.  DESTRUCTIVE
   sweeps as it goes.  Clobbers t0-t6."
  (rvt-with-labels (top run cons none rl byte rend)
    `(,entry ,(rvi-kind 't3 's2)
      ,top (bgeu.s a0 s2 ,none) ,(rvi-kind 't0 'a0) (lbu t1 0 t0)
      (andi t2 t1 #x80) (beqz.s t2 ,run)
      (andi t1 t1 3) ,(and destructive '((sb t1 0 t0)))
      (li t2 2) (beq.s t1 t2 ,cons)
      (lw t2 0 a0) ,(rvi-size 't4 't2) (add a0 a0 t4) (j ,top)
      ,cons (addi a0 a0 16) (j ,top)
      ,run (mv a3 a0)
      ,rl (bgeu.s t0 t3 ,rend) (andi t1 t0 3) (bnez.s t1 ,byte)
      (lw t1 0 t0) (and t1 t1 s6) (bnez.s t1 ,byte)
      ,(and destructive '((sw zero 0 t0))) (addi t0 t0 4) (j ,rl)
      ,byte (lbu t1 0 t0) (andi t2 t1 #x80) (bnez.s t2 ,rend)
      ,(and destructive '((sb zero 0 t0))) (addi t0 t0 1) (j ,rl)
      ,rend ,(rvi-granule 'a0 't0) (sub t1 a0 a3) (bltu.s t1 a1 ,top) (jr ra)
      ,none (li a3 0) (jr ra))))

;;; ------------------------------------------------------------------
;;; The collector's parts
;;; ------------------------------------------------------------------

(defun rvi-entry-code ()
  "Entered with T4 = VA + the bytes wanted and T5 = the return address; returns with [VA, VL) at
   least that, every other register as it was, or does not return."
  `((addi sp sp -128)
    ,(loop for r from 1 below 32 unless (= r 2) collect `(sw ,r ,(* 4 r) sp))
    (sw zero 0 sp) (sw zero 8 sp)
    (sub a6 t4 s8)
    (li t0 ,+rv-hosted-gc-meta+) (lw s1 0 t0) (lw s5 16 t0) (add s2 s1 s5)
    (lui s3 ,(rv-kind-lui)) (li s4 ,+rv-igc-block+) (li s6 #x80808080)
    ,(rvi-put 'zero +rv-igc-done+)
    ,(rvi-get 't0 +rv-igc-gap-end+) (sub t3 s9 t0)        ; not 0: a forced collection
    ;; ---- the small gap set aside for a big object comes back ----
    ,(rvi-get 't0 +rv-igc-stash-va+) (beqz.s t0 unstashed)
    ,(rvi-get 't1 +rv-igc-stash-obj+) ,(rvi-get 't2 +rv-igc-cursor+) (bltu.s t1 t2 below)
    ,(rvi-kind 'a4 't1) (lbu t2 0 a4) (beqz.s t2 below)   ; never made (a fault unwound it)
    (ori t2 t2 #x80) (sb t2 0 a4)                         ; the sweep is to pass it by
    below
    (mv s8 t0) ,(rvi-get 's9 +rv-igc-stash-vl+)
    ,(rvi-put 's9 +rv-igc-gap-end+) ,(rvi-put 'zero +rv-igc-stash-va+)
    unstashed
    (bnez t3 collect)
    ;; ---- room? ----
    retry
    (sub t1 s9 s8) (bgeu t1 a6 done)
    (li t1 512) (bltu.s t1 a6 big)
    ;; ---- small: sweep to the next gap that fits ----
    ,(rvi-get 'a0 +rv-igc-cursor+) (mv a1 a6) (jal ra sweep) ,(rvi-put 'a0 +rv-igc-cursor+)
    (beqz.s a3 none)
    (mv s8 a3) (mv s9 a0) ,(rvi-put 's9 +rv-igc-gap-end+) (j done)
    ;; ---- big: a run ahead of the cursor, from the hint, then from the cursor; its top becomes
    ;; the gap ----
    big
    ,(rvi-get 'a0 +rv-igc-hint+) ,(rvi-get 't1 +rv-igc-cursor+) (bgeu.s a0 t1 ahead) (mv a0 t1)
    ahead
    ;; what is left of the run the last one came off, [a0, RUN-END), without walking it
    ,(rvi-get 't1 +rv-igc-run-end+) (bgeu.s a0 t1 walk) (sub t2 t1 a0) (bltu.s t2 a6 walk)
    (mv a3 a0) (mv a0 t1) (j take)
    walk
    (mv a1 a6) (jal ra measure) (bnez.s a3 take)
    ,(rvi-get 'a0 +rv-igc-cursor+) (jal ra measure) (beqz.s a3 none)
    take
    ,(rvi-put 'a3 +rv-igc-hint+)
    ,(rvi-put 's8 +rv-igc-stash-va+) ,(rvi-put 's9 +rv-igc-stash-vl+)
    (mv s9 a0) (sub s8 a0 a6)
    ,(rvi-put 's8 +rv-igc-stash-obj+ +rv-igc-run-end+) ,(rvi-put 's9 +rv-igc-gap-end+)
    ,(rvi-kind 't1 's8) ,(rvi-kind 't2 's9)               ; the dead starts under it
    dead-start (sb zero 0 t1) (addi t1 t1 1) (bltu.s t1 t2 dead-start)
    (j done)
    none
    ,(rvi-get 't0 +rv-igc-done+) (li t1 1) (beq t0 t1 compact) (bltu t1 t0 exhausted)
    collect
    (jal ra mark-all)
    ;; ---- a new cycle: nothing swept, no gap ----
    ,(rvi-put 's11 +rv-igc-live+) (mv s8 s1) (mv s9 s1)
    ,(rvi-put 's1 +rv-igc-cursor+ +rv-igc-hint+ +rv-igc-run-end+ +rv-igc-gap-end+)
    (li t0 1) ,(rvi-put 't0 +rv-igc-done+)
    ;; under min(1 MB, a sixteenth) free is exhausted: it would collect at every other
    ;; allocation
    (srli t1 s5 4) (li t2 ,+rv-gc-overshoot-margin+) (bgeu.s t2 t1 least) (mv t1 t2)
    least
    (sub t2 s5 s11) (bltu t2 t1 exhausted)
    ,(rvi-get 't0 +rv-igc-request+) (beqz t0 retry)
    (j compact)
    done
    (sw s8 ,(* 4 +rv-s8+) sp) (sw s9 ,(* 4 +rv-s9+) sp)
    ,(loop for r from 1 below 32 unless (= r 2) collect `(lw ,r ,(* 4 r) sp))
    (addi sp sp 128) (jr t5)
    exhausted
    ,(lambda (buf)
       (rv-emit-fatal buf (format nil "~%Modus: heap exhausted (raise --dynamic-space-size)~%")
                      137))))

(defun rvi-compact-code ()
  `(compact
    (jal ra mark-all) ,(rvi-put 's11 +rv-igc-live+) ,(rvi-get 's7 +rv-igc-ms-base+)
    ;; ---- 1. every live granule gets #x20, every dead start 0, and the table each block's
    ;; destination: a0 the granule, a2 its kind byte's address, a3 the destination, a5 the
    ;; object's end
    ,(flet ((block-start ()                      ; the table entry, if a block starts at a0
              (rvt-with-labels (no)
                `((sub t0 a0 s1) (andi t1 t0 #x1F0) (bnez.s t1 ,no)
                  (srli t0 t0 9) (slli t0 t0 2) (add t0 t0 s7) (sw a3 0 t0) ,no))))
       `((mv a0 s1) ,(rvi-kind 'a2 's1) (mv a3 s1)
         plan (bgeu.s a0 s2 planned) (lbu t0 0 a2) (andi t1 t0 #x80) (beqz.s t1 plan-free)
         (li a5 16) (andi t0 t0 3) (li t1 2) (beq.s t0 t1 plan-sized)
         (lw t2 0 a0) ,(rvi-size 'a5 't2)
         plan-sized (add a5 a5 a0)
         plan-granule ,(block-start) (lbu t0 0 a2) (ori t0 t0 #x20) (sb t0 0 a2)
         (addi a2 a2 1) (addi a0 a0 16) (addi a3 a3 16) (bltu.s a0 a5 plan-granule) (j plan)
         plan-free ,(block-start) (sb zero 0 a2) (addi a2 a2 1) (addi a0 a0 16) (j plan)
         planned))
    ;; ---- 2. every pointer: the roots', then the live objects' ----
    ,(rvi-roots 'moved)
    ,(rvi-kind 's8 's1) ,(rvi-kind 's9 's2)
    fix ,(rvi-next-marked 'fixed)
    ,(rvi-granule 'a0 's8) (addi s8 s8 1)
    (addi s11 a0 8) (andi t0 t0 3) (li t1 2) (beq.s t0 t1 fix-slot)
    (lw t2 0 a0) (andi t6 t2 255) ,(rvi-leaf 'fix)
    (srli s11 t2 8) (slli s11 s11 2) (addi a0 a0 4) (add s11 s11 a0)
    fix-slot (bgeu.s a0 s11 fix) (jal ra moved) (addi a0 a0 4) (j fix-slot)
    fixed
    ;; ---- 3. the objects, upwards: each lands at or below itself, over granules already done
    ;; with.  a3 the destination
    ,(rvi-kind 's8 's1) (mv a3 s1)
    move ,(rvi-next-marked 'all-moved)
    ,(rvi-granule 'a0 's8)
    (li a2 16) (andi a7 t0 3) (li t1 2) (beq.s a7 t1 move-sized)
    (lw t2 0 a0) ,(rvi-size 'a2 't2)
    move-sized (srli t0 a2 4) (add t0 t0 s8)
    move-clear (sb zero 0 s8) (addi s8 s8 1) (bltu.s s8 t0 move-clear)
    ,(rvi-kind 't1 'a3) (sb a7 0 t1) (add t2 a3 a2)
    move-copy (lw t0 0 a0) (sw t0 0 a3) (addi a0 a0 4) (addi a3 a3 4) (bltu.s a3 t2 move-copy)
    (j move)
    all-moved
    ;; ---- one gap, as at the start ----
    (mv s8 a3) (mv s9 s2)
    ,(rvi-put 's9 +rv-igc-gap-end+ +rv-igc-cursor+ +rv-igc-hint+ +rv-igc-run-end+)
    ,(rvi-put 'zero +rv-igc-request+) (li t0 2) ,(rvi-put 't0 +rv-igc-done+)
    (j retry)))

(defun rvi-mark-all-code ()
  "Everything reachable: marked, and counted in s11."
  `(mark-all (mv fp ra)
    ,(rvi-get 'a0 +rv-igc-cursor+) (li a1 -1) (jal ra sweep)     ; the sweep's rest: no marks left
    ,(rvi-get 's7 +rv-igc-ms-base+) ,(rvi-get 's10 +rv-igc-ms-end+)
    (sw zero 0 s7) (addi s7 s7 4) ,(rvi-put 'zero +rv-igc-deferred+) (li s11 0)
    ,(rvi-roots 'scan)
    ;; ---- the deferred children, until a pass defers none ----
    again ,(rvi-get 't0 +rv-igc-deferred+) (beqz.s t0 marked)
    ,(rvi-put 'zero +rv-igc-deferred+)
    ,(rvi-kind 's8 's1) ,(rvi-kind 's9 's2) (li a1 #x40404040)
    def-word (bgeu.s s8 s9 again) (lw t0 0 s8) (and t0 t0 a1) (addi s8 s8 4) (beqz.s t0 def-word)
    (addi s8 s8 -4) (mv t2 s8)                    ; this word again after the trace
    def-byte (lbu a3 0 t2) (andi t0 a3 #x40) (bnez.s t0 def-hit) (addi t2 t2 1) (j def-byte)
    def-hit (andi a3 a3 #xBF) (sb a3 0 t2) ,(rvi-granule 'a2 't2) (jal ra trace) (j def-word)
    marked
    (li t1 ,+rv-hosted-gc-meta+) (lw t0 32 t1) (addi t0 t0 1) (sw t0 32 t1)     ; count it
    (jr fp)))

(defun rvi-scan-code ()
  "SCAN: a0 = a slot's address; mark what it reaches.  TRACE: the same from the object a2,
   already marked, with its kind in a3.  Clobbers t0-t6, a0, a2-a5, a7."
  `(scan (lw a0 0 a0)
    value ,(rvi-check 'a0 'pop) ,(rvi-mark #x80)
    trace (andi t0 a3 3) (li t1 2) (bne.s t0 t1 object)
    (addi s11 s11 16) (lw a5 0 a2) (lw a0 4 a2)
    ,(rvi-check 'a5 'value)
    (andi t0 a0 7) (li t1 1) (bne.s t0 t1 car-go)         ; the cdr is no pointer
    (bgeu.s s7 s10 cdr-full) (sw a0 0 s7) (addi s7 s7 4)
    car-go ,(rvi-mark #x80) (j trace)
    cdr-full ,(rvi-defer) (j value)
    object (lw t2 0 a2) ,(rvi-size 't3 't2) (add s11 s11 t3) ,(rvi-leaf 'pop)
    (srli t2 t2 8) (slli t2 t2 2) (addi a5 a2 4) (add a7 a5 t2)
    slots (bgeu.s a5 a7 pop) (lw a0 0 a5) (addi a5 a5 4) ,(rvi-check 'a0 'slots)
    (bgeu.s a5 a7 slot-go)                                ; its last slot
    (addi t2 s7 8) (bltu.s s10 t2 slot-full) (sw a5 0 s7) (sw a7 4 s7) (mv s7 t2)
    slot-go ,(rvi-mark #x80) (j trace)
    slot-full ,(rvi-defer) (j slots)
    pop (lw a0 -4 s7) (beqz.s a0 scanned) (addi s7 s7 -4)
    (andi t0 a0 7) (li t1 1) (beq.s t0 t1 value)
    (mv a7 a0) (addi s7 s7 -4) (lw a5 0 s7) (j slots)
    scanned (jr ra)))

(defun rvi-moved-code ()
  "MOVED: the slot at a0 names an object's new place.  s7 the table.  Keeps a0; clobbers t0-t6,
   a2-a4.  The new place: the block's, and 16 bytes for each live granule (#x20) before it in
   the block."
  `(moved (lw t0 0 a0) (andi t1 t0 7) (li t2 1) (bne.s t1 t2 unmoved)
    (andi t1 t0 15) (andi t3 t0 -16) (sub t4 t3 s1) (bgeu.s t4 s5 unmoved)
    ,(rvi-kind 'a4 't3) (lbu a2 0 a4)
    (srli t5 t1 3) (add a2 a2 t5) (li t5 #xA2) (bne.s a2 t5 unmoved)
    (srli t4 t4 9) (slli t5 t4 2) (add t5 t5 s7) (lw t3 0 t5)
    (slli t5 t4 9) (add t5 t5 s1) ,(rvi-kind 't4 't5)     ; the block's first kind byte
    (li t6 #x01010101) (li a3 0) (li a2 4)                ; a3 = four byte sums
    sum-word (sub t5 a4 t4) (bltu.s t5 a2 sum-byte)
    (lw t5 0 t4) (addi t4 t4 4) (srli t5 t5 5) (and t5 t5 t6) (add a3 a3 t5) (j sum-word)
    sum-byte (bgeu.s t4 a4 summed)
    (lbu t5 0 t4) (addi t4 t4 1) (srli t5 t5 5) (andi t5 t5 1) (add a3 a3 t5) (j sum-byte)
    summed (mul a3 a3 t6) (srli a3 a3 24) (slli a3 a3 4) (add t3 t3 a3) (or t3 t3 t1)
    (sw t3 0 a0)
    unmoved (jr ra)))

(defun rv-emit-inplace-collector (buf)
  "Emit the collector at the end of the image's code."
  (when *riscv-64-bit* (error "riscv: the in-place collector is riscv32's"))
  (rvt-assemble buf (list (rvi-entry-code) (rvi-compact-code) (rvi-mark-all-code)
                          (rvi-finder 'sweep t) (rvi-finder 'measure nil)
                          (rvi-scan-code) (rvi-moved-code))))
