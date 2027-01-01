;;;; translate-i386-inplace.lisp -- hosted i386's IN-PLACE collector (*I386-INPLACE-GC*)
;;;;
;;;; HOST ONLY, as translate-riscv-inplace.lisp: the build emits the collector once, with the
;;;; image's shared routines.  The allocation sites are in translate-i386.lisp, because code
;;;; compiled at run time has them too.
;;;;
;;;; translate-ppc.lisp's design, whose header says how it works: one undivided heap; allocation
;;;; in GAPS, each exactly sized; marking in bit #x80 of the kind byte, a lazy sweep from a
;;;; cursor, big requests off the top of a run ahead of it, a bounded mark stack whose overflow
;;;; is deferred (#x40), and sliding compaction (#x20, a table of one address per 512 bytes in
;;;; the mark stack's memory) when no run fits or on request.  The same words, at
;;;; +I386-IGC-BLOCK+, and seven more: what the other ports keep in registers.
;;;;
;;;;   Everything that lasts is in those words, or in VA, VL and the region's control block.
;;;;   MARKING: esi the mark stack pointer, edi/ebp the slots being scanned, eax the value,
;;;;     ebx/ecx/edx the address, kind and granule number of what CHECK found.  The stack's first
;;;;     word is 0: popping it ends the scan.
;;;;   A RANGE OF ROOTS: cursor RCUR, end REND; the slot's address goes to the callee in edi.
;;;;   COMPACTION: edi/ebp the slots being fixed, esi or ebx the kind bytes' cursor.
;;;;
;;;; A kind byte is at [granule number + +I386-IGC-KIND-BIAS+].

(in-package :modus.mvm.i386)

(defconstant +i386-igc-want+   12)      ; the bytes this call is for
(defconstant +i386-igc-need+   13)      ; the bytes the finder is to find
(defconstant +i386-igc-frame+  14)      ; esp at the saved registers
(defconstant +i386-igc-rcur+   15)      ; a range of roots, or of kind bytes
(defconstant +i386-igc-rend+   16)
(defconstant +i386-igc-hend+   17)      ; the heap's end (the kind bytes' is MS-BASE)
(defconstant +i386-igc-forced+ 18)

;;; ------------------------------------------------------------------
;;; The assembler
;;; ------------------------------------------------------------------
;;; An instruction is (OP DST SRC); a register is its name, a number an immediate, (@ ADDRESS)
;;; and (M BASE [DISP [INDEX SCALE]]) are memory.  A symbol alone is a label; a list of
;;; instructions is spliced; NIL is nothing.

(defvar *i3a-buf*)
(defvar *i3a-labels*)

(defparameter *i3a-regs* '((eax . 0) (ecx . 1) (edx . 2) (ebx . 3) (esp . 4) (ebp . 5) (esi . 6) (edi . 7)
                           (al . 0) (cl . 1) (dl . 2) (bl . 3)))
(defparameter *i3a-alu* '((add . 0) (or . 1) (and . 4) (sub . 5) (xor . 6) (cmp . 7)))
(defparameter *i3a-jcc* '((je . :e) (jne . :ne) (jb . :b) (jae . :ae) (jbe . :be) (ja . :a)))
(defparameter *i3a-ops* '(mov add or and sub xor cmp test lea movzb movb orb andb cmpb testb inc dec
                          shl shr imul push pop call jmp ret pushad popad rep-stosb rep-movsd))

(defun i3a-reg (x) (or (cdr (assoc x *i3a-regs*)) (error "i386 in-place: no register ~S" x)))
(defun i3a-b (&rest bytes) (dolist (b bytes) (i386-emit-byte *i3a-buf* (logand b 255))))
(defun i3a-d (x) (i386-emit-u32 *i3a-buf* (logand x #xFFFFFFFF)))
(defun i3a-label (name)
  (or (gethash name *i3a-labels*) (setf (gethash name *i3a-labels*) (i386-make-label))))

(defun i3a-rm (reg x)
  "ModR/M (and SIB and displacement) of operand X with REG in the reg field."
  (cond ((symbolp x) (i3a-b (i386-modrm 3 reg (i3a-reg x))))
        ((eq (car x) '@) (i3a-b (i386-modrm 0 reg 5)) (i3a-d (second x)))
        (t (destructuring-bind (base &optional (disp 0) index (scale 1)) (cdr x)
             (let* ((b (i3a-reg base)) (sib (or index (= b 4)))
                    (mod (cond ((and (= disp 0) (/= b 5)) 0) ((<= -128 disp 127) 1) (t 2))))
               (i3a-b (i386-modrm mod reg (if sib 4 b)))
               (when sib
                 (i3a-b (logior (ash (- (integer-length scale) 1) 6)
                                (ash (if index (i3a-reg index) 4) 3) b)))
               (case mod (1 (i3a-b disp)) (2 (i3a-d disp))))))))

(defun i3a-ins (op &optional a b c)
  (let ((alu (cdr (assoc op *i3a-alu*))) (cc (cdr (assoc op *i3a-jcc*))))
    (cond
      (cc (i386-emit-jcc *i3a-buf* cc (i3a-label a)))
      ((and alu (integerp b))
       (cond ((<= -128 b 127) (i3a-b #x83) (i3a-rm alu a) (i3a-b b))
             (t (i3a-b #x81) (i3a-rm alu a) (i3a-d b))))
      ((and alu (symbolp a)) (i3a-b (+ 3 (* 8 alu))) (i3a-rm (i3a-reg a) b))
      (alu (i3a-b (+ 1 (* 8 alu))) (i3a-rm (i3a-reg b) a))
      (t (ecase op
           (mov (cond ((and (integerp b) (symbolp a)) (i3a-b (+ #xB8 (i3a-reg a))) (i3a-d b))
                      ((integerp b) (i3a-b #xC7) (i3a-rm 0 a) (i3a-d b))
                      ((symbolp a) (i3a-b #x8B) (i3a-rm (i3a-reg a) b))
                      (t (i3a-b #x89) (i3a-rm (i3a-reg b) a))))
           (test (if (integerp b)
                     (progn (i3a-b #xF7) (i3a-rm 0 a) (i3a-d b))
                     (progn (i3a-b #x85) (i3a-rm (i3a-reg b) a))))
           (lea (i3a-b #x8D) (i3a-rm (i3a-reg a) b))
           (movzb (i3a-b #x0F #xB6) (i3a-rm (i3a-reg a) b))
           (movb (if (integerp b)
                     (progn (i3a-b #xC6) (i3a-rm 0 a) (i3a-b b))
                     (progn (i3a-b #x88) (i3a-rm (i3a-reg b) a))))
           (orb (i3a-b #x80) (i3a-rm 1 a) (i3a-b b))
           (andb (i3a-b #x80) (i3a-rm 4 a) (i3a-b b))
           (cmpb (i3a-b #x80) (i3a-rm 7 a) (i3a-b b))
           (testb (i3a-b #xF6) (i3a-rm 0 a) (i3a-b b))
           (inc (if (symbolp a) (i3a-b (+ #x40 (i3a-reg a))) (progn (i3a-b #xFF) (i3a-rm 0 a))))
           (dec (i3a-b (+ #x48 (i3a-reg a))))
           (shl (i3a-b #xC1) (i3a-rm 4 a) (i3a-b b))
           (shr (i3a-b #xC1) (i3a-rm 5 a) (i3a-b b))
           (imul (i3a-b #x69) (i3a-rm (i3a-reg a) b) (i3a-d c))
           (push (i3a-b (+ #x50 (i3a-reg a))))
           (pop (i3a-b (+ #x58 (i3a-reg a))))
           (call (i386-emit-call-rel32 *i3a-buf* (i3a-label a)))
           (jmp (i386-emit-jmp-rel32 *i3a-buf* (i3a-label a)))
           (ret (i3a-b #xC3))
           (pushad (i3a-b #x60))
           (popad (i3a-b #x61))
           (rep-stosb (i3a-b #xF3 #xAA))
           (rep-movsd (i3a-b #xF3 #xA5)))))))

(defun i3a-asm (x)
  (cond ((null x))
        ((functionp x) (funcall x *i3a-buf*))
        ((symbolp x) (i386-emit-label *i3a-buf* (i3a-label x)))
        ((and (symbolp (car x)) (car x)
              (or (member (car x) *i3a-ops*) (assoc (car x) *i3a-jcc*)))
         (apply #'i3a-ins x))
        (t (mapc #'i3a-asm x))))

(defmacro i3a-with-labels (names &body body)
  `(let ,(mapcar (lambda (n) `(,n (gensym ,(symbol-name n)))) names) ,@body))

;;; ------------------------------------------------------------------
;;; Pieces
;;; ------------------------------------------------------------------

(defun igc@ (i) `(@ ,(+ +i386-igc-block+ (* 4 i))))
(defun igc-meta (offset) `(@ ,(+ modus.mvm::+gc-region-0-base+ offset)))
(defun igc-from () (igc-meta +i386-gc-off-from+))
(defun igc-size () (igc-meta +i386-gc-off-size+))
(defun igc-put (reg &rest is) (mapcar (lambda (i) `(mov ,(igc@ i) ,reg)) is))

(defun igc-kind-pointer (r)             ; an address -> its kind byte's
  `((shr ,r 4) (add ,r ,+i386-igc-kind-bias+)))
(defun igc-granule (r)                  ; and back
  `((sub ,r ,+i386-igc-kind-bias+) (shl ,r 4)))

(defun igc-object-size (dst header low subtag)
  "DST = the bytes of the object whose header is in HEADER, SUBTAG = its subtag; LOW is HEADER's
   low byte's name.  The header word, then COUNT bytes (#x11, the narrow string #x13) or COUNT
   words (all others)."
  (i3a-with-labels (bytes)
    `((movzb ,subtag ,low) (mov ,dst ,header) (shr ,dst 8)
      (cmp ,subtag #x11) (je ,bytes) (cmp ,subtag #x13) (je ,bytes)
      (shl ,dst 2)
      ,bytes (add ,dst 19) (and ,dst -16))))

(defun igc-leaf (r target)
  "To TARGET if the subtag in R is a leaf's: #x10..#x14, #x16, #x60, #x64..#x66."
  (i3a-with-labels (no hi)
    `((cmp ,r #x17) (jae ,hi) (cmp ,r #x10) (jb ,no) (cmp ,r #x15) (jne ,target) (jmp ,no)
      ,hi (cmp ,r #x60) (jb ,no) (je ,target) (cmp ,r #x64) (jb ,no) (cmp ,r #x66) (jbe ,target)
      ,no)))

(defun igc-check (fail)
  "EAX names an unmarked start of its own tag's kind -> ebx its address, ecx the kind, edx its
   granule number; or to FAIL."
  (i3a-with-labels (cons ok)
    `((lea ecx (m eax -1)) (test ecx 7) (jne ,fail)
      (mov ebx eax) (and ebx -16)
      (mov edx ebx) (sub edx ,(igc-from)) (cmp edx ,(igc-size)) (jae ,fail)
      (mov edx ebx) (shr edx 4) (movzb ecx (m edx ,+i386-igc-kind-bias+))
      (test eax 8) (je ,cons)
      (cmp ecx 1) (jne ,fail) (jmp ,ok)
      ,cons (cmp ecx 2) (jne ,fail)
      ,ok)))

(defun igc-mark () `(orb (m edx ,+i386-igc-kind-bias+) #x80))
(defun igc-defer () `((orb (m edx ,+i386-igc-kind-bias+) #xC0) (mov ,(igc@ +i386-igc-deferred+) 1)))

(defun igc-range (f)
  "For each word of [RCUR, REND): F with edi its address."
  (i3a-with-labels (top out)
    `(,top (mov edi ,(igc@ +i386-igc-rcur+)) (cmp edi ,(igc@ +i386-igc-rend+)) (jae ,out)
      (call ,f) (add ,(igc@ +i386-igc-rcur+) 4) (jmp ,top) ,out)))

(defun igc-fixed-roots ()
  "The root words at fixed addresses: ((START . END) ...), the copying collector's list."
  (append (mapcar (lambda (a) (cons a (+ a 4)))
                  (append (list #x10000FA0      ; global-cell cache vector
                                #x10000FB0      ; static-literal vector
                                #x10000080      ; global special-variable alist
                                #x10000088      ; symbol intern table
                                #x10000148      ; keyword intern table
                                #x10000170)     ; package-by-hash table
                          (and *i386-native-tier* (list +i386-native-const-root+))))
          (list (cons *i386-globals-base* (+ *i386-globals-base* #x24))   ; CENV among them
                (cons *i386-jmpbuf-addr* (+ *i386-jmpbuf-addr* +i386-jmpbuf-size+)))))

(defun igc-roots (f)
  "F on every root ONCE: compaction would move a pointer fixed twice twice."
  (let* ((max (modus.mvm::mv-extras-scan-max)) (fixed (igc-fixed-roots))
         (all (append fixed
                      (list (cons modus.mvm::+mv-values-addr+ (+ modus.mvm::+mv-values-addr+ (* 8 max)))
                            (cons *i386-hstack-base-addr*
                                  (+ *i386-hstack-base-addr* (* +i386-jmpbuf-size+ *i386-hstack-max-depth*)))))))
    (loop for (a . rest) on (sort (copy-list all) #'< :key #'car)
          do (assert (or (null rest) (<= (cdr a) (car (first rest)))) ()
                     "i386 in-place collector: root ranges overlap: ~X ~X" a (first rest)))
    (i3a-with-labels (mv-top mv-ok mv-done in-mem none)
      `(;; the stack, the saved registers first
        (mov eax ,(igc@ +i386-igc-frame+)) ,(igc-put 'eax +i386-igc-rcur+)
        (mov eax ,(igc-meta +i386-gc-off-sb+)) ,(igc-put 'eax +i386-igc-rend+)
        ,(igc-range f)
        ,(loop for (lo . hi) in fixed
               collect (if (= hi (+ lo 4))
                           `((mov edi ,lo) (call ,f))
                           `(,(igc-put lo +i386-igc-rcur+) ,(igc-put hi +i386-igc-rend+) ,(igc-range f))))
        ;; the multiple values after the first: 8 bytes each, the value in the low word, and at
        ;; most as many as there is room for (the count can be stale)
        (mov eax (@ ,(mvcount-addr))) (shr eax 1) (cmp eax 1) (jbe ,mv-done) (dec eax)
        (cmp eax ,max) (jbe ,mv-ok) (mov eax ,max)
        ,mv-ok (shl eax 3) (add eax ,modus.mvm::+mv-values-addr+) ,(igc-put 'eax +i386-igc-rend+)
        ,(igc-put modus.mvm::+mv-values-addr+ +i386-igc-rcur+)
        ,mv-top (mov edi ,(igc@ +i386-igc-rcur+)) (cmp edi ,(igc@ +i386-igc-rend+)) (jae ,mv-done)
        (call ,f) (add ,(igc@ +i386-igc-rcur+) 8) (jmp ,mv-top)
        ,mv-done
        ;; the live handler frames, in memory and in the extension
        (mov eax (@ ,*i386-hstack-depth-addr*))
        (cmp eax ,*i386-hstack-max-depth*) (jbe ,in-mem) (mov eax ,*i386-hstack-max-depth*)
        ,in-mem (imul eax eax ,+i386-jmpbuf-size+) (add eax ,*i386-hstack-base-addr*)
        ,(igc-put 'eax +i386-igc-rend+) ,(igc-put *i386-hstack-base-addr* +i386-igc-rcur+)
        ,(igc-range f)
        (mov eax (@ ,*i386-hstack-depth-addr*))
        (cmp eax ,*i386-hstack-max-depth*) (jbe ,none) (sub eax ,*i386-hstack-max-depth*)
        (imul eax eax ,+i386-jmpbuf-size+) (mov ecx (@ ,+i386-hstack-ext-addr+))
        ,(igc-put 'ecx +i386-igc-rcur+) (add eax ecx) ,(igc-put 'eax +i386-igc-rend+)
        ,(igc-range f)
        ,none))))

(defun igc-next-marked (r over)
  "R, a kind byte's address, to the next marked one, EAX = that byte; or to OVER at the end."
  (i3a-with-labels (top byte hit)
    `(,top (cmp ,r ,(igc@ +i386-igc-ms-base+)) (jae ,over) (test ,r 3) (jne ,byte)
      (test (m ,r) #x80808080) (jne ,byte) (add ,r 4) (jmp ,top)
      ,byte (testb (m ,r) #x80) (jne ,hit) (inc ,r) (jmp ,top)
      ,hit (movzb eax (m ,r)))))

(defun igc-finder (entry destructive)
  "From eax: the next run of NEED bytes or more -> ebx its start (0 none), eax its end.
   DESTRUCTIVE sweeps as it goes.  Clobbers ecx, edx, esi, edi, ebp."
  (i3a-with-labels (top run cons none rl byte rend)
    `(,entry (mov edi ,(igc@ +i386-igc-ms-base+))
      ,top (cmp eax ,(igc@ +i386-igc-hend+)) (jae ,none)
      (mov esi eax) ,(igc-kind-pointer 'esi)
      (movzb ecx (m esi)) (test ecx #x80) (je ,run)
      (and ecx 3) ,(and destructive '((movb (m esi) cl)))
      (cmp ecx 2) (je ,cons)
      (mov edx (m eax)) ,(igc-object-size 'ecx 'edx 'dl 'ebp) (add eax ecx) (jmp ,top)
      ,cons (add eax 16) (jmp ,top)
      ,run (mov ebx eax)
      ,rl (cmp esi edi) (jae ,rend) (test esi 3) (jne ,byte)
      (test (m esi) #x80808080) (jne ,byte)
      ,(and destructive '((mov (m esi) 0))) (add esi 4) (jmp ,rl)
      ,byte (testb (m esi) #x80) (jne ,rend)
      ,(and destructive '((movb (m esi) 0))) (inc esi) (jmp ,rl)
      ,rend (mov eax esi) ,(igc-granule 'eax)
      (mov ecx eax) (sub ecx ebx) (cmp ecx ,(igc@ +i386-igc-need+)) (jb ,top) (ret)
      ,none (xor ebx ebx) (ret))))

;;; ------------------------------------------------------------------
;;; The collector's parts
;;; ------------------------------------------------------------------

(defun igc-entry-code ()
  "Called with the bytes wanted in ECX; returns with [VA, VL) at least that, every register as it
   was -- but for pointers to what moved -- or does not return."
  `((pushad)
    ,(igc-put 'esp +i386-igc-frame+) ,(igc-put 'ecx +i386-igc-want+) ,(igc-put 0 +i386-igc-done+)
    (mov eax (@ ,*vl-addr*)) (sub eax ,(igc@ +i386-igc-gap-end+))
    ,(igc-put 'eax +i386-igc-forced+)                    ; not 0: a forced collection
    ;; ---- the small gap set aside for a big object comes back ----
    (mov eax ,(igc@ +i386-igc-stash-va+)) (test eax eax) (je unstashed)
    (mov ecx ,(igc@ +i386-igc-stash-obj+)) (cmp ecx ,(igc@ +i386-igc-cursor+)) (jb below)
    ,(igc-kind-pointer 'ecx) (cmpb (m ecx) 0) (je below) ; never made (a fault unwound it)
    (orb (m ecx) #x80)                                   ; the sweep is to pass it by
    below
    (mov (@ ,*va-addr*) eax) (mov eax ,(igc@ +i386-igc-stash-vl+)) (mov (@ ,*vl-addr*) eax)
    ,(igc-put 'eax +i386-igc-gap-end+) ,(igc-put 0 +i386-igc-stash-va+)
    unstashed
    (cmp ,(igc@ +i386-igc-forced+) 0) (jne collect)
    ;; ---- room? ----
    retry
    (mov ecx ,(igc@ +i386-igc-want+)) ,(igc-put 'ecx +i386-igc-need+)
    (mov eax (@ ,*vl-addr*)) (sub eax (@ ,*va-addr*)) (cmp eax ecx) (jae done)
    (cmp ecx 512) (ja big)
    ;; ---- small: sweep to the next gap that fits ----
    (mov eax ,(igc@ +i386-igc-cursor+)) (call sweep) ,(igc-put 'eax +i386-igc-cursor+)
    (test ebx ebx) (je none)
    (mov (@ ,*va-addr*) ebx) (mov (@ ,*vl-addr*) eax) ,(igc-put 'eax +i386-igc-gap-end+)
    done (popad) (ret)
    ;; ---- big: a run ahead of the cursor, from the hint, then from the cursor; its top becomes
    ;; the gap ----
    big
    (mov eax ,(igc@ +i386-igc-hint+)) (cmp eax ,(igc@ +i386-igc-cursor+)) (jae ahead)
    (mov eax ,(igc@ +i386-igc-cursor+))
    ahead
    ;; what is left of the run the last one came off, [eax, RUN-END), without walking it
    (mov edx ,(igc@ +i386-igc-run-end+)) (cmp eax edx) (jae walk)
    (sub edx eax) (cmp edx ecx) (jb walk)
    (mov ebx eax) (mov eax ,(igc@ +i386-igc-run-end+)) (jmp take)
    walk
    (call measure) (test ebx ebx) (jne take)
    (mov eax ,(igc@ +i386-igc-cursor+)) (call measure) (test ebx ebx) (je none)
    take
    ,(igc-put 'ebx +i386-igc-hint+)
    (mov ecx (@ ,*va-addr*)) ,(igc-put 'ecx +i386-igc-stash-va+)
    (mov ecx (@ ,*vl-addr*)) ,(igc-put 'ecx +i386-igc-stash-vl+)
    (mov (@ ,*vl-addr*) eax) ,(igc-put 'eax +i386-igc-gap-end+)
    (mov ecx ,(igc@ +i386-igc-want+)) (sub eax ecx) (mov (@ ,*va-addr*) eax)
    ,(igc-put 'eax +i386-igc-stash-obj+ +i386-igc-run-end+)
    (mov edi eax) ,(igc-kind-pointer 'edi) (shr ecx 4) (xor eax eax) (rep-stosb)  ; dead starts under it
    (jmp done)
    none
    (cmp ,(igc@ +i386-igc-done+) 1) (je compact) (ja exhausted)
    collect
    (call mark-all)
    ;; ---- a new cycle: nothing swept, no gap ----
    (mov eax ,(igc-from)) (mov (@ ,*va-addr*) eax) (mov (@ ,*vl-addr*) eax)
    ,(igc-put 'eax +i386-igc-cursor+ +i386-igc-hint+ +i386-igc-run-end+ +i386-igc-gap-end+)
    ,(igc-put 1 +i386-igc-done+)
    ;; under min(1 MB, a sixteenth) free is exhausted: it would collect at every other allocation
    (mov eax ,(igc-size)) (mov ecx eax) (shr ecx 4) (cmp ecx #x100000) (jbe least) (mov ecx #x100000)
    least
    (sub eax ,(igc@ +i386-igc-live+)) (cmp eax ecx) (jb exhausted)
    (cmp ,(igc@ +i386-igc-request+) 0) (je retry) (jmp compact)
    exhausted
    ,(lambda (buf) (i386-emit-heap-exhausted buf))))

(defun igc-compact-code ()
  `(compact
    (call mark-all)
    ;; ---- 1. every live granule gets #x20, every dead start 0, and the table each block's
    ;; destination: eax the granule, esi its kind byte's address, edi the destination, ebp the
    ;; object's end, ebx the table
    ,(flet ((block-start ()             ; the table entry, if a block starts at eax
              (i3a-with-labels (no)
                `((mov ecx eax) (sub ecx ,(igc-from)) (test ecx #x1F0) (jne ,no)
                  (shr ecx 7) (mov (m ebx 0 ecx 1) edi) ,no))))
       `((mov ebx ,(igc@ +i386-igc-ms-base+)) (mov eax ,(igc-from)) (mov edi eax)
         (mov esi eax) ,(igc-kind-pointer 'esi)
         plan (cmp eax ,(igc@ +i386-igc-hend+)) (jae planned)
         (movzb ecx (m esi)) (test ecx #x80) (je plan-free)
         (mov ebp eax) (add ebp 16) (and ecx 3) (cmp ecx 2) (je plan-granule)
         (mov edx (m eax)) (push ebx) ,(igc-object-size 'ecx 'edx 'dl 'ebx) (pop ebx)
         (lea ebp (m eax 0 ecx 1))
         plan-granule ,(block-start) (orb (m esi) #x20)
         (inc esi) (add eax 16) (add edi 16) (cmp eax ebp) (jb plan-granule) (jmp plan)
         plan-free ,(block-start) (movb (m esi) 0) (inc esi) (add eax 16) (jmp plan)
         planned))
    ;; ---- 2. every pointer: the roots', then the live objects' ----
    ,(igc-roots 'moved)
    (mov esi ,(igc-from)) ,(igc-kind-pointer 'esi)
    fix ,(igc-next-marked 'esi 'fixed)
    (mov edi esi) ,(igc-granule 'edi) (inc esi)
    (lea ebp (m edi 8)) (and eax 3) (cmp eax 2) (je fix-slot)
    (mov edx (m edi)) (movzb eax dl) ,(igc-leaf 'eax 'fix)
    (shr edx 8) (add edi 4) (lea ebp (m edi 0 edx 4))
    fix-slot (cmp edi ebp) (jae fix) (call moved) (add edi 4) (jmp fix-slot)
    fixed
    ;; ---- 3. the objects, upwards: each lands at or below itself, over granules already done
    ;; with.  edi the destination
    (mov edi ,(igc-from)) (mov ebx edi) ,(igc-kind-pointer 'ebx)
    move ,(igc-next-marked 'ebx 'all-moved)
    (mov esi ebx) ,(igc-granule 'esi)
    (mov ecx 16) (and eax 3) (cmp eax 2) (je move-sized)
    (mov edx (m esi)) ,(igc-object-size 'ecx 'edx 'dl 'ebp)
    move-sized (mov edx ecx) (shr edx 4)
    move-clear (movb (m ebx) 0) (inc ebx) (dec edx) (jne move-clear)
    (mov edx edi) ,(igc-kind-pointer 'edx) (movb (m edx) al)
    (shr ecx 2) (rep-movsd)
    (jmp move)
    all-moved
    ;; ---- one gap, as at the start ----
    (mov (@ ,*va-addr*) edi) (mov eax ,(igc@ +i386-igc-hend+)) (mov (@ ,*vl-addr*) eax)
    ,(igc-put 'eax +i386-igc-gap-end+ +i386-igc-cursor+ +i386-igc-hint+ +i386-igc-run-end+)
    ,(igc-put 0 +i386-igc-request+) ,(igc-put 2 +i386-igc-done+)
    (jmp retry)))

(defun igc-mark-all-code ()
  "Everything reachable: marked, and counted in LIVE."
  `(mark-all
    ,(igc-put -1 +i386-igc-need+)                        ; the sweep's rest: no marks left
    (mov eax ,(igc@ +i386-igc-cursor+)) (call sweep)
    (mov esi ,(igc@ +i386-igc-ms-base+)) (mov (m esi) 0) (add esi 4)
    ,(igc-put 0 +i386-igc-deferred+ +i386-igc-live+)
    ,(igc-roots 'scan)
    ;; ---- the deferred children, until a pass defers none ----
    again (cmp ,(igc@ +i386-igc-deferred+) 0) (je marked) ,(igc-put 0 +i386-igc-deferred+)
    (mov ecx ,(igc-from)) ,(igc-kind-pointer 'ecx)
    def-word (cmp ecx ,(igc@ +i386-igc-ms-base+)) (jae again)
    (test (m ecx) #x40404040) (jne def-byte) (add ecx 4) (jmp def-word)
    def-byte (testb (m ecx) #x40) (jne def-hit) (inc ecx) (jmp def-byte)
    def-hit (andb (m ecx) #xBF)
    (mov eax ecx) (and eax -4) ,(igc-put 'eax +i386-igc-rcur+)     ; this word again after the trace
    (mov ebx ecx) ,(igc-granule 'ebx) (movzb ecx (m ecx)) (call trace)
    (mov ecx ,(igc@ +i386-igc-rcur+)) (jmp def-word)
    marked (inc ,(igc-meta +i386-gc-off-count+)) (ret)))

(defun igc-scan-code ()
  "SCAN: edi = a slot's address; mark what it reaches.  TRACE: the same from the object ebx,
   already marked, with its kind in ecx.  Keeps esi; clobbers the rest."
  `(scan (mov eax (m edi))
    value ,(igc-check 'pop) ,(igc-mark)
    trace (and ecx 3) (cmp ecx 2) (jne object)
    (add ,(igc@ +i386-igc-live+) 16) (mov edi (m ebx 4)) (mov eax (m ebx))
    ,(igc-check 'cdr)
    (lea ebp (m edi -1)) (test ebp 7) (jne car-go)        ; the cdr is no pointer
    (cmp esi ,(igc@ +i386-igc-ms-end+)) (jae cdr-full) (mov (m esi) edi) (add esi 4)
    car-go ,(igc-mark) (jmp trace)
    cdr-full ,(igc-defer)
    cdr (mov eax edi) (jmp value)
    object (mov eax (m ebx)) ,(igc-object-size 'ecx 'eax 'al 'edx)
    (add ,(igc@ +i386-igc-live+) ecx) ,(igc-leaf 'edx 'pop)
    (shr eax 8) (lea edi (m ebx 4)) (lea ebp (m edi 0 eax 4))
    slots (cmp edi ebp) (jae pop) (mov eax (m edi)) (add edi 4) ,(igc-check 'slots)
    (cmp edi ebp) (jae slot-go)                           ; its last slot
    (lea eax (m esi 8)) (cmp eax ,(igc@ +i386-igc-ms-end+)) (ja slot-full)
    (mov (m esi) edi) (mov (m esi 4) ebp) (mov esi eax)
    slot-go ,(igc-mark) (jmp trace)
    slot-full ,(igc-defer) (jmp slots)
    pop (mov eax (m esi -4)) (test eax eax) (je scanned) (sub esi 4)
    (lea ecx (m eax -1)) (test ecx 7) (je value)
    (mov ebp eax) (sub esi 4) (mov edi (m esi)) (jmp slots)
    scanned (ret)))

(defun igc-moved-code ()
  "MOVED: the slot at edi names an object's new place: the block's, and 16 bytes for each live
   granule (#x20) before it in the block.  Clobbers eax, ebx, ecx, edx."
  `(moved (mov eax (m edi)) (lea ecx (m eax -1)) (test ecx 7) (jne unmoved)
    (mov edx eax) (and edx -16)
    (mov ecx edx) (sub ecx ,(igc-from)) (cmp ecx ,(igc-size)) (jae unmoved)
    ,(igc-kind-pointer 'edx) (movzb ebx (m edx))
    (test eax 8) (je moved-cons)
    (cmp ebx #xA1) (jne unmoved) (jmp moved-ok)
    moved-cons (cmp ebx #xA2) (jne unmoved)
    moved-ok
    (and ecx -512) (mov ebx ecx) (shr ebx 7) (add ebx ,(igc@ +i386-igc-ms-base+))
    (and eax 15) (add eax (m ebx)) (mov ebx eax)          ; the block's place, and the tag
    (add ecx ,(igc-from)) ,(igc-kind-pointer 'ecx)        ; the block's first kind byte
    (push esi) (xor eax eax)                              ; four byte sums
    sum-word (lea esi (m ecx 4)) (cmp esi edx) (ja sum-byte)
    (mov esi (m ecx)) (shr esi 5) (and esi #x01010101) (add eax esi) (add ecx 4) (jmp sum-word)
    sum-byte (cmp ecx edx) (jae summed)
    (movzb esi (m ecx)) (shr esi 5) (and esi 1) (add eax esi) (inc ecx) (jmp sum-byte)
    summed (imul eax eax #x01010101) (shr eax 24) (shl eax 4) (add ebx eax) (pop esi)
    (mov (m edi) ebx)
    unmoved (ret)))

(defun i386-emit-inplace-collector (buf entry)
  "Emit the collector, whose entry is the label ENTRY."
  (flet ((boot (name) (symbol-value (find-symbol name :modus.mvm))))
    (assert (and (= (boot "+LINUX-I386-IGC-BLOCK+") +i386-igc-block+)
                 (= (- (boot "+LINUX-I386-IGC-MAP+") (ash (boot "+LINUX-I386-HEAP-HINT+") -4))
                    +i386-igc-kind-bias+))
            () "i386: the boot stub and the collector disagree about where the kind bytes are"))
  (i386-emit-label buf entry)
  (let ((*i3a-buf* buf) (*i3a-labels* (make-hash-table :test 'eq)))
    (i3a-asm (list (igc-entry-code) (igc-compact-code) (igc-mark-all-code)
                   (igc-finder 'sweep t) (igc-finder 'measure nil)
                   (igc-scan-code) (igc-moved-code)))))
