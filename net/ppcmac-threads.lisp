;;;; ppcmac-threads.lisp -- cooperative threads on the bare PowerPC Mac.
;;;;
;;;; One CPU, no interrupts: a thread runs until it calls CO-YIELD (or a wait
;;;; that does: the net stack's YIELD and IO-DELAY do, once threads are on), and
;;;; the next live thread, round robin, resumes where it last yielded.  The
;;;; glass desk is thread 0 (the boot stack); the SSH server is the first one
;;;; spawned (scripts/ppcmac/ppcmac-desk.lisp).
;;;;
;;;; THE MACHINE UNDER IT (translate-ppc.lisp, #x0560 / #x0561, and the
;;;; collector's PARKED THREADS):
;;;;   %CO-SWITCH from to   saves this computation in save area FROM -- the
;;;;                        registers translated code keeps across a call, a
;;;;                        resume address, and the handler-case/catch state
;;;;                        [#x10000180, #x100009E0) -- and resumes TO's.
;;;;   %CO-FORK area top    saves this one in AREA (it resumes with 1) and goes
;;;;                        on below TOP with an empty handler stack (0).
;;;; Each is used in exactly one function of its own (%CO-SWITCH-1, %CO-START):
;;;; nothing may be live across them.  The heap is shared (r19/r20 are never
;;;; switched); the collector roots every parked thread through the table at
;;;; #x07240000 that %CO-PARK-TABLE writes before each switch, and scans the
;;;; running one's stack up to the Cheney block's stack_base (#x10000058), which
;;;; every switch sets to the target's stack top.
;;;;
;;;; PER-THREAD STATE: the handler state (in the save area, by the trap), a
;;;; stack, a handler-frame extension region, and the specials in *CO-SPECIALS*
;;;; -- the printer and stream variables and the runtime's per-computation state
;;;; (the list net/bare-threads.lisp binds for a Pi thread), saved and restored
;;;; at every switch whether bound or only set.  Every other special a thread
;;;; BINDS is its own through the binding log (BINDINGS, below).
;;;;
;;;; PREEMPTION.  A spawned thread (CO-SPAWN's PREEMPT, T by default) gets a
;;;; time slice: the switch to it writes a deadline (TBL's low 29 bits, + CO-SLICE-MS, 10 ms)
;;;; to #x07240FF4, and a SAFEPOINT -- a loop back-edge, in code compiled at run
;;;; time, of a function holding no raw word -- yields past it: native code by
;;;; translate-ppc's PPC-EMIT-PREEMPT-CHECK (calling %CO-PREEMPT), interpreted
;;;; code by %INTERP-SAFEPOINT.  Thread 0, the desk, gets deadline 0: it yields
;;;; only where it did.  The image's own (AOT) code has no safepoints, so the
;;;; net stack and the runtime are never preempted.  (CO-PREEMPTION NIL) turns
;;;; it off.  No interrupts are involved.
;;;;
;;;; MEMORY (boot/boot-ppcmac.lisp's map; DBAT0, cacheable):
;;;;   #x07240000            the parked table: count, then (save area, stack top)
;;;;   #x07240FE8            the time slice in ms (CO-SLICE-MS; 0: 10)
;;;;   #x07240FEC            1 while preemption is on (CO-PREEMPTION)
;;;;   #x07240FF0            1 once CO-INIT has run
;;;;   #x07240FF4            the running thread's deadline (0: none), zeroed at boot
;;;;   #x07240FFC            safepoints until the clock is read again (one in 16 reads it)
;;;;   #x07241000 + #x900*i  thread i's save area (+PPC-CO-SAVE-BYTES+, #x8A0),
;;;;                         to #x07265000
;;;;   THREADS 1..3 ARE BIG, 4..63 SMALL (CO-SPAWN's SIZE):
;;;;   [#x02360000 + 2M*(i-1), +2M)        big thread i's stack
;;;;   [#x02960000 + 96K*(i-4), +96K)      small thread i's stack, to #x02F00000
;;;;                         -- between the image (to ~#x02290000 with its BSS
;;;;                         in 2026-12; the build stops one past #x02360000)
;;;;                         and the native tier's code (#x02F00000).  A small
;;;;                         stack is 96 KB: bobbin's whole suite went 22 KB deep
;;;;                         at most (CO-STACK-HIGH-WATER).  No guard
;;;;                         page: a canary at the bottom, checked at every switch;
;;;;                         the rest is filled with it at spawn, so
;;;;                         CO-STACK-HIGH-WATER can say how deep a thread went.
;;;;   #x07268000 + 128K*(i-1)  big thread i's handler-frame extension (4096
;;;;                         frames), to #x072C8000
;;;;   #x07420000 + 8K*(i-4)    small thread i's (256 frames), to #x07498000:
;;;;                         between SSH-IPC (to #x07416000) and the b43's rings
;;;;                         (#x07500000)
;;;; Thread 0's handler extension stays the boot's (#x07000000), its stack the
;;;; boot stack.

(defun %co-max () 64)
(defun %co-big-p (i) (<= 1 i 3))
(defun %co-area (i) (+ #x07241000 (* i #x900)))
(defun %co-stack-low (i)
  (if (%co-big-p i) (+ #x02360000 (* (- i 1) #x200000)) (+ #x02960000 (* (- i 4) #x18000))))
(defun %co-stack-top-of (i)
  (+ (%co-stack-low i) (if (%co-big-p i) #x200000 #x18000)))
(defun %co-ext (i)
  (if (%co-big-p i) (+ #x07268000 (* (- i 1) #x20000)) (+ #x07420000 (* (- i 4) #x2000))))
(defun %co-ext-frames (i) (if (%co-big-p i) #x1000 #x100))
(defun %co-active-p () (= (mem-ref #x07240FF0 :u32) 1))

;; kernel DEFVARs' initforms do not run: CO-INIT sets these
(defvar *co-current*)
(defvar *co-last*)            ; the last thread but the desk to run (%CO-NEXT)
(defvar *co-state*)          ; per thread: 0 free, 1 live, 2 dead
(defvar *co-fns*)
(defvar *co-tops*)           ; per thread: its stack top
(defvar *co-saved*)          ; per thread: its specials' values while parked
(defvar *co-specials*)
(defvar *co-cells*)          ; each special's (key . value) pair, as *co-specials*
(defvar *co-preempt*)        ; per thread: T when its time slices end
(defvar *co-kill*)           ; per thread: T once CO-KILL asked it to end
(defvar *co-wait-on*)        ; per thread: NIL running/runnable, else what it waits for
(defvar *co-wait-addr*)      ;   (:WORD: until the u32 there is not *CO-WAIT-VAL*;
(defvar *co-wait-val*)       ;    :CELL: the same of a sync cell's 64-bit word;
(defvar *co-wait-dl*)        ;    and/or until the deadline, 0 = none; :WAKE: CO-WAKE)
(defvar *co-registered*)     ; per-computation specials (REGISTER-PER-COMPUTATION-SPECIAL)

(defun %co-special-names ()
  "The specials a thread keeps of its own, by name: they live in COMMON-LISP,
   MODUS.RUNTIME (the condition system's, unexported) or MODUS-INT, so they are
   found at run time rather than read here."
  '("*STANDARD-OUTPUT*" "*STANDARD-INPUT*" "*ERROR-OUTPUT*" "*TRACE-OUTPUT*"
    "*QUERY-IO*" "*DEBUG-IO*" "*TERMINAL-IO*" "*PACKAGE*" "*READTABLE*"
    "*PRINT-BASE*" "*PRINT-RADIX*" "*PRINT-ESCAPE*" "*PRINT-PRETTY*" "*PRINT-READABLY*"
    "*PRINT-CIRCLE*" "*PRINT-CASE*" "*PRINT-LEVEL*" "*PRINT-LENGTH*" "*READ-BASE*"
    "*READ-EVAL*" "*MVM-LAST-MV*" "*NLX-STATE-SERIAL*" "*CURRENT-CONDITION*"
    "*CATCH-ACTIVE*" "*RESTART-STACK*" "*HANDLER-BIND-STACK*"
    "*HANDLER-BIND-EFFECTIVE-SKIP*" "*RESTART-FRAME-CONDITION-MAP*"
    "*%RC-ASSOCIATING-FRAMES*" "*RESTART-CONDITION-ASSOC*"
    "*SIGNAL-WALK-DEPTH*" "*RESTARTS-BEING-INVOKED*" "*RESTART-INVOKING-P*"
    "*RESTART-CASE-RESULT*" "*RC-INVOKED-RESTART*" "*FORMAT-ITER-ESCAPE*"
    "*WRITE-OBJECT-BUDGET*" "*%CIRC-NEXT*" "*%PPX-STACK*" "*%PP-CTX*"
    "*LOAD-ERROR-CONDITION*" "*%LOAD-DEPTH*" "*%NEXT-METHODS*" "*%CURRENT-GF-ARGS*"
    "*%CURRENT-GF*" "*%DMC-CALL-ARGS*" "*CATCH-TAG*" "*CATCH-VALUE*" "*CATCH-VALUES*"
    "*CATCH-TAGS*" "*JIT-NATIVE-RAN*" "*JIT-INHIBIT*"))

(defun %co-find-special (name)
  (let ((hit nil))
    (dolist (p '("COMMON-LISP" "MODUS.RUNTIME" "MODUS-INT") hit)
      (unless hit
        (let ((pkg (find-package p)))
          (when pkg
            (let ((s (find-symbol name pkg)))
              (when (and s (boundp s)) (setq hit s)))))))))

(defun %co-special-list ()
  (let ((out nil))
    (dolist (n (%co-special-names) out)
      (let ((s (%co-find-special n)))
        (when (and s (not (member s out))) (setq out (cons s out)))))))

;;; PER-COMPUTATION SPECIALS.  Specials are shallow-bound here (a LET writes the
;;; global cell), so a special a thread binds is its own only if the switch saves
;;; and restores it: the list above, and every symbol registered here -- the
;;; portable interface hosted threads have (net/hosted-sync.lisp), with the same
;;; meaning: each thread started afterwards begins with its own NIL.  A thread
;;; already running keeps seeing the value it saw.  An actor layer's own state
;;; (a library's *SELF*) belongs here; so does SB-THREAD:*CURRENT-THREAD*.
(defun register-per-computation-special (symbol)
  "Declare SYMBOL's value per-computation state: saved and restored at every
   thread switch, NIL in each thread started from now on.  SYMBOL."
  (%co-add-special symbol)
  (unless (member symbol *co-registered*)
    (setq *co-registered* (cons symbol *co-registered*)))
  symbol)

(defun %co-add-special (symbol)
  "Save and restore SYMBOL at every switch, a new thread starting with the value
   it has outside its spawner's bindings (as the specials in %CO-SPECIAL-NAMES
   do).  Every thread's
   saved vector grows first and the list last, with no slice ending between:
   a switch in that window saved into a vector one too short."
  (co-init)
  (unless (member symbol *co-specials*)
    (unless (boundp symbol) (setf (symbol-value symbol) nil))
    (let ((dl (mem-ref #x07240FF4 :u32))
          (v (symbol-value symbol))
          (n (+ (length *co-specials*) 1)))
      (setf (mem-ref #x07240FF4 :u32) 0)          ; no safepoint switches here
      ;; each thread's saved copy grows by one: what the global holds now (the
      ;; running thread's is saved at its next switch anyway)
      (dotimes (i (%co-max))
        (let ((old (svref *co-saved* i))
              (new (make-array n :initial-element v)))
          (dotimes (k (length old)) (setf (svref new k) (svref old k)))
          (setf (svref *co-saved* i) new)))
      (setq *co-specials* (append *co-specials* (list symbol))
            *co-cells* (append *co-cells* (list (%co-cell symbol))))
      (%co-log-pairs-clear)               ; its bindings are not swapped any more
      (setf (mem-ref #x07240FF4 :u32) dl)))
  symbol)

(defun %co-fresh-state ()
  "A new thread's condition system and CATCH state: empty; its registered
   per-computation specials NIL."
  (dolist (n '("*HANDLER-BIND-STACK*" "*RESTART-STACK*" "*CATCH-ACTIVE*"
               "*CURRENT-CONDITION*" "*CATCH-TAGS*" "*CATCH-TAG*" "*RESTARTS-BEING-INVOKED*"))
    (let ((s (%co-find-special n)))
      (when s (setf (symbol-value s) nil))))
  (dolist (s *co-registered*) (setf (symbol-value s) nil)))

(defun co-init ()
  "Make the running computation thread 0.  Idempotent."
  (unless (%co-active-p)
    (setq *co-current* 0)
    (setq *co-last* 0)
    (setq *co-state* (make-array (%co-max) :initial-element 0))
    (setq *co-fns* (make-array (%co-max) :initial-element nil))
    (setq *co-tops* (make-array (%co-max) :initial-element 0))
    (setq *co-specials* (%co-special-list))
    (setq *co-cells* (mapcar #'%co-cell *co-specials*))
    (setq *co-preempt* (make-array (%co-max) :initial-element nil))
    (setq *co-kill* (make-array (%co-max) :initial-element nil))
    (setq *co-wait-on* (make-array (%co-max) :initial-element nil))
    (setq *co-wait-addr* (make-array (%co-max) :initial-element 0))
    (setq *co-wait-val* (make-array (%co-max) :initial-element 0))
    (setq *co-wait-dl* (make-array (%co-max) :initial-element 0))
    (setq *co-registered* nil)
    (setf (mem-ref #x07240FF4 :u32) 0)
    (setf (mem-ref #x07240FFC :u32) 1)
    (setf (mem-ref #x07240FEC :u32) 1)
    (setq *co-saved* (make-array (%co-max) :initial-element nil))
    (dotimes (i (%co-max))
      (setf (svref *co-saved* i) (make-array (length *co-specials*) :initial-element nil)))
    (setq *co-logs* (make-array (%co-max) :initial-element nil))
    (setq *co-log-ns* (make-array (%co-max) :initial-element 0))
    (setq *co-log-pairs* (make-array 256 :initial-element nil))
    (setq *co-log-kept* (make-array 256 :initial-element nil))
    (setq *co-log* (make-array 384 :initial-element nil) *co-log-n* 0)
    (setf (mem-ref #x10000D60 :u32) 1)      ; from here on bindings are logged
    (setf (svref *co-state* 0) 1)
    (setf (svref *co-tops* 0) (mem-ref #x10000058 :u32))   ; the boot stack's base
    (setf (mem-ref #x07240000 :u32) 0)
    (setf (mem-ref #x07240FF0 :u32) 1))
  t)

;;; THE SWITCH SAVES AND RESTORES THE SPECIALS THROUGH THEIR PAIRS.  A global's
;;; value is the CDR of its (key . value) pair in the globals table, a pair that
;;; is never re-consed or removed (prelude SET-SYMBOL-VALUE, %HT-PINNED-P) --
;;; compiled code caches the same pairs.  SYMBOL-VALUE and SET work out the key
;;; (package tests, a name hash) and look it up every time: 0.26 ms to save and
;;; 0.40 ms to restore 51 specials under QEMU, nearly all of a switch.  Through
;;; the pairs: 0.025 and 0.018 ms.  The pair also carries an unbound value as the
;;; unbound marker.  Not while the hosted runtime's per-thread bindings are armed
;;; (#x10000DB8): a value may live elsewhere then; nor for a symbol with no pair.
(defun %co-cell (symbol)
  "SYMBOL's (key . value) pair in the globals table, or NIL."
  (ignore-errors (%gv-cell (modus.runtime::%sym-global-key symbol))))

(defun %co-save-specials (i)
  (let ((v (svref *co-saved* i)) (k 0) (direct (eql (mem-ref #x10000DB8 :u32) 0))
        (cells *co-cells*))
    (dolist (s *co-specials*)
      (let ((c (car cells)))
        (setf (svref v k) (if (and direct c) (cdr c) (symbol-value s))))
      (setq k (+ k 1) cells (cdr cells)))))

(defun %co-restore-specials (i)
  (let ((v (svref *co-saved* i)) (k 0) (direct (eql (mem-ref #x10000DB8 :u32) 0))
        (cells *co-cells*))
    (dolist (s *co-specials*)
      (let ((c (car cells)))
        (if (and direct c) (set-cdr c (svref v k)) (setf (symbol-value s) (svref v k))))
      (setq k (+ k 1) cells (cdr cells)))))

;;; BINDINGS.  Specials are shallow-bound here: a LET or PROGV writes the global's
;;; pair and puts the old value back when it is left.  A thread switched away from
;;; inside one left its value for the others to read -- secp256k1's per-call scratch
;;; buffers were then shared by whoever ran next ("ECDH produced the point at
;;; infinity", a public key that is not on the curve).  So every binding is logged
;;; (mvm/compiler.lisp %CO-LOG-P: pushed before the bind, popped after its cleanup's
;;; restore), and a switch swaps the leaving thread's values out, last binding
;;; first, and the coming thread's in, first binding first.  While a thread is
;;; parked its log holds the values it bound, and the globals hold the global ones.
;;; The cost is the live bindings', not the program's specials'.
;;;
;;; AN ENTRY IS THREE WORDS: the key (a name hash); OUT, the value outside the
;;; binding -- what the LET saved, or what another thread has set the global to
;;; since -- and, while parked, the bound value instead; and the value the LET
;;; saved, by which its cleanup knows the entry for its own.
;;;
;;; THE SPECIALS IN *CO-SPECIALS* ARE NOT SWAPPED: a switch writes every one of them
;;; from the coming thread's saved vector anyway, and what it finds there is the
;;; leaving thread's, not the global.  A new thread starts outside its spawner's
;;; bindings, of those too (%CO-LOG-LEAVE).
(defvar *co-log*)            ; the running thread's log ...
(defvar *co-log-n*)          ; ... and how much of it is used, in words
(defvar *co-logs*)           ; per thread, while parked
(defvar *co-log-ns*)
(defvar *co-log-pairs*)      ; key -> its pair, direct-mapped (a pair never leaves its table)
(defvar *co-log-kept*)       ; the same slot: T when the pair is one of *CO-CELLS*

(defun %co-log-push (key saved)
  "A LET or PROGV is about to bind the global KEY, which holds SAVED."
  (when (%co-active-p)
    (let ((v *co-log*) (n *co-log-n*))
      (when (>= (+ n 3) (length v))
        (let ((new (make-array (* 2 (length v)) :initial-element nil)))
          (dotimes (k n) (setf (svref new k) (svref v k)))
          (setq v new *co-log* new)))
      (setf (svref v n) key)
      (setf (svref v (+ n 1)) saved)
      (setf (svref v (+ n 2)) saved)
      (setq *co-log-n* (+ n 3))))
  saved)

(defun %co-log-pop (key saved)
  "The cleanup of the binding of KEY that saved SAVED, which it has restored.  A
   LET* that was left before it bound KEY finds another's entry on top, or none."
  (when (%co-active-p)
    (let ((v *co-log*) (n (- *co-log-n* 3)))
      (when (and (>= n 0) (eq (svref v n) key) (eq (svref v (+ n 2)) saved))
        (let ((out (svref v (+ n 1))))
          (setf (svref v (+ n 1)) nil)
          (setf (svref v (+ n 2)) nil)
          (setq *co-log-n* n)
          ;; set by another thread meanwhile: that is the global value now
          (unless (eq out saved)
            (let ((p (%gv-cell key))) (when p (set-cdr p out))))))))
  saved)

(defun %co-log-pairs-clear ()
  (dotimes (i 256) (setf (svref *co-log-pairs* i) nil)))

(defun %co-log-pair (key)
  "KEY's pair, or NIL; *CO-LOG-KEPT*'s slot says whether the switch keeps it itself."
  (let* ((k (logand key 255)) (p (svref *co-log-pairs* k)))
    (if (and p (eq (car p) key))
        p
        (let ((c (%gv-cell key)) (kept nil))
          (when c
            (dolist (x *co-cells*) (when (eq x c) (setq kept t)))
            (setf (svref *co-log-kept* k) kept)
            (setf (svref *co-log-pairs* k) c))
          c))))

(defun %co-log-swap (v k)
  "The value of entry K of log V and its global change places."
  (let ((p (%co-log-pair (svref v k))))
    (when (and p (not (svref *co-log-kept* (logand (svref v k) 255))))
      (let ((now (cdr p)))
        (set-cdr p (svref v (+ k 1)))
        (setf (svref v (+ k 1)) now)))))

(defun %co-log-park (i)
  "The running thread I's bindings out, last first, and its log put away."
  (let ((v *co-log*) (k (- *co-log-n* 3)))
    (loop (when (< k 0) (return nil))
          (%co-log-swap v k)
          (setq k (- k 3))))
  (setf (svref *co-logs* i) *co-log*)
  (setf (svref *co-log-ns* i) *co-log-n*))

(defun %co-log-resume (j)
  "Thread J's log, its bindings back in, first first."
  (setq *co-log* (svref *co-logs* j) *co-log-n* (svref *co-log-ns* j))
  (let ((v *co-log*) (n *co-log-n*) (k 0))
    (loop (when (>= k n) (return nil))
          (%co-log-swap v k)
          (setq k (+ k 3)))))

(defun %co-log-leave (i)
  "For a thread the parked thread I spawns: the specials the switch keeps, as they
   are outside I's bindings."
  (let ((v (svref *co-logs* i)) (k (- (svref *co-log-ns* i) 3)))
    (loop (when (< k 0) (return nil))
          (let ((p (%co-log-pair (svref v k))))
            (when (and p (svref *co-log-kept* (logand (svref v k) 255)))
              (set-cdr p (svref v (+ k 2)))))
          (setq k (- k 3)))))

(defun co-bindings ()
  "How many bindings the running thread is inside."
  (if (%co-active-p) (floor *co-log-n* 3) 0))

(defun %co-park-table (running)
  "The collector's parked table: every live thread but RUNNING."
  (let ((n 0) (a #x07240004))
    (dotimes (i (%co-max))
      (when (and (= (svref *co-state* i) 1) (/= i running))
        (setf (mem-ref a :u32) (%co-area i))
        (setf (mem-ref (+ a 4) :u32) (svref *co-tops* i))
        (setq a (+ a 8) n (+ n 1))))
    (setf (mem-ref #x07240000 :u32) n)))

(defun %co-fill-stack (i)
  "Thread I's stack, below where it starts, filled with the canary word (its
   lowest word is the one each switch checks)."
  (let ((a (%co-stack-low i)) (top (- (%co-stack-top-of i) 256)))
    (loop (when (>= a top) (return nil))
          (setf (mem-ref a :u32) #x0CA4A121)
          (setq a (+ a 4)))))

(defun co-stack-high-water (i)
  "How many bytes of thread I's stack have been used since it was spawned (the
   canary fill's untouched words are the rest)."
  (let ((a (+ (%co-stack-low i) 4)) (top (%co-stack-top-of i)))
    (loop (when (or (>= a top) (/= (mem-ref a :u32) #x0CA4A121)) (return (- top a)))
          (setq a (+ a 4)))))

(defun %co-canary-ok-p (i)
  (or (= i 0) (= (mem-ref (%co-stack-low i) :u32) #x0CA4A121)))

;; the two primitives, each alone in its function
(defun %co-switch-1 (from to) (%co-switch from to))

(defun %co-start (area top)
  ;; parent: 1 when it is resumed; child: on its own stack, and it must never
  ;; return from here or TAIL-call out of here -- its frame pointer is still the
  ;; parent's, so a return or a tail call would land on the parent's stack.
  ;; Hence the calls in non-tail positions and the LOOP after them.
  (if (eql (%co-fork area top) 0)
      (progn (%co-child-main) (%co-dead-loop) (loop))
      1))



(defun %co-switch-to (j)
  "Park the running thread, resume J (live, not running)."
  (let ((i *co-current*))
    (unless (%co-canary-ok-p i)
      (write-string-serial "co: STACK OVERFLOW in thread ") (print-dec i) (write-char-serial 10))
    ;; Everything that can allocate (and so collect) comes first, while the
    ;; collector's stack_base (#x10000058) is still this stack's top: a GC with
    ;; the target's top there scanned the wrong range and lost this stack's
    ;; roots (objects moved under it: stale vectors, code read as data).  From
    ;; the stack_base store to the trap nothing allocates.
    (let ((from (%co-area i)) (to (%co-area j)) (top (svref *co-tops* j)))
      (%co-save-specials i)
      (%co-log-park i)
      (%co-arm j)
      (%co-park-table j)
      (%co-log-resume j)
      (%co-restore-specials j)
      (setq *co-current* j)
      (setf (mem-ref #x10000058 :u32) top)
      (%co-switch-1 from to))
    ;; resumed: whoever switched here restored ours and set *CO-CURRENT*
    nil))

(defun %co-next (i)
  "The next thread after I that is live and not waiting; I when there is none.
   THE DESK FIRST: thread 0 follows every other thread when it is ready, and the
   others go round robin between its turns (*CO-LAST*, the last of them to run).
   In the round with them it waited out a whole time slice of each busy one: a
   PowerBook's desk took 10 to 20 turns a second while the gateway started."
  (let ((j i))
    (if (= i 0)
        (setq j *co-last*)
        (progn
          (setq *co-last* i)
          (when (and (= (svref *co-state* 0) 1) (%co-ready-p 0)) (return-from %co-next 0))))
    (dotimes (k (%co-max) i)
      (setq j (if (< (+ j 1) (%co-max)) (+ j 1) 0))
      (when (and (/= j i) (= (svref *co-state* j) 1) (%co-ready-p j)) (return j)))))

;;; WAITING.  A thread that waits is skipped by the scheduler until what it
;;; waits for is true -- tested here, between switches, so a waiting thread
;;; costs no turn.  The clock is RDTSC's ticks (the timebase >> 16: 1526 Hz on
;;; QEMU mac99, ~280 Hz on a PowerBook6,4), kept to 30 bits: a fixnum read in
;;; one trap.  Not GET-INTERNAL-REAL-TIME: its microseconds are past ppc32's
;;; fixnums, so every read made bignums -- 0.63 ms under QEMU, and the
;;; scheduler read it for every waiting thread at every switch.
(defun %co-now () (logand (rdtsc) #x3FFFFFFF))
(defun %co-ticks (ms)
  "MS milliseconds in clock ticks, at least 1 and at most 2^27."
  (min #x7FFFFFF (max 1 (ceiling (* ms (cntfrq)) 1000))))
(defun %co-elapsed-ms (start)
  "Milliseconds since START, a %CO-NOW (fixnums for 5 minutes and more)."
  (floor (* (logand (- (%co-now) start) #x3FFFFFFF) 1000) (max 1 (cntfrq))))
(defun %co-deadline (ms)
  "The deadline MS milliseconds from now (never 0), at most 2^27 ticks ahead."
  (let ((d (logand (+ (%co-now) (%co-ticks ms)) #x3FFFFFFF)))
    (if (= d 0) 1 d)))
(defun %co-passed-p (d)
  (and (/= d 0) (< (logand (- (%co-now) d) #x3FFFFFFF) #x20000000)))

(defun %co-ready-p (j)
  (let ((on (svref *co-wait-on* j)))
    (or (null on)
        (%co-passed-p (svref *co-wait-dl* j))
        (and (eq on :word) (/= (mem-ref (svref *co-wait-addr* j) :u32) (svref *co-wait-val* j)))
        (and (eq on :cell) (/= (%gc-read64 (svref *co-wait-addr* j)) (svref *co-wait-val* j))))))

;;; NOBODY HAS ANYTHING TO DO: the processor rests a moment before it looks again
;;; (translate-ppc's TRAP #x0571, operation 16).  Looking at once, a PowerBook6,4 at
;;; its full clock was at 70 C with the fan on, its desk doing nothing.
(defvar *co-rest-us* 200 "Microseconds of a rest; 0: none.")
(defvar *co-rests* 0 "Rests taken, mod 2^28: how idle the processor is (scripts/ppcmac/ppcmac-power.lisp).")
(defun %co-rest ()
  (let ((us *co-rest-us*))
    (when (> us 0)
      ;; the timebase's rate >> 16 is at #x07F80118, tagged: fixnums throughout
      (setf (mem-ref #x07F80188 :u32)
            (floor (* (floor (* (ash (mem-ref #x07F80118 :u32) -1) 8192) 125) us) 1000))
      (setf (mem-ref #x07F80184 :u32) 16)
      (%ppcmac-phys)
      (setq *co-rests* (logand (+ *co-rests* 1) #xFFFFFFF))))
  nil)

(defun %co-wait (on addr val deadline)
  "Park this thread until it is ready (%CO-READY-P) for ON (:WORD, :CELL or
   :WAKE), ADDR, VAL and DEADLINE (0: none), letting the others run.  T when
   the wait ended by its condition or CO-WAKE, NIL by the deadline.  With
   threads off, or no other thread to run, it waits here."
  (co-init)
  (let ((i *co-current*))
    (setf (svref *co-wait-addr* i) addr)
    (setf (svref *co-wait-val* i) val)
    (setf (svref *co-wait-dl* i) deadline)
    (setf (svref *co-wait-on* i) on)
    (loop
      (when (or (null (svref *co-wait-on* i))
                (and (not (eq on :wake)) (%co-ready-p i) (not (%co-passed-p deadline))))
        (setf (svref *co-wait-on* i) nil)
        (return t))
      (when (%co-passed-p deadline)
        (setf (svref *co-wait-on* i) nil)
        (return nil))
      (unless (co-yield) (%co-rest)))))

(defun co-wake (j)
  "End thread J's wait (%CO-WAIT), if it is waiting."
  (when (and (%co-active-p) (integerp j) (< -1 j (%co-max)))
    (setf (svref *co-wait-on* j) nil))
  nil)

(defun co-sleep-ms (ms)
  "Wait MS milliseconds, the other threads running meanwhile."
  (let ((left (max 0 ms)))
    (loop (when (<= left 0) (return nil))
          (let ((step (min left 60000)))
            (%co-wait :wake 0 0 (%co-deadline step))
            (setq left (- left step)))))
  nil)

;; the deadline word's arithmetic: TBL's low 29 bits (%TIMEBASE-RAW), mod 2^29
(defun %co-slice ()
  "Timebase ticks in a time slice: CO-SLICE-MS milliseconds (+PPC-MAC-TB-RATE+
   holds rate >> 16, tagged).  Fixnums throughout: rate >> 16 * 65536 * ms was
   past ppc32's fixnums (a bignum on every switch to a preempted thread), as
   (rate >> 16) * 8192 / 125 -- ticks per ms -- * ms is not."
  (max 1 (* (floor (* (ash (mem-ref #x07F80118 :u32) -1) 8192) 125) (co-slice-ms))))

(defun co-slice-ms (&optional ms)
  "A preempted thread's time slice in milliseconds (10 until set); with MS, set
   it (1..1000) from the next switch.  Kept at #x07240FE8, zeroed at boot."
  (when (and (integerp ms) (<= 1 ms 1000))
    (setf (mem-ref #x07240FE8 :u32) ms))
  (let ((v (mem-ref #x07240FE8 :u32)))
    (if (<= 1 v 1000) v 10)))

(defun %co-arm (j)
  "Thread J is about to run: its deadline, or 0 when it is not preempted."
  (setf (mem-ref #x07240FFC :u32) 1)            ; its first safepoint reads the clock
  (setf (mem-ref #x07240FF4 :u32)
        (if (and (= (mem-ref #x07240FEC :u32) 1) (svref *co-preempt* j))
            (let ((d (logand (+ (%timebase-raw) (%co-slice)) #x1FFFFFFF)))
              (if (= d 0) 1 d))
            0)))

(defun %co-due-p ()
  (let ((d (mem-ref #x07240FF4 :u32)))
    (and (/= d 0) (not (logbitp 28 (logand (- (%timebase-raw) d) #x1FFFFFFF))))))

(defun %co-preempt ()
  "A safepoint found the time slice over: the next thread's turn, then a fresh
   slice (also when there was nobody to switch to).
   THE MULTIPLE VALUES STAY PUT.  A safepoint can stand between a VALUES and the
   loop that collects it (MULTIPLE-VALUE-LIST's own back-edge), or inside the
   loop that stores them (VALUES-LIST's), and the buffer (#x10000098, 8 bytes a
   value, 20 after the first; the count at #x10000090) is shared by every thread
   and by the scheduler itself: %CO-SLICE's FLOOR left its remainder as the
   interrupted code's second value, whoever ran next aside.  So the buffer is
   locals across the switch (a stack is a root, moved values and all), one
   variable each: nothing here may call before they are read.  ALL of it, not
   what the count covers: VALUES-LIST stores the count last."
  (let* ((n (mem-ref #x10000090 :u64))
         (v1 (mem-ref #x10000098 :u64))
         (v2 (mem-ref #x100000A0 :u64))
         (v3 (mem-ref #x100000A8 :u64))
         (v4 (mem-ref #x100000B0 :u64))
         (v5 (mem-ref #x100000B8 :u64))
         (v6 (mem-ref #x100000C0 :u64))
         (v7 (mem-ref #x100000C8 :u64))
         (v8 (mem-ref #x100000D0 :u64))
         (v9 (mem-ref #x100000D8 :u64))
         (v10 (mem-ref #x100000E0 :u64))
         (v11 (mem-ref #x100000E8 :u64))
         (v12 (mem-ref #x100000F0 :u64))
         (v13 (mem-ref #x100000F8 :u64))
         (v14 (mem-ref #x10000100 :u64))
         (v15 (mem-ref #x10000108 :u64))
         (v16 (mem-ref #x10000110 :u64))
         (v17 (mem-ref #x10000118 :u64))
         (v18 (mem-ref #x10000120 :u64))
         (v19 (mem-ref #x10000128 :u64))
         (v20 (mem-ref #x10000130 :u64)))
    (co-yield)
    (when (%co-active-p) (%co-arm *co-current*))
    (setf (mem-ref #x10000098 :u64) v1)
    (setf (mem-ref #x100000A0 :u64) v2)
    (setf (mem-ref #x100000A8 :u64) v3)
    (setf (mem-ref #x100000B0 :u64) v4)
    (setf (mem-ref #x100000B8 :u64) v5)
    (setf (mem-ref #x100000C0 :u64) v6)
    (setf (mem-ref #x100000C8 :u64) v7)
    (setf (mem-ref #x100000D0 :u64) v8)
    (setf (mem-ref #x100000D8 :u64) v9)
    (setf (mem-ref #x100000E0 :u64) v10)
    (setf (mem-ref #x100000E8 :u64) v11)
    (setf (mem-ref #x100000F0 :u64) v12)
    (setf (mem-ref #x100000F8 :u64) v13)
    (setf (mem-ref #x10000100 :u64) v14)
    (setf (mem-ref #x10000108 :u64) v15)
    (setf (mem-ref #x10000110 :u64) v16)
    (setf (mem-ref #x10000118 :u64) v17)
    (setf (mem-ref #x10000120 :u64) v18)
    (setf (mem-ref #x10000128 :u64) v19)
    (setf (mem-ref #x10000130 :u64) v20)
    (setf (mem-ref #x10000090 :u64) n)
    nil))

(defun %co-check-kill ()
  "A thread back from a switch: end it here when CO-KILL asked."
  (let ((i *co-current*))
    (when (and (> i 0) (svref *co-kill* i))
      (throw '%co-kill nil))))

;; the interpreter's seam (mvm/interp.lisp): a SAFEPOINT in interpreted code
(defun %interp-safepoint ()
  (when (%co-due-p) (%co-preempt)))

(defun co-preemption (on)
  "Turn preemption on or off; the new setting applies from the next switch."
  (setf (mem-ref #x07240FEC :u32) (if on 1 0))
  (unless on (setf (mem-ref #x07240FF4 :u32) 0))
  (and on t))

(defun co-yield ()
  "Let the next live thread run; back here when its turn comes round.  Free
   when threads are off or there is no other thread: then NIL."
  (let ((ran nil))
    (when (%co-active-p)
      (let ((j (%co-next *co-current*)))
        (when (/= j *co-current*) (setq ran t) (%co-switch-to j)))
      (%co-check-kill))
    ran))

(defun co-yield-if-due ()
  "CO-YIELD when this thread has run 2 ms (at least a tick) since the last
   yield: the board's IO-DELAY calls it, so counted waits stay fast and the
   others still run."
  (when (%co-active-p)
    (let ((now (%co-now)) (last (mem-ref #x07240FF8 :u32)))
      (when (>= (logand (- now last) #x3FFFFFFF) (%co-ticks 2))
        (co-yield)
        (setf (mem-ref #x07240FF8 :u32) (%co-now)))))
  nil)

(defun %co-free-slot (size)
  "A free thread slot for SIZE: :BIG (1..3 only), :SMALL (4.. first, then a big
   one) or :ANY (a big one first).  NIL when there is none."
  (let ((big nil) (small nil))
    (dotimes (i (%co-max))
      (when (and (> i 0) (/= (svref *co-state* i) 1))
        (if (%co-big-p i)
            (unless big (setq big i))
            (unless small (setq small i)))))
    (case size
      (:big big)
      (:small (or small big))
      (t (or big small)))))

(defun co-spawn (fn &optional (preempt t) (size :any))
  "Run FN in a new thread, at once; this one resumes at its next turn.  With
   PREEMPT (the default) the thread is preempted when its time slice is over.
   SIZE picks its stack: :BIG (2 MB, three of them), :SMALL (96 KB, 60), or
   :ANY (a big one while one is free).  The thread's number, or NIL when none
   is free."
  (co-init)
  (let ((k (%co-free-slot size)))
    (when k
      (let ((parent *co-current*))
        (setf (svref *co-fns* k) fn)
        (setf (svref *co-preempt* k) (and preempt t))
        (setf (svref *co-kill* k) nil)
        (setf (svref *co-wait-on* k) nil)
        (setf (svref *co-state* k) 1)
        (setf (svref *co-tops* k) (%co-stack-top-of k))
        (%co-fill-stack k)
        (%co-save-specials parent)
        (%co-log-park parent)
        (%co-log-leave parent)
        (setf (svref *co-logs* k) (make-array 384 :initial-element nil))
        (setf (svref *co-log-ns* k) 0)
        (%co-log-resume k)
        ;; as in %CO-SWITCH-TO: what allocates first, stack_base last
        (let ((area (%co-area parent)) (top (%co-stack-top-of k)))
          (%co-arm k)
          (%co-park-table k)
          (setq *co-current* k)
          (setf (mem-ref #x10000058 :u32) top)
          (%co-start area top))
        k))))

(defun %co-child-main ()
  ;; the new thread: its own handler-frame extension, an empty condition
  ;; system, its function, and then it is gone
  (let ((k *co-current*))
    (setf (mem-ref #x100009D0 :u32) (%co-ext k))
    (setf (mem-ref #x100009D8 :u32) (%co-ext-frames k))
    (%co-fresh-state)
    (catch '%co-kill
      (handler-case (funcall (svref *co-fns* k))
        (error (c) (write-string-serial "co: thread ") (print-dec k)
                   (write-string-serial " ended by an error: ")
                   (let ((text (ignore-errors (princ-to-string c))))
                     (write-string-serial (if (stringp text) text "(unprintable)")))
                   (write-char-serial 10))))
    (setf (svref *co-state* k) 2)
    (setf (svref *co-fns* k) nil)))

(defun %co-dead-loop ()
  ;; a finished thread hands the CPU on for good (nothing resumes it: dead).
  ;; It never returns: when every other thread is waiting it waits with them
  ;; (returning would leave it in %CO-START's LOOP, holding the CPU for ever).
  (loop (let ((j (%co-next *co-current*)))
          (when (/= j *co-current*) (%co-switch-to j)))))

(defun co-kill (k)
  "End thread K (not 0, the desk): at once when K is this thread, else when it
   next comes back from a yield -- its next safepoint past a time slice, or its
   next CO-YIELD -- its UNWIND-PROTECT cleanups run on the way out.  A thread
   that never yields is never ended.  T when K was live."
  (when (and (%co-active-p) (integerp k) (> k 0) (< k (%co-max))
             (= (svref *co-state* k) 1))
    (setf (svref *co-kill* k) t)
    (when (= k *co-current*) (throw '%co-kill nil))
    t))

(defun co-threads ()
  "(number state) for each thread slot in use: state :live or :dead."
  (let ((out nil))
    (when (%co-active-p)
      (dotimes (i (%co-max))
        (let ((s (svref *co-state* i)))
          (when (> s 0) (setq out (cons (list i (if (= s 1) :live :dead) (if (= i *co-current*) :running :parked)) out))))))
    (reverse out)))

;;; The serial REPL's wait for a key yields to the other threads: that override
;;; of lib/serial-repl.lisp's %CONSOLE-READ-CHAR is spliced AFTER the REPL by
;;; mvm/build-cl-repl-common.lisp (here it lost to it, last DEFUN wins, and a
;;; REPL waiting for a key starved the SSH server: its second login was refused).

;;; The raw counters for interpreted code (mvm/interp.lisp's #x0312 / #x0313
;;; arms): AOT wrappers whose bodies ARE the native traps.  Never call these from
;;; compiled code -- write the primitive.
(defun %timebase-raw-1 () (%timebase-raw))
(defun %cycle-counter-1 () (%cycle-counter))

;;; The SB-THREAD shim's primitives on these threads are net/ppcmac-sync.lisp,
;;; baked after net/bare-sync.lisp (build-cl-repl-common.lisp) so they win.
