;;;; x64-spaces.lisp -- ring 3 on page tables of its own, for bare x86-64 (docs/spaces.md).
;;;;
;;;; A SPACE is an address space: a PML4 and the frames it owns.  A CONTEXT is a register set
;;;; to run in one.  (SP-ENTER ctx) runs it until it makes a syscall, faults or is
;;;; interrupted, and returns which: a function call that takes a while, so what answers a
;;;; child is ordinary Lisp and none of it runs in an interrupt.
;;;;
;;;; The native half is test/x64-spaces/enter.s (gen-bytes.sh puts its bytes below), which
;;;; also has the layout of the area S and of a context's trap frame.
;;;;
;;;; A space maps nothing of the kernel but the area S, for the supervisor, at VH.  The
;;;; kernel reaches a space's memory by its frames' identity addresses, through SP-WALK.
;;;; One core; no NMI stack; memory is the 128 MB at *SP-POOL-LO*, which must be RAM nothing else uses.

(in-package :modus-int)

(defparameter *sp-enter-hex*
  "9cfa50515253555657415041514152415341544155415641570fae05e0230000b9000100c00f328905f31f00008915f1
   1f0000ffc10f328905eb1f00008915e91f00000f010df61f00000f20d8488905b41f0000488925a51f0000488b1db61f
   0000488d8300100000488905942100000f011dd91f0000488b05921f00000f22d8b9000100c08b83480f00008b934c0f
   00000f30ffc18b83400f00008b93440f00000f300fae0b488da3500f0000415f415e415d415c415b415a415941585f5e
   5d5b5a59584883c41048cf00000000000000000000000000000000000000000000000000000000000000000000000000
   00000000000000000000000000000000488925291f0000488b25f62000006a2bff351a1f000041536a33516a00680001
   0000eb1c0000000000000000000000000000000000000000000000000000000050515253555657415041514152415341
   54415541564157fcb9000100c00f325289042489542404ffc10f3252890424895424040f20d050488b1d9a1e00000fae
   034c8babc80f0000488b05791e00000f22d80f011da71e0000b9000100c08b057c1e00008b157a1e00000f30ffc18b05
   741e00008b15721e00000f3031c08ed0488b25391e00000fae0d32220000418d45e03de000000073484489e8c1e0048d
   480f663b0d571e00007736480305501e0000f640058074290fb7080fb75006c1e21009d18b500848c1e2204809d14889
   e26a00529c6a10488d050300000050ffe1415f415e415d415c415b415a415941585f5e5d5b5a59589db800000000c300
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   51565752488d15f5220000488b3a4885ff7421488b7208488b4a1048c1e9034883c2184885f67405f348a5ebde31c0f3
   48abebd75a5f5e59b800000000c300009cfa515248b90000000080ffffff488d15abfcffff4829d1488d05a1fdffff48
   01c8488905071d00000f0115f01c000031c08ed0b8400000000f00d8b9800000c00f320d010800000f30b9810000c031
   c0ba100023000f30ffc18b05d01c00008b15ce1c00000f30b9840000c0b80047040031d20f305a599db800000000c300
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   488d4424084801c0c3000000000000009cfa488b056f1c00000fae0048050010000048c740f82b00000048c740e80202
   000048c740e03300000048c740c002000000488948b8488950b0488958a8488968a048897098488978904c8940884c89
   48804c899078ffffff4c899870ffffff4c89a068ffffff4c89a860ffffff4c89b058ffffff4c89b850ffffff51525348
   89c3488b442420488943d8488d442428488943f0b9000100c00f32898348ffffff89934cffffffffc10f32898340ffff
   ff899344ffffff5b5a59e841feffff9db800000000c30000000000000000000000000000000000000000000000000000
   000000000000000000000000000000000000000000000000000000000000000052500fb715e7200000803de320000000
   7509ec8805d9200000eb078a05d1200000ee585ab800000000c300000000000000000000000000000000000000000000
   9cfbf49db800000000c30000000000000000000000000000000000000000000000000000000000000000000000000000
   0000000000000000000000000000000052515657fc488b0d7c200000488b157d200000833d7e20000000750c488b3d5d
   20000066f36deb0a488b355120000066f36f5f5e595ab800000000c30000000000000000000000000000000000000000
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   52500fb715e71f00008b05e91f0000803ddd1f0000007509ed8905d91f0000eb01ef585ab800000000c3")

(defvar *sp-area* 0 "The area S, or 0 before SP-INIT.")
(defvar *sp-ctx-pte* 0 "The entry that maps VH + 0x4000: the context to run.")
(defconstant +sp-vh-hi+ #xFFFFFF80)     ; VH = #xFFFFFF8000000000: PML4 slot 511, its first page

;;; 64-bit words as two halves: an address above 2^62 is no fixnum
(defun sp-w (a hi lo) (setf (mem-ref a :u32) lo) (setf (mem-ref (+ a 4) :u32) hi) 0)
(defun sp-w64 (a v) (sp-w a (logand (ash v -32) #xFFFFFFFF) (logand v #xFFFFFFFF)))
(defun sp-r64 (a) (+ (mem-ref a :u32) (ash (mem-ref (+ a 4) :u32) 32)))
;;; An entry is a frame and flags: bit 63, no instructions here, is the high half's.
(defconstant +sp-frame+ #x000FFFFFFFFFF000)
(defun sp-pte (a) "The entry at A but for its top bits." (+ (mem-ref a :u32) (ash (logand (mem-ref (+ a 4) :u32) #xFFFFF) 32)))
(defun sp-set-pte (a frame flags &optional (top 0)) (sp-w a (logior (ash frame -32) top) (logior (logand frame #xFFFFFFFF) flags)))
(defun sp-table (e) "The frame the entry at E has." (logand (sp-pte e) +sp-frame+))
(defun sp-page-of (w) "The frame in W, as SP-SEEN gives it." (logand w +sp-frame+))
(defun sp-zero (a n) (dotimes (i (ash n -2)) (setf (mem-ref (+ a (* i 4)) :u32) 0)) a)

(defun sp-kernel-pml4 () #x10000)         ; boot-x64 +X64-PAGE-TABLES-ADDR+, the UEFI stub's too
(defun sp-kernel-idt () #x18000)          ; +X64-IDT-ADDR+
(defun sp-kernel-pde (va) (+ #x12000 (* 8 (ash va -21))))

;;; ---- memory ----

;;; Children's memory is a POOL of 2 MB chunks that no space maps but the owner of each: not the
;;; heap, not the JIT's arena.  RAM the image does not use; 1 GB of it is a multiboot image's.
;;; It may be above 4 GB, once SP-MAP-RAM has mapped it.
(defvar *sp-pool-lo* #x38000000)
(defvar *sp-pool-hi* #x40000000)
(defvar *sp-chunks* nil "Free chunks.")
(defvar *sp-free* nil "Free 4 KB frames, for tables, contexts and small mappings.")
(defun sp-data () (+ *sp-area* #x2000))
(defun sp-copy-table (list)
  "((to from bytes) ...) for COPY and FORK; FROM 0 zeroes."
  (when (> (length list) 20) (error "spaces: too much to copy"))
  (let ((a (+ (sp-data) #x600)))
    (dolist (e list) (sp-w64 a (first e)) (sp-w64 (+ a 8) (second e)) (sp-w64 (+ a 16) (third e)) (setq a (+ a 24)))
    (sp-w64 a 0)))
(defun sp-stub (offset) (%jit-call (+ (- (ash 1 39)) offset)))       ; at VH, as a fixnum
(defun sp-port-in (port) (let ((a (+ (sp-data) #x5F0))) (setf (mem-ref a :u32) port) (sp-stub #x500) (mem-ref (+ a 2) :u8)))
(defun sp-port-out (port byte) (setf (mem-ref (+ (sp-data) #x5F0) :u32) (logior port (ash byte 16) #x1000000)) (sp-stub #x500) byte)
(defun sp-port-in32 (port) (let ((a (+ (sp-data) #x5F0))) (setf (mem-ref a :u32) port) (sp-stub #x600) (mem-ref (+ a 8) :u32)))
(defun sp-port-out32 (port n) (let ((a (+ (sp-data) #x5F0))) (setf (mem-ref a :u32) (logior port #x1000000) (mem-ref (+ a 8) :u32) n) (sp-stub #x600) n))
(defun sp-copy (to from bytes) (sp-copy-table (list (list to from bytes))) (sp-stub #x300))
(defun sp-chunk ()
  "2 MB, whatever was in it."
  (or (pop *sp-chunks*) (error "spaces: out of memory")))
(defun sp-physical (va)
  "Where the kernel's page tables have VA: the JIT's arena may be elsewhere than its address says."
  (let ((table (sp-kernel-pml4)))
    (dolist (shift '(39 30 21 12))
      (let* ((v (sp-pte (+ table (* 8 (logand 511 (ash va (- shift))))))) (f (logand v +sp-frame+)))
        (when (zerop (logand v 1)) (error "spaces: ~X is not mapped" va))
        (when (or (= shift 12) (and (< shift 39) (logtest v #x80)))
          (return (+ (logand f (- (ash 1 shift))) (logand va (- (ash 1 shift) 1)))))
        (setq table f)))))
(defun sp-hex (c) (let ((n (char-code c))) (cond ((<= 48 n 57) (- n 48)) ((<= 97 n 102) (- n 87)) (t -1))))
(defun sp-put-hex (a hex)
  (let ((hi -1) (n 0))
    (dotimes (k (length hex) n)
      (let ((v (sp-hex (char hex k))))
        (when (>= v 0)
          (if (< hi 0) (setq hi v)
              (progn (setf (mem-ref (+ a n) :u8) (+ (* hi 16) v)) (setq n (+ n 1) hi -1))))))))
(defun sp-exec-page (n)
  "N bytes that can be run, of the JIT's arena, or of its overflow region when that is full, as a desk's is.  An
   error when there are none: %MMAP-EXEC-PAGE alone says 0, and at address 0 are the CPU's own tables."
  (let* ((held (%eval-lock-acquire)) (a (unwind-protect (%jit-ovf-or (%mmap-exec-page n) n) (when (> held 0) (%eval-lock-release)))))
    (if (< a 4096) (error "spaces: no room for code") a)))
(defun sp-flush ()
  "CR3 again: the CPU forgets the entries it kept.  Intel's keep those above the last level too."
  (let ((a (sp-exec-page 64))) (sp-put-hex a "0f20d80f22d8b800000000c3") (%jit-call a)))
(defun sp-map-ram (lo hi)
  "Give the kernel the RAM [LO, HI) at its own addresses, whole 2 MB pages of which it had none: where what is
   left of it begins.  Its first 2 MB have the tables; a first one, by which they can be written, is in the arena."
  (let* ((pdpt (sp-table (sp-kernel-pml4))) (first (ash lo -30)) (last (ash (- hi 1) -30)) (tmp (logand (+ (sp-exec-page #x2000) 4095) (lognot 4095)))
         (old (make-array (- (+ last 1) first))))
    (when (or (logtest (logior lo hi) #x1FFFFF) (>= last 512)) (error "spaces: RAM that cannot be mapped"))
    (flet ((pdpte (g) (+ pdpt (* 8 g))) (own (g) (+ lo (* 4096 (- g first)))))
      (loop for g from first to last
            do (let ((v (mem-ref (pdpte g) :u32)))
                 (when (= #x81 (logand v #x81)) (error "spaces: 1 GB pages are there"))
                 (setf (aref old (- g first)) (if (logtest v 1) (sp-table (pdpte g)) 0))))
      (sp-zero tmp 4096)
      (when (plusp (aref old 0)) (dotimes (i 512) (sp-w64 (+ tmp (* 8 i)) (sp-r64 (+ (aref old 0) (* 8 i))))))
      (sp-set-pte (+ tmp (* 8 (logand 511 (ash lo -21)))) lo #x83)
      (sp-set-pte (pdpte first) (sp-physical tmp) 3) (sp-flush)
      (loop for g from first to last
            do (dotimes (i 512)
                 (let ((a (+ (ash g 30) (ash i 21))) (from (aref old (- g first))) (e (+ (own g) (* 8 i))))
                   (cond ((and (<= lo a) (< a hi)) (sp-set-pte e a #x83))
                         ((plusp from) (sp-w64 e (sp-r64 (+ from (* 8 i)))))
                         (t (sp-w64 e 0)))))
               (sp-set-pte (pdpte g) (own g) 3))
      (sp-flush))
    (+ lo #x200000)))
(defun sp-gather ()
  "Make whole chunks again of the free frames, where all 512 of one are."
  (let ((n (make-array (ash (- *sp-pool-hi* *sp-pool-lo*) -21) :initial-element 0)) (rest nil))
    (flet ((slot (f) (ash (- f *sp-pool-lo*) -21)))
      (dolist (f *sp-free*) (setf (aref n (slot f)) (+ 1 (aref n (slot f)))))
      (dolist (f *sp-free*) (unless (= 512 (aref n (slot f))) (push f rest)))
      (setq *sp-free* rest)
      (dotimes (i (length n)) (when (= 512 (aref n i)) (push (+ *sp-pool-lo* (ash i 21)) *sp-chunks*))))))
(defvar *sp-kind* nil "What each frame of the pool is: 0 free, 1 the kernel's (tables, contexts), 2 a program's bytes.")
(defun sp-kind (f)
  (let ((i (ash (- f *sp-pool-lo*) -12)) (k *sp-kind*)) (if (and (>= i 0) (< i (length k))) (aref k i) 0)))
(defun sp-mark (f kind)
  "Say what the frame F is from now on: F."
  (let ((i (ash (- f *sp-pool-lo*) -12)))
    (unless (and (zerop (logand f 4095)) (>= i 0) (< i (length *sp-kind*))) (error "spaces: ~X is no frame" f))
    (setf (aref *sp-kind* i) kind) f))
(defun sp-frame (&optional raw)
  "A zeroed 4 KB frame, the kernel's.  RAW: whatever was in it, for one who fills it at once."
  (when (null *sp-free*)
    (let ((c (sp-chunk))) (dotimes (i 512) (push (+ c (* i 4096)) *sp-free*))))
  (let ((f (pop *sp-free*)))
    (unless (zerop (sp-kind f)) (error "spaces: the frame ~X is in use" f))
    (sp-mark f 1) (cond (raw nil) ((zerop *sp-area*) (sp-zero f 4096)) (t (sp-copy f 0 4096))) f))
(defun sp-give-back (f)
  (when (zerop (sp-kind f)) (error "spaces: the frame ~X is given back twice" f))
  (sp-mark f 0) (push f *sp-free*) nil)
(defun sp-mark-chunk (c kind)
  "All at once: SP-FORK, which comes here, may not make much garbage."
  (sp-mark c kind) (let ((i (ash (- c *sp-pool-lo*) -12))) (fill *sp-kind* kind :start i :end (+ i 512))) c)

;;; ---- spaces ----

(defstruct (space (:conc-name space-))
  (pml4 0) (frames nil) (chunks nil)
  (used 0) (limit 32768)                           ; 4 KB pages it owns, and may own
  (blank nil)                                      ; ((lo . hi) ...): zeroes until written
  (origin nil) (children 0) (retired nil)          ; the template it is of; a template's own
  (spare nil)                                      ; frames of its own that it unmapped
  (inbox nil) (outbox nil)
  (server 'sp-serve) (faulter 'sp-fault))           ; its personality: what answers its syscalls, its faults
(defun sp-own (s &optional raw)
  (let ((f (sp-frame raw))) (push f (space-frames s)) (setf (space-used s) (+ 1 (space-used s))) f))
(defun sp-own-chunk (s)
  (let ((c (sp-mark-chunk (sp-chunk) 2))) (push c (space-chunks s)) (setf (space-used s) (+ 512 (space-used s))) c))

(defun sp-entry (s va level make)
  "The address of VA's entry at LEVEL (12: a 4 KB page, 21: 2 MB); 0 when a table above it is
   missing and not to be MADE, or a 2 MB page stands there."
  (let ((table (space-pml4 s)))
    (dolist (shift '(39 30 21))
      (when (= shift level) (return))
      (let* ((e (+ table (* 8 (logand 511 (ash va (- shift)))))) (v (sp-pte e)))
        (cond ((zerop (logand v 1))
               (unless make (return-from sp-entry 0))
               (setq v (logior (sp-own s) 7))      ; present, writable, user: the last level says
               (sp-w64 e v))
              ((and (= shift 21) (not (zerop (logand v #x80)))) (return-from sp-entry 0)))
        (setq table (logand v +sp-frame+))))
    (+ table (* 8 (logand 511 (ash va (- level)))))))

(defun sp-map (s va frame &key (write t) (exec nil) (level 12))
  "Map the page VA of S to FRAME for ring 3."
  (unless (< -1 va #x800000000000) (error "spaces: ~X is not a user address" va))
  (let ((e (sp-entry s va level t)))
    (when (zerop e) (error "spaces: ~X is mapped already" va))
    (sp-set-pte e frame (logior (if write 7 5) (if (= level 21) #x80 0)) (if exec 0 #x80000000))))
(defun sp-add (s va &rest keys) (let ((f (sp-mark (sp-own s) 2))) (apply #'sp-map s va f keys) f))

(defun sp-walk (s va write)
  "The identity address of S's byte VA if ring 3 may read it (WRITE: write it), else NIL."
  (when (< -1 va #x800000000000)
    (let* ((big (sp-entry s va 21 nil)) (need (if write 7 5)))
      (unless (zerop big)
        (let* ((v (mem-ref big :u32)) (page (= (logand v #x81) #x81))
               (e (if page big (sp-entry s va 12 nil))))
          (unless (zerop e)
            (when (= need (logand (mem-ref e :u32) need))
              (+ (sp-table e) (logand va (if page #x1FFFFF 4095))))))))))

(defun sp-copy-in (s va bytes)
  "BYTES into S at VA, as the kernel: the pages must be there, read-only ones too."
  (dotimes (i (length bytes) t)
    (setf (mem-ref (or (sp-walk s (+ va i) nil) (error "spaces: ~X is not mapped" (+ va i))) :u8) (aref bytes i))))
(defun sp-copy-out (s va n)
  "N bytes from VA of S, or NIL when ring 3 could not read them all."
  (let ((v (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n v)
      (let ((a (sp-walk s (+ va i) nil)))
        (if a (setf (aref v i) (mem-ref a :u8)) (return nil))))))

(defun make-user-space ()
  (let ((s (make-space)))
    (setf (space-pml4 s) (sp-own s))
    (sp-w64 (+ (space-pml4 s) 4088) (sp-r64 (+ (sp-kernel-pml4) 4088)))   ; VH, as the kernel has it
    s))
(defun space-kill (s)
  "Give back all memory of S.  Its contexts cannot be entered again."
  (unless (zerop (space-pml4 s))
    (unless (zerop (space-children s)) (error "spaces: a template with children"))
    (setf (space-pml4 s) 0)
    (dolist (f (space-frames s)) (sp-give-back f))
    (dolist (c (space-chunks s)) (push (sp-mark-chunk c 0) *sp-chunks*))
    (setf (space-frames s) nil (space-chunks s) nil)
    (let ((k (space-origin s)))
      (when k
        (setf (space-children k) (- (space-children k) 1))
        (when (and (space-retired k) (zerop (space-children k))) (space-kill k)))))
  nil)

(defun sp-in (ranges va) (some (lambda (r) (and (<= (car r) va) (< va (cdr r)))) ranges))
(defun sp-retable (e frame flags) "FRAME in place of what E has; bit 63 stays." (sp-set-pte e frame flags (logand #x80000000 (mem-ref (+ e 4) :u32))))
(defun sp-own-page (s va)
  "Make the page at VA S's own: a copy of what it shows, or zeroes (16 pages at once) where S is
   blank.  NIL when it is S's own already or nothing S may have."
  (let* ((e (sp-entry s va 21 t)) (v (mem-ref e :u32)) (k (* 8 (logand 511 (ash va -12)))) (blank nil) (pt 0))
    (cond ((zerop (logand v 1))
           (unless (sp-in (space-blank s) va) (return-from sp-own-page nil))
           (setq pt (sp-own s))
           (sp-set-pte e pt 7 (logand #x80000000 (mem-ref (+ (sp-kernel-pde va) 4) :u32))))
          ((= (logand v #x82) #x82) (return-from sp-own-page nil))
          ((= (logand v #x82) #x80)                              ; 2 MB, shared: 512 of 4 KB
           (setq pt (sp-own s))
           (let ((f (logand (sp-table e) (lognot #x1FFFFF)))) (dotimes (i 512) (sp-set-pte (+ pt (* 8 i)) (+ f (* 4096 i)) 5)))
           (sp-retable e pt 7))
          ((zerop (logand v 2))                                  ; the template's table
           (setq pt (sp-own s))
           (sp-copy pt (sp-table e) 4096)
           (sp-retable e pt 7))
          (t (setq pt (sp-table e))))
    (setq v (mem-ref (+ pt k) :u32) blank (zerop (logand v 1)))
    (cond ((and blank (sp-in (space-blank s) va))
           (let ((k (logand k #xF80)))
             (dotimes (i 16 t)
               (let ((e (+ pt k (* 8 i))))
                 (when (zerop (logand 1 (mem-ref e :u32))) (sp-set-pte e (sp-mark (sp-own s) 2) 7))))))
          ((or blank (not (zerop (logand v 2)))) nil)
          (t (let ((f (sp-mark (sp-own s) 2)))
               (sp-copy f (sp-table (+ pt k)) 4096)
               (sp-retable (+ pt k) f 7)
               t)))))
(defun sp-room-p (s)
  "Whether SP-OWN-PAGE can have what it may need."
  (and (<= (+ (space-used s) 20) (space-limit s)) (or (cdr *sp-chunks*) (nthcdr 20 *sp-free*)) t))
(defun sp-touch (s va)
  "SP-WALK for the kernel to write a child's memory."
  (or (sp-walk s va t) (and (< -1 va #x800000000000) (sp-room-p s) (sp-own-page s va) (sp-walk s va t))))

;;; ---- the area S ----

(defun sp-stubs (s)
  "The 256 vector stubs and the IDT that names them."
  (dotimes (v 256)
    (let* ((off (+ #x1000 (* 16 v))) (a (+ s off)) (gate (+ s #x3000 (* 16 v))))
      ;; push 0, unless the CPU pushes an error code ; push imm32 v ; jmp leave_space
      (unless (member v '(8 10 11 12 13 14 17 21 29 30))
        (setf (mem-ref a :u8) #x6A) (setf (mem-ref (+ a 1) :u8) 0) (setq a (+ a 2)))
      (setf (mem-ref a :u8) #x68) (setf (mem-ref (+ a 1) :u32) v)
      (setf (mem-ref (+ a 5) :u8) #xE9)
      (setf (mem-ref (+ a 6) :u32) (logand #xFFFFFFFF (- (+ s #x140) (+ a 10))))
      ;; an interrupt gate at VH + off, CS 0x10; ring 3 may INT3 itself
      (sp-w gate (logior (logand off #xFFFF0000) (if (= v 3) #xEE00 #x8E00)) (logior #x100000 (logand off #xFFFF)))
      (sp-w (+ gate 8) 0 +sp-vh-hi+))))

(defun sp-init ()
  "Once: the area S and its place at VH in the kernel's tables, the GDT, TSS and syscall MSRs."
  (unless (zerop *sp-area*) (return-from sp-init *sp-area*))
  (unless (%jit-enabled-p) (error "spaces: this image has no JIT: build it with MODUS_X64_JIT=1"))
  (setq *sp-chunks* (loop for c from *sp-pool-lo* below *sp-pool-hi* by #x200000 collect c))
  (setq *sp-kind* (make-array (ash (- *sp-pool-hi* *sp-pool-lo*) -12) :element-type '(unsigned-byte 8) :initial-element 0))
  (let* ((s (sp-frame)) (d (+ s #x2000)) (pdpt 0) (pd 0) (pt 0) (e (+ (sp-kernel-pml4) 4088)))
    ;; five frames in a row: they come off the list from the chunk's top down
    (dotimes (i 4) (let ((f (sp-frame))) (unless (= f (- s 4096)) (error "spaces: frames not in a row")) (setq s f)))
    (setq d (+ s #x2000) pdpt (sp-frame) pd (sp-frame) pt (sp-frame))
    (unless (zerop (logand 1 (mem-ref e :u32))) (error "spaces: PML4 slot 511 is taken"))
    (sp-put-hex s *sp-enter-hex*)
    (sp-stubs s)
    (dotimes (i 5) (sp-w64 (+ pt (* 8 i)) (logior (+ s (* 4096 i)) 3)))
    (setq *sp-ctx-pte* (+ pt 32))
    (sp-w64 pd (logior pt 3)) (sp-w64 pdpt (logior pd 3)) (sp-w64 e (logior pdpt 3))
    (sp-w (+ d 24) +sp-vh-hi+ #x4000)                              ; the context
    ;; the IDT used in a space: limit, then base VH + 0x3000
    (setf (mem-ref (+ d 80) :u16) 4095) (sp-w (+ d 82) +sp-vh-hi+ #x3000)
    ;; the GDT at VH + 0x2100: 08 and 10 as the kernel's, 20/28/30 user, 40 the TSS
    (let ((g (+ d #x100)))
      (sp-w (+ g 8) #x00CF9A00 #xFFFF) (sp-w (+ g 16) #x00AF9A00 #xFFFF)
      (sp-w (+ g #x28) #x00CFF200 #xFFFF) (sp-w (+ g #x30) #x00AFFA00 #xFFFF)
      (sp-w (+ g #x40) #x00008900 (logior 103 (ash #x2200 16)))
      (sp-w (+ g #x48) 0 +sp-vh-hi+)
      (setf (mem-ref (+ d 96) :u16) #x4F) (sp-w (+ d 98) +sp-vh-hi+ #x2100))
    ;; the TSS at VH + 0x2200; IST1 is the stack guard's, from its TSS at 0x700 (boot-x64), or 0
    (let ((tss (+ d #x200)))
      (setf (mem-ref (+ tss #x66) :u16) 104)
      (when (= (mem-ref #x766 :u16) 104) (sp-w64 (+ tss #x24) (sp-r64 #x724))))
    (setq *sp-area* s)
    (sp-stub #x340)                                                ; INIT
    s))

;;; ---- contexts ----

(defvar *sp-regs* '((:ss . 8) (:rsp . 16) (:rflags . 24) (:cs . 32) (:rip . 40) (:error . 48) (:vector . 56)
                    (:rax . 64) (:rcx . 72) (:rdx . 80) (:rbx . 88) (:rbp . 96) (:rsi . 104) (:rdi . 112)
                    (:r8 . 120) (:r9 . 128) (:r10 . 136) (:r11 . 144) (:r12 . 152) (:r13 . 160) (:r14 . 168)
                    (:r15 . 176) (:fs . 184) (:gs . 192) (:cr2 . 200)))
(defstruct (context (:conc-name context-)) space (page 0) waiting)
(defun sp-reg-at (r)
  "How far below its page's end a context has R.  Every syscall asks some ten times: no list to search, and
   those of a syscall first.  As *SP-REGS* has them, which test/x64-spaces/space.py sees."
  (case r
    (:rax 64) (:rdi 112) (:rsi 104) (:rdx 80) (:r10 136) (:r8 120) (:r9 128) (:rip 40) (:rsp 16) (:vector 56) (:error 48) (:cr2 200)
    (:ss 8) (:rflags 24) (:cs 32) (:rcx 72) (:rbx 88) (:rbp 96) (:r11 144) (:r12 152) (:r13 160) (:r14 168) (:r15 176)
    (:fs 184) (:gs 192) (t (error "spaces: no register ~S" r))))
(defun sp-reg (c r) (sp-r64 (- (+ (context-page c) 4096) (sp-reg-at r))))
(defun sp-fit (r v)
  "V as the register R may have it.  The way back to ring 3 loads these in ring 0, where a value the CPU
   refuses is a fault of the kernel's: RIP, FS and GS must be ring 3's addresses, and the flags those
   it may set.  A RIP that is not becomes one where nothing is, so the fault is the program's."
  (case r
    (:rip (if (< v #x7FFFFFFFF000) v #x7FFFFFFFF000))
    ((:fs :gs) (if (< v #x7FFFFFFFF000) v 0))
    (:rflags (logior #x202 (logand v #xCD5)))
    (:cs #x33) (:ss #x2B)
    (t v)))
(defun (setf sp-reg) (v c r)
  (sp-w64 (- (+ (context-page c) 4096) (sp-reg-at r)) (sp-fit r (logand v #xFFFFFFFFFFFFFFFF))) v)

(defun make-user-context (s rip rsp)
  "A context of S that starts at RIP with RSP and every other register 0."
  (let ((c (make-context :space s :page (sp-own s))))
    (setf (mem-ref (context-page c) :u16) #x37F)                   ; x87 control word
    (setf (mem-ref (+ (context-page c) 24) :u32) #x1F80)           ; MXCSR
    (setf (sp-reg c :ss) #x2B (sp-reg c :cs) #x33 (sp-reg c :rflags) #x202
          (sp-reg c :rip) rip (sp-reg c :rsp) rsp)
    c))

(defun sp-enter (c)
  "Run C until something happens: :SYSCALL, :TICK (an interrupt, which the kernel has already
   served) or :FAULT (its number is C's :VECTOR, with :ERROR and :CR2)."
  (let ((pml4 (space-pml4 (context-space c))))
    (when (zerop pml4) (error "spaces: this space was killed"))
    (sp-w64 *sp-ctx-pte* (logior (context-page c) 3))          ; the stub's change of CR3 flushes it
    (sp-w64 (+ (sp-data) 16) pml4)
    (sp-stub 0)
    (let ((v (mem-ref (- (+ (context-page c) 4096) 56) :u32)))
      (cond ((= v 256) :syscall) ((>= v 32) :tick) (t :fault)))))

;;; ---- the gate ----
;;;
;;; A personality that answers programs nobody trusts (x64-linux.lisp) touches memory, tables and
;;; contexts through these alone.  Whatever it was talked into asking, they refuse an address that is not
;;; a program's memory (kind 2) or something to be shown, an entry that would give a program anything
;;; else, and a register the CPU would choke on.  So a mistake up there gives a wrong answer or an
;;; error, not the machine.  test/x64-spaces/space.py sees that no raw access is left up there.

(defconstant +sp-end+ #x7FFFFFFFF000)              ; where ring 3's addresses end
(defvar *sp-shown* nil "((lo . hi) ...): what else a program may be shown, never to be written.")

(defun sp-fair-p (a n write)
  "Whether [A, A+N) is programs' memory, or, unless it is to WRITE, something to be shown."
  (or (and (not write) (some (lambda (r) (and (<= (car r) a) (<= (+ a n) (cdr r)))) *sp-shown*))
      (let ((p (logand a (lognot 4095))) (end (+ a n)))
        (loop (when (>= p end) (return t)) (unless (= 2 (sp-kind p)) (return nil)) (setq p (+ p 4096))))))
(defun sp-fair (a n write) (unless (and (>= n 0) (sp-fair-p a n write)) (error "spaces: ~X is not a program's memory" a)) a)
(defun sp-get8 (a) (mem-ref (sp-fair a 1 nil) :u8))
(defun sp-get16 (a) (mem-ref (sp-fair a 2 nil) :u16))
(defun sp-get32 (a) (mem-ref (sp-fair a 4 nil) :u32))
(defun sp-get64 (a) (sp-r64 (sp-fair a 8 nil)))
(defun sp-clear (a n) "Zero N bytes at A." (sp-fair a n t) (dotimes (i n a) (setf (mem-ref (+ a i) :u8) 0)))

(defun sp-clear-page (f) "Zero the program's page F." (sp-fair f 4096 t) (if (zerop *sp-area*) (sp-zero f 4096) (sp-copy f 0 4096)) f)

(defun sp-bytes (to from n)
  (let ((k (if (> n 64) (logand n (lognot 7)) 0)))
    (when (> k 0) (sp-copy to from k))
    (loop while (< k n) do (setf (mem-ref (+ to k) :u8) (mem-ref (+ from k) :u8)) (setq k (+ k 1)))))
(defun sp-move (to from n) "N bytes between programs' addresses." (sp-fair to n t) (sp-fair from n nil) (sp-bytes to from n))
(defun sp-vector-copy (v at address n out)
  "The most of N bytes that are whole words, from V's byte AT on to ADDRESS (OUT) or the other way: how many.
   Nothing here conses or loops between the question where V is and the copy, so no other thread gets a turn
   in which a collection could move it."
  (let ((k (logand n (lognot 7))) (a (+ (sp-data) #x600)))
    (when (> k 0)
      (sp-w64 (+ a 16) k) (sp-w64 (+ a 24) 0) (sp-w64 (+ a (if out 0 8)) address)
      (sp-w64 (+ a (if out 8 0)) (+ (%val->word v) (%u8-vector-data-offset) at))
      (sp-stub #x300))
    k))
(defun sp-peek (address v at n)
  "N bytes at ADDRESS into V."
  (sp-fair address n nil)
  (unless (<= 0 at (+ at n) (length v)) (error "spaces: ~D bytes do not fit" n))
  (loop for i from (if (and (> n 64) (%u8-bare-p v)) (sp-vector-copy v at address n nil) 0) below n
        do (setf (aref v (+ at i)) (mem-ref (+ address i) :u8)))
  v)
(defun sp-poke (v at address n)
  "N bytes of V to ADDRESS."
  (sp-fair address n t)
  (unless (<= 0 at (+ at n) (length v)) (error "spaces: there are not ~D bytes" n))
  (loop for i from (if (and (> n 64) (%u8-bare-p v)) (sp-vector-copy v at address n t) 0) below n
        do (setf (mem-ref (+ address i) :u8) (aref v (+ at i)))))

(defun sp-leaf (s va make)
  "The address of VA's entry, or 0.  VA must be ring 3's: above that are the kernel's own tables."
  (unless (and (>= va 0) (< va +sp-end+)) (error "spaces: ~X is not a user address" va))
  (sp-entry s va 12 make))
(defun sp-seen (s va) "VA's entry (SP-PAGE-OF: its frame), or 0; NIL where there is no table for it." (let ((e (sp-leaf s va nil))) (if (zerop e) nil (sp-pte e))))
(defun sp-show (s va frame prot own)
  "Let S have FRAME at VA.  PROT as mmap has it: 1 read, 2 write, 4 execute.  OWN is T for a frame of
   S's (bit 9), :SHARED for a file's, NIL for one it may not write whatever PROT says, :FROZEN (bit 11) for one of a freeze's:
   S's own as far as S knows, but the first to write gets a copy."
  (unless (and (zerop (logand frame 4095)) (sp-fair-p frame 4096 (if own t nil))) (error "spaces: ~X is not to be shown" frame))
  (let ((e (sp-leaf s va t)))
    (when (zerop e) (error "spaces: no table for ~X" va))
    (sp-set-pte e frame (logior (if (zerop prot) 0 5) (if (and own (not (eq own :frozen)) (not (zerop (logand prot 2)))) 2 0) (case own ((nil) 0) (:shared #x400) (:frozen #x800) (t #x200)))
                (if (zerop (logand prot 4)) #x80000000 0))))
(defun sp-owe (s va i)
  "What S has at VA is page I of its freeze, not read yet: nothing the CPU would show."
  (let ((e (sp-leaf s va t))) (when (or (zerop e) (not (<= 0 i #xFFFFFFF))) (error "spaces: no table for ~X" va)) (sp-set-pte e (ash i 12) #x900)))
(defun sp-owed-p (w) "Whether the entry W, as SP-SEEN gives it, is one of SP-OWE's; SP-PAGE-OF is its page's number, times 4096." (= #x900 (logand w #x901)))
(defvar *sp-pairs* (make-array 40 :initial-element 0) "Frames to copy: to, from, to, from ...: as many as SP-COPY's table has room for.")
(defun sp-copy-pairs (n)
  "Copy the N pages in *SP-PAIRS*.  Nothing in the last loop makes garbage, so no other thread gets at the table in between."
  (let ((v *sp-pairs*) (a (+ (sp-data) #x600)) (i 0))
    (loop (when (>= i n) (return)) (sp-fair (svref v (* 2 i)) 4096 t) (sp-fair (svref v (+ 1 (* 2 i))) 4096 nil) (setq i (+ i 1)))
    (setq i 0)
    (loop (when (>= i n) (return))
          (sp-w64 a (svref v (* 2 i))) (sp-w64 (+ a 8) (svref v (+ 1 (* 2 i)))) (sp-w64 (+ a 16) 4096) (setq a (+ a 24) i (+ i 1)))
    (when (> n 0) (sp-w64 a 0) (sp-stub #x300)) 0))
(defun sp-copy-own (s d lo hi prot)
  "D, which has nothing there, gets a copy of the pages of S's own from LO to HI, as SP-SHOW gives them with PROT."
  (let ((pairs *sp-pairs*) (n 0) (va lo) (e 0) (de 0))
    (loop
      (when (>= va hi) (return))
      (when (or (zerop e) (zerop (logand va #x1FFFFF))) (setq e (sp-leaf s va nil) de 0))          ; a table has the entries of 2 MB
      (if (zerop e) (setq va (logand (+ va #x200000) (lognot #x1FFFFF)))
          (progn
            (when (logtest (mem-ref e :u32) #x200)
              (when (zerop de) (setq de (sp-leaf d va t)))
              (let ((f (sp-mark (sp-own d t) 2)))
                (setf (svref pairs (* 2 n)) f (svref pairs (+ 1 (* 2 n))) (sp-table e))
                (sp-set-pte de f (logior (if (zerop prot) 0 5) (if (logtest prot 2) 2 0) #x200) (if (logtest prot 4) 0 #x80000000))
                (when (= (setq n (+ n 1)) 20) (setq n (sp-copy-pairs n)))))
            (when (logtest (mem-ref e :u32) #x800) (when (zerop de) (setq de (sp-leaf d va t))) (sp-w64 de (sp-r64 e)))      ; neither's to write
            (setq va (+ va 4096) e (+ e 8)) (unless (zerop de) (setq de (+ de 8))))))
    (sp-copy-pairs n) nil))
(defun sp-hide (s va) (let ((e (sp-leaf s va nil))) (unless (zerop e) (sp-w e 0 0))))
(defun sp-dirty (s va on)
  "Set or clear the CPU's note that VA was written."
  (let ((e (sp-leaf s va nil))) (unless (zerop e) (setf (mem-ref e :u32) (if on (logior (mem-ref e :u32) #x40) (logand (mem-ref e :u32) (lognot #x40)))))))
(defun sp-unused (s va)
  "Clear the CPU's note that VA was used: bit 5 of what SP-SEEN gives."
  (let ((e (sp-leaf s va nil))) (unless (zerop e) (setf (mem-ref e :u32) (logand (mem-ref e :u32) (lognot #x20))))))

(defun sp-context-out (c frame) "All that C is to the frame of a file's." (sp-fair frame 4096 t) (sp-copy frame (context-page c) 4096) frame)
(defun sp-context-in (s page frame)
  "A context of S's in PAGE, a frame of its own, as SP-CONTEXT-OUT left it in FRAME: whatever is there, no more than ring 3 may have."
  (sp-fair frame 4096 nil) (sp-mark page 1) (sp-copy page frame 4096)
  (let ((c (make-context :space s :page page)) (m (+ page 24)))
    (setf (mem-ref m :u32) (logand #xFFBF (mem-ref m :u32)))
    (dolist (r *sp-regs*) (unless (member (car r) '(:error :vector :cr2)) (setf (sp-reg c (car r)) (sp-reg c (car r)))))
    c))
(defun sp-page-sum (f)
  "A number that pages that are the same have in common, and others hardly; 0: nothing but zeroes."
  (sp-fair f 4096 nil)
  (let ((a 0) (b 0) (i 0) (or 0))
    (declare (type fixnum a b i or))
    (loop
      (when (>= i 4096) (return))
      (let ((x (mem-ref (+ f i) :u32)) (y (mem-ref (+ f i 4) :u32)))
        (declare (type fixnum x y))
        (setq or (logior or x y) a (logand #xFFFFFFFFFFF (+ (* 31 (logand a #xFFFFFFFFFF)) x (ash a -40))) b (logand #xFFFFFFFFFFF (+ (* 8191 (logand b #xFFFFFFFF)) y (ash b -32) a)) i (+ i 8))))
    (if (zerop or) 0 (logior 1 (logxor a (ash (logand b #xFFFFFFFFFFF) 12))))))
(defun sp-page-same-p (f g)
  (sp-fair f 4096 nil) (sp-fair g 4096 nil)
  (let ((i 0)) (declare (type fixnum i)) (loop (when (>= i 4096) (return t)) (unless (= (mem-ref (+ f i) :u32) (mem-ref (+ g i) :u32)) (return nil)) (setq i (+ i 4)))))
(defun sp-words-out (v at address n) "N 32-bit numbers of V from AT on to ADDRESS."
  (sp-fair address (* 4 n) t) (dotimes (i n) (setf (mem-ref (+ address (* 4 i)) :u32) (aref v (+ at i)))))
(defun sp-words-in (address v at n) (sp-fair address (* 4 n) nil) (dotimes (i n v) (setf (aref v (+ at i)) (mem-ref (+ address (* 4 i)) :u32))))

(defun sp-context (s page &optional from)
  "A context of S's in PAGE, a frame of its own: a copy of FROM's."
  (sp-mark page 1)
  (sp-copy page (context-page from) 4096)
  (make-context :space s :page page))
(defun sp-fpu-out (c at address n) "N bytes from AT on of C's FXSAVE area to ADDRESS."
  (unless (<= 0 at (+ at n) 512) (error "spaces: the FPU's state is 512 bytes"))
  (sp-fair address n t) (dotimes (i n) (setf (mem-ref (+ address i) :u8) (mem-ref (+ (context-page c) at i) :u8))))
(defun sp-fpu-in (c at address n)
  (unless (<= 0 at (+ at n) 512) (error "spaces: the FPU's state is 512 bytes"))
  (sp-fair address n nil) (dotimes (i n) (setf (mem-ref (+ (context-page c) at i) :u8) (mem-ref (+ address i) :u8)))
  (let ((m (+ (context-page c) 24))) (setf (mem-ref m :u32) (logand #xFFBF (mem-ref m :u32)))))        ; FXRSTOR faults on others

(defun sp-check (s)
  "What S's tables give ring 3 that they should not, a list of (what va entry); NIL is as it should be.
   Every table is a frame of the kernel's, every page a program's or, read only, something to be shown;
   a page marked S's own is, and once; the top slot is the kernel's, closed to ring 3."
  (let ((bad nil) (own (make-hash-table)) (mask #x000FFFFFFFFFF000))
    (dolist (f (space-frames s)) (setf (gethash f own) 1))
    (labels ((see (table level va)
               (dotimes (i (if (= level 39) 511 512))
                 (let* ((v (sp-r64 (+ table (* 8 i)))) (at (+ va (ash i level))) (f (logand v mask)))
                   (cond ((zerop (logand v 1)))
                         ((and (> level 12) (zerop (logand v #x80))) (if (and (= 1 (sp-kind f)) (gethash f own)) (see f (- level 9) at) (push (list :table at v) bad)))
                         ((> level 12) (push (list :large at v) bad))
                         ((not (sp-fair-p f 4096 (logtest v 2))) (push (list :page at v) bad))
                         ((logtest v #x200) (if (eql 1 (gethash f own)) (setf (gethash f own) 2) (push (list :own at v) bad))))))))
      (unless (and (= 1 (sp-kind (space-pml4 s))) (= (sp-r64 (+ (space-pml4 s) 4088)) (sp-r64 (+ (sp-kernel-pml4) 4088)))) (push (list :top 0 0) bad))
      (when (logtest 4 (sp-r64 (+ (space-pml4 s) 4088))) (push (list :open 0 0) bad))
      (dotimes (i 5) (unless (= (logand (sp-r64 (+ *sp-ctx-pte* -32 (* 8 i))) #x800FFFFFFFFFFF9F) (logior (if (= i 4) (logand (sp-r64 *sp-ctx-pte*) mask) (+ *sp-area* (* 4096 i))) 3)) (push (list :entry i 0) bad)))
      (see (space-pml4 s) 39 0))
    bad))

(defun sp-archive-list (a from)
  "What the header at A says, with FROM added to where each file is."
  (unless (= (mem-ref a :u32) #x4152584C) (error "linux: no archive at ~X" a))
  (let ((p (+ a 8)) (l nil))
    (dotimes (k (mem-ref (+ a 4) :u32))
      (let ((n (mem-ref (+ p 12) :u32)) (at (+ from (mem-ref p :u32))) (size (mem-ref (+ p 4) :u32)) (c nil))
        (dotimes (i n) (push (code-char (mem-ref (+ p 16 i) :u8)) c))
        (push (list (coerce (nreverse c) 'string) at size (mem-ref (+ p 8) :u32)) l)
        (setq p (+ p 16 (logand (+ n 3) (lognot 3))))))
    (nreverse l)))
(defun sp-archive (a)
  "What QEMU's loader (or a boot loader) put at A, ((path address size mode) ...), which may be shown: archive.py."
  (let ((l (sp-archive-list a a)) (end a))
    (dolist (x l) (setq end (max end (logand (+ (second x) (third x) 4095) (lognot 4095)))))
    (pushnew (cons a end) *sp-shown* :test #'equal) l))
;;; ---- packed pages: DEFLATE (RFC 1951), from memory to memory ----

(defvar *sp-huff-lit* (make-array 1024 :element-type '(unsigned-byte 16)) "By the next 10 bits: a code's length times 512, and its symbol; 0: it is longer.")
(defvar *sp-huff-far* (make-array 1024 :element-type '(unsigned-byte 16)))
(defvar *sp-huff-lengths* (make-array 320 :element-type '(unsigned-byte 16)))
(defvar *sp-huff-lit-long* (make-array 320 :element-type '(unsigned-byte 16)) "For the longer ones: how many codes there are of each length 0 to 15; from 16 on the symbols in order.")
(defvar *sp-huff-far-long* (make-array 320 :element-type '(unsigned-byte 16)))
(defvar *sp-huff-next* (make-array 17 :element-type '(unsigned-byte 16)))
(defvar *sp-huff-far-base* (make-array 32 :element-type '(unsigned-byte 16) :initial-contents '(1 2 3 4 5 7 9 13 17 25 33 49 65 97 129 193 257 385 513 769 1025 1537 2049 3073 4097 6145 8193 12289 16385 24577 0 0)))
(defvar *sp-huff-len-base* (make-array 32 :element-type '(unsigned-byte 16) :initial-contents '(3 4 5 6 7 8 9 10 11 13 15 17 19 23 27 31 35 43 51 59 67 83 99 115 131 163 195 227 258 0 0 0)))
(defvar *sp-huff-order* (make-array 19 :element-type '(unsigned-byte 16) :initial-contents '(16 17 18 0 8 7 9 6 10 5 11 4 12 3 13 2 14 1 15)))
(defun sp-huff (fast long from n)
  "The tables for the N codes whose lengths *SP-HUFF-LENGTHS* has from FROM on."
  (let ((l *sp-huff-lengths*) (next *sp-huff-next*) (code 0) (at 16))
    (declare (type (simple-array (unsigned-byte 16) (*)) l next fast long) (type fixnum from n code at))
    (fill fast 0) (dotimes (i 16) (setf (aref long i) 0))
    (dotimes (i n) (let ((k (aref l (+ from i)))) (setf (aref long k) (+ 1 (aref long k)))))
    (setf (aref long 0) 0)
    (loop for k fixnum from 1 to 15 do (setf (aref next k) at) (setq at (+ at (aref long k))))
    (dotimes (i n) (let ((k (aref l (+ from i)))) (when (> k 0) (setf (aref long (aref next k)) i (aref next k) (+ 1 (aref next k))))))
    (setq at 16)
    (loop for k fixnum from 1 to 10
          do (setq code (ash code 1))
             (let ((many (aref long k)) (step (ash 1 k))) (declare (type fixnum many step))
               (dotimes (j many)
                 (when (>= code step) (error "linux: a packed file is damaged"))
                 (let ((r 0) (c code) (e (+ (* 512 k) (aref long at)))) (declare (type fixnum r c e))
                   (dotimes (b k) (setq r (logior (ash r 1) (logand c 1)) c (ash c -1)))
                   (loop while (< r 1024) do (setf (aref fast r) e) (setq r (+ r step))))
                 (setq at (+ at 1) code (+ code 1)))))))
(defun sp-huff-fixed ()
  (let ((l *sp-huff-lengths*)) (dotimes (i 288) (setf (aref l i) (cond ((< i 144) 8) ((< i 256) 9) ((< i 280) 7) (t 8)))) (dotimes (i 30) (setf (aref l (+ 288 i)) 5)))
  (sp-huff *sp-huff-lit* *sp-huff-lit-long* 0 288) (sp-huff *sp-huff-far* *sp-huff-far-long* 288 30))
(defun sp-inflate (from bytes to size)
  "The SIZE bytes at TO that the stream of BYTES at FROM stands for; an error if it is not one of just as many.  Up to 16 bytes
   after it are looked at, nothing else but these is, and nothing but the SIZE is written."
  (sp-fair from (+ bytes 16) nil) (sp-fair to size t)
  (let ((p from) (end (+ from bytes 8)) (o to) (last (+ to size)) (acc 0) (n 0) (e 0) (k 0) (final 0)
        (lit *sp-huff-lit*) (far *sp-huff-far*) (lbase *sp-huff-len-base*) (fbase *sp-huff-far-base*))
    (declare (type fixnum p end o last acc n e k final) (type (simple-array (unsigned-byte 16) (*)) lit far lbase fbase))
    (macrolet ((more () '(when (< n 30) (when (> p end) (error "linux: a packed file is damaged"))
                           (setq acc (logior acc (the fixnum (ash (the (unsigned-byte 32) (mem-ref p :u32)) (the (integer 0 29) n)))) p (+ p 4) n (+ n 32))))
               (drop (x) `(let ((x ,x)) (declare (type (integer 0 32) x)) (setq acc (ash acc (- x)) n (- n x))))
               (bits (x) `(let* ((c ,x) (v (logand acc (- (the fixnum (ash 1 c)) 1)))) (declare (type (integer 0 16) c) (type fixnum v)) (setq acc (ash acc (- c)) n (- n c)) v))
               (code (fast long)                                          ; the next symbol, in E
                 `(progn (setq e (aref ,fast (logand acc 1023)))
                         (if (> e 0) (progn (drop (ash e -9)) (setq e (logand e 511)))
                             (let ((c 0) (first 0) (at 16) (long ,long)) (declare (type fixnum c first at) (type (simple-array (unsigned-byte 16) (*)) long))
                               (setq e -1)
                               (loop for len fixnum from 1 to 15
                                     do (setq c (logior c (logand acc 1))) (drop 1)
                                        (let ((many (aref long len))) (declare (type fixnum many))
                                          (when (< (- c first) many) (setq e (aref long (+ at (- c first)))) (return))
                                          (setq at (+ at many) first (ash (+ first many) 1) c (ash c 1))))
                               (when (< e 0) (error "linux: a packed file is damaged")))))))
      (loop
        (more) (setq final (bits 1) k (bits 2))
        (cond ((= k 0)
               (drop (logand n 7)) (more)
               (let ((len (bits 16))) (declare (type fixnum len))
                 (more) (bits 16) (setq p (- p (ash n -3)) acc 0 n 0)
                 (when (or (> (+ p len) (+ from bytes)) (> (+ o len) last)) (error "linux: a packed file is damaged"))
                 (sp-move o p len) (setq p (+ p len) o (+ o len))))
              ((= k 3) (error "linux: a packed file is damaged"))
              (t (if (= k 1) (sp-huff-fixed)
                     (let ((l *sp-huff-lengths*) (order *sp-huff-order*) (nl 0) (nf 0) (nc 0) (i 0) (long *sp-huff-far-long*))
                       (declare (type fixnum nl nf nc i) (type (simple-array (unsigned-byte 16) (*)) l order long))
                       (more) (setq nl (+ 257 (bits 5)) nf (+ 1 (bits 5)) nc (+ 4 (bits 4)))
                       (dotimes (j 19) (setf (aref l j) 0))
                       (dotimes (j nc) (more) (setf (aref l (aref order j)) (bits 3)))
                       (sp-huff far long 0 19)
                       (loop while (< i (+ nl nf))
                             do (more) (code far long)
                                (if (< e 16) (progn (setf (aref l i) e) (setq i (+ i 1)))
                                    (let ((v 0) (r 0)) (declare (type fixnum v r))
                                      (cond ((= e 16) (when (= i 0) (error "linux: a packed file is damaged")) (setq v (aref l (- i 1)) r (+ 3 (bits 2)))) ((= e 17) (setq r (+ 3 (bits 3)))) (t (setq r (+ 11 (bits 7)))))
                                      (when (> (+ i r) (+ nl nf)) (error "linux: a packed file is damaged"))
                                      (dotimes (j r) (setf (aref l i) v) (setq i (+ i 1))))))
                       (sp-huff lit *sp-huff-lit-long* 0 nl) (sp-huff far long nl nf)))
                 (loop
                   (more) (code lit *sp-huff-lit-long*)
                   (cond ((< e 256) (when (>= o last) (error "linux: a packed file is damaged")) (setf (mem-ref o :u8) e) (setq o (+ o 1)))
                         ((= e 256) (return))
                         (t (let* ((s (- e 257)) (len (aref lbase s)) (dist 0) (a 0)) (declare (type fixnum s len dist a))
                              (when (< 7 s 28) (setq len (+ len (bits (- (ash s -2) 1)))))
                              (more) (code far *sp-huff-far-long*)
                              (setq dist (aref fbase (logand e 31)))
                              (when (> e 3) (setq dist (+ dist (bits (- (ash (logand e 31) -1) 1)))))
                              (setq a (- o dist))
                              (when (or (< a to) (= dist 0) (> (+ o len) last)) (error "linux: a packed file is damaged"))
                              (setq len (+ o len))
                              (when (>= dist 4) (loop while (<= o (- len 4)) do (setf (mem-ref o :u32) (mem-ref a :u32)) (setq o (+ o 4) a (+ a 4))))
                              (loop while (< o len) do (setf (mem-ref o :u8) (mem-ref a :u8)) (setq o (+ o 1) a (+ a 1)))))))))
        (when (= final 1) (return)))
      (unless (and (= o last) (<= (- p (ash n -3)) (+ from bytes))) (error "linux: a packed file is damaged"))
      size)))
(defun sp-heap-part ()
  "How much of this image's heap is taken, 0 to 1: garbage too, but right after a collection."
  (let* ((a (sp-r64 #x10000040)) (b (sp-r64 #x10000048)) (size (sp-r64 #x10000050)) (p (%val->word (cons 0 0))))
    (/ (ash (- p (if (and (<= a p) (< p (+ a size))) a b)) -10) (ash size -10))))
(defvar *sp-entropy* nil "Where the randomness comes from in place of RDRAND: a function of a number of bytes.")
(defun sp-entropy (n)
  "N random bytes of the machine's own, or NIL where it has none."
  (let ((v (make-array n)))
    (if *sp-entropy* (return-from sp-entropy (funcall *sp-entropy* n)))
    (if (/= 3 (logand 15 (mem-ref #x1D100 :u32))) nil
        (let ((w 0)) (dotimes (i n v) (when (zerop (logand i 3)) (setq w (or (funcall (mem-ref #x1D100 :u64)) (return nil)))) (setf (aref v i) (logand 255 (ash w (* -8 (logand i 3))))))))))

;;; ---- a closure in a space of its own ----
;;;
;;; A TEMPLATE is a copy of this image, the same Lisp at the same addresses in ring 3, made
;;; once by SP-FORK and stopped where it asks for its first message.  Nothing runs in it again,
;;; so its memory never changes, and a child starts as a view of it that copies the pages the
;;; child writes.  So a child sees the image as it was at the template, and what it is sent.
;;; (A view of the live image would need the parent's writes trapped too, and the parent's
;;; collector writes all of its heap: docs/spaces.md.)  It reaches the kernel by SP-CALL alone.
;;; It can READ all that was in the image: a space is for code that may go wrong, not for
;;; hostile code, which wants an image of its own.

(defvar *sp-call-page* 0 "SYSCALL for a child: code, then at +0x100 RAX RDI RSI RDX, at +0x200 a buffer.")
(defconstant +sp-buffer+ 15872)
(defvar *sp-child-p* nil "True in a space.")

(defun sp-call-page ()
  (when (zerop *sp-call-page*)
    (setq *sp-call-page* (logand (+ (sp-exec-page #x5000) 4095) (lognot 4095)))
    ;; push rcx rsi rdi rdx r11 ; the four loaded from [rip] ; syscall ; [rip] = rax ; pop ; eax = 0 ; ret
    (sp-put-hex *sp-call-page* (concatenate 'string "51565752" "4153" "488b05f3000000" "488b3df4000000" "488b35f5000000"
                                            "488b15f6000000" "0f05" "488905d5000000" "415b" "5a5f5e59" "b800000000" "c3")))
  *sp-call-page*)
(defun sp-call (n &optional (a 0) (b 0) (c 0))
  "In a space: ask the kernel."
  (let ((d (+ *sp-call-page* #x100)))
    (sp-w64 d n) (sp-w64 (+ d 8) a) (sp-w64 (+ d 16) b) (sp-w64 (+ d 24) c)
    (%jit-call *sp-call-page*)
    (sp-r64 d)))

;;; Plain data crosses as its printed form, for now.
(defun sp-text (x) (with-standard-io-syntax (let ((*print-readably* nil)) (prin1-to-string x))))
(defun sp-untext (s) (with-standard-io-syntax (let ((*read-eval* nil)) (read-from-string s))))

(defun space-send (x)
  "In a space: X, plain data, to whoever runs it."
  (let* ((s (sp-text x)) (n (length s)) (a (+ *sp-call-page* #x200)))
    (when (> n (ash +sp-buffer+ -2)) (error "spaces: message too long"))
    (dotimes (i n) (setf (mem-ref (+ a (* 4 i)) :u32) (char-code (char s i))))
    (sp-call 2 a n)))
(defun space-receive ()
  "In a space: the next message sent to it."
  (let* ((a (+ *sp-call-page* #x200)) (n (sp-call 3 a (ash +sp-buffer+ -2))) (s (make-string n)))
    (dotimes (i n) (setf (char s i) (code-char (mem-ref (+ a (* 4 i)) :u32))))
    (sp-untext s)))

(defun sp-child (fn)
  (setq *sp-child-p* t)
  (space-send (handler-case (list :value (funcall fn))
                (error (e) (list :error (type-of e) (handler-case (princ-to-string e) (error () ""))))))
  (loop (sp-call 1)))

(defun sp-align (lo hi) (cons (logand lo (lognot #x1FFFFF)) (logand (+ hi #x1FFFFF) (lognot #x1FFFFF))))
(defun sp-image-map (sp)
  "What of this image a child has: the ranges copied at the fork, those shared read-only, those
   that start blank."
  (let* ((gc #x10000040) (a (sp-r64 gc)) (b (sp-r64 (+ gc 8))) (size (sp-r64 (+ gc 16))) (alloc (%val->word (cons 0 0)))
         (bitmaps (sp-r64 #x10000E18)) (heap (min a b)) (top (+ (max a b) size)) (from (if (<= a alloc (+ a size)) a b)))
    (values (list (cons #x0FC00000 #x10200000)                     ; handler frames, I/O scratch, the window
                  (sp-align (max from #x10200000) (+ alloc #x100000))
                  (sp-align (sp-r64 #x10000E10) (+ bitmaps #x1C0000))
                  (sp-align (+ bitmaps #xFE4000) (+ bitmaps #xFE4000 #x1C0000))
                  (sp-align (- sp #x100000) (sp-r64 (+ gc 24)))    ; the stack
                  (sp-align #x30000000 (sp-r64 #x10000FB8)))       ; the JIT's arena
            (list (cons 0 #x0FC00000))
            (list (sp-align heap top) (cons #x30000000 #x38000000)))))

(defun sp-private (s va from)
  "Give S a chunk of its own at VA, to be a copy of FROM (0: zeroes): the copy to make."
  (let ((c (sp-own-chunk s)) (e (sp-entry s va 21 t)))
    (sp-set-pte e c #x87 (logand #x80000000 (mem-ref (+ (sp-kernel-pde va) 4) :u32)))
    (list c from #x200000)))

(defun sp-child-heap (c bytes)
  "Make C's semispaces BYTES (not the kernel's 100 MB and more, all of which it would fill before
   its first collection): the limit in R14, the size in region 0's block.  The limit is a sixteenth
   short of the end, as the collector's own (LIMIT HEADROOM, translate-x64): at the very end, a
   first collection that frees nothing would leave R12 past the next limit, and collect for ever."
  (let* ((s (context-space c)) (r12 (sp-reg c :r12)) (gc #x10000040) (max (sp-r64 (+ gc 16)))
         (a (sp-r64 (sp-walk s gc nil))) (b (sp-r64 (sp-walk s (+ gc 8) nil)))
         (from (if (<= a r12 (+ a max)) a b)) (n (min bytes max)) (limit (+ from (- n (min #x1000000 (ash n -4))))))
    (when (< (- limit r12) #x400000) (error "spaces: a heap of ~D bytes is too small for this image" bytes))
    (setf (sp-reg c :r14) limit)
    (sp-w64 (or (sp-touch s (+ gc 16)) (error "spaces: out of memory")) n)))

(defun sp-fork (fn)
  "A context that runs FN, a function of no arguments, in a copy of this image as it is now."
  (sp-init) (sp-call-page)
  (when (< (length *sp-chunks*) 32) (sp-gather))
  (gc)                                                            ; none after this until the copy
  (let* ((s (make-user-space)) (c (make-context :space s :page (sp-own s))) (copies nil) (from (sp-r64 #x10000048)))
    (multiple-value-bind (copied shared blank) (sp-image-map (sp-stub #x3F0))
      (let ((n 2))                                               ; and two for tables
        (dolist (r copied) (setq n (+ n (ash (- (cdr r) (car r)) -21))))
        (when (< (length *sp-chunks*) n) (space-kill s) (error "spaces: out of memory")))
      (dolist (r copied)
        (loop for va from (car r) below (cdr r) by #x200000
              do (when (zerop (logand 1 (mem-ref (sp-entry s va 21 t) :u32)))
                   (push (sp-private s va va) copies))))
      (dolist (r shared)
        (loop for va from (car r) below (cdr r) by #x200000
              do (let ((k (sp-kernel-pde va)))
                   (when (= 1 (logand 1 (mem-ref k :u32)))
                     (sp-w (sp-entry s va 21 t) (mem-ref (+ k 4) :u32) (logior va #x85))))))
      (setf (space-blank s) blank))
    (sp-copy-table copies)
    (sp-w64 (+ (sp-data) 120) (context-page c))
    (unless (= from (sp-r64 #x10000048)) (space-kill s) (error "spaces: a collection during the fork"))
    (if (eql 0 (sp-stub #x400)) c (sp-child fn))))

(defun sp-deliver (c)
  "Hand C's fault to its own Lisp, as the CPU hands the kernel's: to the handler the kernel's IDT
   names, which makes it a condition.  NIL when nothing there would handle it."
  (let* ((s (context-space c)) (armed (sp-walk s #x10000180 nil)) (v (sp-reg c :vector))
         (g (+ (sp-kernel-idt) (* 16 v))) (sp (- (sp-reg c :rsp) 16)) (a (sp-touch s sp)) (b (sp-touch s (+ sp 8))))
    (when (and armed a b (< v 32) (not (zerop (sp-r64 armed))) (not (zerop (logand #x80 (mem-ref (+ g 5) :u8)))))
      (sp-w64 b (sp-reg c :rip))
      (if (= v 6) (setq sp (+ sp 8)) (sp-w64 a (sp-reg c :error)))
      (setf (sp-reg c :rsp) sp
            (sp-reg c :rip) (logior (mem-ref g :u16) (ash (mem-ref (+ g 6) :u16) 16)))
      t)))

(defun sp-fault (c)
  "Settle C's fault: a page it is owed, an instruction only the kernel has, or a condition of its
   own.  NIL, or how C ended."
  (let* ((s (context-space c)) (v (sp-reg c :vector)) (cr2 (sp-reg c :cr2)) (rip (sp-walk s (sp-reg c :rip) nil)))
    (cond ((and (= v 14) (= 6 (logand 6 (sp-reg c :error))) (< -1 cr2 #x40000000) (space-blank s)   ; an image's
                (not (sp-room-p s)))
           (list :exit :out-of-memory))
          ((and (= v 14) (= 6 (logand 6 (sp-reg c :error))) (< -1 cr2 #x40000000) (sp-own-page s cr2)) nil)
          ((and (= v 13) rip (member (mem-ref rip :u8) '(#xFA #xFB)))     ; CLI, STI: the fault handler's
           (setf (sp-reg c :rip) (+ 1 (sp-reg c :rip))) nil)
          ((sp-deliver c) nil)
          (t (list :exit (list :fault v (sp-reg c :rip) cr2))))))

(defun sp-serve (c)
  "Answer C's syscall: NIL, or how C ended."
  (let ((s (context-space c)) (a (sp-reg c :rdi)) (n (sp-reg c :rsi)))
    (case (sp-reg c :rax)
      (1 (list :exit :normal))
      (2 (let ((b (and (<= n (ash +sp-buffer+ -2)) (sp-copy-out s a (* 4 n)))))
           (if (null b)
               (setf (sp-reg c :rax) -14)
               (let ((str (make-string n)))
                 (dotimes (i n) (setf (char str i) (code-char (logior (aref b (* 4 i)) (ash (aref b (+ 1 (* 4 i))) 8) (ash (aref b (+ 2 (* 4 i))) 16)))))
                 (setf (space-outbox s) (append (space-outbox s) (list (sp-untext str))) (sp-reg c :rax) 0)))
           nil))
      (3 (if (null (space-inbox s))
             (progn (setf (context-waiting c) t) (list :waiting))
             (let ((str (sp-text (pop (space-inbox s)))))
               (dotimes (i (length str))
                 (dotimes (k 4) (setf (mem-ref (or (sp-touch s (+ a (* 4 i) k)) (error "spaces: a bad buffer")) :u8)
                                      (logand 255 (ash (char-code (char str i)) (* -8 k))))))
               (setf (sp-reg c :rax) (length str))
               nil)))
      (t (setf (sp-reg c :rax) -38) nil))))                             ; ENOSYS

(defun space-run (c &key (ticks nil))
  "Run C until it ends, waits for a message or has had TICKS timer ticks: (:EXIT reason),
   (:WAITING) or (:TICKS).  An ended space gives its memory back."
  (loop
    (let ((r (case (if (context-waiting c) :syscall (sp-enter c))      ; a receive is asked again
               (:syscall (setf (context-waiting c) nil) (funcall (space-server (context-space c)) c))
               (:fault (funcall (space-faulter (context-space c)) c))
               (t (when (and ticks (< (setq ticks (- ticks 1)) 1)) (list :ticks))))))
      (when r
        (when (eq (car r) :exit) (space-kill (context-space c)))
        (return r)))))
(defvar *space-template* nil "The context SPACE-SPAWN starts children from.")
(defun sp-directory (s) "The table of its first GB, where all of an image is." (sp-entry s 0 21 t))
(defun sp-freeze (c)
  "Make all of C's space read-only, each 2 MB page of its own a table of 4 KB ones."
  (let* ((s (context-space c)) (pd (sp-directory s)))
    (dotimes (i 512)
      (let* ((e (+ pd (* 8 i))) (v (mem-ref e :u32)))
        (when (= 3 (logand v 3))
          (let ((pt (sp-table e)))
            (if (zerop (logand v #x80))
                (dotimes (j 512)
                  (let ((a (+ pt (* 8 j)))) (setf (mem-ref a :u32) (logand (mem-ref a :u32) #xFFFFFFFD))))
                (let ((f (logand pt (lognot #x1FFFFF))))
                  (setq pt (sp-own s))
                  (dotimes (j 512) (sp-set-pte (+ pt (* 8 j)) (+ f (* 4096 j)) 5))))
            (sp-retable e pt 5)))))
    ;; Of the heap only the old space and what is young and live hold anything.  The rest goes
    ;; blank: a child is given zeroes there, and whole chunks go back now.
    (let* ((gc #x10000040) (r12 (sp-reg c :r12)) (young (sp-r64 (sp-walk s gc nil)))
           (old (ash (sp-r64 (sp-walk s #x10000CC0 nil)) -1)) (old-end (ash (sp-r64 (sp-walk s #x10000CC8 nil)) -1)))
      (unless (and (< 0 old old-end) (<= young r12)) (error "spaces: the template has no old space"))
      (flet ((live (lo hi) (or (< lo #x10001000) (and (< lo old-end) (< old hi)) (and (< lo r12) (< young hi)))))
        (loop for va from (car (first (space-blank s))) below (cdr (first (space-blank s))) by #x200000
              do (let* ((e (+ pd (* 8 (ash va -21)))) (v (mem-ref e :u32)) (pt (sp-table e)))
                   (when (= 1 (logand v #x81))
                     (if (live va (+ va #x200000))
                         (dotimes (j 512)
                           (let ((a (+ va (* 4096 j)))) (unless (live a (+ a 4096)) (sp-w (+ pt (* 8 j)) 0 0))))
                         (let ((f (sp-table pt)))
                           (sp-w e 0 0)
                           (when (member f (space-chunks s))
                             (setf (space-chunks s) (remove f (space-chunks s)) (space-used s) (- (space-used s) 512))
                             (push (sp-mark-chunk f 0) *sp-chunks*)))))))))
    c))

(defun sp-function (f)
  (if (and (consp f) (eq (car f) 'lambda)) (eval (list 'function f)) f))
(defun sp-template-main ()
  ;; What the image holds becomes old space, which a child's collector leaves where it is; one
  ;; collection more, and it reads only the 512-byte cards of it that the child has written.
  (gc-tenure) (gc) (gc)
  (let ((m (space-receive))) (apply (sp-function (car m)) (cdr m))))
(defun space-template (&key (heap #x2000000))
  "Take a new template of this image for the children to come, with HEAP bytes for the
   old space and as many for the two young ones.  The last one goes when its children have ended."
  (let ((old (and *space-template* (context-space *space-template*))))
    (setq *space-template* nil)
    (when old
      (setf (space-retired old) t)
      (when (zerop (space-children old)) (space-kill old))))
  (let ((c (sp-fork #'sp-template-main)))
    (sp-child-heap c heap)
    (let ((r (space-run c)))
      (unless (equal r '(:waiting)) (space-kill (context-space c)) (error "spaces: the template ended: ~S" r)))
    (setq *space-template* (sp-freeze c))))

(defun space-spawn (message &key (limit 128))
  "A context that will call (CAR MESSAGE), a function's name or a lambda expression, on the rest of
   it, in a space of its own (SPACE-RUN).  The function is the template's: what this image defined
   since the last (SPACE-TEMPLATE) is not there.  At most LIMIT MB."
  (unless (and (consp message) (or (symbolp (car message)) (and (consp (car message)) (eq (caar message) 'lambda))))
    (error "spaces: a child is sent a function's name or a lambda expression, not ~S" message))
  (let* ((k (or *space-template* (space-template))) (ks (context-space k)) (s (make-space :limit (* 256 limit))))
    (unless (sp-room-p s) (error "spaces: out of memory"))
    (setf (space-pml4 s) (sp-own s) (space-blank s) (space-blank ks))
    (sp-w64 (+ (space-pml4 s) 4088) (sp-r64 (+ (sp-kernel-pml4) 4088)))
    (sp-copy (sp-directory s) (sp-directory ks) 4096)
    (let ((c (make-context :space s :page (sp-own s) :waiting t)))
      (sp-copy (context-page c) (context-page k) 4096)
      (setf (space-origin s) ks (space-children ks) (+ 1 (space-children ks)) (space-inbox s) (list message))
      c)))

(defun space-value (c)
  "Run C to its end: (:VALUE v), (:ERROR type text) or (:EXIT reason)."
  (let ((r (space-run c))) (or (car (last (space-outbox (context-space c)))) r)))
