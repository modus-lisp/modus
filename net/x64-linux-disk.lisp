;;;; x64-linux-disk.lisp -- directories of a LINUX-TREE that outlive the machine (docs/spaces.md).
;;;;
;;;;   (linux-keep tree '("/home" "/work"))     ; from now on, on the first IDE disk
;;;;
;;;; The disk has a LOG of what happened to the files, in one of two halves.  It goes out in FRAMES of
;;;; whole sectors with a number and a sum, a second after the first change in it or when a program
;;;; asks (fsync); a frame that did not get there whole ends the log, so what is read back is the
;;;; files as they were at some moment, the last second at most before the end.  At LINUX-KEEP, and
;;;; when a half is full, the files as they are go into the other half, and one sector then says
;;;; which half counts.
;;;;
;;;; With a second disk, the STORE (*LXS-DISK*), the log says of files above 2 KB only where their pages
;;;; are in it.  A page is read when it is first used, and its frame may be taken again: so a tree
;;;; can be larger than memory, and is there at once.  A page is never written where the log has it:
;;;; what is new goes to pages that are free, then the log, and only then are the old ones free.
;;;; Files can also be in a BASE, an archive that is never written (LINUX-BASE).

(in-package :modus-int)

;;; ---- the disk: the first of the first IDE channel ----
;;; By DMA where the controller has it: under KVM every word of a PIO write is a trip to the host,
;;; 6 seconds for a megabyte.

(defun lxd-wait (drq)
  (let ((end (+ (get-internal-real-time) (* 60 internal-time-units-per-second))))
    (loop (let ((s (sp-port-in #x1F7)))
            (when (zerop (logand s #x80))
              (when (logtest s #x21) (error "linux: the disk says ~X, error ~X" s (sp-port-in #x1F1)))
              (when (or (not drq) (logtest s 8)) (return s)))
            (when (> (get-internal-real-time) end) (error "linux: the disk does not answer"))))))
(defun lxd-block (address words write)
  (let ((a (+ (sp-data) #x600))) (sp-w64 a address) (sp-w64 (+ a 8) words) (sp-w64 (+ a 16) #x1F0) (sp-w64 (+ a 24) (if write 1 0)) (sp-stub #x580)))
(defun lxd-command (command lba n)
  (lxd-wait nil) (sp-port-out #x1F6 (logior #xE0 (logand 15 (ash lba -24)))) (lxd-wait nil)
  (sp-port-out #x1F2 (logand n 255)) (dotimes (i 3) (sp-port-out (+ #x1F3 i) (logand 255 (ash lba (* -8 i))))) (when command (sp-port-out #x1F7 command)))
(defvar *lxd-dma* nil "The I/O port of the controller's bus master.")
(defun lxd-pci (bdf reg &optional value)
  (sp-port-out32 #xCF8 (logior #x80000000 (ash bdf 8) reg))
  (if value (sp-port-out32 #xCFC value) (sp-port-in32 #xCFC)))
(defun lxd-find-dma ()
  "An IDE controller on bus 0 that drives the old ports and can be a bus master."
  (setq *lxd-dma* nil)
  (dotimes (bdf 256)
    (let ((class (lxd-pci bdf 8)))
      (when (and (= (ash class -16) #x0101) (not (logtest class #x100)) (logtest class #x8000))
        (let ((bar (lxd-pci bdf #x20)))
          (when (and (logtest bar 1) (> bar 1))
            (lxd-pci bdf 4 (logior 5 (logand #xFFFF (lxd-pci bdf 4))))
            (return (setq *lxd-dma* (logand bar #xFFFC)))))))))
(defun lxd-dma (address bytes write)
  "Do the command just prepared, by DMA; a piece may not cross 64 KB."
  (let* ((table (+ *lxd-buffer* #x1FF000)) (p table))
    (loop (let ((k (min bytes (- #x10000 (logand address #xFFFF)))))
            (setf (mem-ref p :u32) address)
            (setq bytes (- bytes k) address (+ address k))
            (setf (mem-ref (+ p 4) :u32) (logior (logand k #xFFFF) (if (zerop bytes) #x80000000 0)))
            (setq p (+ p 8))
            (when (zerop bytes) (return))))
    (sp-port-out *lxd-dma* 0) (sp-port-out32 (+ *lxd-dma* 4) table)
    (sp-port-out (+ *lxd-dma* 2) 6)
    (sp-port-out #x1F7 (if write #xCA #xC8))
    (sp-port-out *lxd-dma* (if write 1 9))
    (let ((end (+ (get-internal-real-time) (* 60 internal-time-units-per-second))))
      (loop (let ((s (sp-port-in (+ *lxd-dma* 2))))
              (when (logtest s 2) (error "linux: the disk's DMA failed"))
              (when (and (not (logtest s 1)) (not (logtest (sp-port-in #x1F7) #x88))) (return)))
            (when (> (get-internal-real-time) end) (error "linux: the disk does not answer"))))
    (sp-port-out *lxd-dma* 0) (lxd-wait nil)))
(defvar *lxd-other* nil "Another disk than the first IDE one: (F :READ/:WRITE lba n address), (F :FLUSH), (F :WAIT), and (F :SIZE), its sectors.")
(defun lxd-transfer (lba n address write)
  "N sectors from LBA on, between the disk and ADDRESS."
  (when *lxd-other* (return-from lxd-transfer (funcall *lxd-other* (if write :write :read) lba n address)))
  (loop while (> n 0)
        do (let ((k (min n 128)))
             (lxd-command (if *lxd-dma* nil (if write #x30 #x20)) lba k)
             (if *lxd-dma* (lxd-dma address (* 512 k) write)
                 (dotimes (i k) (lxd-wait t) (lxd-block (+ address (* 512 i)) 256 write)))
             (setq n (- n k) lba (+ lba k) address (+ address (* 512 k)))))
  (when write (lxd-wait nil)))
(defun lxd-settle () (if *lxd-other* (funcall *lxd-other* :wait) (lxd-wait nil)))
(defun lxd-flush ()
  "What was written is on the disk before anything written from now on; LXD-SETTLE waits until it is."
  (if *lxd-other* (funcall *lxd-other* :flush) (lxd-command #xE7 0 0)))

(defun lxd-open ()
  "Get the first IDE disk ready: its sectors."
  (sp-port-out #x3F6 2)                                                 ; it need not interrupt
  (sp-port-out #x1F6 #xE0)                                              ; the first drive: the BIOS may have left the other
  (when (member (sp-port-in #x1F7) '(0 255)) (error "linux: no disk"))
  (lxd-command #xEC 0 0) (lxd-wait t) (lxd-block *lxd-buffer* 256 nil)
  (lxd-find-dma)
  (mem-ref (+ *lxd-buffer* 120) :u32))

;;; ---- frames ----

(defvar *lxd-buffer* 0 "2 MB for one frame.")
(defvar *lxd-half* 0 "Sectors in a half.")
(defvar *lxd-gen* 0 "Counts the halves written; the log is in half GEN mod 2.")
(defvar *lxd-seq* 0)
(defvar *lxd-at* 0 "The sector of the half the next frame goes to.")
(defvar *lxd-out* (make-array 4096 :element-type '(unsigned-byte 8)) "Records not written yet, *LXD-N* bytes.")
(defvar *lxd-n* 0)
(defvar *lxd-since* 0)
(defvar *lxd-ids* 0)
(defvar *lxd-roots* nil "((path . node) ...)")
(defvar *lxd-base* 1 "The least number of a file that this half of the log has.")
(defvar *lxd-moving* nil "True while the other half is written.")
(defconstant +lxd-frame+ #x100000)
(defconstant +lxd-magic+ #x4652584C)

(defun lxd-start (gen) (+ 8 (if (oddp gen) *lxd-half* 0)))
(defun lxd-sum (address bytes start)
  (let ((h start)) (dotimes (i (ash (+ bytes 3) -2) h) (setq h (logand #xFFFFFFFF (+ (* 31 h) 7 (mem-ref (+ address (* 4 i)) :u32)))))))
(defun lxd-poke (v address n) (dotimes (i n) (setf (mem-ref (+ address i) :u8) (aref v i))))
(defun lxd-peek (address v at n) (dotimes (i n) (setf (aref v (+ at i)) (mem-ref (+ address i) :u8))))
(defun lxd-warm ()
  "A function is compiled after 64 calls; until then it is 400 times slower: not with a megabyte in it."
  (let ((v (make-array 8 :element-type '(unsigned-byte 8))))
    (dotimes (i 70) (lxd-peek *lxd-buffer* v 0 8) (lxd-poke v *lxd-buffer* 8) (lxd-sum *lxd-buffer* 8 0))))
(defun lxd-frame-sum (n) (lxd-sum (+ *lxd-buffer* 32) n (lxd-sum *lxd-buffer* 16 1)))
(defun lxd-write-frame ()
  "What is in *LXD-OUT* goes to the log."
  (let* ((n *lxd-n*) (b *lxd-buffer*) (sectors (ash (+ n 32 511) -9)))
    (when (> n 0)
      (sp-zero (+ b (logand (+ n 32) (lognot 511))) 512)
      (setf (mem-ref b :u32) +lxd-magic+ (mem-ref (+ b 4) :u32) *lxd-gen* (mem-ref (+ b 8) :u32) *lxd-seq* (mem-ref (+ b 12) :u32) n)
      (dotimes (i 3) (setf (mem-ref (+ b 20 (* 4 i)) :u32) 0))
      (lxd-poke *lxd-out* (+ b 32) n)
      (setf (mem-ref (+ b 16) :u32) (lxd-frame-sum n))
      (when (> (+ *lxd-at* sectors) *lxd-half*) (error "linux: the disk is full"))
      (lxd-transfer (+ (lxd-start *lxd-gen*) *lxd-at*) sectors b t)
      (setq *lxd-at* (+ *lxd-at* sectors) *lxd-seq* (+ 1 *lxd-seq*) *lxd-n* 0))))
(defun lxd-read-frame ()
  "The next frame of the log into the buffer: its length, or NIL after the last whole one."
  (let ((b *lxd-buffer*) (lba (+ (lxd-start *lxd-gen*) *lxd-at*)))
    (when (< *lxd-at* *lxd-half*)
      (lxd-transfer lba 1 b nil)
      (let* ((n (mem-ref (+ b 12) :u32)) (sectors (ash (+ n 32 511) -9)))
        (when (and (= (mem-ref b :u32) +lxd-magic+) (= (mem-ref (+ b 4) :u32) *lxd-gen*) (= (mem-ref (+ b 8) :u32) *lxd-seq*) (<= 1 n #x1F0000) (<= (+ *lxd-at* sectors) *lxd-half*))
          (when (> sectors 1) (lxd-transfer (+ lba 1) (- sectors 1) (+ b 512) nil))
          (when (= (mem-ref (+ b 16) :u32) (lxd-frame-sum n))
            (setq *lxd-at* (+ *lxd-at* sectors) *lxd-seq* (+ 1 *lxd-seq*))
            n))))))

;;; ---- the store ----
;;; A slot is a page's number in the store; 0, its first page, is what says that it is one, and stands
;;; for no page at all.  From 2^32 on it is one of a base: its number, times 2^32, and the page.

(defvar *lxs-disk* nil "The store, a function as *LXD-OTHER* is.")
(defvar *lxs-id* 0 "The number that it and the log know each other by.")
(defvar *lxs-used* nil "For each slot 1 when it is taken.")
(defvar *lxs-next* 1)
(defvar *lxs-late* nil "((first . count) ...): given up, and free once the log on the disk says so.")
(defvar *lxs-dirty* nil "The files with pages that are not in the store yet,")
(defvar *lxs-much* 0 "and about how many pages these are.")
(defvar *lxs-bases* nil "((number . a function as *LXD-OTHER* is) ...)")
(defconstant +lxs-base+ #x100000000)
(defconstant +lxs-run+ 256)                        ; pages at once

(defun lxs-io (slot n address write)
  (if (< slot +lxs-base+) (funcall *lxs-disk* (if write :write :read) (* 8 slot) (* 8 n) address)
      (let* ((k (floor slot +lxs-base+)) (at (* 8 (- slot (* k +lxs-base+)))) (base (or (cdr (assoc k *lxs-bases*)) (error "linux: the programs a file is one of are not there"))))
        (when write (error "linux: a base is not written"))
        (funcall base :read at (min (* 8 n) (- (funcall base :size) at)) address))))
(defun lxs-fetch (node i &optional much)
  "Read NODE's page I, and some that come after it in the file and in the store, and in a base also before it, for that may
   be packed, 16 pages together: its frame, or NIL when it is a hole.  Of a base not many, unless the file is read from one end to the other.
   MUCH: up to so many, whatever it is."
  (let* ((s (lxn-slot node i)) (n 1) (back 0) (p (lxn-pages node)) (room (nthcdr 8 *sp-chunks*)) (most (if much much (if (and (>= s +lxs-base+) (not (and (< 0 i) (<= i (length p)) (aref p (- i 1))))) 16 64))))
    (flet ((missing (j) (not (and (< j (length p)) (aref p j)))))
      (when (plusp s)
        (when room
          (when (>= s +lxs-base+)
            (loop while (and (< back (logand s 15)) (< back i) (= (- s back 1) (lxn-slot node (- i back 1))) (missing (- i back 1))) do (setq back (+ back 1))))
          (loop while (and (< n most) (= (+ s n) (lxn-slot node (+ i n))) (missing (+ i n)) (not (and (>= n (- most 16)) (>= s +lxs-base+) (zerop (logand (+ s n) 15))))) do (setq n (+ n 1))))
        (multiple-value-bind (f k) (lxk-take (+ back n))
          (when (and (null f) (nthcdr 64 *sp-free*)) (setq f (sp-mark (sp-frame) 2) k 1))
          (unless f (error "linux: no memory for a file's page"))
          (when (<= k back)                                            ; not as many: I and what follows, but no more than do
            (loop while (> k n) do (setq k (- k 1)) (lxk-give-back (+ f (* 4096 k))))
            (setq back 0))
          (handler-case (lxs-io (- s back) k f nil)
            (error (e) (dotimes (j k) (lxk-give-back (+ f (* 4096 j)))) (error "linux: a file could not be read: ~A" e)))
          (dotimes (j k) (lxn-set-page node (+ (- i back) j) (+ f (* 4096 j))))
          (lxk-list node) (+ f (* 4096 back)))))))
(defun lxs-give-up (slot n) (when (< 0 slot +lxs-base+) (push (cons slot n) *lxs-late*)))
(defun lxs-vector (node n)
  "NODE's slots as a vector of N or more."
  (let ((s (lxn-slots node)))
    (unless (and (vectorp s) (>= (length s) n))
      (let ((v (make-array (max n 4 (if (vectorp s) (min (* 2 (length s)) #x400000) (if s (cdr s) 0))) :initial-element 0)))
        (if (consp s) (dotimes (i (cdr s)) (setf (aref v i) (+ (car s) i))) (when s (replace v s)))
        (setq s (setf (lxn-slots node) v))))
    s))
(defun lxs-touched (node from to)
  "NODE's pages [FROM, TO) are not what the store has any more."
  (when (< from to)
    (let ((v (lxs-vector node to)) (d (lxn-dirty node)))
      (loop for i from from below to do (when (plusp (aref v i)) (lxs-give-up (aref v i) 1) (setf (aref v i) 0)))
      (cond (d (setf (car d) (min from (car d)) (cdr d) (max to (cdr d))))
            (t (when (and (null *lxs-dirty*) (zerop *lxd-n*)) (setq *lxd-since* (get-internal-real-time)))
               (setf (lxn-dirty node) (cons from to)) (push node *lxs-dirty*)))
      (setq *lxs-much* (+ *lxs-much* (- to from))))))
(defun lxs-cut (node old)
  "NODE's size was OLD."
  (let* ((n (lxn-size node)) (k (ash (lx-up n) -12)))
    (when (< n old)
      (let ((s (lxn-slots node)))
        (cond ((and (consp s) (> (cdr s) k)) (lxs-give-up (+ (car s) k) (- (cdr s) k)) (setf (lxn-slots node) (if (> k 0) (cons (car s) k) nil)))
              ((vectorp s) (loop for i from k below (length s) do (when (plusp (aref s i)) (lxs-give-up (aref s i) 1) (setf (aref s i) 0))))))
      (when (and (logtest n 4095) (lxn-page node (- k 1))) (lxs-touched node (- k 1) k)))))
(defun lxs-find (n)
  "Up to N free slots in a row: the first, now taken, and how many; NIL when there are none."
  (let ((u *lxs-used*) (size *lxs-size*) (at *lxs-next*) (looked 0))
    (loop
      (when (>= at size) (setq at 1))
      (when (> looked size) (return nil))
      (if (= 1 (aref u at)) (setq at (+ at 1) looked (+ looked 1))
          (let ((k 0))
            (loop while (and (< k n) (< (+ at k) size) (zerop (aref u (+ at k)))) do (setf (aref u (+ at k)) 1) (setq k (+ k 1)))
            (setq *lxs-next* (+ at k) *lxs-free* (- *lxs-free* k))
            (return (values at k)))))))
(defun lxs-free-late (l)
  "The slots in L are free."
  (dolist (x l) (loop for i from (car x) repeat (cdr x) do (when (= 1 (aref *lxs-used* i)) (setf (aref *lxs-used* i) 0) (setq *lxs-free* (+ 1 *lxs-free*))))))
(defun lxs-count ()
  "Find out anew which slots are free: those that no file has which is in the log, open, mapped or in a tree of a program."
  (let ((u *lxs-used*) (live (list nil)) (free 0))
    (setq *lxs-late* nil)
    (fill u 0) (setf (aref u 0) 1)
    (labels ((take (s) (when (< 0 s *lxs-size*) (setf (aref u s) 1)))
             (see (n) (when (and n (not (eq (lxn-mark n) live)))
                        (setf (lxn-mark n) live)
                        (let ((s (lxn-slots n))) (cond ((consp s) (when (< (car s) +lxs-base+) (dotimes (i (cdr s)) (take (+ (car s) i))))) (s (dotimes (i (length s)) (take (aref s i))))))
                        (when (lxn-kids n) (loop for k being the hash-values of (lxn-kids n) do (see k)))))
             (file (f) (see (lxf-node f)) (when (eq (lxf-kind f) :sock) (dolist (d (lxf-data f)) (when (consp d) (mapc #'file (car d)))) (mapc #'file (lxf-queue f)))))
      (dolist (r *lxd-roots*) (see (cdr r)))
      (dolist (top *lx-tops*)
        (see (lx-root top)) (mapc #'file (lx-flying top))
        (dolist (p (lx-all top)) (dolist (x (lx-fds p)) (file (cdr x))) (do-maps (v p) (see (vma-node v))))))
    (dotimes (i *lxs-size*) (when (zerop (aref u i)) (setq free (+ free 1))))
    (setq *lxs-free* free)))
(defun lxs-room-p (more)
  "Whether MORE bytes fit."
  (let ((n (+ 64 *lxs-much* (ash (lx-up more) -12))))
    (or (<= n *lxs-free*) (progn (lxd-commit) (lxs-count) (<= (+ 64 *lxs-much* (ash (lx-up more) -12)) *lxs-free*)))))
(defun lxs-write ()
  "What is not in the store yet goes there, and into the records where it is.  Whether there was any."
  (let ((l *lxs-dirty*) (b *lxd-buffer*) (any nil))
    (setq *lxs-dirty* nil *lxs-much* 0)
    (dolist (node l any)
      (let* ((d (lxn-dirty node)) (p (lxn-pages node)) (i (car d)) (end (min (cdr d) (length p) (ash (lx-up (lxn-size node)) -12))))
        (setf (lxn-dirty node) nil)
        (when (lxd-here-p node)
          (flet ((wanted (i) (and (< i end) (aref p i) (zerop (lxn-slot node i)))))
            (loop while (< i end)
                  do (if (not (wanted i)) (setq i (+ i 1))
                         (let ((n 1) (v (lxs-vector node end)))
                           (loop while (and (< n +lxs-run+) (wanted (+ i n))) do (setq n (+ n 1)))
                           (multiple-value-bind (s k) (lxs-find n)
                             (unless s (error "linux: the store is full"))
                             (dotimes (j k) (sp-bytes (+ b (* 4096 j)) (aref p (+ i j)) 4096))
                             (lxs-io s k b t)
                             (dotimes (j k) (setf (aref v (+ i j)) (+ s j)))
                             (lxs-say node i s k) (setq any t i (+ i k)))))))
          (lxd-meta node))))))
(defun lxs-say (node page slot n) (lxd-put '(1 . 7) (cons 4 (lxn-keep node)) (cons 4 page) (cons 4 n) (cons 8 slot)))
(defconstant +fz-base+ 16) ;  the bases that are freezes have numbers from here on
(defun lxs-take-in (node)
  "What of NODE only a freeze has is from now on its own: the store has to have it."
  (let ((s (lxn-slots node)) (lo (* +fz-base+ +lxs-base+)))
    (when (if (consp s) (>= (car s) lo) (some (lambda (x) (>= x lo)) s))
      (let ((n (ash (lx-up (lxn-size node)) -12)))
        (setq s (lxs-vector node n))
        (dotimes (i n) (when (>= (aref s i) lo) (lxn-page node i) (setf (aref s i) 0)))))))
(defun lxs-say-all (node)
  "Where all of NODE is; and what of it is not in the store will be."
  (let ((s (lxn-slots node)) (n (ash (lx-up (lxn-size node)) -12)))
    (if (consp s) (lxs-say node 0 (car s) (cdr s))
        (let ((i 0))
          (loop while (< i n)
                do (let ((a (lxn-slot node i)) (k 1))
                     (when (plusp a) (loop while (and (< (+ i k) n) (= (+ a k) (lxn-slot node (+ i k)))) do (setq k (+ k 1))) (lxs-say node i a k)
                       (when (= k n) (setf (lxn-slots node) (cons a n))))          ; in one piece
                     (setq i (+ i k))))))
    (let ((p (lxn-pages node)) (lo nil) (hi 0))
      (dotimes (i (min n (length p))) (when (and (aref p i) (zerop (lxn-slot node i))) (unless lo (setq lo i)) (setq hi (+ i 1))))
      (when lo (lxs-touched node lo hi)))))
(defun lxs-open ()
  "Get the store ready, if there is one: true when it is new."
  (setq *lxs-size* nil *lxs-late* nil *lxs-dirty* nil *lxs-much* 0 *lxs-next* 1)
  (when *lxs-disk*
    (let ((b *lxd-buffer*) (new nil))
      (funcall *lxs-disk* :read 0 8 b)
      (cond ((dotimes (i 128 t) (unless (zerop (mem-ref (+ b (* 4 i)) :u32)) (return nil)))
             (setq *lxs-id* (+ 1 (random #x7FFFFFF0)) new t)
             (setf (mem-ref b :u32) #x5352584C (mem-ref (+ b 4) :u32) *lxs-id*)
             (funcall *lxs-disk* :write 0 8 b) (funcall *lxs-disk* :flush))
            ((= (mem-ref b :u32) #x5352584C) (setq *lxs-id* (mem-ref (+ b 4) :u32)))
            (t (error "linux: the store has something else in it")))
      (setq *lxs-size* (min (ash (funcall *lxs-disk* :size) -3) (- +lxs-base+ 1)) *lxs-used* (make-array *lxs-size* :element-type '(unsigned-byte 8) :initial-element 1) *lxs-free* 0
            *lxk-reserve* (max 4 (min 32 (ash (- *sp-pool-hi* *sp-pool-lo*) -26))))
      new)))
(defun lxs-adopt (n seen)
  "Files that the log had, or an archive, go to the store."
  (unless (gethash n seen)
    (setf (gethash n seen) t)
    (when (and (eq (lxn-kind n) :file) (> (lxn-size n) +lxs-small+) (null (lxn-pages n)))
      (unless (integerp (lxn-keep n)) (setf (lxn-keep n) 0))
      (let ((k (ash (lx-up (lxn-size n)) -12)))
        (unless (lx-node-share nil n) (error "linux: no memory to move a file to the store"))
        (setf (lxn-keep n) *lxd-base*)                                        ; for LXS-WRITE; LXD-MOVE numbers it again
        (lxs-touched n 0 k)
        (when (> *lxs-much* 1024) (lxs-write) (setq *lxd-n* 0) (unless (nthcdr *lxk-reserve* *sp-chunks*) (lxk-make-room)))))
    (when (lxn-kids n) (loop for k being the hash-values of (lxn-kids n) do (lxs-adopt k seen)))))
(defun lxs-wipe ()
  "Zero all of the store that no file has."
  (lxs-count) (sp-zero *lxd-buffer* #x100000)
  (let ((i 1))
    (loop while (< i *lxs-size*)
          do (let ((k 0)) (loop while (and (< k 256) (< (+ i k) *lxs-size*) (zerop (aref *lxs-used* (+ i k)))) do (setq k (+ k 1)))
               (when (> k 0) (lxs-io i k *lxd-buffer* t)) (setq i (+ i (max k 1)))))))

;;; An archive may be packed: "LXRZ", 0, its size as an archive (8 bytes), and where the packed form of each 64 KB of it
;;; begins, and the last ends, 4 bytes each.  One that is as long as what it stands for is just that; the rest is DEFLATE.
(defun linux-unpacked (read)
  "READ, a function as *LXS-BASES* has, or if what it reads is packed one that reads as if it were not."
  (let ((b (sp-mark-chunk (sp-chunk) 2)) (at (make-array 0)) (size 0) (held (make-array 8 :initial-element nil)) (turn 0))      ; B: 1 MB as it is on the disk; from there on what was last unpacked, eight times
    (funcall read :read 0 8 b)
    (unless (= (sp-get32 b) #x5A52584C) (push (sp-mark-chunk b 0) *sp-chunks*) (return-from linux-unpacked read))
    (setq size (sp-get64 (+ b 8)))
    (let* ((n (ceiling size 65536)) (head (+ 16 (* 4 (+ n 1)))))
      (when (or (> head #x100000) (> (ash (+ head 511) -9) (funcall read :size))) (error "linux: this is no archive"))
      (funcall read :read 0 (ash (+ head 511) -9) b)
      (setq at (make-array (+ n 1))) (dotimes (i (+ n 1)) (setf (aref at i) (sp-get32 (+ b 16 (* 4 i)))))
      (dotimes (i n) (unless (<= head (aref at i) (aref at (+ i 1)) (+ 65536 (aref at i))) (error "linux: this is no archive"))))
    (labels ((whole (k) (min 65536 (- size (* 65536 k))))
             (unpack (k from to)                                       ; piece K, whose bytes are at FROM
               (let ((n (- (aref at (+ k 1)) (aref at k)))) (if (= n (whole k)) (sp-move to from n) (sp-inflate from n to (whole k)))))
             (fetch (k last)                                           ; the pieces from K on that fit, but none after LAST, into B; which was the last, and where K is
               (let* ((first (ash (aref at k) -9)) (e k))
                 (loop while (and (< e last) (<= (- (aref at (+ e 2)) (ash first 9)) #xFF000)) do (setq e (+ e 1)))
                 (funcall read :read first (- (ash (+ (aref at (+ e 1)) 511) -9) first) b)
                 (values e (+ b (- (aref at k) (ash first 9))))))
             (piece (k)                                                ; where piece K is unpacked
               (let ((i (position k held)))
                 (unless i
                   (setq i turn turn (logand 7 (+ turn 1))) (setf (aref held i) nil)
                   (multiple-value-bind (e from) (fetch k k) (declare (ignore e)) (unpack k from (+ b #x100000 (* i 65536))))
                   (setf (aref held i) k))
                 (+ b #x100000 (* i 65536)))))
      (lambda (what &optional lba n address)
        (ecase what
          (:size (ash (+ size 511) -9))
          (:read
            (let ((pos (* 512 lba)) (end (* 512 (+ lba n))))
              (unless (and (<= 0 pos) (< pos end) (<= end (logand (+ size 4095) (lognot 4095)))) (error "linux: past an archive's end"))
              (setq end (min end size))
              (loop while (< pos end)
                    do (let* ((k (floor pos 65536)) (o (logand pos 65535)) (m (min (- 65536 o) (- end pos))))
                         (cond ((and (= o 0) (= m (whole k)) (not (position k held)))
                                (multiple-value-bind (e from) (fetch k (- (floor (if (= end size) (+ end 65535) end) 65536) 1))
                                  (loop for j from k to e do (unpack j (+ from (- (aref at j) (aref at k))) (+ address (- (* 65536 j) (* 512 lba)))))
                                  (setq pos (min end (* 65536 (+ e 1))))))
                               (t (sp-move (+ address (- pos (* 512 lba))) (+ (piece k) o) m) (setq pos (+ pos m)))))))
            t))))))
(defun linux-base (number)
  "The files of the archive that *LXS-BASES* has under NUMBER, ((path . node) ...), none of them read yet."
  (let ((b *lxd-buffer*) (read (cdr (assoc number *lxs-bases*))))
    (funcall read :read 0 8 b)
    (unless (= (mem-ref b :u32) #x4152584C) (error "linux: this is no archive"))
    (let ((head (mem-ref (+ b 8) :u32)))
      (when (> head #x1F0000) (error "linux: an archive of too many files"))
      (when (> head 4096) (funcall read :read 8 (- (ash (+ head 511) -9) 8) (+ b 4096)))
      (mapcar (lambda (x)
                (destructuring-bind (path at size mode) x
                  (cons path (if (= #o120000 (logand mode #o170000))
                                 (progn (funcall read :read (ash at -9) (max 1 (ash (+ size 511) -9)) (+ b #x1F0000))
                                        (lx-new-node :kind :link :mode mode :target (let ((s (make-string size))) (dotimes (i size s) (setf (char s i) (code-char (mem-ref (+ b #x1F0000 i) :u8)))))))
                                 (lx-new-node :size size :mode mode :pages (vector) :slots (if (zerop size) nil (cons (+ (* number +lxs-base+) (ash at -12)) (ash (lx-up size) -12))))))))
              (sp-archive-list b 0)))))

;;; ---- records ----

(defun lxd-room (k)
  (when (> (+ *lxd-n* k) (length *lxd-out*))
    (let ((new (make-array (max (* 2 (length *lxd-out*)) (+ *lxd-n* k)) :element-type '(unsigned-byte 8)))) (replace new *lxd-out* :end2 *lxd-n*) (setq *lxd-out* new))))
(defun lxd-put (&rest l)
  "Each of L: (bytes . number), a string with its length, or a vector."
  (when (zerop *lxd-n*) (setq *lxd-since* (get-internal-real-time)))
  (dolist (x l)
    (cond ((consp x) (lxd-room (car x)) (dotimes (i (car x)) (setf (aref *lxd-out* *lxd-n*) (logand 255 (ash (cdr x) (* -8 i)))) (setq *lxd-n* (+ 1 *lxd-n*))))
          ((stringp x) (lxd-put (cons 2 (length x)) (lx-ascii x)))
          (t (lxd-room (length x)) (replace *lxd-out* x :start1 *lxd-n*) (setq *lxd-n* (+ *lxd-n* (length x)))))))
(defvar *lxd-kinds* '(:file :dir :link :socket :fifo))
(defun lxd-meta (n) (lxd-put '(1 . 6) (cons 4 (lxn-keep n)) (cons 4 (lxn-mode n)) (cons 8 (lxn-mtime n))))
(defun lxd-data (n pos k)
  (progn
    (loop while (> k 0)
          do (let ((m (min k 65536)))
               (lxd-put '(1 . 4) (cons 4 (lxn-keep n)) (cons 8 pos) (cons 4 m) (cons 8 (lxn-mtime n)) (lx-node-bytes n pos m))
               (setq pos (+ pos m) k (- k m))
               (when (> *lxd-n* (- +lxd-frame+ 70000)) (lxd-commit))))))
(defun lxd-here-p (n) (let ((k (lxn-keep n))) (and (integerp k) (>= k *lxd-base*))))
(defun lxd-may-p (n) "Whether N is to be kept at all." (and (not (eq (lxn-keep n) :no)) (member (lxn-kind n) *lxd-kinds*) t))
(defun lxd-name (dir name node) (lxd-put '(1 . 2) (cons 4 dir) name (cons 4 (lxn-keep node))))
(defun lxd-owner (n)
  "Whose N is and what is noted on it, as a name for it in no directory: a desk of before this reads over that.
   A 0 begins it; the user, the group, whether there are such; then of each note its name and its bytes, with their lengths."
  (let* ((who (lxn-who n)) (l (list 0)))
    (flet ((num (k v) (dotimes (i k) (push (logand 255 (ash v (* -8 i))) l))) (all (v) (loop for x across v do (push x l))))
      (num 1 (if who 1 0)) (num 4 (if who (car who) 0)) (num 4 (if who (cdr who) 0))
      (loop for (name . bytes) in (lxn-notes n) while (< (+ (length l) (length name) (length bytes)) 60000)      ; the list is short
            do (num 2 (length name)) (all (lx-ascii name)) (num 2 (length bytes)) (all bytes)))
    (lxd-put '(1 . 2) '(4 . 0) (cons 2 (length l)) (coerce (nreverse l) 'vector) (cons 4 (lxn-keep n)))))
(defun lxd-replay-owner (n s)
  (let ((p 1))
    (flet ((num (k) (let ((v 0)) (dotimes (i k v) (setq v (logior v (ash (char-code (char s p)) (* 8 i))) p (+ p 1))))))
      (let ((some (num 1)) (u (num 4)) (g (num 4)))
        (setf (lxn-who n) (if (= some 1) (cons u g) nil)
              (lxn-notes n) (loop while (< p (length s))
                                  collect (let* ((k (num 2)) (name (subseq s p (+ p k)))) (setq p (+ p k)) (let ((m (num 2))) (prog1 (cons name (lx-ascii (subseq s p (+ p m)))) (setq p (+ p m)))))))))))
(defun lxd-node (n)
  "All about N, and what is in it, unless this half has it."
  (unless (lxd-here-p n)
    (setf (lxn-keep n) (setq *lxd-ids* (+ 1 *lxd-ids*)))
    (lxd-put '(1 . 1) (cons 4 (lxn-keep n)) (cons 1 (or (position (lxn-kind n) *lxd-kinds*) 0)) (cons 4 (lxn-mode n)) (cons 8 (lxn-mtime n)) (if (eq (lxn-kind n) :link) (lxn-target n) ""))
    (when (or (lxn-who n) (lxn-notes n)) (lxd-owner n))
    (when (and (eq (lxn-kind n) :file) (> (lxn-size n) 0))
      (when (and *lxs-size* (null (lxn-pages n)) (> (lxn-size n) +lxs-small+)) (unless (lx-node-share nil n) (error "linux: no memory for a file")))
      (if (and *lxs-size* (lxn-pages n))
          (progn (lxd-put '(1 . 5) (cons 4 (lxn-keep n)) (cons 8 (lxn-size n))) (lxs-take-in n) (lxs-say-all n))
          (lxd-data n 0 (lxn-size n))))
    (when (lxn-kids n) (loop for k being the hash-keys of (lxn-kids n) using (hash-value v) do (when (lxd-may-p v) (lxd-node v) (lxd-name (lxn-keep n) k v)))))
  (when (> *lxd-n* (- +lxd-frame+ 70000)) (lxd-commit)))

(defun lxd-super (gen)
  "Say that GEN's half counts."
  (let ((b *lxd-buffer*))
    (sp-zero b 512)
    (setf (mem-ref b :u32) #x4B52584C (mem-ref (+ b 4) :u32) gen (mem-ref (+ b 8) :u32) *lxd-half*)
    (setf (mem-ref (+ b 12) :u32) (lxd-sum b 12 5))
    (lxd-transfer (logand gen 1) 1 b t) (lxd-flush)))
(defun lxd-gen-at (sector)
  "The generation the sector speaks of; 0 for a blank one, NIL for something else."
  (let ((b *lxd-buffer*))
    (lxd-transfer sector 1 b nil)
    (cond ((dotimes (i 128 t) (unless (zerop (mem-ref (+ b (* 4 i)) :u32)) (return nil))) 0)
          ((and (= (mem-ref b :u32) #x4B52584C) (= (mem-ref (+ b 8) :u32) *lxd-half*) (= (mem-ref (+ b 12) :u32) (lxd-sum b 12 5))) (mem-ref (+ b 4) :u32)))))
(defun lxd-move ()
  "The files as they are, to the other half.  If that fails the half that counts still does, and is full:
   what is written next must try this again, and not write over it."
  (when *lxs-size* (lxs-write) (funcall *lxs-disk* :flush))
  (let ((*lxd-moving* t) (gen *lxd-gen*) (whole nil) (late *lxs-late*))
    (setq *lxs-late* nil *lxd-base* (+ 1 *lxd-ids*))
    (setq *lxd-n* 0 *lxd-gen* (+ 1 gen) *lxd-seq* 0 *lxd-at* 0)
    (unwind-protect
        (progn
          (when *lxs-size* (lxd-put '(1 . 8) (cons 4 *lxs-id*)))
          (dolist (r *lxd-roots*) (lxd-node (cdr r)) (lxd-name 0 (car r) (cdr r)))
          (lxd-write-frame) (lxd-flush) (lxd-super *lxd-gen*) (setq whole t)
          (when *lxs-size* (lxs-free-late late)))
      (unless whole (setq *lxd-gen* gen *lxd-at* *lxd-half* *lxs-late* (append late *lxs-late*))))))
(defvar *lxd-known* nil "What the files kept weighed when they were last weighed; NIL: never yet.")
(defvar *lxd-grown* 0 "And how much they were let grow since.")
(defun lxd-most () "Bytes of files that surely fit a half, with all that is said of them." (floor (* 15 *lxd-half* 512) 16))
(defun lxd-room-p (more)
  "Whether MORE bytes of files still fit.  They are weighed again only when what is known says no."
  (flet ((fits () (<= (+ *lxd-known* *lxd-grown* more) (lxd-most))))
    (when (or (null *lxd-known*) (not (fits)))
      (setq *lxd-known* (let ((w 0)) (dolist (r *lxd-roots* w) (setq w (+ w (lx-weight (cdr r)))))) *lxd-grown* 0))
    (and (fits) (progn (setq *lxd-grown* (+ *lxd-grown* more)) t))))
(defun lxd-commit ()
  "All that was not written yet; what files gave up in the store before it is free then."
  (when (and *lxs-dirty* (not *lxd-moving*)) (when (lxs-write) (funcall *lxs-disk* :flush)))
  (when (> *lxd-n* 0)
    (if (and (not *lxd-moving*) (> (+ *lxd-at* 4 (ash *lxd-n* -9)) *lxd-half*)) (lxd-move)
        (progn (lxd-write-frame)
               (unless *lxd-moving* (lxd-flush) (when *lxs-size* (lxs-free-late (shiftf *lxs-late* nil))))))))
(defun lxd-keeper (what node a b)
  (case what
    (:room (return-from lxd-keeper (if (and *lxs-size* (eq (lxn-kind node) :file) (> (+ (lxn-size node) a) +lxs-small+)) (lxs-room-p a) (lxd-room-p a))))
    (:roots (return-from lxd-keeper (mapcar #'cdr *lxd-roots*)))
    (:tick (when (and (or (> *lxd-n* 0) *lxs-dirty*) (> (- (get-internal-real-time) *lxd-since*) internal-time-units-per-second)) (lxd-commit)))
    (:sync (lxd-commit) (lxd-settle))
    (:name (when (and (lxd-here-p node) (lxd-may-p b)) (lxd-node b) (lxd-name (lxn-keep node) a b)))
    (t (when (lxd-here-p node)
         (let ((paged (and *lxs-size* (lxn-pages node))))
           (case what
             (:data (if paged (lxs-touched node (ash a -12) (ash (lx-up (+ a b)) -12)) (lxd-data node a b)))
             (:paged (lxs-touched node 0 (ash (lx-up (lxn-size node)) -12)))
             (:size (when paged (lxs-cut node a)) (lxd-put '(1 . 5) (cons 4 (lxn-keep node)) (cons 8 (lxn-size node))))
             (:meta (lxd-meta node))
             (:owner (lxd-owner node))
             (:unname (lxd-put '(1 . 3) (cons 4 (lxn-keep node)) a)))))))
  (when (or (> *lxd-n* (- +lxd-frame+ 70000)) (> *lxs-much* 4096)) (lxd-commit)))

(defun lxs-replay-size (x size)
  "The file X, all of it in the store, has SIZE from now on."
  (let ((k (ash (lx-up size) -12)) (s (lxn-slots x)))
    (unless (lxn-pages x) (setf (lxn-pages x) (vector) (lxn-data x) nil))
    (cond ((and (consp s) (> (cdr s) k)) (setf (lxn-slots x) (if (> k 0) (cons (car s) k) nil)))
          ((vectorp s) (when (< k (length s)) (fill s 0 :start k))))
    (setf (lxn-size x) size)))
(defun lxs-replay-bytes (x)
  "The log has bytes of the file X itself, one LXS-REPLAY-SIZE took to be in the store: a log of before the store
   says the size first."
  (let ((s (lxn-slots x)))
    (when (if (consp s) t (some #'plusp s)) (error "linux: the disk's log has bytes of a file that is in the store"))
    (setf (lxn-pages x) nil (lxn-slots x) nil (lxn-data x) (make-array (lxn-size x) :element-type '(unsigned-byte 8) :initial-element 0))))
(defun lxd-replay (n nodes roots)
  "Do what the N bytes of records in the buffer say, to NODES, number -> node, and ROOTS, path -> node."
  (let ((p (+ *lxd-buffer* 32)) (end (+ *lxd-buffer* 32 n)))
    (labels ((num (k) (let ((v 0)) (dotimes (i k) (setq v (logior v (ash (mem-ref (+ p i) :u8) (* 8 i))))) (setq p (+ p k)) v))
             (str () (let* ((k (num 2)) (s (make-string k))) (dotimes (i k) (setf (char s i) (code-char (mem-ref (+ p i) :u8)))) (setq p (+ p k)) s))
             (node () (let ((id (num 4))) (or (gethash id nodes) (error "linux: the disk's log names a file it does not have: ~D" id)))))
      (loop while (< p end)
            do (case (num 1)
                 (1 (let* ((id (num 4)) (kind (nth (num 1) *lxd-kinds*)) (x (lx-new-node :kind kind :mode (num 4) :mtime (num 8) :keep id :data (if (eq kind :file) (vector) nil) :kids (if (eq kind :dir) (make-hash-table :test 'equal) nil))) (to (str)))
                      (case kind (:link (setf (lxn-target x) to)) (:fifo (setf (lxn-target x) (lx-new-fifo))))
                      (setf (gethash id nodes) x *lxd-ids* (max id *lxd-ids*))))
                 (2 (let* ((id (num 4)) (name (str)) (to (node)))
                      (if (and (zerop id) (plusp (length name)) (zerop (char-code (char name 0)))) (lxd-replay-owner to name)
                          (setf (gethash name (if (zerop id) roots (lxn-kids (gethash id nodes)))) to))))
                 (3 (let ((dir (node))) (remhash (str) (lxn-kids dir))))
                 (4 (let* ((x (node)) (pos (num 8)) (k (num 4)) (time (num 8)))
                      (when (lxn-pages x) (lxs-replay-bytes x))
                      (when (> (+ pos k) (lxn-size x)) (lx-resize nil x (+ pos k)))
                      (lxd-peek p (lx-node-data x (lxn-size x)) pos k)
                      (setf (lxn-mtime x) time) (setq p (+ p k))))
                 (5 (let ((x (node)) (size (num 8)))
                      (if (or (lxn-pages x) (and *lxs-size* (> size +lxs-small+) (zerop (lxn-size x)))) (progn (lxs-replay-size x size)) (lx-resize nil x size))))
                 (6 (let ((x (node))) (setf (lxn-mode x) (num 4) (lxn-mtime x) (num 8))))
                 (7 (let* ((x (node)) (page (num 4)) (n (num 4)) (slot (num 8)))
                      (unless (lxn-pages x) (setf (lxn-pages x) (vector) (lxn-data x) nil))
                      (if (and (zerop page) (null (lxn-slots x)) (= n (ash (lx-up (lxn-size x)) -12))) (setf (lxn-slots x) (cons slot n))
                          (let ((v (lxs-vector x (+ page n)))) (dotimes (i n) (setf (aref v (+ page i)) (+ slot i)))))))
                 (8 (unless (and *lxs-size* (= (num 4) *lxs-id*)) (error "linux: the store that goes with these files is not there")))
                 (t (error "linux: the disk's log has a record nobody knows")))))))

(defun linux-keep (tree paths)
  "Keep the directories PATHS of TREE on the disk: what is there of them already takes the place of
   what TREE has.  How many files and directories came from it, and the KB of its log."
  (sp-init)
  (setq *lx-keeper* nil *lxd-known* nil *lxd-base* 1 *lxd-moving* nil)
  (when (zerop *lxd-buffer*) (setq *lxd-buffer* (if (or *lxd-other* (< *sp-pool-hi* #x100000000)) (sp-mark-chunk (sp-chunk) 2)
                                                              (logand (+ (%mmap-exec-page #x210000) #xFFFF) (lognot #xFFFF)))))      ; the controller has 32 bits
  (lxd-warm)
  (setq *lxd-half* (ash (- (if *lxd-other* (funcall *lxd-other* :size) (lxd-open)) 8) -1) *lxd-seq* 0 *lxd-at* 0 *lxd-ids* 0 *lxd-n* 0)
  (lxs-open)
  (let ((g0 (lxd-gen-at 0)) (g1 (lxd-gen-at 1)) (nodes (make-hash-table)) (roots (make-hash-table :test 'equal)))
    (unless (or g0 g1) (error "linux: the disk has something else on it"))
    (setq *lxd-gen* (max (or g0 0) (or g1 0)))
    (when (> *lxd-gen* 0) (loop (let ((n (lxd-read-frame))) (if n (lxd-replay n nodes roots) (return)))))
    (let ((kb (ash *lxd-at* -1)))
      (setq *lxd-roots*
            (mapcar (lambda (path)
                      (multiple-value-bind (n dir name) (lx-walk tree (lx-parts path) nil)
                        (let ((k (or (gethash path roots) n (lx-new-dir))))
                          (cons path (setf (gethash name (lxn-kids dir)) k)))))
                    paths))
      (let ((seen (make-hash-table :test 'eq)))                       ; how many names each file has
        (labels ((look (d) (loop for n being the hash-values of (lxn-kids d)      ; a directory can be in two others: LINUX-SHARE
                                 do (cond ((eq (lxn-kind n) :dir) (unless (gethash n seen) (setf (gethash n seen) t) (look n))) ((gethash n seen) (setf (lxn-names n) (+ 1 (lxn-names n)))) (t (setf (gethash n seen) t (lxn-names n) 1))))))
          (dolist (r *lxd-roots*) (look (cdr r)))))
      (setq *lxd-ids* (+ 1 *lxd-ids*) *lxd-base* *lxd-ids* *lx-keeper* 'lxd-keeper)
      (when *lxs-size*
        (lxs-count)
        (let ((seen (make-hash-table :test 'eq))) (dolist (r *lxd-roots*) (lxs-adopt (cdr r) seen))))
      (lxd-move)
      (list (hash-table-count nodes) kb))))

(defun linux-share (tree path kept at)
  "Let the directory PATH of TREE be AT, a directory in the tree KEPT, one LINUX-KEEP was given; whatever other trees
   it is in too.  What TREE has at PATH is its beginning: put there when it is empty."
  (let ((to (linux-kept-directory kept at)))
    (multiple-value-bind (n dir name) (lx-walk tree (lx-parts path) nil)
      (unless dir (error "linux: ~A would be in no directory" path))
      (when (and n (lxn-kids n) (not (eq n to)) (zerop (hash-table-count (lxn-kids to))))
        (loop for k being the hash-keys of (lxn-kids n) using (hash-value v) do (setf (gethash k (lxn-kids to)) v) (lx-kept :name to k v)))
      (setf (gethash name (lxn-kids dir)) to))))

(defun linux-lend (tree path files)
  "Let PATH in TREE be a directory of FILES, (NAME ADDRESS BYTES) each, that lie in memory for good, from the beginning
   of a page on.  All trees they are lent to show the same frames; whoever writes to one gets a copy.  It is not kept."
  (let* ((parts (lx-parts path)) (dir (linux-kept-directory tree (lx-join (butlast parts)))) (d (lx-new-dir)) (sum 0))
    (loop for (name at size) in files
          do (pushnew (cons at (+ at (lx-up size))) *sp-shown* :test #'equal)
             (setf (gethash name (lxn-kids d)) (lx-new-node :addr at :size size :mode #o100444 :keep :no)) (setq sum (+ (* 31 sum) size)))
    (setf (lxn-keep d) :no (lxn-mode d) #o40555 (lxn-mtime d) (+ 1700000000 (mod sum 10000000))   ; other files, another time: for fontconfig's cache
          (lxn-mtime dir) (max (lxn-mtime dir) (lxn-mtime d))
          (gethash (car (last parts)) (lxn-kids dir)) d)))

(defun linux-forget (tree paths)
  "While no program runs: take the files PATHS out of TREE and off the disk, their bytes too: what is kept is
   written to the other half, and the half that had them is zeroed.  How many there were."
  (let ((n 0))
    (dolist (path paths)
      (multiple-value-bind (node dir name) (lx-walk tree (lx-parts path) nil)
        (when (and node dir) (setq n (+ n 1)) (remhash name (lxn-kids dir)) (lx-kept :unname dir name))))
    (when (> n 0)
      (lxd-commit)
      (dotimes (i 2)                                            ; both halves: the older one has an older copy
        (lxd-move)
        (let ((lba (lxd-start (+ 1 *lxd-gen*))) (left *lxd-half*))
          (sp-zero *lxd-buffer* #x100000)
          (loop while (> left 0)
                do (let ((k (min left 2048))) (lxd-transfer lba k *lxd-buffer* t) (setq lba (+ lba k) left (- left k))))))
      (when *lxs-size* (lxs-wipe) (funcall *lxs-disk* :flush))
      (lxd-flush) (lxd-settle))
    n))

(defun linux-root (kept at files)
  "A whole file system that stays, the directory AT of the tree KEPT: its root.  When there is none yet it
   starts as the files that the function FILES gives (LINUX-BASE), and the second value is true.  /tmp, /run and /dev are new each time."
  (multiple-value-bind (root dir name) (lx-walk kept (lx-parts at) nil)
    (let ((fresh (linux-tree (if root nil (funcall files)))) (new nil))
      (unless root
        (unless dir (error "linux: ~A would be in no directory" at))
        (setq root fresh new t))
      (dolist (w '("tmp" "run" "dev"))
        (let ((d (or (gethash w (lxn-kids fresh)) (lx-new-dir))))
          (unless (string= w "dev") (setf (lxn-mode d) #o41777))
          (setf (lxn-keep d) :no (gethash w (lxn-kids root)) d)))
      (when new (setf (gethash name (lxn-kids dir)) root) (lx-kept :name dir name root))
      (values root new))))
(defun linux-base-sum (number)
  "A number that says which archive this is: a sum of its header."
  (let ((b *lxd-buffer*) (read (cdr (assoc number *lxs-bases*))))
    (funcall read :read 0 8 b)
    (let ((head (min #x1F0000 (mem-ref (+ b 8) :u32)))) (when (> head 4096) (funcall read :read 0 (ash (+ head 511) -9) b)) (lxd-sum b head 1))))
(defun linux-kept-directory (kept path)
  "The directory PATH in the tree KEPT, one LINUX-KEEP was given, made if need be."
  (let ((to kept))
    (dolist (w (lx-parts path) to)
      (setq to (or (gethash w (lxn-kids to)) (let ((new (lx-new-dir))) (setf (gethash w (lxn-kids to)) new) (lx-kept :name to w new) new))))))
(defun linux-kept-file (kept path string)
  "Let the file PATH of KEPT, whose directory is there, hold the line STRING."
  (let* ((parts (lx-parts path)) (dir (linux-kept-directory kept (lx-join (butlast parts)))) (name (car (last parts))) (v (lx-ascii (concatenate 'string string (string (code-char 10)))))
         (n (lx-new-node :data v :size (length v))))
    (setf (gethash name (lxn-kids dir)) n) (lx-kept :name dir name n) n))
