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
(defvar *lxd-kinds* '(:file :dir :link :socket))
(defun lxd-meta (n) (lxd-put '(1 . 6) (cons 4 (lxn-keep n)) (cons 4 (lxn-mode n)) (cons 8 (lxn-mtime n))))
(defun lxd-data (n pos k)
  (progn
    (loop while (> k 0)
          do (let ((m (min k 65536)))
               (lxd-put '(1 . 4) (cons 4 (lxn-keep n)) (cons 8 pos) (cons 4 m) (cons 8 (lxn-mtime n)) (lx-node-bytes n pos m))
               (setq pos (+ pos m) k (- k m))
               (when (> *lxd-n* (- +lxd-frame+ 70000)) (lxd-commit))))))
(defun lxd-name (dir name node) (lxd-put '(1 . 2) (cons 4 dir) name (cons 4 (lxn-keep node))))
(defun lxd-node (n done)
  "All about N, and what is in it; DONE has those written in this half."
  (unless (gethash n done)
    (setf (gethash n done) t)
    (unless (lxn-keep n) (setf (lxn-keep n) (setq *lxd-ids* (+ 1 *lxd-ids*))))
    (lxd-put '(1 . 1) (cons 4 (lxn-keep n)) (cons 1 (or (position (lxn-kind n) *lxd-kinds*) 0)) (cons 4 (lxn-mode n)) (cons 8 (lxn-mtime n)) (or (lxn-target n) ""))
    (when (and (eq (lxn-kind n) :file) (> (lxn-size n) 0)) (lxd-data n 0 (lxn-size n)))
    (when (lxn-kids n) (loop for k being the hash-keys of (lxn-kids n) using (hash-value v) do (lxd-node v done) (lxd-name (lxn-keep n) k v)))))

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
  (let ((*lxd-moving* t) (done (make-hash-table :test 'eq)) (gen *lxd-gen*) (whole nil))
    (setq *lxd-n* 0 *lxd-gen* (+ 1 gen) *lxd-seq* 0 *lxd-at* 0)
    (unwind-protect
        (progn
          (dolist (r *lxd-roots*) (lxd-node (cdr r) done) (lxd-name 0 (car r) (cdr r)))
          (lxd-write-frame) (lxd-flush) (lxd-super *lxd-gen*) (setq whole t))
      (unless whole (setq *lxd-gen* gen *lxd-at* *lxd-half*)))))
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
  (when (> *lxd-n* 0)
    (if (and (not *lxd-moving*) (> (+ *lxd-at* 4 (ash *lxd-n* -9)) *lxd-half*)) (lxd-move)
        (progn (lxd-write-frame) (unless *lxd-moving* (lxd-flush))))))
(defun lxd-keeper (what node a b)
  (case what
    (:room (return-from lxd-keeper (lxd-room-p a)))
    (:tick (when (and (> *lxd-n* 0) (> (- (get-internal-real-time) *lxd-since*) internal-time-units-per-second)) (lxd-commit)))
    (:sync (lxd-commit) (lxd-settle))
    (:data (lxd-data node a b))
    (:size (lxd-put '(1 . 5) (cons 4 (lxn-keep node)) (cons 8 (lxn-size node))))
    (:meta (lxd-meta node))
    (:unname (lxd-put '(1 . 3) (cons 4 (lxn-keep node)) a))
    (:name (unless (lxn-keep b) (lxd-node b (make-hash-table :test 'eq))) (lxd-name (lxn-keep node) a b)))
  (when (> *lxd-n* (- +lxd-frame+ 70000)) (lxd-commit)))

(defun lxd-replay (n nodes roots)
  "Do what the N bytes of records in the buffer say, to NODES, number -> node, and ROOTS, path -> node."
  (let ((p (+ *lxd-buffer* 32)) (end (+ *lxd-buffer* 32 n)))
    (labels ((num (k) (let ((v 0)) (dotimes (i k) (setq v (logior v (ash (mem-ref (+ p i) :u8) (* 8 i))))) (setq p (+ p k)) v))
             (str () (let* ((k (num 2)) (s (make-string k))) (dotimes (i k) (setf (char s i) (code-char (mem-ref (+ p i) :u8)))) (setq p (+ p k)) s))
             (node () (let ((id (num 4))) (or (gethash id nodes) (error "linux: the disk's log names a file it does not have: ~D" id)))))
      (loop while (< p end)
            do (case (num 1)
                 (1 (let* ((id (num 4)) (kind (nth (num 1) *lxd-kinds*)) (x (lx-new-node :kind kind :mode (num 4) :mtime (num 8) :keep id :data (if (eq kind :file) (vector) nil) :kids (if (eq kind :dir) (make-hash-table :test 'equal) nil))) (to (str)))
                      (when (eq kind :link) (setf (lxn-target x) to))
                      (setf (gethash id nodes) x *lxd-ids* (max id *lxd-ids*))))
                 (2 (let* ((id (num 4)) (name (str)) (to (node))) (setf (gethash name (if (zerop id) roots (lxn-kids (gethash id nodes)))) to)))
                 (3 (let ((dir (node))) (remhash (str) (lxn-kids dir))))
                 (4 (let* ((x (node)) (pos (num 8)) (k (num 4)) (time (num 8)))
                      (when (> (+ pos k) (lxn-size x)) (lx-resize nil x (+ pos k)))
                      (lxd-peek p (lx-node-data x (lxn-size x)) pos k)
                      (setf (lxn-mtime x) time) (setq p (+ p k))))
                 (5 (let ((x (node))) (lx-resize nil x (num 8))))
                 (6 (let ((x (node))) (setf (lxn-mode x) (num 4) (lxn-mtime x) (num 8))))
                 (t (error "linux: the disk's log has a record nobody knows")))))))

(defun linux-keep (tree paths)
  "Keep the directories PATHS of TREE on the disk: what is there of them already takes the place of
   what TREE has.  How many files and directories came from it, and the KB of its log."
  (sp-init)
  (setq *lx-keeper* nil *lxd-known* nil)
  (when (zerop *lxd-buffer*) (setq *lxd-buffer* (if (or *lxd-other* (< *sp-pool-hi* #x100000000)) (sp-chunk)
                                                              (logand (+ (%mmap-exec-page #x210000) #xFFFF) (lognot #xFFFF)))))      ; the controller has 32 bits
  (lxd-warm)
  (setq *lxd-half* (ash (- (if *lxd-other* (funcall *lxd-other* :size) (lxd-open)) 8) -1) *lxd-seq* 0 *lxd-at* 0 *lxd-ids* 0 *lxd-n* 0)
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
        (labels ((look (d) (loop for n being the hash-values of (lxn-kids d)
                                 do (cond ((eq (lxn-kind n) :dir) (look n)) ((gethash n seen) (setf (lxn-names n) (+ 1 (lxn-names n)))) (t (setf (gethash n seen) t (lxn-names n) 1))))))
          (dolist (r *lxd-roots*) (look (cdr r)))))
      (lxd-move)
      (setq *lx-keeper* 'lxd-keeper)
      (list (hash-table-count nodes) kb))))

(defun linux-share (tree path kept at)
  "Let the directory PATH of TREE be AT, a directory in the tree KEPT, one LINUX-KEEP was given; whatever other trees
   it is in too.  What TREE has at PATH is its beginning: put there when it is empty."
  (let ((to kept))
    (dolist (w (lx-parts at))
      (setq to (or (gethash w (lxn-kids to))
                   (let ((new (lx-new-dir))) (setf (gethash w (lxn-kids to)) new) (lx-kept :name to w new) new))))
    (multiple-value-bind (n dir name) (lx-walk tree (lx-parts path) nil)
      (unless dir (error "linux: ~A would be in no directory" path))
      (when (and n (lxn-kids n) (not (eq n to)) (zerop (hash-table-count (lxn-kids to))))
        (loop for k being the hash-keys of (lxn-kids n) using (hash-value v) do (setf (gethash k (lxn-kids to)) v) (lx-kept :name to k v)))
      (setf (gethash name (lxn-kids dir)) to))))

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
      (lxd-flush) (lxd-settle))
    n))
