;;;; x64-linux.lisp -- a Linux/x86-64 program in a space of its own (docs/spaces.md).
;;;;
;;;; A clean space: nothing of this image is mapped in it but the area S.  The Linux ABI is what
;;;; answers it (SPACE-SERVER, SPACE-FAULTER), ordinary Lisp all of it:
;;;;
;;;;   (linux-run "/bin/busybox" '("ls" "-l" "/etc") :files (linux-archive #x80000000))
;;;;     => (:exit 0), its output, and the syscalls it made that nothing here answers
;;;;
;;;; The program reaches what it is handed and no more: FILES, in memory; its INPUT, a string; its
;;;; output, which is collected; and NET, a function that answers its connections, or nobody.  Its
;;;; children are processes as it is, each in a space of its own.  What is not here is ENOSYS, and
;;;; recorded.

(in-package :modus-int)

(defstruct (lxtable (:conc-name lxt-of-))           ; a process's descriptors: by number, the file and whether exec closes it
  (files (make-array 16 :initial-element nil)) (marks (make-array 16 :initial-element nil)) (count 0) (low 0))   ; no number below LOW is free
(defstruct (linux (:conc-name lx-))
  (space nil) (maps (make-array 0)) (many 0) (brk0 0) (brk 0) (next #x7F0000000000)
  (table (make-lxtable)) (most-files '(1024 . 1024)) (root nil) (cwd "/") (umask #o22) (net nil)
  (threads nil) (sigs nil) (start 0) (exe "") (args nil)
  (pid 0) (group 0) (session 0) (parent nil) (children nil) (dead nil)      ; DEAD: how it ended, until its parent asks
  (ctty nil)                                       ; its terminal, an LXTTY
  (stopped nil) (tidings nil)                      ; the signal it was stopped by, while it is; a status that its parent was not told
  (born nil)                                       ; in the first process: the number its environment has as a machine that started once
  (rights nil)                                     ; the capabilities it said it keeps, as capset has them, if anybody asks: x64-linux-android.lisp
  (borrows nil)                                    ; true while it runs in its parent's space: vfork
  (top nil)                                        ; the first process, which keeps what is all of theirs:
  (queue nil) (all nil) (tty nil) (ttys nil) (watchers nil) (tids 100) (paged nil) (fresh 0)
  (alarm nil) (orphan 0)                           ; (when interval), for SIGALRM; the signal it wants when its parent ends, or 0
  (uid 1000) (gid nil) (names nil) (flying nil) (ports 40000)           ; (name . socket) ...; files in messages; the last port given out
  (frozen nil)                                     ; the file with the pages it had when it was frozen, if it is from a freeze
  (out nil) (unknown nil) (calls 0)                ; threads, processes, ...
  (line nil) (line-end nil)                        ; the threads that can go on, and the last cons of that
  (session-p nil) (guest nil) (ended nil) (over nil))         ; a first process that is none, LINUX-SESSION's; one LINUX-ADD put in it; those of them that ended; what to call then
(defstruct (lxthread (:conc-name lxt-))
  (files nil)                                      ; the files whose news can end its wait; T: it is told itself; NIL: anything may, so it is asked again and again
  (check nil)                                      ; when one of them, a timer, goes off
  (busy nil)                                       ; true: its last turn was most of a tick long, and not over because it waits
  (open nil) (listed nil) (looked nil) (lined nil) ; NIL of FILES; whether it is in *LX-OPEN*, *LX-LOOK* and its environment's LINE
  (context nil) (process nil) (tid 0) (clear 0) (alt nil) (mask 0) (saved nil) (pending nil)
  (sent nil)                                       ; (signal pid . code) each: who sent it last
  (wait nil)                                       ; NIL: it runs.  (:futex va bits), or a function: its RAX, or NIL for not yet
  (until nil) (late 0) (call 0))                   ; when the wait is over whatever happens, and its RAX then; the syscall
(defstruct (vma (:conc-name vma-)) (lo 0) (hi 0) (prot 0)      ; a mapping; LX-MAPS has the MANY of them, by address
  (src nil)                                        ; the frame LO shows, one of a file that nobody writes in place; or NIL
  (sealed nil)                                     ; true: it can never be written, whatever is asked
  (node nil) (off 0) (shared nil)                  ; or the file it shows, from OFF on; whether what is written here is the file's
  (name nil)                                       ; the path it was mapped by, for /proc/self/maps
  (watch nil)                                      ; the file of userfaultfd's that fills its missing pages: x64-linux-android.lisp
  (wipe nil))                                      ; true: in a copy of the process it is empty
(defstruct (lxnode (:conc-name lxn-))              ; a file, whoever has it open
  (kind :file) (mode #o100644) (ino 0) (mtime 0) (size 0)
  (addr nil) (data nil)                            ; its bytes: in the archive, or a vector (longer than SIZE)
  (pages nil)                                      ; or its frames, from when someone mapped it: a vector, NIL where nothing was written
  (seals nil) (mark nil) (names 1)                 ; how many names it has, if it is no directory
  (locks nil)                                      ; (KIND OWNER WRITE FROM TO) each: LX-LOCK
  (keep nil)                                       ; its number on the disk, if it is kept there; :NO for a directory that is not, in one that is
  (slots nil) (dirty nil) (listed nil)             ; where its pages are in the store: x64-linux-disk.lisp
  (who nil) (notes nil)                            ; its (user . group), if not its environment's; its extended attributes, (name . bytes)
  (kids nil) (target nil))                         ; :DIR: name -> node; :LINK: a path
(defstruct (lxfile (:conc-name lxf-))              ; what a descriptor stands for
  (kind :file) (path "") (node nil) (dir nil) (name "") (pos 0) (flags 0)
  (data nil)                                       ; :EVENT: its count; :EPOLL: its watches; else what came in, vectors
  (gen 0) (eof nil) (link nil)
  (uses 0)                                         ; how many descriptors, of all processes, are for it
  (busy nil) (err 0) (peer nil) (dgram nil)        ; :SOCK: still connecting; why it failed; (ip port); datagrams
  (family 2) (type 1) (local nil) (remote nil)     ; its name and the other end's, as a sockaddr's bytes
  (other nil) (shut nil) (gone nil)                ; the other end, if that is here; it says no more; nobody has it open
  (room nil) (queue nil)                           ; how many may wait to be accepted, if it listens; those who do
  (tty nil)                                        ; :TTY, :PTM: the LXTTY
  (waits nil) (epolls nil)                         ; the threads that wait for its news, and the epolls that watch it
  (cred nil) (pass nil))                           ; (pid uid gid) of the other end; wants that with each message                    ; how often it became ready; no more comes; :SOCK, :PIPE-W: the other end; :INOTIFY: ((wd node mask) ...)
(defstruct (lxtty (:conc-name lxy-))
  (file nil) (cols 80) (rows 24) (wide 0) (high 0) (group 0) (line nil)      ; what reads get; the size, in characters and in pixels; whom ^C is for; a line being typed, reversed
  (n 0) (session 0) (master nil)                   ; /dev/pts/N; whose it is; the :PTM that is its other end, if that is a program's
  (in nil) (out nil)                               ; its keys, a function: bytes, or NIL for none now; its screen, a function of bytes
  (mode (vector 0 5 0 0 5 0 0 0 #xBF 0 0 0 #x3B #x8A 0 0 0 3 28 127 21 4 0 1 0 17 19 26 0 18 15 23 22 0 0 0 0 0 0 0 0 0 0 0)))      ; termios
(defvar *linux* nil "The process that runs.")
(defvar *lx-thread* nil "And its thread.")
(defvar *linux-trace* nil "True: a list of the syscalls made, newest first, is kept in it.")

;;; ---- memory ----
;;; A page is mapped when it is first touched.  A page of a file shows the file's own frame until
;;; it is written; one that is the space's own has bit 9 of its entry set, one that is a file's and
;;; may be written, bit 10.

(defun lx-up (x) (logand (+ x 4095) (lognot 4095)))
(defun lx-map-at (lx va)
  "Which of LX's mappings is the first that ends after VA; how many there are, if none."
  (let ((m (lx-maps lx)) (lo 0) (hi (lx-many lx)))
    (loop
      (when (>= lo hi) (return lo))
      (let ((i (ash (+ lo hi) -1))) (if (< va (vma-hi (svref m i))) (setq hi i) (setq lo (+ i 1)))))))
(defun lx-find (lx va) (let ((i (lx-map-at lx va))) (and (< i (lx-many lx)) (let ((v (svref (lx-maps lx) i))) (and (<= (vma-lo v) va) v)))))
(defmacro do-maps ((v lx &optional (lo 0) (hi '+sp-end+)) &body body)
  "BODY with V each mapping that has something in [LO, HI), by address.  It must not change which there are."
  (let ((x (gensym)) (i (gensym)) (end (gensym)))
    `(let* ((,x ,lx) (,i (lx-map-at ,x ,lo)) (,end ,hi))
       (loop
         (when (>= ,i (lx-many ,x)) (return nil))
         (let ((,v (svref (lx-maps ,x) ,i)))
           (when (>= (vma-lo ,v) ,end) (return nil))
           ,@body)
         (setq ,i (+ ,i 1))))))
(defun lx-maps-in (lx lo hi) "The mappings that have something in [LO, HI), a new list." (let ((l nil)) (do-maps (v lx lo hi) (push v l)) (nreverse l)))
(defun lx-free-p (lx lo hi) "Whether nothing is mapped in [LO, HI)." (let ((i (lx-map-at lx lo))) (or (>= i (lx-many lx)) (>= (vma-lo (svref (lx-maps lx) i)) hi))))
(defun lx-splice (lx i j new)
  "The list NEW takes the place of the mappings from the Ith to before the Jth."
  (let* ((m (lx-maps lx)) (n (lx-many lx)) (by (- (length new) (- j i))) (k (+ n by)))
    (when (> k (length m))
      (let ((g (make-array (max 16 (+ k (ash k -1))) :initial-element nil))) (dotimes (x n) (setf (svref g x) (svref m x))) (setf (lx-maps lx) g m g)))
    (cond ((> by 0) (loop for x from (- n 1) downto j do (setf (svref m (+ x by)) (svref m x))))
          ((< by 0) (loop for x from j below n do (setf (svref m (+ x by)) (svref m x))) (loop for x from k below n do (setf (svref m x) nil))))
    (dolist (v new) (setf (svref m i) v) (setq i (+ i 1)))
    (setf (lx-many lx) k)))
(defun lx-forget-maps (lx) (setf (lx-maps lx) (make-array 0) (lx-many lx) 0))

(defun lx-shown-as (w) "What SP-SHOW is to be told of the page whose entry is W." (cond ((logtest w #x200) t) ((logtest w #x400) :shared) ((logtest w #x800) :frozen)))
(defun lx-each-page (lx lo hi fn)
  "FN of the entry's low word and the address of each page in [LO, HI) that has a table."
  (let ((va lo) (s (lx-space lx)))
    (loop
      (when (>= va hi) (return nil))
      (let ((w (sp-seen s va)))
        (if w (progn (funcall fn w va) (setq va (+ va 4096)))
            (setq va (logand (+ va #x200000) (lognot #x1FFFFF))))))))

(defun lx-part (v lo hi &optional (prot (vma-prot v)))
  "The piece [LO, HI) of V."
  (let ((d (- lo (vma-lo v)))) (make-vma :lo lo :hi hi :prot prot :src (and (vma-src v) (+ (vma-src v) d)) :node (vma-node v) :off (+ (vma-off v) d) :shared (vma-shared v) :name (vma-name v) :watch (vma-watch v) :wipe (vma-wipe v) :sealed (vma-sealed v))))
(defun lx-tell-disk (lx v w va)
  "If the page VA of the shared V was written, whoever keeps the file hears of it.  Its entry is W."
  (let ((node (vma-node v)))
    (when (= #x440 (logand w #x440))
      (sp-dirty (lx-space lx) va nil)
      (when node
        (let* ((pos (+ (vma-off v) (- va (vma-lo v)))) (k (min 4096 (- (lxn-size node) pos)))) (when (> k 0) (lx-kept :data node pos k)))))))
(defun lx-tell-disk-all (lx lo hi)
  (when (or *lx-keeper* (lx-frozen lx))
    (do-maps (v lx lo hi) (when (vma-shared v) (lx-each-page lx (max lo (vma-lo v)) (min hi (vma-hi v)) (lambda (w va) (lx-tell-disk lx v w va)))))))
(defun lx-drop-pages (lx v lo hi)
  "The pages of the mapping V in [LO, HI) go; V stays."
  (let ((s (lx-space lx)))
    (lx-each-page lx lo hi
                  (lambda (w va)
                    (unless (zerop w)
                      (lx-tell-disk lx v w va)
                      (sp-hide s va)
                      (unless (zerop (logand w #x200)) (push (sp-page-of w) (space-spare s))))))))
(defun lx-cut (lx lo hi new)
  "The mappings NEW, a list by address, are what [LO, HI) has from now on; nothing happens to pages."
  (let* ((i (lx-map-at lx lo)) (j i) (m (lx-maps lx)) (n (lx-many lx)) (left nil) (right nil))
    (loop while (and (< j n) (< (vma-lo (svref m j)) hi)) do (setq j (+ j 1)))
    (when (< i j)
      (let ((a (svref m i)) (b (svref m (- j 1))))
        (when (< (vma-lo a) lo) (setq left (list (lx-part a (vma-lo a) lo))))
        (when (< hi (vma-hi b)) (setq right (list (lx-part b hi (vma-hi b)))))))
    (lx-splice lx i j (append left new right))))
(defun lx-wipe (lx)
  "LX is a copy of a process: what is not to be in one is gone.  A program knows by that that it is one, and does not go on with its parent's random numbers."
  (do-maps (v lx) (when (vma-wipe v) (lx-drop-pages lx v (vma-lo v) (vma-hi v)))))
(defun lx-unmap (lx lo hi)
  (when (and (< lo hi) (not (lx-free-p lx lo hi)))
    (do-maps (v lx lo hi) (lx-drop-pages lx v (max lo (vma-lo v)) (min hi (vma-hi v))))
    (lx-cut lx lo hi nil)))
(defun lx-map (lx lo hi prot &optional src node (off 0) shared)
  (unless (and (<= 0 lo hi +sp-end+) (zerop (logand (logior lo hi off) 4095))) (error "linux: a mapping where none can be"))
  (lx-unmap lx lo hi)
  (when (< lo hi) (lx-cut lx lo hi (list (make-vma :lo lo :hi hi :prot prot :src src :node node :off off :shared shared))))
  lo)
(defun lx-joins-p (a b)
  "Whether the mapping B goes on where A ends, and as A does."
  (and (= (vma-hi a) (vma-lo b)) (= (vma-prot a) (vma-prot b)) (eq (vma-node a) (vma-node b)) (eq (vma-shared a) (vma-shared b)) (eq (vma-watch a) (vma-watch b)) (eq (vma-wipe a) (vma-wipe b)) (eq (vma-sealed a) (vma-sealed b)) (equal (vma-name a) (vma-name b))
       (or (null (vma-node a)) (= (vma-off b) (+ (vma-off a) (- (vma-hi a) (vma-lo a)))))
       (if (vma-src a) (and (vma-src b) (= (vma-src b) (+ (vma-src a) (- (vma-hi a) (vma-lo a))))) (null (vma-src b)))))
(defun lx-mend (lx lo hi)
  "The mappings that touch [LO, HI) become one where they can."
  (let* ((i (lx-map-at lx (- lo 1))) (j i) (m (lx-maps lx)) (new nil))
    (loop while (and (< j (lx-many lx)) (<= (vma-lo (svref m j)) hi))
          do (let ((v (svref m j)))
               (if (and new (lx-joins-p (car new) v)) (let ((x (copy-vma (car new)))) (setf (vma-hi x) (vma-hi v) (car new) x)) (push v new)))
             (setq j (+ j 1)))
    (when (< (length new) (- j i)) (lx-splice lx i j (nreverse new)))))
(defun lx-seal (lx at) "What is mapped at AT, just now, stays unwritten." (setf (vma-sealed (lx-find lx at)) t) at)
(defun lx-label (lx lo hi name) "What is mapped in [LO, HI) and has no name has this one." (do-maps (v lx lo hi) (when (and (null (vma-name v)) (<= lo (vma-lo v)) (<= (vma-hi v) hi)) (setf (vma-name v) name))))      ; fresh ones, not yet a child's too
(defun lx-protect (lx lo hi prot)
  (when (< lo hi)
    (lx-tell-disk-all lx lo hi)
    (lx-cut lx lo hi (mapcar (lambda (v) (lx-part v (max lo (vma-lo v)) (min hi (vma-hi v)) prot)) (lx-maps-in lx lo hi)))
    (lx-mend lx lo hi)
    (do-maps (v lx lo hi)
      (lx-each-page lx (max lo (vma-lo v)) (min hi (vma-hi v))
                    (lambda (w va)
                      (unless (or (zerop w) (sp-owed-p w)) (sp-show (lx-space lx) va (sp-page-of w) prot (lx-shown-as w))))))))

(defun lx-frame (lx)
  "A zeroed frame of LX's space's own, for a program's bytes."
  (let ((s (lx-space lx)))
    (if (space-spare s) (sp-clear-page (sp-mark (pop (space-spare s)) 2)) (sp-mark (sp-own s) 2))))
(defun lx-file-page (lx v page write)
  "LX-PAGE, where V shows a file: the file's own frame, or a copy where something private is written."
  (let* ((node (vma-node v)) (shared (vma-shared v)) (i (ash (+ (vma-off v) (- page (vma-lo v))) -12)) (n (ash (lx-up (lxn-size node)) -12))
         (s (lx-space lx)) (old (or (sp-seen s page) 0)) (prot (vma-prot v)))
    (cond ((logtest old #x200) nil)                                       ; its own: a fault for another reason
          ((>= i n) :past)
          ((and write (not shared))
           (let ((from (lx-node-frame lx node i nil))) (if (null from) :full (let ((f (lx-frame lx))) (sp-move f from 4096) (sp-show s page f prot t) t))))
          ((and (logtest old 1) (or (not write) (logtest old 2))) nil)
          (write (let ((f (lx-node-frame lx node i t))) (if f (progn (sp-show s page f prot :shared) t) :full)))
          (t (let ((lo (logand page #xFFFFFFFF0000)))                     ; and its neighbours, but for holes: whoever fills the missing ones would find them there
               (dotimes (k 16)
                 (let ((a (+ lo (* 4096 k))))
                   (when (and (<= (vma-lo v) a) (< a (vma-hi v)))
                     (let ((i (ash (+ (vma-off v) (- a (vma-lo v))) -12)))
                       (when (and (< i n) (zerop (or (sp-seen s a) 0)) (or (= a page) (lxn-addr node) (lxn-page node i)))
                         (let ((f (lx-node-frame lx node i nil)))
                           (if f (sp-show s a f prot (if (and shared (lxn-pages node)) :shared nil)) (return)))))))))
             (if (zerop (or (sp-seen s page) 0)) :full t)))))
(defun lx-frozen-page (lx v page write old)
  "LX-PAGE, for a page that is as it was frozen: that page itself, which others may see too, or a copy to write to."
  (let* ((s (lx-space lx)) (node (lx-frozen lx)) (owed (sp-owed-p old)) (f (if owed (lxn-page node (ash (sp-page-of old) -12)) (sp-page-of old))))
    (cond (write (let ((g (lx-frame lx))) (sp-move g f 4096) (sp-show s page g (vma-prot v) t) t))
          ((not owed) nil)
          (t (sp-show s page f (vma-prot v) :frozen)
             (let ((lo (logand page #xFFFFFFFF0000)) (p (lxn-pages node)))      ; and its neighbours that were read with it
               (dotimes (k 16 t)
                 (let ((a (+ lo (* 4096 k))))
                   (when (and (<= (vma-lo v) a) (< a (vma-hi v)))
                     (let* ((w (or (sp-seen s a) 0)) (i (ash (sp-page-of w) -12)) (g (and (sp-owed-p w) (< i (length p)) (aref p i))))
                       (when g (sp-show s a g (vma-prot v) :frozen)))))))))))
(defvar *lx-filling* nil "True while a watched page is given what it lacks.")
(defun lx-page (lx va write)
  "Give the program the page at VA, if it may have it: T, NIL, :FULL, or :PAST the end of a file."
  (let ((v (lx-find lx va)) (s (lx-space lx)))
    (cond ((or (null v) (zerop (logand (vma-prot v) (if write 2 7)))) nil)
          ((not (sp-room-p s)) :full)
          ((logtest #x800 (or (sp-seen s va) 0)) (lx-frozen-page lx v (logand va (lognot 4095)) write (sp-seen s va)))
          ((and (vma-watch v) (not *lx-filling*)
                (if (vma-node v) (null (lxn-page (vma-node v) (ash (+ (vma-off v) (- va (vma-lo v))) -12))) (zerop (or (sp-seen s va) 0)))) :watched)
          ((vma-node v) (lx-file-page lx v (logand va (lognot 4095)) write))
          (t (let* ((page (logand va (lognot 4095))) (prot (vma-prot v)) (src (vma-src v)) (old (or (sp-seen s page) 0)))
               (cond ((and src write)
                      (if (zerop (logand old #x200))
                          (let ((f (lx-frame lx))) (sp-move f (+ src (- page (vma-lo v))) 4096) (sp-show s page f prot t) t)
                          nil))
                     ((not (zerop (logand old 1))) nil)
                     (t                                          ; and its neighbours, up to 16
                      (let ((n (cond ((vma-watch v) 1) (src 32) (t 16))) (lo (cond ((vma-watch v) page) (t (logand page (if src #xFFFFFFFE0000 #xFFFFFFFF0000))))))
                        (dotimes (i n t)
                          (let ((a (+ lo (* 4096 i))))
                            (when (and (<= (vma-lo v) a) (< a (vma-hi v)))
                              (when (zerop (or (sp-seen s a) 0))
                                (if src
                                    (sp-show s a (+ src (- a (vma-lo v))) prot nil)
                                    (sp-show s a (lx-frame lx) prot t))))))))))))))

(defun lx-touch (lx va write)
  "The identity address of the program's byte VA, or NIL where it could not reach it itself."
  (and (< -1 va #x7FFFFFFFF000)
       (let ((p (or (sp-walk (lx-space lx) va write)
                    (and (eq t (lx-page lx va write)) (sp-walk (lx-space lx) va write)))))
         (when (and p write (or *lx-keeper* (lx-frozen lx)))                                  ; the CPU does not note what we write
           (when (logtest #x400 (or (sp-seen (lx-space lx) va) 0)) (sp-dirty (lx-space lx) va t)))
         p)))
(defun lx-spans (lx va n write fn)
  "FN of (address offset bytes) for each run of the program's [VA, VA+N) within a page: T, or NIL
   at the first it could not reach."
  (let ((done 0))
    (loop
      (when (>= done n) (return t))
      (let* ((a (+ va done)) (k (min (- n done) (- 4096 (logand a 4095)))) (p (lx-touch lx a write)))
        (unless p (return nil))
        (funcall fn p done k)
        (setq done (+ done k))))))
(defun lx-put (lx va bytes &optional (at 0) (n (- (length bytes) at)))
  "N of BYTES to VA: T, or NIL."
  (lx-spans lx va n t (lambda (p o k) (sp-poke bytes (+ at o) p k))))
(defun lx-get-into (lx va v at n) (and (lx-spans lx va n nil (lambda (p o k) (sp-peek p v (+ at o) k))) v))
(defconstant +lx-much+ #x100000)                   ; the most that is taken from a program at once
(defun lx-get (lx va n) (and (<= n (* 2 +lx-much+)) (lx-get-into lx va (make-array n :element-type '(unsigned-byte 8)) 0 n)))
(defun lx-fail (error) "Leave the syscall, which answers ERROR." (throw 'lx-fail error))
(defun lx-put-from (lx va from n)
  "N bytes at the address FROM (a file's) to VA."
  (lx-spans lx va n t (lambda (p o k) (sp-move p (+ from o) k))))
(defun lx-string (lx va &optional (most 4096) (error -36))
  "The string at VA; one longer than MOST is ERROR."
  (let ((l nil) (n 0))
    (loop
      (let* ((k (- 4096 (logand va 4095))) (b (or (lx-get lx va k) (lx-fail -14))) (z (position 0 b)))
        (dotimes (i (or z k)) (push (code-char (aref b i)) l))
        (when z (return (coerce (nreverse l) 'string)))
        (setq n (+ n k) va (+ va k)) (when (> n most) (lx-fail error))))))
(defun lx-at-once (lx va n)
  "The identity address of the program's N bytes at VA where they are within a page, or NIL: then LX-GET says."
  (and (<= (+ (logand va 4095) n) 4096) (lx-touch lx va nil)))
(defun lx-r64 (lx va) (let ((p (lx-at-once lx va 8))) (if p (sp-get64 p) (lx-r64-slow lx va))))
(defun lx-r64-slow (lx va) (let ((b (or (lx-get lx va 8) (lx-fail -14))) (v 0)) (dotimes (i 8 v) (setq v (logior v (ash (aref b i) (* 8 i)))))))
(defun lx-ascii (s) (map 'vector #'char-code s))
(defun lx-words (&rest l)
  "Bytes of L, (bits . value) or a 64-bit value each, little end first."
  (let ((out nil))
    (dolist (x l) (let ((n (if (consp x) (ash (car x) -3) 8)) (v (if (consp x) (cdr x) x)))
                    (dotimes (i n) (push (logand 255 (ash v (* -8 i))) out))))
    (coerce (nreverse out) 'vector)))

;;; ---- files ----

(defvar *lx-ino* 1)
(defun lx-new-node (&rest keys) (setq *lx-ino* (+ 1 *lx-ino*)) (apply #'make-lxnode :ino *lx-ino* keys))
(defun lx-new-dir () (lx-new-node :kind :dir :mode #o40755 :kids (make-hash-table :test 'equal)))
(defun linux-archive (a)
  "The files QEMU's loader (or a boot loader) put at the address A, ((path . node) ...): test/x64-spaces/archive.py."
  (mapcar (lambda (x)
            (destructuring-bind (path at size mode) x
              (cons path (if (= #o120000 (logand mode #o170000))
                             (lx-new-node :kind :link :mode mode :target (let ((s (make-string size))) (dotimes (i size s) (setf (char s i) (code-char (sp-get8 (+ at i)))))))
                             (lx-new-node :addr at :size size :mode mode)))))
          (sp-archive a)))
(defun lx-parts (path)
  "The names PATH goes through, without . and .."
  (let ((parts nil) (cur nil))
    (dolist (c (append (coerce path 'list) (list #\/)))
      (if (char= c #\/)
          (let ((w (coerce (reverse cur) 'string)))
            (cond ((or (string= w "") (string= w "."))) ((string= w "..") (pop parts)) (t (push w parts)))
            (setq cur nil))
          (push c cur)))
    (nreverse parts)))
(defun lx-join (parts) (if parts (apply #'concatenate 'string (loop for w in parts collect "/" collect w)) "/"))
(defun lx-norm (path) (lx-join (lx-parts path)))
(defun lx-walk (root parts follow &optional (depth 0))
  "The node PARTS lead to, or NIL; the directory it is, or would be, in; and its name there."
  (let ((node root) (dir nil) (name "") (at nil))
    (loop
      (when (null parts) (return (values node dir name)))
      (unless (and node (eq (lxn-kind node) :dir)) (return (values nil nil "")))
      (setq dir node name (pop parts) node (gethash name (lxn-kids dir)))
      (if (and node (eq (lxn-kind node) :link) (or parts follow))
          (let ((to (lxn-target node)))
            (when (> depth 20) (return (values nil nil "")))
            (return (lx-walk root (append (lx-parts (if (and (> (length to) 0) (char= (char to 0) #\/)) to (concatenate 'string (lx-join (reverse at)) "/" to))) parts)
                             follow (+ depth 1))))
          (push name at)))))
(defvar *lx-devices* '(("/dev/null" . :null) ("/dev/zero" . :zero) ("/dev/urandom" . :random) ("/dev/random" . :random) ("/dev/ptmx" . :ptmx)))
(defun linux-tree (files)
  "A file system that starts with FILES, ((path . node) ...); their nodes stay as they are."
  (let ((root (lx-new-dir)))
    (dolist (f (append files (list (cons "/tmp/." nil) (cons "/dev/shm/." nil))
                             (loop for (path . kind) in *lx-devices* collect (cons path (make-lxnode :ino 1 :kind kind :mode #o20666)))) root)     ; for a listing
      (let ((parts (lx-parts (car f))) (dir root))
        (loop while (if (cdr f) (cdr parts) parts)
              do (let ((w (pop parts))) (setq dir (or (gethash w (lxn-kids dir)) (setf (gethash w (lxn-kids dir)) (lx-new-dir))))))
        (when (cdr f) (unless (lxnode-p (cdr f)) (error "linux: ~A is not given as a file" (car f))) (setf (gethash (car parts) (lxn-kids dir)) (copy-lxnode (cdr f))))))))
(defun linux-directory (root path mode)
  "The directory PATH in the tree ROOT, made if need be, with MODE for permissions: its node."
  (let ((dir root))
    (dolist (w (lx-parts path)) (setq dir (or (gethash w (lxn-kids dir)) (setf (gethash w (lxn-kids dir)) (lx-new-dir)))))
    (setf (lxn-mode dir) (logior #o40000 mode)) dir))
(defun lx-command (lx) (let* ((e (lx-exe lx)) (e (subseq e (+ 1 (or (position #\/ e :from-end t) -1))))) (subseq e 0 (min 15 (length e)))))
(defvar *lx-made* nil "((path . function of the process) ...): files that are the string it gives.")
(defun lx-through (lx p follow)
  "P, or where it leads through /proc/self/fd/N."
  (if (and (> (length p) 14) (string= "/proc/self/fd/" (subseq p 0 14)))
      (let* ((e (or (position #\/ p :start 14) (length p))) (f (lx-fd lx (or (parse-integer p :start 14 :end e :junk-allowed t) -1))))
        (if (and f (lxf-node f) (or follow (< e (length p)))) (concatenate 'string (lxf-path f) (subseq p e)) p))
      p))
(defun lx-real (lx path)
  "The path without links that PATH leads to, as far as there are files."
  (let ((path (if (string= path "/proc/self/exe") (lx-exe lx) path)) (left 20))
    (loop
      (let* ((parts (lx-parts path)) (node (lx-root lx)) (at nil) (link nil))
        (loop while (and parts node (null link))
              do (let* ((w (pop parts)) (k (and (lxn-kids node) (gethash w (lxn-kids node)))))
                   (if (and k (eq (lxn-kind k) :link)) (setq link (lxn-target k)) (progn (push w at) (setq node k)))))
        (when (or (null link) (zerop (setq left (- left 1)))) (return path))
        (setq path (lx-join (append (lx-parts (if (and (plusp (length link)) (char= #\/ (char link 0))) link (concatenate 'string (lx-join (reverse at)) "/" link))) parts)))))))
(defun lx-listed (names fn)
  "A directory of /proc: NAMES, and FN of each its node."
  (let ((d (make-lxnode :ino 1 :kind :dir :mode #o40555 :kids (make-hash-table :test 'equal)))) (dolist (n names d) (setf (gethash (format nil "~A" n) (lxn-kids d)) (funcall fn n)))))
(defun lx-of-proc (lx p)
  "P with /proc/self/ for a process's number and for one of its threads' directories, and that process."
  (let* ((l (lx-parts p)) (who lx) (n (and (cdr l) (parse-integer (second l) :junk-allowed t))) (o (and n (find n (lx-all (lx-top lx)) :key #'lx-pid))))
    (cond ((or (null (cdr l)) (string/= (first l) "proc")) (return-from lx-of-proc (values p lx)))
          (o (setq who o l (list* "proc" "self" (cddr l)))))
    (when (and (string= (second l) "self") (equal (third l) "task") (fifth l)) (setq l (list* "proc" "self" (nthcdr 4 l))))
    (values (lx-join l) who)))
(defun lx-lookup (lx path &optional (follow t))
  (multiple-value-bind (p who) (lx-of-proc lx (lx-through lx (lx-norm path) follow))
    (if (string= p "/proc/self/exe") (setq p (lx-exe who)))
    (multiple-value-bind (n dir name) (lx-look lx who p follow)
      (let* ((l (and (null n) follow (lx-parts (lx-norm path)))) (f (and (= 4 (length l)) (equal (first l) "proc") (equal (third l) "fd") (lx-fd who (or (parse-integer (fourth l) :junk-allowed t) -1)))))
        (if f (lx-stat-of f) (values n dir name))))))                ; /proc/self/fd/N of what has no name
(defun lx-pts (lx name)
  "The node of the terminal /dev/pts/NAME, or NIL."
  (let ((y (find name (lx-ttys (lx-top lx)) :key (lambda (y) (format nil "~D" (lxy-n y))) :test #'string=))) (and y (lxf-node (lxy-file y)))))
(defun lx-look (lx who p follow)
  (let* ((m (assoc p *lx-made* :test #'string=)) (d (assoc p *lx-devices* :test #'string=)) (l (if (and (> (length p) 4) (string= "/proc" (subseq p 0 5))) (lx-parts p) nil)))
    (cond ((string= p "/proc") (let ((made (loop for (m) in *lx-made* for l = (lx-parts m) when (and (string= (car l) "proc") (null (cddr l))) collect (second l))))
             (lx-listed (append made (cons "self" (mapcar #'lx-pid (lx-all (lx-top lx))))) (lambda (n) (if (member n made :test #'equal) (make-lxnode :ino 1 :mode #o100444) (lx-listed nil nil))))))
          ((string= p "/proc/self") (lx-listed '("fd" "task") (lambda (n) (lx-listed nil nil))))
          ((string= p "/proc/self/task") (lx-listed (mapcar #'lxt-tid (lx-threads who)) (lambda (n) (lx-listed nil nil))))
          ((and (equal (third l) "task") (find (parse-integer (fourth l) :junk-allowed t) (lx-threads who) :key #'lxt-tid)) (lx-listed nil nil))
          ((string= p "/proc/self/fd")
           (lx-listed (mapcar #'car (lx-fds who)) (lambda (n) (make-lxnode :ino 1 :kind :link :mode #o120777 :target (lxf-path (lx-fd who n))))))
          ((string= p "/dev/tty") (and (lx-ctty who) (lxf-node (lxy-file (lx-ctty who)))))
          ((string= p "/dev/pts") (lx-listed (mapcar (lambda (y) (format nil "~D" (lxy-n y))) (lx-ttys (lx-top lx))) (lambda (n) (lx-pts lx n))))
          ((and (> (length p) 9) (string= "/dev/pts/" (subseq p 0 9))) (lx-pts lx (subseq p 9)))
          (m (let ((d (lx-ascii (funcall (cdr m) who)))) (make-lxnode :ino 1 :mode #o100444 :data d :size (length d))))
          (d (make-lxnode :ino 1 :kind (cdr d) :mode #o20666))
          (t (lx-walk (lx-root lx) (lx-parts p) follow)))))

;;; What a file holds is in the archive (ADDR), or a vector (DATA), or, once it was mapped by someone
;;; who may write it or it had been written before, in frames (PAGES), which every mapping of it shows.
;;; Nothing says when the last name, descriptor or mapping of a file goes, so LX-SWEEP looks for those
;;; that have none, now and then.  One that is kept on a disk with a store (x64-linux-disk.lisp) has
;;; there what it has not in frames (SLOTS), and its frames can be taken at any time between two turns.

(defvar *lx-tops* nil "The first processes there are.")
(defvar *lx-keeper* nil "Who is told what happens to nodes that are kept: x64-linux-disk.lisp.")
(defvar *lxs-size* nil "Pages in the store, if there is one,")
(defvar *lxs-free* 0 "and those of them that no file has.")
(defconstant +lxs-small+ 2048)                     ; a file no larger is in the log, and a vector
(defun lxs-stored-p (node) (and *lxs-size* *lx-keeper* (integerp (lxn-keep node))))
(defun lxs-log-weight (n) (let ((size (lxn-size n))) (if (and *lxs-size* (> size +lxs-small+)) (+ 32 (ash size -10)) size)))
(defun lxn-slot (node i)
  "Where NODE's page I is in the store, or 0.  SLOTS is (first . count) of a file that is in one piece, or a vector."
  (let ((s (lxn-slots node))) (cond ((null s) 0) ((consp s) (if (< i (cdr s)) (+ (car s) i) 0)) ((< i (length s)) (aref s i)) (t 0))))

;;; The frames of files that are in the store come from chunks of their own, in order; so what was
;;; read together lies together, and the oldest chunks can be had back whole: LXK-MAKE-ROOM.

(defvar *lxk-live* nil "For each chunk of the pool how many of its frames files have, or -1: it is none of these.")
(defvar *lxk-chunks* nil "Those there are, the newest first.")
(defvar *lxk-used* 512 "How many frames of the newest were given out.")
(defvar *lxk-nodes* nil "The files that have frames.")
(defvar *lxk-reserve* 16 "With fewer free chunks than these, files give theirs back.")
(defvar *lxk-tired* 0 "When there was nothing to be had: not again before then.")
(defun lxk-slot (f) (ash (- f *sp-pool-lo*) -21))
(defun lxk-recycle (c) (setf (aref *lxk-live* (lxk-slot c)) -1) (setq *lxk-chunks* (remove c *lxk-chunks*)) (push c *sp-chunks*))
(defun lxk-take (n)
  "Up to N frames in a row, whatever is in them: the first, and how many; NIL when memory is short."
  (when (= *lxk-used* 512)
    (unless (nthcdr 2 *sp-chunks*) (return-from lxk-take nil))
    (unless *lxk-live* (setq *lxk-live* (make-array (ash (- *sp-pool-hi* *sp-pool-lo*) -21) :initial-element -1)))
    (let ((old (car *lxk-chunks*)) (c (sp-chunk)))
      (push c *lxk-chunks*) (setf (aref *lxk-live* (lxk-slot c)) 0) (setq *lxk-used* 0)
      (when (and old (zerop (aref *lxk-live* (lxk-slot old)))) (lxk-recycle old))))
  (let* ((c (car *lxk-chunks*)) (f (+ c (* 4096 *lxk-used*))) (k (min n (- 512 *lxk-used*))) (i (lxk-slot c)))
    (dotimes (j k) (sp-mark (+ f (* 4096 j)) 2))
    (setq *lxk-used* (+ *lxk-used* k)) (setf (aref *lxk-live* i) (+ k (aref *lxk-live* i)))
    (values f k)))
(defun lxk-frame (node)
  "A zeroed frame for NODE, if it is one of those in the store; or NIL."
  (and (lxs-stored-p node) (let ((f (lxk-take 1))) (and f (sp-clear-page f)))))
(defun lxk-give-back (f)
  (let* ((i (lxk-slot f)) (n (if *lxk-live* (aref *lxk-live* i) -1)))
    (if (< n 0) (sp-give-back f)
        (progn
          (when (zerop (sp-kind f)) (error "spaces: the frame ~X is given back twice" f))
          (sp-mark f 0) (setf (aref *lxk-live* i) (- n 1))
          (let ((c (+ *sp-pool-lo* (ash i 21)))) (when (and (= n 1) (/= c (car *lxk-chunks*))) (lxk-recycle c))) nil))))
(defun lxk-list (node)
  "Note that NODE, if it is one of those in the store, has frames."
  (when (or (lxn-slots node) (lxs-stored-p node))
    (unless (lxn-listed node) (setf (lxn-listed node) t) (push node *lxk-nodes*)) t))
(defun lxk-each (fn)
  "FN of the process, the entry and the address of each page of a file in the store that a program is shown."
  (dolist (top *lx-tops*)
    (dolist (p (lx-all top))
      (unless (lx-dead p)
        (do-maps (v p)
          (when (and (vma-node v) (lxn-listed (vma-node v)))
            (lx-each-page p (vma-lo v) (vma-hi v) (lambda (w va) (when (and (logtest w 1) (not (logtest w #x200))) (funcall fn p w va))))))))))
(defun lxk-make-room (&optional (want (* 2 *lxk-reserve*)))
  "Between two turns: up to WANT chunks back from files that can be read again, the longest there first.  How many.
   Not what a program has mapped to write to: a futex in it is known by its frame."
  (if (or (null (cdr *lxk-chunks*)) (< (get-internal-real-time) *lxk-tired*)) 0
      (let* ((n (length *lxk-live*)) (pin (make-array n :initial-element nil)) (pick (make-array n :initial-element nil)) (had (length *lxk-chunks*)) (live (list nil)) (keep nil) (got 0))
        (dolist (top *lx-tops*) (dolist (p (lx-all top)) (unless (lx-dead p) (lx-tell-disk-all p 0 +sp-end+))))
        (when *lx-keeper* (funcall *lx-keeper* :sync nil nil nil))
        (lx-mark-all live *lx-tops* (and *lx-keeper* (funcall *lx-keeper* :roots nil nil nil)))
        (dolist (x *lxk-nodes*) (if (eq (lxn-mark x) live) (push x keep) (progn (setf (lxn-listed x) nil) (lx-free-pages x 0))))
        (flet ((slot (w) (let ((i (lxk-slot (sp-page-of w)))) (and (< -1 i n) i))))
          (dolist (top *lx-tops*)                                       ; nor what is shown of a freeze
            (when (lx-frozen top)
              (dolist (p (lx-all top)) (unless (lx-dead p) (do-maps (v p) (lx-each-page p (vma-lo v) (vma-hi v) (lambda (w va) (declare (ignore va)) (when (and (logtest w #x800) (not (sp-owed-p w))) (let ((i (slot w))) (when i (setf (aref pin i) t)))))))))))
          (lxk-each (lambda (p w va) (when (logtest w #x400) (let ((i (slot w))) (when i (setf (aref pin i) t))))))
          (dolist (c (reverse (cdr *lxk-chunks*)))
            (let ((i (lxk-slot c))) (when (and (< got want) (not (aref pin i))) (setf (aref pick i) t) (setq got (+ got 1)))))
          (lxk-each (lambda (p w va) (let ((i (slot w))) (when (and i (aref pick i)) (unless (logtest w #x800) (sp-hide (lx-space p) va)))))))
        (setq *lxk-nodes* nil)
        (dolist (x keep)
          (let ((p (lxn-pages x)) (left nil))
            (dotimes (i (length p))
              (let ((f (aref p i)))
                (when f
                  (if (not (aref pick (lxk-slot f))) (setq left t)
                      (if (plusp (lxn-slot x i)) (progn (setf (aref p i) nil) (lxk-give-back f))
                          (progn (setq left t)                            ; the disk does not have it: it moves
                                 (when (or *sp-chunks* (nthcdr 64 *sp-free*))
                                   (let ((g (sp-mark (sp-frame) 2))) (sp-move g f 4096) (setf (aref p i) g) (lxk-give-back f)))))))))
            (if left (push x *lxk-nodes*) (setf (lxn-listed x) nil (lxn-pages x) (vector)))))
        (setq got (- had (length *lxk-chunks*)))
        (when (< got want) (setq *lxk-tired* (+ (get-internal-real-time) (ash internal-time-units-per-second -2))))
        got)))

(defun lx-node-data (node room)
  "NODE's bytes as a vector of its own with ROOM; not for one with frames."
  (let ((d (lxn-data node)))
    (when (or (null d) (< (length d) room))
      (let ((new (make-array (max room (* 2 (length d)) 256) :element-type '(unsigned-byte 8) :initial-element 0)))
        (if d (replace new d :end2 (lxn-size node))
            (when (lxn-addr node) (sp-peek (lxn-addr node) new 0 (min room (lxn-size node)))))
        (setf (lxn-data node) new (lxn-addr node) nil)))
    (lxn-data node)))
(defun lx-node-bytes (node pos n)
  "N bytes of NODE from POS on, a new vector."
  (cond ((lxn-addr node) (sp-peek (+ (lxn-addr node) pos) (make-array n :element-type '(unsigned-byte 8)) 0 n))
        ((lxn-pages node)
         (let ((v (make-array n :element-type '(unsigned-byte 8) :initial-element 0)) (done 0))
           (loop while (< done n)
                 do (let* ((p (+ pos done)) (k (min (- n done) (- 4096 (logand p 4095)))) (f (lxn-page node (ash p -12))))
                      (when f (sp-peek (+ f (logand p 4095)) v done k)) (setq done (+ done k))))
           v))
        (t (subseq (lxn-data node) pos (+ pos n)))))

(defvar *lx-held* nil "Files that are being written and that no directory names yet.")
(defun lx-mark-all (live tops roots)
  "Mark with LIVE each node that a process of TOPS can reach, or that is in ROOTS."
  (labels ((mark (n) (when (and n (not (eq (lxn-mark n) live))) (setf (lxn-mark n) live) (when (lxn-kids n) (loop for k being the hash-values of (lxn-kids n) do (mark k)))))
           (file (f) (mark (lxf-node f)) (when (eq (lxf-kind f) :sock) (dolist (d (lxf-data f)) (when (consp d) (mapc #'file (car d)))) (mapc #'file (lxf-queue f)))))
    (mapc #'mark roots) (mapc #'mark *lx-held*)
    (dolist (top tops)
      (mark (lx-root top)) (mark (lx-frozen top)) (mapc #'file (lx-flying top))
      (dolist (p (lx-all top)) (dolist (x (lx-fds p)) (file (cdr x))) (do-maps (v p) (mark (vma-node v)))))))
(defun lx-sweep (lx)
  "Take back the frames of files that nobody can reach."
  (let* ((top (lx-top lx)) (live (list nil)) (keep nil))                    ; a new mark each time
    (lx-mark-all live (list top) nil)
    (dolist (n (lx-paged top)) (if (eq (lxn-mark n) live) (push n keep) (lx-free-pages n 0)))
    (setf (lx-paged top) keep (lx-fresh top) 0)))
(defun lx-free-pages (node from)
  (let ((p (lxn-pages node))) (loop for i from from below (length p) do (when (aref p i) (lxk-give-back (aref p i)) (setf (aref p i) nil)))))
(defun lx-new-frame (lx)
  "A zeroed frame for a file, or NIL when there is none."
  (let ((top (lx-top lx)))
    (when (or (> (lx-fresh top) 8192) (not (or *sp-chunks* (nthcdr 64 *sp-free*)))) (lx-sweep lx))
    (setf (lx-fresh top) (+ 1 (lx-fresh top)))
    (if (or *sp-chunks* (nthcdr 64 *sp-free*)) (sp-mark (sp-frame) 2) nil)))
(defun lx-forget-pages (lx node from)
  "No mapping of NODE shows its pages from FROM on any more, till they are touched again."
  (dolist (p (lx-all (lx-top lx)))
    (unless (lx-dead p)
      (do-maps (v p)
        (when (eq node (vma-node v))
          (lx-each-page p (max (vma-lo v) (+ (vma-lo v) (- (* 4096 from) (vma-off v)))) (vma-hi v)
                       (lambda (w va) (unless (logtest #xA00 w) (sp-hide (lx-space p) va)))))))))
(defun lxn-page (node i)
  "NODE's frame I, read from the store if it is only there; or NIL: a hole, if it is not past the end."
  (let ((p (lxn-pages node))) (or (if (< i (length p)) (aref p i) nil) (and (lxn-slots node) (lxs-fetch node i)))))
(defun lxn-set-page (node i f)
  (let ((p (lxn-pages node)))
    (when (>= i (length p)) (setf (lxn-pages node) (replace (make-array (max (+ i 1) (min (* 2 (length p)) #x400000)) :initial-element nil) p)))
    (setf (aref (lxn-pages node) i) f)))
(defun lx-node-share (lx node)
  "NODE's bytes go into frames: T, or NIL when there are too few."
  (or (and (lxn-pages node) t)
      (let* ((n (ash (lx-up (lxn-size node)) -12)) (p (make-array (max 16 n) :initial-element nil)) (a (lxn-addr node)))
        (dotimes (i n)
          (let ((f (or (lxk-frame node) (lx-new-frame lx))) (k (min 4096 (- (lxn-size node) (* 4096 i)))))
            (when (null f) (dotimes (j i) (lxk-give-back (aref p j))) (return-from lx-node-share nil))
            (if a (sp-move f (+ a (* 4096 i)) k) (sp-poke (lxn-data node) (* 4096 i) f k))
            (setf (aref p i) f)))
        (when a (lx-forget-pages lx node 0))
        (setf (lxn-pages node) p (lxn-addr node) nil (lxn-data node) nil)
        (if (lxk-list node) (lx-kept :paged node) (push node (lx-paged (lx-top lx))))
        t)))
(defvar *lx-noted* nil "While an environment is watched, LINUX-WATCH: it, and a table of which pages of its files were used, a vector of a byte each.")
(defun lx-note (node i)
  (let* ((h (cdr *lx-noted*)) (v (or (gethash node h) (setf (gethash node h) (make-array (+ 1 (ash (lx-up (lxn-size node)) -12)) :element-type '(unsigned-byte 8) :initial-element 0)))))
    (when (< i (length v)) (setf (aref v i) 1))))
(defun lx-node-frame (lx node i write)
  "The frame of NODE's page I, one it may WRITE; or NIL when memory is out."
  (when (and *lx-noted* (eq (car *lx-noted*) (lx-top lx))) (lx-note node i))
  (when (and (null (lxn-pages node)) (or write (null (lxn-addr node))) (not (lx-node-share lx node))) (return-from lx-node-frame nil))
  (if (lxn-addr node) (+ (lxn-addr node) (* 4096 i))
      (or (let ((f (lxn-page node i))) (when (and f write (lxn-slots node) (not (integerp (lxn-keep node)))) (lxn-loosen node i (+ i 1))) f)
          (let ((f (or (lxk-frame node) (lx-new-frame lx)))) (when f (lxn-set-page node i f))))))
(defun lxn-loosen (node from to)
  "NODE, a file that is not kept, is no longer what its base has in the pages [FROM, TO)."
  (let ((s (lxn-slots node)))
    (when (consp s) (let ((v (make-array (cdr s) :initial-element 0))) (dotimes (i (cdr s)) (setf (aref v i) (+ (car s) i))) (setq s (setf (lxn-slots node) v))))
    (when s (loop for i from from below (min to (length s)) do (setf (aref s i) 0)))))
(defun lx-mapped-p (lx node) (dolist (p (lx-all (lx-top lx)) nil) (do-maps (v p) (when (eq node (vma-node v)) (return-from lx-mapped-p t)))))
(defun lx-settle (lx)
  "The end: files with frames that still have a name get a vector, and all frames go back."
  (lx-sweep lx)
  (dolist (n (lx-paged lx))
    (let ((d (if (> (lxn-size n) #x4000000) nil (handler-case (lx-node-bytes n 0 (lxn-size n)) (error () nil)))))
      (unless d (format t "linux: a file of ~D bytes is too big to be kept, and is empty now~%" (lxn-size n)) (setf (lxn-size n) 0 d (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0)))
      (lx-free-pages n 0) (setf (lxn-pages n) nil (lxn-data n) d)))
  (setf (lx-paged lx) nil))
(defun lx-weight (n)
  "What N, and all in it, takes on the disk, about; in its log, if there is a store."
  (let ((w (+ 128 (if (eq (lxn-kind n) :file) (lxs-log-weight n) 0)))) (when (lxn-kids n) (loop for k being the hash-values of (lxn-kids n) do (setq w (+ w (lx-weight k))))) w))
(defun lx-no-room-p (node more)
  "Whether NODE is kept on a disk that has no room for MORE bytes of it."
  (and *lx-keeper* (integerp (lxn-keep node)) (> more 0) (not (funcall *lx-keeper* :room node more nil))))
(defun lx-resize (lx node n)
  (let ((old (lxn-size node)))
    (cond ((> n #x400000000) -27)                                         ; 16 GB
          ((lx-no-room-p node (- n old)) -28)
          ((and (lxn-seals node) (logtest (lxn-seals node) (if (< n old) 2 4)) (/= n old)) -1)
          (t (when (and (lxn-addr node) (lx-mapped-p lx node)) (lx-node-share lx node))
             (if (lxn-pages node)
                 (let ((k (ash (lx-up n) -12)))
                   (when (< n old)
                     (lx-forget-pages lx node k) (lx-free-pages node k)
                     (let ((f (and (logtest n 4095) (lxn-page node (ash n -12))))) (when f (sp-clear (+ f (logand n 4095)) (- 4096 (logand n 4095)))))))
                 (let ((d (lx-node-data node (max n old)))) (when (> n old) (fill d 0 :start old :end n))))
             (setf (lxn-size node) n) (lx-kept :size node old) 0))))
(defun lx-truncate (lx node n)
  "What a program asks for by size alone gets frames, which it has yet to touch."
  (when (> n (+ (lxn-size node) 65536)) (lx-node-share lx node))
  (lx-resize lx node n))
(defun lx-kept (what node &optional a b)
  (cond ((integerp (lxn-keep node)) (when *lx-keeper* (funcall *lx-keeper* what node a b)))
        ((null (lxn-slots node)) nil)
        ((eq what :data) (lxn-loosen node (ash a -12) (ash (lx-up (+ a b)) -12)))
        ((and (eq what :size) (< (lxn-size node) a)) (lxn-loosen node (ash (lxn-size node) -12) (ash (lx-up a) -12)))))
(defun lx-now (lx) (+ (lx-start lx) (floor (lx-ns lx) 1000000000)))
(defun lx-node-read (lx node pos va n)
  (let ((k (max 0 (min n (- (lxn-size node) pos) (if (lxn-slots node) (ash *lxk-reserve* 20) n)))))
    (if (cond ((lxn-addr node) (lx-put-from lx va (+ (lxn-addr node) pos) k))
              ((zerop k) t)
              ((lxn-pages node)
               (let ((done 0))
                 (loop (when (>= done k) (return t))
                       (let* ((p (+ pos done)) (m (min (- k done) (- 4096 (logand p 4095)))) (f (lx-node-frame lx node (ash p -12) nil)))
                         (unless (and f (lx-put-from lx (+ va done) (+ f (logand p 4095)) m)) (return nil))
                         (setq done (+ done m))))))
              (t (lx-put lx va (subseq (lxn-data node) pos (+ pos k)))))
        k -14)))
(defun lx-node-write (lx node pos va n)
  (when (and (lxn-seals node) (logtest 24 (lxn-seals node))) (return-from lx-node-write -1))
  (when (or (> n 65536) (> (+ pos n) (if (lxs-stored-p node) +lxs-small+ #x100000)) (and (lxn-addr node) (lx-mapped-p lx node))) (lx-node-share lx node))
  (if (lxn-pages node)
      (let ((done 0) (r 0))
        (setq n (min n (max 0 (- (lxn-size node) pos -67108864)) (if (lxs-stored-p node) (ash *lxk-reserve* 20) n)))        ; what is not there ends it, not a huge size
        (when (> (+ pos n) (lxn-size node)) (setq r (lx-resize lx node (+ pos n))))
        (when (< r 0) (return-from lx-node-write r))
        (loop (when (>= done n) (return))
              (let* ((p (+ pos done)) (m (min (- n done) (- 4096 (logand p 4095)))) (f (lx-node-frame lx node (ash p -12) t)))
                (when (null f) (setq r -28) (return))
                (unless (lx-spans lx (+ va done) m nil (lambda (q o k) (sp-move (+ f (logand p 4095) o) q k))) (setq r -14) (return))
                (setq done (+ done m))))
        (when (> done 0) (setf (lxn-mtime node) (lx-now lx)) (lx-kept :data node pos done))
        (if (> done 0) done r))
      (let ((b (lx-get lx va n)))
        (cond ((null b) -14)
              ((and (> (+ pos n) (lxn-size node)) (let ((r (lx-resize lx node (+ pos n)))) (and (< r 0) r))))
              (t (replace (lx-node-data node (lxn-size node)) b :start1 pos) (setf (lxn-mtime node) (lx-now lx)) (lx-kept :data node pos n) n)))))
(defun lx-event (f wd mask cookie name)
  (let* ((n (if name (logand (+ (length name) 16) (lognot 15)) 0))
         (v (concatenate 'vector (lx-words (cons 32 wd) (cons 32 mask) (cons 32 cookie) (cons 32 n)) (if name (lx-ascii name) nil) (make-array (- n (length name)) :initial-element 0))))
    (unless (equalp v (car (last (lxf-data f)))) (lx-give f v))))
(defun lx-notice (lx mask node dir name &optional (cookie 0))
  "Tell who watches NODE, or DIR where it is NAME, that MASK happened to it (inotify's bits)."
  (dolist (f (lx-watchers (lx-top lx)))
    (dolist (w (lxf-link f))
      (let ((kind (if (and node (eq (lxn-kind node) :dir)) #x40000000 0)))
        (cond ((and dir (eq (second w) dir) (logtest mask (third w))) (lx-event f (first w) (logior mask kind) cookie name))
              ((and node (eq (second w) node) (logtest mask (third w))) (lx-event f (first w) (logior mask kind) cookie nil)))))))
(defun lx-changed (lx f k) "K bytes of F were written." (when (> k 0) (lx-notice lx 2 (lxf-node f) (lxf-dir f) (lxf-name f))) k)
(defun lx-who (lx) "The user LX is: that of its environment, until it, being root, becomes another." (lx-uid lx))
(defun lx-set (lx) "And the group." (or (lx-gid lx) (lx-uid lx)))
(defun lx-owner (lx) "Whose all files are, but those that say otherwise." (lx-uid (lx-top lx)))
(defun lx-made-by (lx n) "The new file N, LX's." (let ((u (lx-who lx)) (g (lx-set lx)) (o (lx-owner lx))) (unless (and (= u o) (= g o)) (setf (lxn-who n) (cons u g))) n))
(defun lx-whose (n) (format nil "~D ~D ~D ~D" n n n n))
(defun lx-stat-of (f) "A node to describe the open file F." (or (lxf-node f) (make-lxnode :ino 2 :kind (lxf-kind f) :mode (if (eq (lxf-kind f) :sock) #o140600 #o10600))))
(defun lx-links (n) "How many names N has." (if (eq (lxn-kind n) :dir) (+ 2 (loop for k being the hash-values of (lxn-kids n) count (eq (lxn-kind k) :dir))) (max 0 (lxn-names n))))
(defun lx-size (n) (if (eq (lxn-kind n) :link) (length (lxn-target n)) (lxn-size n)))
(defun lx-stat (n uid)
  (lx-words 1 (lxn-ino n) (lx-links n) (cons 32 (lxn-mode n)) (cons 32 (if (lxn-who n) (car (lxn-who n)) uid)) (cons 32 (if (lxn-who n) (cdr (lxn-who n)) uid)) (cons 32 0) (case (lxn-kind n) ((:null :zero :random) #x103) (:tty (+ #x8800 (lxy-n (lxn-target n)))) (:ptmx #x502) (t 0))
            (lx-size n) 4096 (ash (+ (lxn-size n) 511) -9) (lxn-mtime n) 0 (lxn-mtime n) 0 (lxn-mtime n) 0 0 0 0))

;;; A device whose files do more than bytes: x64-linux-android.lisp.
(defvar *lx-drivers* nil "(KIND . functions) each: :OPEN (lx file), :IOCTL (lx file number argument), :MAP (lx file address bytes protection offset), :READ and :WRITE (lx file address bytes), :READY (file), as LX-READY, :DROP (lx file), after its last descriptor.")
(defun lx-driver (kind &rest functions) (setq *lx-drivers* (cons (cons kind functions) (remove kind *lx-drivers* :key #'car))))
(defun lx-drive (f what) (getf (cdr (assoc (lxf-kind f) *lx-drivers*)) what))
(defun lx-fd (lx n)
  "The open file N; a descriptor is 32 bits, whatever else is in the register."
  (let ((n (logand n #xFFFFFFFF)) (v (lxt-of-files (lx-table lx)))) (if (< n (length v)) (svref v n) nil)))
(defun lx-fd-count (lx) (lxt-of-count (lx-table lx)))
(defun lx-fd-most (lx) (car (lx-most-files lx)))
(defun lx-each-fd (lx fn) "FN gets the number and the file of each descriptor." (let ((v (lxt-of-files (lx-table lx)))) (dotimes (i (length v)) (let ((f (svref v i))) (when f (funcall fn i f))))))
(defun lx-fds (lx) "((number . file) ...)" (let ((l nil)) (lx-each-fd lx (lambda (n f) (push (cons n f) l))) (nreverse l)))
(defun lx-mark (lx n cloexec) (let ((v (lxt-of-marks (lx-table lx))) (n (logand n #xFFFFFFFF))) (when (< n (length v)) (setf (svref v n) cloexec)) n))
(defun lx-marked-p (lx n) (let ((v (lxt-of-marks (lx-table lx))) (n (logand n #xFFFFFFFF))) (and (< n (length v)) (svref v n))))
(defun lx-put-fd (lx n f)
  "N, which was free, is F."
  (let* ((x (lx-table lx)) (v (lxt-of-files x)))
    (when (>= n (length v))
      (let* ((k (max (+ n 1) (* 2 (length v)))) (new (make-array k :initial-element nil)) (marks (make-array k :initial-element nil)))
        (replace new v) (replace marks (lxt-of-marks x)) (setf (lxt-of-files x) new (lxt-of-marks x) marks v new)))
    (setf (svref v n) f (svref (lxt-of-marks x) n) nil (lxt-of-count x) (+ 1 (lxt-of-count x)) (lxf-uses f) (+ 1 (lxf-uses f))) n))
(defun lx-take-fd (lx n)
  "N is free now: the file it was, or NIL.  Who asks also says LX-DROP."
  (let* ((x (lx-table lx)) (f (lx-fd lx n)))
    (when f (setf (svref (lxt-of-files x) n) nil (svref (lxt-of-marks x) n) nil (lxt-of-count x) (- (lxt-of-count x) 1) (lxt-of-low x) (min n (lxt-of-low x)) (lxf-uses f) (- (lxf-uses f) 1)))
    f))
(defun lx-set-fds (lx fds) "A new table for LX, of ((number . file) ...)." (setf (lx-table lx) (make-lxtable)) (dolist (x fds) (lx-put-fd lx (car x) (cdr x))))
(defun lx-fd-room-p (lx n) (<= (+ n (lx-fd-count lx)) (lx-fd-most lx)))
(defun lx-new-fd (lx f &optional cloexec (n 0))
  (when (>= n (lx-fd-most lx)) (lx-fail -22))
  (let* ((x (lx-table lx)) (v (lxt-of-files x)) (i (max n (lxt-of-low x))))
    (loop (if (and (< i (length v)) (svref v i)) (setq i (+ i 1)) (return)))
    (when (<= n (lxt-of-low x)) (setf (lxt-of-low x) i))
    (when (>= i (lx-fd-most lx)) (lx-fail -24))
    (lx-put-fd lx i f) (lx-mark lx i cloexec)))
(defun lx-drop (lx f)
  "F lost a descriptor; after its last, in any process, its other end hears of it."
  (when (and (lxf-node f) (lxn-locks (lxf-node f))) (lx-unlock (lxf-node f) :range lx 0 (ash 1 60)))
  (unless (or (member f (lx-flying (lx-top lx))) (plusp (lxf-uses f)))
    (when (and (lxf-node f) (lxn-locks (lxf-node f))) (lx-unlock (lxf-node f) :flock f 0 1) (lx-unlock (lxf-node f) :range f 0 (ash 1 60)))
    (case (lxf-kind f)
      ((:tty :ptm) (lx-tty-closed lx f))
      (:pipe-w (lx-hang-up (lxf-link f)))
      (:fifo (lx-fifo-ends lx (lxf-node f)))
      (:file (when (logtest 3 (lxf-flags f)) (lx-notice lx 8 (lxf-node f) (lxf-dir f) (lxf-name f))))
      (:epoll (dolist (w (lxf-data f)) (setf (lxf-epolls (second w)) (remove f (lxf-epolls (second w))))))
      (:inotify (setf (lx-watchers (lx-top lx)) (remove f (lx-watchers (lx-top lx)))))
      (:pipe-r (setf (lxf-eof f) t (lxf-data f) nil))
      (:sock
       (let ((top (lx-top lx)) (data (lxf-data f)) (queue (lxf-queue f)))
         (when (and (lxf-other f) (not (lxf-dgram f)) (= 1 (lxf-type f)) data) (setf (lxf-err (lxf-other f)) 104))
         (setf (lxf-gone f) t (lxf-data f) nil (lxf-queue f) nil (lx-names top) (remove f (lx-names top) :key #'cdr))
         (when (lxf-link f) (lx-do (lxf-link f) f :close nil))
         (dolist (m data) (when (consp m) (lx-release lx (first m))))
         (dolist (y queue) (setf (lxf-err (lxf-other y)) 104) (lx-drop lx y))))
      (t (let ((fn (lx-drive f :drop))) (when fn (funcall fn lx f)))))))
(defun lx-landed (lx files) "FILES are in a message no more." (let ((top (lx-top lx))) (dolist (f files) (setf (lx-flying top) (remove f (lx-flying top) :count 1)))))
(defun lx-release (lx files) "Nobody takes the FILES of a message." (lx-landed lx files) (dolist (f files) (lx-drop lx f)))
(defun lx-close (lx n)
  (let* ((n (logand n #xFFFFFFFF)) (f (lx-fd lx n))) (if f (progn (lx-take-fd lx n) (lx-drop lx f) 0) -9)))
(defvar *lx-stamp* 0 "Counts the news of all files, so that of two the later is known.")
(defun lx-stamp () (setq *lx-stamp* (+ 1 *lx-stamp*)))
(defvar *lx-soon* 0 "When the first of the waits that end by the clock does, or before.")
(defvar *lx-look* nil "Threads whose wait may be over.")
(defun lx-rouse (th) (unless (lxt-looked th) (setf (lxt-looked th) t) (push th *lx-look*)))
(defun lx-herald (f &optional (deep 0))
  "Something about F, or its watches, is new to those that wait."
  (when (lxf-waits f) (dolist (th (shiftf (lxf-waits f) nil)) (lx-rouse th)))
  (when (and (lxf-epolls f) (< deep 5)) (dolist (e (lxf-epolls f)) (lx-herald e (+ deep 1)))))
(defun lx-news (f) "F is ready for something it was not." (setf (lxf-gen f) (lx-stamp)) (lx-herald f))
(defun lx-give (f bytes) "BYTES came for F." (when (or (consp bytes) (plusp (length bytes))) (setf (lxf-data f) (append (lxf-data f) (list bytes))) (lx-news f)))
(defun lx-full-p (f)
  "Whether no more may be put before F's reader."
  (let ((n 0) (bytes 0)) (dolist (m (lxf-data f) nil) (setq n (+ n 1) bytes (+ bytes (length (if (consp m) (second m) m)))) (when (or (> n 63) (>= bytes +lx-much+)) (return t)))))
;;; A FIFO's node has as its target a hidden file, what is on its way: its EOF, nobody writes; its GONE,
;;; nobody reads; its POS, how often it was opened to write, its ERR, to read.  Each open file is its own.
(defun lx-new-fifo () (make-lxfile :kind :none :eof t :gone t))
(defun lxf-reads-p (f) (/= 1 (logand 3 (lxf-flags f))))
(defun lxf-writes-p (f) (logtest 3 (lxf-flags f)))
(defun lx-fifo-ends (lx node)
  "Who has NODE open now is who says whether there are readers and writers."
  (let ((q (lxn-target node)) (r nil) (w nil) (top (lx-top lx)))
    (flet ((see (f) (when (and (eq node (lxf-node f)) (lxf-link f)) (when (lxf-reads-p f) (setq r t)) (when (lxf-writes-p f) (setq w t)))))
      (dolist (f (lx-flying top)) (see f)) (dolist (p (lx-all top)) (dolist (x (lx-fds p)) (see (cdr x)))))
    (unless r (setf (lxf-data q) nil))
    (setf (lxf-gone q) (not r) (lxf-eof q) (not w)) (lx-news q)))
(defun lx-hang-up (f) "No more comes for F." (setf (lxf-eof f) t) (lx-news f))

;;; ---- syscalls ----

(defvar *lx-calls* (make-hash-table) "Number -> a function of (process a b c d e f), giving RAX, or what LX-SERVE says.")
(defvar *lx-mistakes* nil "The latest Lisp errors programs led us into, (syscall text).")
(defun lx-mistake (what e)
  (let ((l (list what (handler-case (princ-to-string e) (error () "?")))))
    (unless (nthcdr 100 *lx-mistakes*) (push l *lx-mistakes*)) (list :exit (cons :bug l))))
(defun lx-do (f &rest args)
  "Call F: a function, or (NAME . more), the function NAME with ARGS and then the rest, which is how one is stored that a
   frozen environment may have: x64-linux-freeze.lisp."
  (if (consp f) (apply (car f) (append args (cdr f))) (apply f args)))
(defmacro lx-guarded (what &rest body)
  "BODY; a Lisp error in it, a mistake of ours, ends the process and nothing else."
  `(handler-case (progn ,@body) (error (e) (lx-mistake ,what e))))
(defun lx-def (n fn) (dolist (n (if (consp n) n (list n))) (setf (gethash n *lx-calls*) fn)))
(defun lx-ok (n) (lx-def n (lambda (lx a b c d e f) 0)))
(defun lx-int (n) (let ((n (logand n #xFFFFFFFF))) (if (>= n #x80000000) (- n #x100000000) n)))
(defun lx-path (lx dir va)
  "The path at VA, from the directory the descriptor DIR is, or from the current one."
  (let ((p (lx-string lx va)) (dir (lx-int dir)))
    (when *linux-trace* (push p *linux-trace*))
    (if (and (> (length p) 0) (char= (char p 0) #\/)) p
        (concatenate 'string (let ((f (and (>= dir 0) (lx-fd lx dir)))) (if f (lxf-path f) (lx-cwd lx))) "/" p))))

(defun lx-take (lx f va n peek)
  "What came in for F, up to N bytes of it, to VA."
  (let ((v (car (lxf-data f))))
    (cond ((null v) (if (lxf-eof f) 0 -11))
          ((>= n (length v)) (if (lx-put lx va v) (progn (unless peek (pop (lxf-data f))) (length v)) -14))
          ((lx-put lx va (subseq v 0 n)) (unless peek (setf (lxf-data f) (cons (subseq v n) (cdr (lxf-data f))))) n)
          (t -14))))
(defun lx-read (lx f va n)
  "Up to N bytes of F to VA: how many, or an error; -11 when there are none yet."
  (case (lxf-kind f)
    (:file (let ((k (lx-node-read lx (lxf-node f) (lxf-pos f) va n))) (when (> k 0) (setf (lxf-pos f) (+ k (lxf-pos f)))) k))
    (:event (let ((v (lxf-data f))) (cond ((zerop v) -11) ((lx-put lx va (lx-words (if (lxf-pass f) 1 v))) (setf (lxf-data f) (if (lxf-pass f) (- v 1) 0)) 8) (t -14))))
    (:sock (lx-hear lx f (list (cons va n)) 0))
    (:timer (let ((k (lx-rung lx f))) (cond ((zerop k) -11) ((lx-put lx va (lx-words k)) (lx-wind lx f) 8) (t -14))))
    ((:pipe-r :inotify) (lx-take lx f va n nil))
    (:fifo (if (lxf-reads-p f) (lx-take lx (lxf-link f) va n nil) -9))
    (:tty (lx-take lx (lxf-link f) va n nil))
    (:ptm (if (and (null (lxf-data f)) (lxf-eof f)) -5 (lx-take lx f va n nil)))
    (:zero (if (lx-spans lx va n t (lambda (p o k) (sp-clear p k))) n -14))
    (:random (lx-random lx va n))
    (:null 0) (:dir -21) (t (let ((fn (lx-drive f :read))) (if fn (funcall fn lx f va n) -9)))))
(defun lx-write (lx f va n)
  (case (lxf-kind f)
    (:out (let ((b (lx-get lx va n))) (cond ((null b) -14) ((lxf-link f) (lx-do (lxf-link f) b) n) (t (push (map 'string #'code-char b) (lxf-data f)) n))))
    (:file (if (zerop (logand 3 (lxf-flags f))) -9
               (let ((k (lx-node-write lx (lxf-node f) (if (logtest #x400 (lxf-flags f)) (lxn-size (lxf-node f)) (lxf-pos f)) va n)))
                 (lx-changed lx f k)
                 (when (> k 0) (setf (lxf-pos f) (if (logtest #x400 (lxf-flags f)) (lxn-size (lxf-node f)) (+ k (lxf-pos f))))) k)))
    (:tty (cond ((lxf-eof (lxf-link f)) -5) ((zerop (logand 4 (lx-ready f))) -11) (t (let ((b (lx-get lx va n))) (if b (progn (lx-show (lxf-tty f) b) n) -14)))))
    (:ptm (if (zerop (logand 4 (lx-ready f))) -11 (let ((b (lx-get lx va n))) (if b (progn (lx-keyed lx (lxf-tty f) b) n) -14))))
    (:event (setf (lxf-data f) (+ (lxf-data f) (lx-r64 lx va))) (lx-news f) 8)
    (:fifo (let ((q (lxf-link f))) (cond ((not (lxf-writes-p f)) -9) ((lxf-gone q) -32) ((lx-full-p q) -11) (t (let ((b (lx-get lx va n))) (if b (progn (lx-give q b) n) -14))))))
    (:pipe-w (cond ((lxf-eof (lxf-link f)) -32) ((zerop (lx-ready f)) -11)
                   (t (let ((b (lx-get lx va n))) (if b (progn (lx-give (lxf-link f) b) n) -14)))))
    (:sock (lx-say lx f (list (cons va n)) nil nil))
    ((:null :zero :random) n) (t (let ((fn (lx-drive f :write))) (if fn (funcall fn lx f va n) -9)))))
(defun lx-iovs (lx va n)
  "The pieces, (address . bytes), of the N that VA tells of."
  (when (> n 1024) (lx-fail -22))
  (let ((l nil)) (dotimes (i n (nreverse l)) (push (cons (lx-r64 lx (+ va (* 16 i))) (lx-r64 lx (+ va 8 (* 16 i)))) l))))
(defun lx-iov (lx f va n fn)
  (let ((sum 0))
    (when (> n 1024) (lx-fail -22))
    (when (eq (lxf-kind f) :sock) (return-from lx-iov (if (eq fn 'lx-read) (lx-hear lx f (lx-iovs lx va n) 0) (lx-say lx f (lx-iovs lx va n) nil nil))))
    (dotimes (i n sum)
      (let* ((k (lx-r64 lx (+ va 8 (* 16 i)))) (r (if (zerop k) 0 (funcall fn lx f (lx-r64 lx (+ va (* 16 i))) k))))
        (when (< r 0) (return (if (> sum 0) sum r)))
        (setq sum (+ sum r))
        (when (< r k) (return sum))))))
(defun lx-later (f fn &optional flags)
  "What FN gives; while that is -11 and F is one to wait for, a wait."
  (let ((r (funcall fn)))
    (when (and (eql r -32) (not (logtest #x4000 (or flags 0)))) (return-from lx-later (list :send *lx-thread* 13 -32)))      ; SIGPIPE
    (if (or (not (eql r -11)) (logtest #x800 (lxf-flags f)) (logtest #x40 (or flags 0))) r
        (list :wait (lambda () (let ((r (funcall fn))) (if (eql r -11) nil r))) nil 0 (list f)))))

(defun lx-open-fifo (lx node path flags)
  "Opened to read it waits for one who writes, and the other way round; a signal in that wait leaves it open."
  (let* ((q (lxn-target node)) (wants (logand 3 flags)) (nb (logtest flags #x800)) (f (make-lxfile :path path :kind :fifo :node node :link q :flags (logand flags #x7FFFF))) (r (lxf-err q)) (w (lxf-pos q)))
    (if (and nb (= 1 wants) (progn (lx-fifo-ends lx node) (lxf-gone q))) -6
        (let ((fd (lx-new-fd lx f (logtest flags #x80000))))
          (when (lxf-reads-p f) (setf (lxf-err q) (+ 1 r) (lxf-pos f) w)) (when (lxf-writes-p f) (setf (lxf-pos q) (+ 1 w)))
          (lx-fifo-ends lx node)
          (flet ((met () (if (zerop wants) (or (not (lxf-eof q)) (/= w (lxf-pos q))) (or (not (lxf-gone q)) (/= r (lxf-err q))))))
            (if (or nb (= 2 wants) (met)) fd (list :wait (lambda () (and (met) fd)) nil 0)))))))
(defun lx-open (lx path flags mode)
  (multiple-value-bind (n dir name) (lx-lookup lx path (not (logtest flags #x20000)))
    (cond ((and n (eq (lxn-kind n) :tty)) (lx-open-tty lx (lxn-target n) flags))
          ((and n (eq (lxn-kind n) :ptmx)) (lx-new-pty lx flags))
          ((and n (eq (lxn-kind n) :fifo) (/= #xC0 (logand flags #xC0)) (zerop (logand flags #x210000))) (lx-open-fifo lx n (lx-norm path) flags))
          ((and n (= #xC0 (logand flags #xC0))) -17)
          ((and (null n) (string= path "/dev/tty")) -6)
          ((and (null n) (not (logtest flags #x40))) -2)
          ((and (null n) (null dir)) -2)
          ((and (null n) (lx-no-room-p dir 128)) -28)
          ((and n (logtest flags #x10000) (not (eq (lxn-kind n) :dir))) -20)
          ((and n (eq (lxn-kind n) :dir) (logtest flags 3)) -21)
          ((and n (eq (lxn-kind n) :link)) -40)
          (t (unless n (setq n (setf (gethash name (lxn-kids dir)) (lx-made-by lx (lx-new-node :mode (logior #o100000 (logand mode #o777 (lognot (lx-umask lx)))) :mtime (lx-now lx) :data (vector))))) (lx-kept :name dir name n) (lx-touched lx dir) (lx-notice lx #x100 n dir name))
             (when (and (logtest flags #x200) (eq (lxn-kind n) :file)) (lx-resize lx n 0))
             (let* ((f (make-lxfile :path (lx-real lx (lx-through lx (lx-norm path) t)) :kind (lxn-kind n) :node n :dir dir :name name :flags (logand flags #x7FFFF))) (fn (and (not (logtest flags #x200000)) (lx-drive f :open))))
               (when fn (funcall fn lx f)) (lx-new-fd lx f (logtest flags #x80000)))))))
(defun lx-put-stat (lx n va) (cond ((null n) -2) ((lx-put lx va (lx-stat n (lx-owner lx))) 0) (t -14)))
(defmacro lx-with (f &rest body) "BODY with F the open file A." `(let* ((a (logand a #xFFFFFFFF)) (,f (lx-fd lx a))) (if ,f (progn ,@body) -9)))

(lx-def 0 (lambda (lx a b c d e f) (lx-with x (lx-later x (lambda () (lx-read lx x b c))))))
(defmacro lx-with-kind (kind error f &rest body) `(lx-with ,f (if (eq (lxf-kind ,f) ,kind) (progn ,@body) ,error)))
(defun lx-write-on (lx f va n)
  "A write of any length as a function to call till it is not -11: a piece at a time, but for files."
  (let ((done 0))
    (lambda ()
      (if (or (eq (lxf-kind f) :file) (<= n +lx-much+)) (lx-write lx f va n)
          (loop
            (let ((r (lx-write lx f (+ va done) (min +lx-much+ (- n done)))))
              (cond ((and (eql r -11) (or (zerop done) (not (logtest #x800 (lxf-flags f))))) (return -11))
                    ((<= r 0) (return (if (zerop done) r done))))
              (setq done (+ done r)) (when (>= done n) (return done))))))))
(lx-def 1 (lambda (lx a b c d e f) (lx-with x (lx-later x (lx-write-on lx x b c)))))
(lx-def 19 (lambda (lx a b c d e f) (lx-with x (lx-later x (lambda () (lx-iov lx x b c 'lx-read))))))
(lx-def 20 (lambda (lx a b c d e f) (lx-with x (lx-later x (lambda () (lx-iov lx x b c 'lx-write))))))
(lx-def 327 (lambda (lx a b c d e f)                                    ; preadv2; flag 8: do not wait
  (lx-with x
    (if (= d #xFFFFFFFFFFFFFFFF) (lx-later x (lambda () (lx-iov lx x b c 'lx-read)) (if (logtest f 8) #x40 0))
        (if (/= c 1) -38 (if (eq (lxf-kind x) :file) (lx-node-read lx (lxf-node x) d (lx-r64 lx b) (lx-r64 lx (+ b 8))) -29))))))
(lx-def 17 (lambda (lx a b c d e f) (lx-with x (if (eq (lxf-kind x) :file) (lx-node-read lx (lxf-node x) d b c) -29))))
(lx-def 18 (lambda (lx a b c d e f) (lx-with x (if (eq (lxf-kind x) :file) (lx-changed lx x (lx-node-write lx (lxf-node x) d b c)) -29))))
(lx-def 2 (lambda (lx a b c d e f) (lx-open lx (lx-path lx -100 a) b c)))
(lx-def 85 (lambda (lx a b c d e f) (lx-open lx (lx-path lx -100 a) #x241 b)))
(lx-def 257 (lambda (lx a b c d e f) (lx-open lx (lx-path lx a b) c d)))
(lx-def 3 (lambda (lx a b c d e f) (lx-close lx a)))
(lx-def 4 (lambda (lx a b c d e f) (lx-put-stat lx (lx-lookup lx (lx-path lx -100 a)) b)))
(lx-def 6 (lambda (lx a b c d e f) (lx-put-stat lx (lx-lookup lx (lx-path lx -100 a) nil) b)))
(lx-def 5 (lambda (lx a b c d e f) (lx-with x (lx-put-stat lx (lx-stat-of x) b))))
(defun lx-at (lx a b flags)                                             ; AT_EMPTY_PATH: the fd itself; #x100: not through a link
  (if (string= (lx-string lx b) "") (let ((x (lx-fd lx a))) (and x (lx-stat-of x))) (values (lx-lookup lx (lx-path lx a b) (not (logtest flags #x100))))))
(lx-def 262 (lambda (lx a b c d e f) (lx-put-stat lx (lx-at lx a b d) c)))
(lx-def 21 (lambda (lx a b c d e f) (if (lx-lookup lx (lx-path lx -100 a)) 0 -2)))
(lx-def '(269 439) (lambda (lx a b c d e f) (if (lx-lookup lx (lx-path lx a b)) 0 -2)))
(lx-def 8 (lambda (lx a b c d e f)
  (lx-with x
    (if (not (member (lxf-kind x) '(:file :dir))) -29
        (progn (when (>= b #x8000000000000000) (setq b (- b #x10000000000000000)))
               (let ((p (+ b (case c (0 0) (1 (lxf-pos x)) (t (lxn-size (lxf-node x))))))) (if (< p 0) -22 (setf (lxf-pos x) p))))))))
(lx-def 32 (lambda (lx a b c d e f) (lx-with x (lx-new-fd lx x))))
(lx-def 33 (lambda (lx a b c d e f) (setq b (logand b #xFFFFFFFF)) (lx-with x (cond ((>= b (lx-fd-most lx)) -9) ((/= (logand a #xFFFFFFFF) b) (lx-close lx b) (lx-put-fd lx b x)) (t b)))))
(lx-def 292 (lambda (lx a b c d e f) (setq b (logand b #xFFFFFFFF)) (lx-with x (cond ((= (logand a #xFFFFFFFF) b) -22) ((>= b (lx-fd-most lx)) -9) (t (lx-close lx b) (lx-put-fd lx b x) (lx-mark lx b (logtest c #x80000)))))))
(lx-def 72 (lambda (lx a b c d e f)                                     ; fcntl: dup, flags
  (lx-with x (case (setq b (logand b #xFFFFFFFF)) ((0 1030) (lx-new-fd lx x (= b 1030) c)) (1 (if (lx-marked-p lx a) 1 0)) (2 (lx-mark lx a (logtest c 1)) 0)
               (3 (if (eq (lxf-kind x) :out) (logior 1 (lxf-flags x)) (lxf-flags x)))
               (4 (setf (lxf-flags x) (logior (logand 3 (lxf-flags x)) (logand c #xC00))) 0)
               ((5 6 7 36 37 38) (lx-fcntl-lock lx x b c))
               (1034 (or (and (lxf-node x) (lxn-seals (lxf-node x))) -22))
               (1033 (let* ((n (lxf-node x)) (old (and n (lxn-seals n)))) (cond ((null old) -22) ((logtest old 1) -1) (t (setf (lxn-seals n) (logior old c)) 0))))
               ((1031 1032) (if (member (lxf-kind x) '(:pipe-r :pipe-w :fifo)) (if (= b 1032) 65536 (max 4096 (min c 1048576))) -9))      ; how much a pipe holds: heard
               (t 0)))))
;;; Locks.  Of :FLOCK the owner is an open file; of :RANGE it is a process, which loses all it has on a file when it
;;; closes any descriptor of it, or an open file (F_OFD_SETLK).  The two kinds do not know each other.
(defun lx-locked-by (node kind owner write from to)
  "A lock that keeps OWNER from its own on NODE's bytes FROM up to TO, or NIL."
  (find-if (lambda (l) (and (eq kind (first l)) (not (eq owner (second l))) (or write (third l)) (< from (fifth l)) (< (fourth l) to))) (lxn-locks node)))
(defun lx-unlock (node kind owner from to)
  "OWNER's locks end between FROM and TO: what is before and after stays."
  (let ((l nil) (any nil))
    (dolist (x (lxn-locks node))
      (destructuring-bind (k o w a b) x
        (if (and (eq k kind) (eq o owner) (< from b) (< a to))
            (progn (setq any t) (when (< a from) (push (list k o w a from) l)) (when (< to b) (push (list k o w to b) l)))
            (push x l))))
    (when any (setf (lxn-locks node) l) (lx-stamp))))
(defun lx-lock (lx node kind owner write from to wait)
  "The answer of the syscall that wants the lock."
  (flet ((try () (unless (lx-locked-by node kind owner write from to)
                   (lx-unlock node kind owner from to) (push (list kind owner write from to) (lxn-locks node)) 0)))
    (or (try) (if wait (list :wait #'try nil 0) -11))))
(lx-def 73 (lambda (lx a b c d e f)                                     ; flock: 1 shared, 2 exclusive, 8 to end it; 4: do not wait
  (lx-with x (let ((node (lxf-node x)))
    (cond ((null node) 0) ((logtest b 8) (lx-unlock node :flock x 0 1) 0) ((logtest b 3) (lx-lock lx node :flock x (logtest b 2) 0 1 (not (logtest b 4)))) (t -22))))))
(defun lx-fcntl-lock (lx x cmd va)
  "F_GETLK, F_SETLK and F_SETLKW, 5 to 7, and those for open files, 36 to 38, on the struct flock at VA."
  (let* ((node (lxf-node x)) (h (lx-r64 lx va)) (type (logand h #xFFFF)) (whence (logand (ash h -16) #xFFFF)) (signed (lambda (n) (if (logbitp 63 n) (- n (ash 1 64)) n)))
         (from (+ (funcall signed (lx-r64 lx (+ va 8))) (case whence (0 0) (1 (lxf-pos x)) (2 (if node (lxn-size node) 0)) (t (lx-fail -22))))) (n (funcall signed (lx-r64 lx (+ va 16))))
         (to (if (zerop n) (ash 1 60) (+ from n))) (own (< cmd 8)) (owner (if own lx x)) (mode (logand 3 (lxf-flags x))))
    (when (< to from) (rotatef from to))
    (cond ((null node) -22) ((or (< from 0) (> type 2)) -22)
          ((member cmd '(5 36))
           (let ((l (and (< type 2) (lx-locked-by node :range owner (= type 1) from to))))
             (if l (lx-put lx va (lx-words (cons 16 (if (third l) 1 0)) (cons 16 0) (cons 32 0) (fourth l) (if (= (fifth l) (ash 1 60)) 0 (- (fifth l) (fourth l)))
                                           (cons 32 (if (linux-p (second l)) (lx-pid (second l)) #xFFFFFFFF))))
                 (lx-put lx va (lx-words (cons 16 2))))
             0))
          ((= type 2) (lx-unlock node :range owner from to) 0)
          ((or (and (= type 0) (= mode 1)) (and (= type 1) (= mode 0))) -9)
          (t (lx-lock lx node :range owner (= type 1) from to (member cmd '(7 38)))))))
;;; the terminal

(defun lx-flag (tty at bits) (logtest bits (logior (aref (lxy-mode tty) at) (ash (aref (lxy-mode tty) (+ at 1)) 8))))
(defun lx-show (tty bytes)
  (progn
    (funcall (lxy-out tty) (if (and (lx-flag tty 4 1) (lx-flag tty 4 4) (find 10 bytes))
                               (let ((l nil)) (dotimes (i (length bytes) (coerce (nreverse l) 'vector)) (when (= 10 (aref bytes i)) (push 13 l)) (push (aref bytes i) l)))
                               bytes))))
(defun lx-tell-group (lx group sig) (dolist (p (copy-list (lx-all (lx-top lx)))) (when (= group (lx-group p)) (lx-tell p sig))))
(defun lx-typed (lx tty b)
  "The key B: a signal, a line edited, or something to read."
  (let ((echo (and (lx-flag tty 12 8) (if (and (lx-flag tty 12 #x200) (< b 32) (not (member b '(9 10 13)))) (vector 94 (+ b 64)) (vector b)))) (f (lxy-file tty)))
    (when (and (= b 13) (lx-flag tty 0 #x100)) (setq b 10))
    (cond ((and (lx-flag tty 12 1) (member b '(3 26 28))) (setf (lxy-line tty) nil) (when echo (lx-show tty echo)) (lx-tell-group lx (lxy-group tty) (case b (3 2) (26 20) (t 3))))
          ((not (lx-flag tty 12 2)) (when echo (lx-show tty (if (= b 10) (vector 10) echo))) (lx-give f (vector b)))
          ((= b 127) (when (lxy-line tty) (pop (lxy-line tty)) (when echo (lx-show tty (vector 8 32 8)))))
          ((= b 4) (if (lxy-line tty) (progn (lx-give f (coerce (reverse (lxy-line tty)) 'vector)) (setf (lxy-line tty) nil)) (setf (lxf-data f) (append (lxf-data f) (list (vector))))))
          (t (push b (lxy-line tty)) (when echo (lx-show tty (if (= b 10) (vector 10) echo)))
             (when (= b 10) (lx-give f (coerce (reverse (lxy-line tty)) 'vector)) (setf (lxy-line tty) nil))))))
(defun lx-keyed (lx tty v)
  "The bytes V are typed."
  (if (or (lx-flag tty 12 3) (lx-flag tty 12 8) (lx-flag tty 0 #x100)) (dotimes (i (length v)) (lx-typed lx tty (aref v i)))
      (lx-give (lxy-file tty) (coerce v 'vector))))
(defun lx-keys (lx tty) (let ((v (let ((*linux* lx)) (funcall (lxy-in tty))))) (when v (lx-keyed lx tty v))))
(defun lx-take-tty (lx tty)
  "The terminal is its session's, when LX is the first of one that has none."
  (when (and (= (lx-pid lx) (lx-session lx)) (null (lx-ctty lx)) (zerop (lxy-session tty)))
    (setf (lx-ctty lx) tty (lxy-session tty) (lx-session lx) (lxy-group tty) (lx-group lx))))
(defun lx-open-tty (lx tty flags)
  "Its own flags, the same keys."
  (let ((f (copy-lxfile (lxy-file tty))))
    (setf (lxf-uses f) 0 (lxf-flags f) (logand flags #x7FFFF) (lxf-data f) nil)
    (when (lxy-master tty) (setf (lxf-eof (lxy-master tty)) nil))
    (unless (logtest flags #x100) (lx-take-tty lx tty))
    (lx-new-fd lx f (logtest flags #x80000))))
(defun lx-add-tty (lx tty)
  "TTY is /dev/pts/N, the first N that is free: what a program that opens that gets a copy of."
  (let* ((top (lx-top lx)) (n (loop for i from 0 unless (find i (lx-ttys top) :key #'lxy-n) return i))
         (f (make-lxfile :path (format nil "/dev/pts/~D" n) :kind :tty :flags 2 :tty tty :node (lx-new-node :kind :tty :mode #o20620 :target tty))))
    (setf (lxf-link f) f (lxy-n tty) n (lxy-file tty) f (lx-ttys top) (append (lx-ttys top) (list tty)))
    f))
(defun lx-new-pty (lx flags)
  "A terminal whose keys and screen a program has: that end of it."
  (when (> (length (lx-ttys (lx-top lx))) 255) (lx-fail -28))
  (let* ((m (make-lxfile :path "/dev/ptmx" :kind :ptm :flags (logand flags #x7FFFF) :node (make-lxnode :ino 1 :kind :ptmx :mode #o20666)))
         (tty (make-lxtty :master m :out (lambda (bytes) (lx-give m bytes)) :mode (copy-seq (lxy-mode (make-lxtty))))))
    (setf (lxf-tty m) tty)
    (lx-add-tty lx tty)
    (lx-new-fd lx m (logtest flags #x80000))))
(defun lx-tty-closed (lx f)
  "F, an end of a terminal, is closed: the other hears of it when it was the last there."
  (let* ((tty (lxf-tty f)) (m (lxy-master tty)) (top (lx-top lx)))
    (cond ((eq f m)
           (lx-hang-up (lxy-file tty)) (setf (lx-ttys top) (remove tty (lx-ttys top)))
           (unless (zerop (lxy-group tty)) (lx-tell-group lx (lxy-group tty) 1) (lx-tell-group lx (lxy-group tty) 18)))
          ((and m (notany (lambda (p) (some (lambda (x) (and (eq (lxf-kind (cdr x)) :tty) (eq (lxf-tty (cdr x)) tty))) (lx-fds p))) (lx-all top))) (lx-hang-up m)))))
(defun linux-resize (lx cols rows &optional (wide 0) (high 0)) (lx-resize-tty lx (lx-tty lx) cols rows wide high))
(defun lx-resize-tty (lx tty cols rows wide high)
  (progn (setf (lxy-cols tty) cols (lxy-rows tty) rows (lxy-wide tty) wide (lxy-high tty) high) (lx-tell-group lx (lxy-group tty) 28)))
(defun lx-ioctl-tty (lx tty b c)
  (case b
    (#x80045430 (if (lxy-master tty) (progn (lx-put lx c (lx-words (cons 32 (lxy-n tty)))) 0) -25)) (#x40045431 0)      ; TIOCGPTN, TIOCSPTLCK
    (#x5441 (lx-open-tty lx tty c))                                       ; TIOCGPTPEER
    (#x5401 (lx-put lx c (subseq (lxy-mode tty) 0 36)) 0) (#x802C542A (lx-put lx c (lxy-mode tty)) 0)
    ((#x5402 #x5403 #x5404) (when (= b #x5404) (setf (lxf-data (lxy-file tty)) nil)) (replace (lxy-mode tty) (lx-get lx c 36)) 0)
    ((#x402C542B #x402C542C #x402C542D) (replace (lxy-mode tty) (lx-get lx c 44)) 0)
    (#x5413 (lx-put lx c (lx-words (cons 16 (lxy-rows tty)) (cons 16 (lxy-cols tty)) (cons 16 (lxy-wide tty)) (cons 16 (lxy-high tty)))) 0)
    (#x5414 (let ((v (lx-get lx c 8))) (lx-resize-tty lx tty (logior (aref v 2) (ash (aref v 3) 8)) (logior (aref v 0) (ash (aref v 1) 8)) (logior (aref v 4) (ash (aref v 5) 8)) (logior (aref v 6) (ash (aref v 7) 8))) 0))
    (#x540F (lx-put lx c (lx-words (cons 32 (lxy-group tty)))) 0) (#x5410 (setf (lxy-group tty) (lx-r32 lx c)) 0)
    (#x5429 (if (eq tty (lx-ctty lx)) (progn (lx-put lx c (lx-words (cons 32 (lxy-session tty)))) 0) -25))
    (#x541B (lx-put lx c (lx-words (cons 32 (reduce #'+ (mapcar #'length (lxf-data (lxy-file tty))))))) 0)
    (#x540E (cond ((eq tty (lx-ctty lx)) 0) ((lx-take-tty lx tty) 0) (t -1))) (#x5422 (setf (lx-ctty lx) nil) 0)
    ((#x540B #x5409 #x540A) 0) (t -25)))
(defvar *lx-ports* '((1 "lo" #x49 65536 772 (0 0 0 0 0 0) (127 0 0 1) 8) (2 "eth0" #x1043 1500 1 (82 84 0 18 52 86) (10 0 2 15) 24))
  "The network's devices, as programs see them: number, name, flags, most bytes at once, kind, address, IP, how many bits of that are the network's.")
(defun lx-port-ioctl (lx b c)
  "What is asked of a socket about a device, a struct ifreq: its name, and 24 bytes for an answer.  Nothing can be changed."
  (flet ((inet (ip) (concatenate 'vector #(2 0 0 0) ip (make-array 8 :initial-element 0))) (say (at v) (if (lx-put lx at v) 0 -14)))
    (if (= b #x8912)                                                       ; all that have an address
        (let* ((at (lx-r64 lx (+ c 8))) (room (floor (lx-r32 lx c) 40)) (l (if (zerop at) *lx-ports* (subseq *lx-ports* 0 (min room (length *lx-ports*))))))
          (unless (zerop at) (loop for (nil name nil nil nil nil ip) in l for i from 0 do (say (+ at (* 40 i)) (concatenate 'vector (lx-ascii name) (make-array (- 16 (length name)) :initial-element 0) (inet ip) (make-array 8 :initial-element 0)))))
          (say c (lx-words (cons 32 (* 40 (length l))))))
        (let* ((v (or (lx-get lx c 40) (lx-fail -14))) (name (map 'string #'code-char (subseq v 0 (or (position 0 v :end 16) 16))))
               (p (if (= b #x8910) (find (lx-r32 lx (+ c 16)) *lx-ports* :key #'first) (find name *lx-ports* :key #'second :test #'string=))))
          (if (null p) -19
              (destructuring-bind (i name flags most kind address ip bits) p
                (case b
                  (#x8910 (say c (concatenate 'vector (lx-ascii name) #(0))))
                  (#x8913 (say (+ c 16) (lx-words (cons 16 flags)))) (#x8915 (say (+ c 16) (inet ip)))
                  (#x8919 (say (+ c 16) (inet (if (= i 1) '(0 0 0 0) (append (butlast ip) '(255))))))
                  (#x891B (say (+ c 16) (inet (loop for k below 4 collect (logand 255 (ash #xFF00 (- (max 0 (min 8 (- bits (* 8 k))))))))))) 
                  (#x8921 (say (+ c 16) (lx-words (cons 32 most)))) (#x8927 (say (+ c 16) (concatenate 'vector (lx-words (cons 16 kind)) address)))
                  (#x8933 (say (+ c 16) (lx-words (cons 32 i)))) (#x8942 (say (+ c 16) (lx-words (cons 32 1000))))
                  ((#x8914 #x8916 #x891C #x8922 #x8924 #x8943) (if (zerop (lx-uid lx)) 0 -1)) (t -25))))))))
(lx-def 16 (lambda (lx a b c d e f)                                     ; ioctl: the terminal's; FIONBIO
  (lx-with x (let ((b (logand b #xFFFFFFFF)))
    (cond ((= b #x5421) (setf (lxf-flags x) (logior (logand (lxf-flags x) (lognot #x800)) (if (zerop (aref (lx-get lx c 4) 0)) 0 #x800))) 0)
          ((and (= b #x541B) (member (lxf-kind x) '(:sock :pipe-r :fifo))) (lx-put lx c (lx-words (cons 32 (length (lx-said (car (lxf-data (if (eq (lxf-kind x) :fifo) (lxf-link x) x)))))))) 0)
          ((and (= b #x541B) (eq (lxf-kind x) :ptm)) (lx-put lx c (lx-words (cons 32 (reduce #'+ (mapcar #'length (lxf-data x)))))) 0)
          ((and (eq (lxf-kind x) :sock) (<= #x8910 b #x8943)) (lx-port-ioctl lx b c))
          ((member (lxf-kind x) '(:tty :ptm)) (lx-ioctl-tty lx (lxf-tty x) b c)) (t (let ((fn (lx-drive x :ioctl))) (if fn (funcall fn lx x b c) -25))))))))
(defun lx-readlink (lx path va n)
  (let* ((p (lx-norm path)) (fd (and (> (length p) 14) (string= "/proc/self/fd/" (subseq p 0 14)) (lx-fd lx (parse-integer p :start 14 :junk-allowed t))))
         (node (lx-lookup lx p nil))
         (to (cond ((string= p "/proc/self/exe") (lx-real lx p)) (fd (lxf-path fd)) ((and node (eq (lxn-kind node) :link)) (lxn-target node)))))
    (cond (to (let ((v (lx-ascii (subseq to 0 (min n (length to)))))) (if (lx-put lx va v) (length v) -14))) (node -22) (t -2))))
(lx-def 89 (lambda (lx a b c d e f) (lx-readlink lx (lx-path lx -100 a) b c)))
(lx-def 267 (lambda (lx a b c d e f) (lx-readlink lx (lx-path lx a b) c d)))
(lx-def 79 (lambda (lx a b c d e f) (let ((v (concatenate 'vector (lx-ascii (lx-cwd lx)) #(0)))) (if (lx-put lx a v) (length v) -14))))
(lx-def 80 (lambda (lx a b c d e f)                                     ; chdir
  (let* ((p (lx-path lx -100 a)) (n (lx-lookup lx p))) (cond ((null n) -2) ((not (eq (lxn-kind n) :dir)) -20) (t (setf (lx-cwd lx) (lx-norm p)) 0)))))
(lx-def 81 (lambda (lx a b c d e f)                                     ; fchdir
  (lx-with x (if (eq (lxf-kind x) :dir) (progn (setf (lx-cwd lx) (lx-norm (lxf-path x))) 0) -20))))
(lx-def 217 (lambda (lx a b c d e f)                                    ; getdents64
  (lx-with x
    (if (not (eq (lxf-kind x) :dir)) -20
        (let ((n 0) (kids (lxn-kids (lxf-node x))))
          (when (zerop (lxf-pos x)) (setf (lxf-data x) (append '("." "..") (sort (loop for k being the hash-keys of kids collect k) #'string<))))
          (dolist (w (nthcdr (lxf-pos x) (lxf-data x)) n)
            (let* ((k (logand (+ 19 (length w) 8) (lognot 7))) (y (gethash w kids))
                   (r (lx-words (if y (lxn-ino y) 1) (+ 1 (lxf-pos x)) (cons 16 k) (cons 8 (if y (case (lxn-kind y) (:dir 4) (:link 10) (:fifo 1) (:socket 12) (t 8)) 4)))))
              (when (> (+ n k) c) (return n))
              (lx-put lx (+ b n) (concatenate 'vector r (lx-ascii w) (make-array (- k 19 (length w)) :initial-element 0)))
              (setf (lxf-pos x) (+ 1 (lxf-pos x))) (setq n (+ n k)))))))))

;;; what changes the file system

(defun lx-touched (lx dir)
  "What is in DIR changed: its time.  Programs that remember what a directory has, fontconfig say, go by that."
  (let ((now (lx-now lx))) (unless (= now (lxn-mtime dir)) (setf (lxn-mtime dir) now) (lx-kept :meta dir))))
(defun lx-make (lx path node)
  (multiple-value-bind (n dir name) (lx-lookup lx path nil)
    (cond (n -17) ((null dir) -2) ((lx-elsewhere-p dir node) -18) ((lx-no-room-p dir (if (lxn-keep node) 128 (lx-weight node))) -28) (t (setf (lxn-mtime node) (lx-now lx) (gethash name (lxn-kids dir)) node) (lx-kept :name dir name node) (lx-touched lx dir) (lx-notice lx #x100 node dir name) 0))))
(defun lx-mkdir (lx path mode) (let ((d (lx-made-by lx (lx-new-dir)))) (setf (lxn-mode d) (logior #o40000 (logand mode #o1777 (lognot (lx-umask lx))))) (lx-make lx path d)))
(defun lx-unlink (lx path dir-p)
  (multiple-value-bind (n dir name) (lx-lookup lx path nil)
    (cond ((null n) -2) ((null dir) -16)
          ((and dir-p (not (eq (lxn-kind n) :dir))) -20) ((and (not dir-p) (eq (lxn-kind n) :dir)) -21)
          ((and dir-p (plusp (hash-table-count (lxn-kids n)))) -39)
          (t (remhash name (lxn-kids dir)) (setf (lxn-names n) (- (lxn-names n) 1)) (lx-kept :unname dir name) (lx-touched lx dir) (lx-notice lx #x200 n dir name) (lx-notice lx #x400 n nil nil) 0))))
(defun lx-elsewhere-p (dir node)
  "Whether DIR is on the disk and NODE, which has been somewhere before, is not, or the other way: two file systems."
  (and *lx-keeper* (or (lxn-keep node) (lxn-slots node) (lxn-pages node)) (not (eq (integerp (lxn-keep dir)) (integerp (lxn-keep node))))))
(defun lx-rename (lx from to flags)
  (multiple-value-bind (n dir name) (lx-lookup lx from nil)
    (multiple-value-bind (n2 dir2 name2) (lx-lookup lx to nil)
      (cond ((or (null n) (null dir) (null dir2)) -2)
            ((and n2 (logtest flags 1)) -17)
            ((eq n n2) 0)
            ((and *lx-keeper* (not (eq (integerp (lxn-keep dir)) (integerp (lxn-keep dir2))))) -18)
            ((and n2 (eq (lxn-kind n2) :dir) (plusp (hash-table-count (lxn-kids n2)))) -39)
            (t (when n2 (setf (lxn-names n2) (- (lxn-names n2) 1)))
               (remhash name (lxn-kids dir)) (setf (gethash name2 (lxn-kids dir2)) n) (lx-kept :unname dir name) (lx-kept :name dir2 name2 n) (lx-touched lx dir) (lx-touched lx dir2)
               (let ((c (lx-next-id lx))) (lx-notice lx #x40 n dir name c) (lx-notice lx #x80 n dir2 name2 c) (lx-notice lx #x800 n nil nil)) 0)))))
(defun lx-link (lx from to)
  (let ((n (lx-lookup lx from nil)))
    (cond ((null n) -2) ((eq (lxn-kind n) :dir) -1)
          (t (let ((r (lx-make lx to n))) (when (eql r 0) (setf (lxn-names n) (+ (lxn-names n) 1))) r)))))
(defun lx-chmod (n mode) (if n (progn (setf (lxn-mode n) (logior (logand (lxn-mode n) #o170000) (logand mode #o7777))) (lx-kept :meta n) 0) -2))
(defun lx-mknod (lx path mode)
  "A FIFO, a socket's name or an empty file; devices are not for users."
  (let ((m (logior (if (zerop (logand mode #o170000)) #o100000 (logand mode #o170000)) (logand mode #o777 (lognot (lx-umask lx))))))
    (case (ash m -12)
      (1 (lx-make lx path (lx-new-node :kind :fifo :mode m :target (lx-new-fifo)))) (8 (lx-make lx path (lx-new-node :mode m :data (vector)))) (12 (lx-make lx path (lx-new-node :kind :socket :mode m))) (t -1))))
(lx-def 133 (lambda (lx a b c d e f) (lx-mknod lx (lx-path lx -100 a) b)))
(lx-def 259 (lambda (lx a b c d e f) (lx-mknod lx (lx-path lx a b) c)))
(lx-def 83 (lambda (lx a b c d e f) (lx-mkdir lx (lx-path lx -100 a) b)))
(lx-def 258 (lambda (lx a b c d e f) (lx-mkdir lx (lx-path lx a b) c)))
(lx-def 87 (lambda (lx a b c d e f) (lx-unlink lx (lx-path lx -100 a) nil)))
(lx-def 84 (lambda (lx a b c d e f) (lx-unlink lx (lx-path lx -100 a) t)))
(lx-def 263 (lambda (lx a b c d e f) (lx-unlink lx (lx-path lx a b) (logtest c #x200))))
(lx-def 82 (lambda (lx a b c d e f) (lx-rename lx (lx-path lx -100 a) (lx-path lx -100 b) 0)))
(lx-def '(264 316) (lambda (lx a b c d e f) (lx-rename lx (lx-path lx a b) (lx-path lx c d) (logand e #xFF))))
(lx-def 86 (lambda (lx a b c d e f) (lx-link lx (lx-path lx -100 a) (lx-path lx -100 b))))
(lx-def 265 (lambda (lx a b c d e f) (lx-link lx (lx-path lx a b) (lx-path lx c d))))
(lx-def 88 (lambda (lx a b c d e f) (lx-make lx (lx-path lx -100 b) (lx-new-node :kind :link :mode #o120777 :target (lx-string lx a)))))
(lx-def 266 (lambda (lx a b c d e f) (lx-make lx (lx-path lx b c) (lx-new-node :kind :link :mode #o120777 :target (lx-string lx a)))))
(lx-def 90 (lambda (lx a b c d e f) (lx-chmod (lx-lookup lx (lx-path lx -100 a)) b)))
(lx-def 91 (lambda (lx a b c d e f) (lx-with x (lx-chmod (lx-stat-of x) b))))
(lx-def 268 (lambda (lx a b c d e f) (lx-chmod (lx-lookup lx (lx-path lx a b)) c)))
(lx-def 77 (lambda (lx a b c d e f) (lx-with x (if (eq (lxf-kind x) :file) (let ((r (lx-truncate lx (lxf-node x) b))) (lx-changed lx x 1) r) -22))))
(lx-def 76 (lambda (lx a b c d e f) (let ((n (lx-lookup lx (lx-path lx -100 a)))) (if n (lx-truncate lx n b) -2))))
(lx-def 280 (lambda (lx a b c d e f)                                    ; utimensat
  (let ((n (if (zerop b) (let ((x (lx-fd lx a))) (and x (lx-stat-of x))) (lx-lookup lx (lx-path lx a b)))))
    (if n (progn (setf (lxn-mtime n) (if (or (zerop c) (= (lx-r64 lx (+ c 24)) #x3FFFFFFF)) (lx-now lx) (lx-r64 lx (+ c 16)))) (lx-kept :meta n) 0) -2))))
(defvar *lx-magic* nil "(path . number) each: directories that say they are file systems of a kind of their own.")
(defun lx-statfs (lx path b) (let ((all (or *lxs-size* 262144)) (free (if *lxs-size* *lxs-free* 196608)))
    (if (lx-put lx b (lx-words (or (cdr (assoc path *lx-magic* :test #'equal)) #x01021994) 4096 all free free (* 4 all) (* 4 free) 0 255 4096 0 0 0 0 0)) 0 -14)))
(lx-def 137 (lambda (lx a b c d e f) (let ((p (lx-path lx -100 a))) (if (lx-lookup lx p) (lx-statfs lx (lx-norm p) b) -2))))
(lx-def 138 (lambda (lx a b c d e f) (lx-with x (lx-statfs lx (lxf-path x) b))))
(lx-def '(74 75 162 306) (lambda (lx a b c d e f) (when *lx-keeper* (funcall *lx-keeper* :sync nil nil nil)) 0))
(lx-ok '(92 93 94 260))                                           ; owners
(defun lx-hole (lx n c d)
  "Zeroes in D bytes of the file N from C on, which is as long as it was."
  (if (null (lx-node-share lx n)) -12
      (let* ((at c) (end (min (+ c d) (lxn-size n))))
        (loop while (< at end)
              do (let* ((k (min (- end at) (- 4096 (logand at 4095)))) (f (lxn-page n (ash at -12))))
                   (when f (sp-clear (+ f (logand at 4095)) k)) (setq at (+ at k))))
        (when (> end c) (lx-kept :data n c (- end c))) 0)))
(lx-def 285 (lambda (lx a b c d e f)                                    ; fallocate: room is always there; 3 makes a hole
  (lx-with x
    (cond ((not (eq (lxf-kind x) :file)) -29)
          ((zerop b) (if (> (+ c d) (lxn-size (lxf-node x))) (lx-truncate lx (lxf-node x) (+ c d)) 0))
          ((= b 1) 0)
          ((= b 3) (lx-hole lx (lxf-node x) c d))
          (t -95)))))

(defun lx-place (lx n)
  "Where N bytes can be mapped: below all that was placed so before, and where the program has put nothing itself."
  (let ((at (- (lx-next lx) n #x1000)))
    (loop
      (let ((v (car (lx-maps-in lx at (+ at n)))))
        (if v (setq at (- (vma-lo v) n #x1000)) (return (setf (lx-next lx) at)))))))
(defun lx-place-low (lx n)
  "The same for a program that wants an address of 31 bits: from 1 GB up; 0 where there is no room."
  (let ((at #x40000000))
    (loop
      (when (> (+ at n) #x80000000) (return 0))
      (let ((v (car (lx-maps-in lx at (+ at n)))))
        (if v (setq at (vma-hi v)) (return at))))))
(lx-def 9 (lambda (lx a b c d e f)                                      ; mmap
  (let* ((n (lx-up b)) (file (and (zerop (logand d #x20)) (lx-fd lx (logand e #xFFFFFFFF)))) (node (and file (eq (lxf-kind file) :file) (lxf-node file)))
         (shared (logtest d 1)) (none (or (logtest d #x20) (and file (eq (lxf-kind file) :zero))))
         (at (if (or (not (zerop (logand d #x100010))) (and (not (zerop a)) (zerop (logand a 4095)) (lx-free-p lx a (+ a n))))
                 a (cond ((> n +sp-end+) 0) ((logtest d #x40) (lx-place-low lx n)) (t (lx-place lx n))))))
    (cond ((or (zerop n) (/= 0 (logand at 4095))) -22)
          ((or (< at 65536) (> (+ at n) +sp-end+) (> (lx-many lx) 65530)) -12)
          ((and (= #x100000 (logand d #x100010)) (not (lx-free-p lx at (+ at n)))) -17)
          ((and none (not shared)) (lx-map lx at (+ at n) c))
          (none (let ((x (lx-new-node :data (vector)))) (if (lx-node-share lx x) (progn (lx-resize lx x n) (lx-map lx at (+ at n) c nil x 0 t)) -12)))
          ((null file) -9)
          ((lx-drive file :map) (funcall (lx-drive file :map) lx file at n c f))
          ((null node) -19)
          ((logtest f 4095) -22)
          ((or (= 1 (logand 3 (lxf-flags file))) (and shared (logtest c 2) (zerop (logand 3 (lxf-flags file))))) -13)
          ((and (lxn-addr node) (not shared))                            ; it shows the archive's frames
           (let ((k (min n (max 0 (- (lx-up (lxn-size node)) f)))))   ; past the file: zeroes, where Linux has SIGBUS
             (lx-map lx at (+ at n) c)
             (when (> k 0) (lx-map lx at (+ at k) c (+ (lxn-addr node) f) nil f))
             (lx-label lx at (+ at n) (lxf-path file))
             at))
          ((not (if (and (lxn-addr node) (zerop (logand 3 (lxf-flags file)))) t (lx-node-share lx node))) -12)
          (t (lx-map lx at (+ at n) c nil node f shared) (lx-label lx at (+ at n) (lxf-path file)) (if (and shared (zerop (logand 3 (lxf-flags file)))) (lx-seal lx at) at))))))
(defun lx-range-p (a n) "Whether N bytes from A on are whole pages a program could have." (and (zerop (logand a 4095)) (<= (+ a (lx-up n)) +sp-end+)))
(lx-def 10 (lambda (lx a b c d e f) (cond ((logtest a 4095) -22) ((or (not (lx-range-p a b)) (> (lx-many lx) 65530)) -12)
                                              ((and (logtest c 2) (some #'vma-sealed (lx-maps-in lx a (+ a (lx-up b))))) -13)
                                              (t (lx-protect lx a (+ a (lx-up b)) c) 0))))
(lx-def 11 (lambda (lx a b c d e f) (cond ((or (zerop b) (not (lx-range-p a b))) -22) ((> (lx-many lx) 65530) -12) (t (lx-unmap lx a (+ a (lx-up b))) 0))))
(lx-def 12 (lambda (lx a b c d e f)                                     ; brk
  (when (and (<= (lx-brk0 lx) a #x7E0000000000)
             (or (<= (lx-up a) (lx-up (lx-brk lx))) (lx-free-p lx (lx-up (lx-brk lx)) (lx-up a))))
    (let ((old (lx-up (lx-brk lx))) (new (lx-up a)))
      (cond ((> new old) (lx-map lx old new 3)) ((< new old) (lx-unmap lx new old))))
    (setf (lx-brk lx) a))
  (lx-brk lx)))
;;; Pages that move keep their frames: what was written stays, and nothing is copied.
(defun lx-move (lx from to n)
  "The mappings of [FROM, FROM+N) are at TO now, where nothing is."
  (let ((s (lx-space lx)) (moved nil))
    (do-maps (v lx from (+ from n))
      (let* ((a (max from (vma-lo v))) (b (min (+ from n) (vma-hi v))) (x (lx-part v a b)))
        (lx-each-page lx a b (lambda (w va)
                               (lx-tell-disk lx v w va) (sp-hide s va)
                               (cond ((zerop w)) ((sp-owed-p w) (sp-owe s (+ to (- va from)) (ash (sp-page-of w) -12))) (t (sp-show s (+ to (- va from)) (sp-page-of w) (vma-prot v) (lx-shown-as w))))))
        (setf (vma-lo x) (+ to (- a from)) (vma-hi x) (+ to (- b from)) (vma-watch x) nil) (push x moved)))
    (lx-cut lx from (+ from n) nil) (lx-cut lx to (+ to n) (nreverse moved)) to))
(lx-def 25 (lambda (lx a b c d e f)                                     ; mremap; flag 1: it may move, 2: to E, 4: and leave zeroes where it was
  (let* ((old (lx-up b)) (new (lx-up c)) (v (progn (lx-mend lx a (min +sp-end+ (+ a old))) (lx-find lx a))))
    (flet ((free-p (lo hi) (and (<= 65536 lo hi +sp-end+) (lx-free-p lx lo hi)))
           (longer (at) (let* ((i (lx-map-at lx (+ at old -1))) (x (copy-vma (svref (lx-maps lx) i))))
                          (if (vma-src x) (lx-map lx (+ at old) (+ at new) (vma-prot x)) (progn (setf (vma-hi x) (+ at new)) (lx-splice lx i (+ i 1) (list x)))))))
      (cond ((or (logtest a 4095) (zerop new) (zerop old) (logtest d (lognot 7)) (and (logtest d 6) (not (logtest d 1))) (not (lx-range-p a b)) (> c +sp-end+)) -22)
            ((or (null v) (> (+ a old) (loop with at = (vma-hi v) while (< at (+ a old)) do (let ((w (lx-find lx at))) (if w (setq at (vma-hi w)) (return at))) finally (return at)))) -14)
            ((and (or (> new old) (logtest d 4)) (< (vma-hi v) (+ a old))) -14)      ; only one mapping grows, or stays
            ((> (lx-many lx) 65530) -12)
            ((and (not (logtest d 6)) (<= new old)) (when (< new old) (lx-unmap lx (+ a new) (+ a old))) a)
            ((and (not (logtest d 6)) (= (vma-hi v) (+ a old)) (free-p (+ a old) (+ a new))) (longer a) a)
            ((not (logtest d 1)) -12)
            ((and (logtest d 2) (or (logtest e 4095) (< e 65536) (> (+ e new) +sp-end+) (and (< e (+ a old)) (< a (+ e new))))) -22)
            ((and (logtest d 4) (or (/= old new) (logtest e 4095))) -22)
            (t (let ((at (if (logtest d 2) e (lx-place lx new))) (stay (if (logtest d 4) (lx-part v a (+ a old)))))   ; what stays is what it was, watched too, without its pages
                 (if (logtest d 2) (lx-unmap lx at (+ at new)) (unless (free-p at (+ at new)) (lx-fail -12)))
                 (when (< new old) (lx-unmap lx (+ a new) (+ a old)))
                 (lx-move lx a at (min old new)) (when (> new old) (longer at))
                 (when stay (lx-cut lx a (+ a old) (list stay)))
                 at)))))))
(lx-def 28 (lambda (lx a b c d e f)                                     ; madvise: DONTNEED drops a range; it is as it was mapped; REMOVE leaves zeroes in what is shared; WIPEONFORK, KEEPONFORK
  (unless (and (lx-range-p a b) (or (<= 0 c 4) (<= 8 c 25))) (lx-fail -22))
  (when (= c 9)
    (let ((end (+ a (lx-up b))))
      (loop while (< a end)
            do (let ((v (lx-find lx a)))
                 (cond ((null v) (lx-fail -12))
                       ((not (and (vma-node v) (vma-shared v))) (lx-fail -22))
                       ((not (logtest 2 (vma-prot v))) (lx-fail -13)))
                 (let* ((hi (min end (vma-hi v))) (e (lx-hole lx (vma-node v) (+ (vma-off v) (- a (vma-lo v))) (- hi a)))) (unless (zerop e) (lx-fail e)) (setq a hi))))))
  (when (and (<= 18 c 19) (plusp b))
    (let* ((end (+ a (lx-up b))) (l (lx-maps-in lx a end)))
      (when (null l) (lx-fail -12))
      (when (and (= c 18) (some (lambda (v) (or (vma-node v) (vma-shared v) (vma-src v))) l)) (lx-fail -22))
      (lx-cut lx a end (mapcar (lambda (v) (let ((p (lx-part v (max a (vma-lo v)) (min end (vma-hi v))))) (setf (vma-wipe p) (= c 18)) p)) l))))
  (when (or (= c 4) (= c 24))
    (let ((end (+ a (lx-up b)))) (do-maps (v lx a end) (lx-drop-pages lx v (max a (vma-lo v)) (min end (vma-hi v))))))      ; the mappings stay whole
  0))

(defvar *lx-ahead* 0 "What programs' clock is ahead of Modus's, in ns: an environment that was frozen had seen a later time.")
(defun lx-ns (lx) (+ *lx-ahead* (* (get-internal-real-time) (floor 1000000000 internal-time-units-per-second))))      ; no bignum: it is asked all the time
(defun lx-wall-p (clock) "Does CLOCK tell the time of day?  The coarse one, that of alarms and TAI do too." (member clock '(0 5 8 11)))
(lx-def 228 (lambda (lx a b c d e f)
  (multiple-value-bind (s ns) (floor (lx-ns lx) 1000000000)
    (if (lx-put lx b (lx-words (if (lx-wall-p a) (+ s (lx-start lx)) s) ns)) 0 -14))))
(lx-def 96 (lambda (lx a b c d e f)
  (multiple-value-bind (s ns) (floor (lx-ns lx) 1000000000) (if (lx-put lx a (lx-words (+ s (lx-start lx)) (floor ns 1000))) 0 -14))))
(lx-def 229 (lambda (lx a b c d e f) (unless (zerop b) (lx-put lx b (lx-words 0 1000000))) 0))
(lx-def 201 (lambda (lx a b c d e f)                                    ; time: OpenSSL looks at where it is stored
  (let ((s (lx-now lx))) (if (or (zerop a) (lx-put lx a (lx-words s))) s -14))))
(lx-def 63 (lambda (lx a b c d e f)                                     ; uname
  (let ((l nil))
    (dolist (w '("Linux" "space" "6.1.0" "modus" "x86_64" "")) (dotimes (i 65) (push (if (< i (length w)) (char-code (char w i)) 0) l)))
    (if (lx-put lx a (coerce (nreverse l) 'vector)) 0 -14))))
(lx-def 39 (lambda (lx a b c d e f) (lx-pid lx)))
(lx-def 186 (lambda (lx a b c d e f) (lxt-tid *lx-thread*)))
(lx-def 218 (lambda (lx a b c d e f) (setf (lxt-clear *lx-thread*) a) (lxt-tid *lx-thread*)))
(defun lx-parent-id (lx) (cond ((lx-parent lx) (lx-pid (lx-parent lx))) ((eq lx (lx-top lx)) 0) (t 1)))
(lx-def 110 (lambda (lx a b c d e f) (if (lx-parent lx) (lx-pid (lx-parent lx)) 1)))
(defun lx-become (lx new now set)
  "setuid and its kin: to be who one is, or, for root, someone else for good.  Only for a while is not to be had."
  (let ((new (logand new #xFFFFFFFF))) (cond ((member new (list now #xFFFFFFFF)) 0) ((zerop (lx-uid lx)) (funcall set new) 0) (t -1))))
(lx-def '(105 113 117) (lambda (lx a b c d e f) (let ((g (lx-set lx))) (lx-become lx a (lx-who lx) (lambda (n) (setf (lx-gid lx) g (lx-uid lx) n))))))
(lx-def '(106 114 119) (lambda (lx a b c d e f) (lx-become lx a (lx-set lx) (lambda (n) (setf (lx-gid lx) n)))))
(lx-def 115 (lambda (lx a b c d e f)                                    ; getgroups: the one
  (cond ((zerop (lx-int a)) 1) ((< (lx-int a) 1) -22) ((lx-put lx b (lx-words (cons 32 (lx-set lx)))) 1) (t -14))))
(lx-def '(102 107) (lambda (lx a b c d e f) (lx-who lx)))
(lx-def '(104 108) (lambda (lx a b c d e f) (lx-set lx)))
(defun lx-limit (lx what va)                                            ; stack, files, memory, else none
  (when (= what 7) (return-from lx-limit (if (or (zerop va) (lx-put lx va (lx-words (car (lx-most-files lx)) (cdr (lx-most-files lx))))) 0 -14)))
  (let ((n (case what (3 8388608) (t #xFFFFFFFFFFFFFFFF)))) (if (or (zerop va) (lx-put lx va (lx-words n n))) 0 -14)))
(lx-def 97 (lambda (lx a b c d e f) (lx-limit lx a b)))
(defun lx-set-limit (lx what va)
  "Only the number of files can be limited, and up to what it was: the others are taken as said."
  (if (/= what 7) 0
      (let ((soft (lx-r64 lx va)) (hard (lx-r64 lx (+ va 8))))
        (cond ((> soft hard) -22) ((> hard (cdr (lx-most-files lx))) -1) (t (setf (lx-most-files lx) (cons soft hard)) 0)))))
(lx-def 302 (lambda (lx a b c d e f)                                    ; prlimit
  (let ((r (lx-limit lx b d))) (if (or (< r 0) (zerop c)) r (lx-set-limit lx b c)))))
(lx-def 160 (lambda (lx a b c d e f) (lx-set-limit lx a b)))
(defun lx-uuid () (flet ((x (n) (random (ash 1 n)))) (format nil "~(~4,'0X~4,'0X-~4,'0X-4~3,'0X-~4,'0X-~4,'0X~4,'0X~4,'0X~)~%" (x 16) (x 16) (x 16) (x 12) (logior #x8000 (x 14)) (x 16) (x 16) (x 16))))
(defun lx-random (lx va n) (let* ((n (min n #x10000)) (v (make-array n))) (dotimes (i n) (setf (aref v i) (random 256)))
  (let ((h (sp-entropy n))) (if (lx-put lx va (or h v)) n -14))))
(lx-def 318 (lambda (lx a b c d e f) (lx-random lx a b)))
(lx-def 204 (lambda (lx a b c d e f) (lx-put lx c (lx-words 1)) 8))      ; one CPU
(lx-def 95 (lambda (lx a b c d e f) (prog1 (lx-umask lx) (setf (lx-umask lx) (logand a #o777)))))
(lx-ok 273)
(lx-def 324 (lambda (lx a b c d e f) (cond ((zerop a) #x7F) ((or (logtest a (- a 1)) (> a 64)) -22) (t 0))))             ; membarrier: with one CPU, who runs next has seen all
(lx-def 157 (lambda (lx a b c d e f)                                    ; prctl
  (case a (1 (if (<= 0 b 64) (progn (setf (lx-orphan lx) b) 0) -22)) (2 (if (lx-put lx b (lx-words (cons 32 (lx-orphan lx)))) 0 -14))
        ((4 15 38) 0) (3 1) (t -22))))                                  ; dumpable or not, a name, no new privileges; is it dumpable
(lx-def 125 (lambda (lx a b c d e f)                                    ; capget: nobody has any
  (let* ((v (lx-r32 lx a)) (n (case v (#x19980330 1) ((#x20071026 #x20080522) 2) (t nil))))
    (cond ((null n) (lx-put lx a (lx-words (cons 32 #x20080522))) (if (zerop b) 0 -22))
          ((zerop b) 0) ((lx-put lx b (make-array (* 12 n) :element-type '(unsigned-byte 8) :initial-element 0)) 0) (t -14)))))
(lx-def 126 (lambda (lx a b c d e f)                                    ; capset: nor gets one
  (let* ((n (case (lx-r32 lx a) (#x19980330 1) ((#x20071026 #x20080522) 2) (t (lx-fail -22)))) (v (or (lx-get lx b (* 12 n)) (lx-fail -14)))) (if (every #'zerop v) 0 -1))))
(defconstant +lx-namespaces+ #x7E020000 "Clone's flags for what only an administrator may have, on a Linux where users have none: programs know that answer.")
(lx-def 272 (lambda (lx a b c d e f)                                    ; unshare
  (cond ((logtest a (logior #x80 +lx-namespaces+)) -1) ((cdr (lx-threads lx)) -38) (t 0))))
(lx-def 122 (lambda (lx a b c d e f) (lx-who lx)))
(lx-def 123 (lambda (lx a b c d e f) (lx-set lx)))               ; setfsuid, setfsgid: who it was, whatever was asked
(lx-def 221 (lambda (lx a b c d e f) (if (lx-fd lx a) 0 -9)))           ; fadvise64: heard
(lx-def 158 (lambda (lx a b c d e f) (if (>= b +sp-end+) -1 (case a (#x1002 (list :set :fs b)) (#x1001 (list :set :gs b)) (t -22)))))
(lx-def '(40 326 328 334 435) (lambda (lx a b c d e f) -38))            ; sendfile, copy_file_range, pwritev2, rseq, clone3: known, and not here
(lx-def 24 (lambda (lx a b c d e f) (setf (sp-reg (lxt-context *lx-thread*) :rax) 0) (list :next)))  ; yield

;;; ---- waiting ----
;;; A syscall that must wait gives (:WAIT what until late); LX-NEXT-THREAD asks again, in turn.  When
;;; every thread waits for good and there is no connection to hear from, the program ends as :STUCK.

(defun lx-in (lx va scale)
  "The time in ns that lies as far ahead as the timespec at VA says, or NIL."
  (if (zerop va) nil (+ (lx-ns lx) (* 1000000000 (lx-r64 lx va)) (* scale (lx-r64 lx (+ va 8))))))
(defun lx-in-ms (lx ms) (let ((ms (lx-int ms))) (if (< ms 0) nil (+ (lx-ns lx) (* 1000000 ms)))))
(lx-def '(35) (lambda (lx a b c d e f) (when (zerop a) (lx-fail -14)) (list :wait '(:sleep) (lx-in lx a 1) 0)))
(lx-def 230 (lambda (lx a b c d e f)                                    ; clock_nanosleep; flag 1: until
  (when (zerop c) (lx-fail -14))
  (list :wait '(:sleep) (if (logtest b 1) (- (lx-in lx c 1) (lx-ns lx) (if (lx-wall-p a) (* 1000000000 (lx-start lx)) 0)) (lx-in lx c 1)) 0)))
(lx-def 34 (lambda (lx a b c d e f) (list :wait '(:sleep) nil 0)))      ; pause

(defun lx-futex-key (lx va)
  "What a futex at VA is known by: its address, or in memory that processes share where that really is."
  (let ((w (if (< va +sp-end+) (or (sp-seen (lx-space lx) va) 0) 0))) (if (logtest #x400 w) (- 0 (sp-page-of w) (logand va 4095)) va)))
(defun lx-sleepers (lx key &optional (kind :futex))
  "Threads that sleep on the futex KEY."
  (remove-if-not (lambda (th) (let ((w (lxt-wait th))) (and (consp w) (eq (car w) kind) (= (second w) key)))) (if (< key 0) (lx-queue (lx-top lx)) (lx-threads lx))))
(defun lx-futex-wake (lx va n bits)
  (let ((woken 0))
    (dolist (th (lx-sleepers lx (lx-futex-key lx va)) woken)
      (when (>= woken n) (return woken))
      (when (logtest bits (third (lxt-wait th))) (lx-answer th 0) (setq woken (+ woken 1))))))
(defun lx-requeue (lx va n to)
  (let ((k 0) (to (progn (lx-touch lx to nil) (lx-futex-key lx to))))
    (dolist (th (lx-sleepers lx (lx-futex-key lx va)) k)
      (when (< k n) (setf (lxt-wait th) (list :futex to (third (lxt-wait th)))) (setq k (+ k 1))))))
(defun lx-r32 (lx va) (let ((p (lx-at-once lx va 4))) (if p (sp-get32 p) (lx-r32-slow lx va))))
(defun lx-r32-slow (lx va) (let ((v (or (lx-get lx va 4) (lx-fail -14)))) (logior (aref v 0) (ash (aref v 1) 8) (ash (aref v 2) 16) (ash (aref v 3) 24))))
(defun lx-lend (lx va v try until)
  "A futex that is a lock, V its word: its owner's number, and the highest bit when others wait.  Who lets it go gives it to the next."
  (let* ((me (lxt-tid *lx-thread*)) (owner (logand v #x3FFFFFFF)))
    (flet ((put (v) (or (lx-put lx va (lx-words32 v)) (lx-fail -14))))
      (cond ((= owner 0) (put (logior me (logand v #x40000000))) 0)
            ((= owner me) -35) (try -11)
            ((notany (lambda (p) (and (not (lx-dead p)) (find owner (lx-threads p) :key #'lxt-tid))) (lx-all (lx-top lx))) -3)
            (t (put (logior v #x80000000)) (list :wait (list :lock (lx-futex-key lx va)) until -110))))))
(defun lx-lend-on (lx va v)
  (if (/= (logand v #x3FFFFFFF) (lxt-tid *lx-thread*)) -1
      (let* ((l (lx-sleepers lx (lx-futex-key lx va) :lock)) (next (car l)))
        (or (lx-put lx va (lx-words32 (if next (logior (lxt-tid next) (if (cdr l) #x80000000 0)) 0))) (lx-fail -14))
        (when next (lx-answer next 0))
        0)))
(defun lx-words32 (v) (let ((b (make-array 4 :element-type '(unsigned-byte 8)))) (dotimes (i 4 b) (setf (aref b i) (logand 255 (ash v (* -8 i)))))))
(lx-def 202 (lambda (lx a b c d e f)
  (let ((op (logand b 127)) (v (lx-r32 lx a)) (c (logand c #xFFFFFFFF)))
    (cond ((null v) -14)
          ((member op '(0 9))
           (if (/= v c) -11
               (list :wait (list :futex (lx-futex-key lx a) (if (= op 9) (logand f #xFFFFFFFF) #xFFFFFFFF))
                     (cond ((zerop d) nil) ((= op 0) (lx-in lx d 1))
                           (t (- (lx-in lx d 1) (lx-ns lx) (if (logtest b 256) (* 1000000000 (lx-start lx)) 0))))
                     -110)))
          ((= op 1) (lx-futex-wake lx a c #xFFFFFFFF))
          ((= op 10) (lx-futex-wake lx a c (logand f #xFFFFFFFF)))
          ((member op '(6 8 13))                                           ; until a time of the wall clock; 13: of the other, unless told so
           (lx-lend lx a v (= op 8) (if (zerop d) nil (- (lx-in lx d 1) (lx-ns lx) (if (or (= op 6) (logtest b 256)) (* 1000000000 (lx-start lx)) 0)))))
          ((= op 7) (lx-lend-on lx a v))
          ((and (= op 4) (/= v (logand f #xFFFFFFFF))) -11)
          ((member op '(3 4)) (let ((n (lx-futex-wake lx a c #xFFFFFFFF))) (+ n (lx-requeue lx a d e))))
          (t -38)))))

(defvar *lx-nested* 0 "How many epolls deep LX-READY is.")
(defun lx-ready (f)
  "What F is ready for: 1 to read, 4 to write, 16 its other end is gone, #x2000 half of it."
  (case (lxf-kind f)
    ((:file :null :zero :random) 5) (:out 4) (:tty (let ((m (lxy-master (lxf-tty f)))) (logior (if (lxf-data (lxf-link f)) 1 0) (if (lxf-eof (lxf-link f)) 29 0) (if (and m (lx-full-p m)) 0 4))))
    (:ptm (logior (if (lxf-data f) 1 0) (if (lxf-eof f) 16 0) (if (lx-full-p (lxy-file (lxf-tty f))) 0 4)))
    (:pidfd (if (lx-dead (lxf-data f)) 1 0))
    (:pipe-w (cond ((lxf-eof (lxf-link f)) 12) ((not (lx-full-p (lxf-link f))) 4) (t 0)))
    (:event (if (zerop (lxf-data f)) 4 5)) (:inotify (if (lxf-data f) 1 0))
    (:pipe-r (logior (if (lxf-data f) 1 0) (if (lxf-eof f) 16 0)))
    (:fifo (let ((q (lxf-link f)))                                      ; POS: the writers there had been when it was opened
             (logior (if (lxf-reads-p f) (logior (if (lxf-data q) 1 0) (if (and (lxf-eof q) (/= (lxf-pos f) (lxf-pos q))) 16 0)) 0)
                     (if (lxf-writes-p f) (cond ((lxf-gone q) 12) ((lx-full-p q) 0) (t 4)) 0))))
    (:timer (if (zerop (lx-rung nil f)) 0 1))
    (:epoll (if (and (< *lx-nested* 5) (let ((*lx-nested* (+ 1 *lx-nested*))) (some (lambda (w) (and (/= (third w) #x40000000) (logtest (lx-ready (second w)) (logior (logand (third w) #xFFFF) 24)))) (lxf-data f)))) 1 0))
    (:sock (let ((o (lxf-other f)))
             (cond ((lxf-room f) (if (lxf-queue f) 1 0))
                   ((and (null (lxf-link f)) (not (lxf-busy f)) (not (lxf-dgram f))) (logior 20 (if (plusp (lxf-err f)) 8 0)))
                   (t (logior (if (or (lxf-data f) (lxf-eof f)) 1 0) (if (plusp (lxf-err f)) 12 0) (if (lxf-eof f) #x2000 0)
                              (cond ((lxf-busy f) 0) ((and o (not (lxf-gone o)) (lx-full-p o)) 0) (t 4))
                              (if (and o (lxf-eof f) (or (lxf-shut f) (and (lxf-gone o) (= 1 (lxf-family f))))) 16 0))))))
    (t (let ((fn (lx-drive f :ready))) (if fn (funcall fn f) 0)))))
(lx-def '(213 291) (lambda (lx a b c d e f) (lx-new-fd lx (make-lxfile :path "anon_inode:[eventpoll]" :kind :epoll) (logtest a #x80000))))
(defun lx-odd-p (flags known) "FLAGS has some that Linux does not know, which programs ask about." (logtest (logand flags #xFFFFFFFF) (lognot known)))
(lx-def 290 (lambda (lx a b c d e f)                                    ; eventfd2; flag 1: a semaphore
  (if (lx-odd-p b #x80801) -22
      (lx-new-fd lx (make-lxfile :path "anon_inode:[eventfd]" :kind :event :data (logand a #xFFFFFFFF) :pass (logtest b 1) :flags (logand b #x800)) (logtest b #x80000)))))
(lx-def 284 (lambda (lx a b c d e f) (funcall (gethash 290 *lx-calls*) lx a 0 c d e f)))
(lx-def 233 (lambda (lx a b c d e f)                                    ; epoll_ctl: 1 add, 2 delete, 3 modify
  (setq c (logand c #xFFFFFFFF))
  (let* ((ep (lx-fd lx a)) (x (lx-fd lx c)) (old (and ep (eq (lxf-kind ep) :epoll) (find c (lxf-data ep) :key #'car))))
    (when (and old x (not (eq x (second old)))) (setf (lxf-data ep) (remove old (lxf-data ep))) (setq old nil))      ; one that was closed
    (cond ((or (null ep) (null x)) -9) ((not (eq (lxf-kind ep) :epoll)) -22) ((member (lxf-kind x) '(:file :dir :null)) -1)
          ((and (= b 1) old) -17) ((and (/= b 1) (null old)) -2)
          (t (setf (lxf-data ep) (remove old (lxf-data ep)))
             (if (= b 2) (unless (find x (lxf-data ep) :key #'second) (setf (lxf-epolls x) (remove ep (lxf-epolls x)))) (pushnew ep (lxf-epolls x)))
             (lx-herald ep)
             (unless (= b 2) (setf (lxf-data ep) (append (lxf-data ep) (list (list c x (lx-r32 lx d) (lx-r64 lx (+ d 4)) -1)))))
             0)))))
(defun lx-gen (x) (case (lxf-kind x) ((:tty :fifo) (lxf-gen (lxf-link x))) (:timer (+ (lxf-gen x) (min 1 (lx-rung nil x)))) (t (lxf-gen x))))
(defun lx-epoll (lx ep va max)
  "Put what EP's watches, (fd file events datum gen), are ready for at VA, what came first first, as programs expect:
how many, or NIL for none."
  (let ((n 0) (found nil))
    (dolist (w (lxf-data ep))
      (let* ((x (second w)) (ev (third w)) (r (logand (lx-ready x) (logior ev 24))) (r (if (and (/= r 0) (eq x (lx-fd lx (car w)))) r 0)))
        (when (not (or (zerop r) (= ev #x40000000) (and (logtest ev #x80000000) (= (fifth w) (lx-gen x)))))
          (push (list (if (eq (lxf-kind x) :timer) 0 (lx-gen x)) w r) found))))
    (setq found (nreverse found))
    (dolist (m (if (cdr found) (stable-sort found #'< :key #'car) found) (if (zerop n) nil n))
      (when (< n max)
        (let ((w (second m)))
          (lx-put lx (+ va (* 12 n)) (lx-words (cons 32 (third m)) (fourth w)))
          (setf (fifth w) (lx-gen (second w))) (when (logtest (third w) #x40000000) (setf (third w) #x40000000))      ; once, and no more
          (setq n (+ n 1)))))))
(defun lx-epoll-wait (lx a b c until)
  (lx-with ep (or (lx-epoll lx ep b c) (list :wait (lambda () (lx-epoll lx ep b c)) until 0 (list ep)))))
(lx-def '(232 281) (lambda (lx a b c d e f) (lx-with-kind :epoll -22 x (lx-epoll-wait lx a b c (lx-in-ms lx d)))))
(lx-def 441 (lambda (lx a b c d e f) (lx-epoll-wait lx a b c (lx-in lx d 1))))
(defun lx-poll (lx va k)
  (when (> k 1024) (lx-fail -22))
  (let ((n 0))
    (dotimes (i k (if (zerop n) nil n))
      (let* ((p (+ va (* 8 i))) (v (or (lx-get lx p 8) (lx-fail -14))) (fd (lx-int (lx-r32 lx p))) (x (and (>= fd 0) (lx-fd lx fd)))
             (r (cond ((< fd 0) 0) (x (logand (lx-ready x) (logior 24 (aref v 4) (ash (aref v 5) 8)))) (t 32))))
        (lx-put lx (+ p 6) (vector (logand r 255) (ash r -8)))
        (unless (zerop r) (setq n (+ n 1)))))))
(lx-def 7 (lambda (lx a b c d e f) (or (lx-poll lx a b) (list :wait (lambda () (lx-poll lx a b)) (lx-in-ms lx c) 0))))
(lx-def 271 (lambda (lx a b c d e f) (or (lx-poll lx a b) (list :wait (lambda () (lx-poll lx a b)) (lx-in lx c 1) 0))))
;;; select: a set is a bit for each file, in 64-bit words.  The answer goes over the question, also when time is up, so
;;; that end is seen here; the scheduler's own, a little later, only wakes us for it.
(defun lx-select (lx k sets until)
  "What of the files below K in SETS (addresses, to read, to write, in trouble; 0 for none) is ready, put there: how many, or NIL."
  (let* ((n 0) (words (ceiling k 64)) (out (mapcar (lambda (va) (and (plusp va) (make-array words :initial-element 0))) sets)))
    (loop for va in sets for o in out for want in '(#x2019 12 2)       ; an end that is gone can be read; an error is both
          when o do (dotimes (w words)
                      (let ((bits (lx-r64 lx (+ va (* 8 w)))))
                        (loop for i from (* 64 w) below (min k (* 64 (+ w 1)))
                              when (logbitp (logand i 63) bits)
                                do (let ((x (or (lx-fd lx i) (lx-fail -9))))
                                     (when (logtest want (lx-ready x)) (setq n (+ n 1)) (setf (aref o w) (logior (aref o w) (ash 1 (logand i 63))))))))))
    (when (or (plusp n) (and until (>= (lx-ns lx) until)))
      (loop for va in sets for o in out when o do (dotimes (w words) (unless (lx-put lx (+ va (* 8 w)) (lx-words (aref o w))) (lx-fail -14))))
      n)))
(defun lx-select-on (lx k sets until)
  (let ((k (lx-int k)))
    (when (< k 0) (lx-fail -22))
    (let ((k (min k 1024))) (or (lx-select lx k sets until) (list :wait (lambda () (lx-select lx k sets until)) (and until (+ until 100000)) 0)))))
(lx-def 23 (lambda (lx a b c d e f) (lx-select-on lx a (list b c d) (lx-in lx e 1000))))        ; a timeval: microseconds
(lx-def 270 (lambda (lx a b c d e f) (lx-select-on lx a (list b c d) (lx-in lx e 1))))          ; pselect6
(lx-def 22 (lambda (lx a b c d e f) (funcall (gethash 293 *lx-calls*) lx a 0 c d e f)))
(lx-def 293 (lambda (lx a b c d e f)                                    ; pipe2
  (let* ((nb (logand b #x800)) (ce (logtest b #x80000)) (r (make-lxfile :path "pipe:[1]" :kind :pipe-r :flags nb)) (w (make-lxfile :path "pipe:[1]" :kind :pipe-w :link r :flags (logior 1 nb))))
    (lx-put lx a (lx-words (cons 32 (lx-new-fd lx r ce)) (cons 32 (lx-new-fd lx w ce)))) 0)))
(lx-def 253 (lambda (lx a b c d e f) (funcall (gethash 294 *lx-calls*) lx 0 b c d e f)))
(lx-def 294 (lambda (lx a b c d e f)                                    ; inotify_init1
  (let ((x (make-lxfile :path "anon_inode:inotify" :kind :inotify :flags (logand a #x800)))) (push x (lx-watchers (lx-top lx))) (lx-new-fd lx x (logtest a #x80000)))))
(lx-def 254 (lambda (lx a b c d e f)                                    ; inotify_add_watch
  (lx-with-kind :inotify -22 x
    (let* ((n (lx-lookup lx (lx-path lx -100 b) (not (logtest c #x2000000)))) (w (find n (lxf-link x) :key #'second)))
      (cond ((null n) -2) ((and (logtest c #x1000000) (not (eq (lxn-kind n) :dir))) -20)
            (w (setf (third w) c) (first w))
            (t (setf (lxf-pos x) (+ 1 (lxf-pos x))) (push (list (lxf-pos x) n c) (lxf-link x)) (lxf-pos x)))))))
(lx-def 255 (lambda (lx a b c d e f)                                    ; inotify_rm_watch
  (lx-with-kind :inotify -22 x (let ((w (assoc b (lxf-link x)))) (if w (progn (setf (lxf-link x) (remove w (lxf-link x))) (lx-event x b #x8000 0 nil) 0) -22)))))

;;; ---- timers that are files ----

(defun lx-rung (lx f)
  "How often F, set to (when interval), went off since it was read."
  (let ((d (lxf-data f)) (now (lx-ns lx)))
    (cond ((or (null d) (< now (first d))) 0) ((zerop (second d)) 1) (t (+ 1 (floor (- now (first d)) (second d)))))))
(defun lx-wind (lx f)
  "F was read."
  (let ((d (lxf-data f)))
    (setf (lxf-gen f) (+ (lxf-gen f) (lx-rung lx f))
          (lxf-data f) (if (zerop (second d)) nil (list (+ (first d) (* (second d) (lx-rung lx f))) (second d))))))
(defun lx-put-timer (lx f va)
  (let* ((d (lxf-data f)) (left (if d (max 1 (- (first d) (lx-ns lx))) 0)) (every (if d (second d) 0)))
    (or (zerop va) (lx-put lx va (lx-words (floor every 1000000000) (mod every 1000000000) (floor left 1000000000) (mod left 1000000000))))))
(lx-def 283 (lambda (lx a b c d e f) (lx-new-fd lx (make-lxfile :path "anon_inode:[timerfd]" :kind :timer :pos (if (lx-wall-p a) (* 1000000000 (lx-start lx)) 0) :flags (logand b #x800)) (logtest b #x80000))))
(lx-def 286 (lambda (lx a b c d e f)                                    ; timerfd_settime
  (lx-with x
    (cond ((not (eq (lxf-kind x) :timer)) -22) ((not (lx-put-timer lx x d)) -14)
          (t (flet ((ns (p) (+ (* 1000000000 (lx-r64 lx p)) (lx-r64 lx (+ p 8)))))
               (let ((every (ns c)) (at (ns (+ c 16))))
                 (setf (lxf-gen x) (+ 1 (lxf-gen x))
                       (lxf-data x) (if (zerop at) nil (list (if (logtest b 1) (max 0 (- at (lxf-pos x))) (+ at (lx-ns lx))) every)))
                 (when (lxf-data x) (lx-outer lx x)) (lx-herald x)
                 0)))))))
(lx-def 287 (lambda (lx a b c d e f) (lx-with x (cond ((not (eq (lxf-kind x) :timer)) -22) ((lx-put-timer lx x b) 0) (t -14)))))

(defun lx-alarm-left (lx) (let ((a (lx-alarm lx))) (if a (max 1000 (- (first a) (lx-ns lx))) 0)))
(lx-def 37 (lambda (lx a b c d e f)                                     ; alarm, in seconds
  (prog1 (ceiling (lx-alarm-left lx) 1000000000) (let ((n (logand a #xFFFFFFFF))) (setf (lx-alarm lx) (if (zerop n) nil (list (+ (lx-ns lx) (* n 1000000000)) 0)))))))
(defun lx-put-alarm (lx va)
  (or (zerop va)
      (let ((left (floor (lx-alarm-left lx) 1000)) (every (if (lx-alarm lx) (floor (second (lx-alarm lx)) 1000) 0)))
        (lx-put lx va (lx-words (floor every 1000000) (mod every 1000000) (floor left 1000000) (mod left 1000000))))))
(lx-def 36 (lambda (lx a b c d e f) (cond ((/= a 0) (if (or (zerop b) (lx-put lx b (lx-words 0 0 0 0))) 0 -14)) ((lx-put-alarm lx b) 0) (t -14))))
(lx-def 38 (lambda (lx a b c d e f)                                     ; setitimer; the clocks of CPU time do not run
  (cond ((/= a 0) (if (or (zerop c) (lx-put lx c (lx-words 0 0 0 0))) 0 -14)) ((not (lx-put-alarm lx c)) -14)
        (t (flet ((ns (p) (* 1000 (+ (* 1000000 (lx-r64 lx p)) (lx-r64 lx (+ p 8))))))
             (let ((at (ns (+ b 16)))) (setf (lx-alarm lx) (if (zerop at) nil (list (+ at (lx-ns lx)) (ns b)))) 0))))))

;;; ---- sockets ----
;;; The other end of a connection is a function of (file what message), the file's LINK.  It is told
;;; :SEND (how many it took, or an error), :POLL (true if it may yet hear something from outside)
;;; and :CLOSE, and answers with LX-GIVE and LX-HANG-UP.  A message is bytes, or (files bytes from
;;; sender) where there is more to it: from sockets that keep messages apart, or with open files.
;;; Between programs in here the function is LX-PAIR-END's.  For addresses outside, and those in here
;;; where none of the programs listens, NET is asked: a function of (file ip port), IP four bytes, that
;;; gives NIL, nobody is there, or the function for the other end.

(defun lx-said (m) (if (consp m) (second m) m))
(defun lx-apart-p (x) "X keeps messages apart." (or (lxf-dgram x) (= 5 (lxf-type x))))
(defun lx-me (lx) (list (lx-pid lx) (lx-who lx) (lx-set lx)))
(defun lx-inet (v)
  "(ip port) of a sockaddr's bytes, or NIL when it is not one of the Internet's."
  (let ((n (length v)) (port (if (> (length v) 3) (logior (ash (aref v 2) 8) (aref v 3)) 0)))
    (case (if (> n 1) (aref v 0) 0)
      (2 (and (>= n 8) (list (coerce (subseq v 4 8) 'list) port)))
      (10 (and (>= n 24) (list (cond ((and (= 1 (aref v 23)) (every #'zerop (subseq v 8 23))) (list 127 0 0 1)) (t (coerce (subseq v 20 24) 'list))) port))))))
(defun lx-sockaddr (family ip port)
  "The other way."
  (let ((v (make-array (if (= family 10) 28 16) :initial-element 0)))
    (setf (aref v 0) family (aref v 2) (ash port -8) (aref v 3) (logand 255 port))
    (cond ((= family 2) (replace v ip :start1 4))
          ((equal ip '(127 0 0 1)) (setf (aref v 23) 1))
          ((not (equal ip '(0 0 0 0))) (setf (aref v 18) 255 (aref v 19) 255) (replace v ip :start1 20)))
    v))
(defun lx-put-name (lx v va lenp)
  "The name V to VA, where the word at LENP says there is room, and will say how much there was to put."
  (unless (or (zerop va) (zerop lenp))
    (let ((room (lx-r32 lx lenp))) (lx-put lx va (subseq v 0 (min room (length v)))) (lx-put lx lenp (lx-words (cons 32 (length v)))))))
(defun lx-name-of (x v)
  "V, a name of X's or its other end's; what X says when there is none."
  (or v (if (= 1 (lxf-family x)) (vector 1 0) (lx-sockaddr (lxf-family x) '(0 0 0 0) 0))))
(defun lx-peer-name (x) (cond ((lxf-remote x)) ((lxf-peer x) (lx-sockaddr (lxf-family x) (first (lxf-peer x)) (second (lxf-peer x))))))
(defun lx-unix-name (lx v)
  "What a Unix sockaddr's bytes name: a path, or (name) where it is not one of the file system's; NIL for none."
  (cond ((< (length v) 3) nil)
        ((zerop (aref v 2)) (list (map 'string #'code-char (subseq v 3))))
        (t (let ((p (map 'string #'code-char (subseq v 2 (or (position 0 v :start 2) (length v)))))) (if (char= (char p 0) #\/) p (concatenate 'string (lx-cwd lx) "/" p))))))
(defun lx-named (lx key) (cdr (assoc key (lx-names (lx-top lx)) :test #'equal)))
(defun lx-take-name (lx x key v) (push (cons key x) (lx-names (lx-top lx))) (setf (lxf-local x) v) 0)
(defun lx-port-key (x port) (list (if (lxf-dgram x) :udp :tcp) port))
(defun lx-new-port (lx x)
  (let ((top (lx-top lx)))
    (loop (setf (lx-ports top) (if (= (lx-ports top) 65535) 40001 (+ 1 (lx-ports top)))) (unless (lx-named lx (lx-port-key x (lx-ports top))) (return (lx-ports top))))))
(defun lx-name-self (lx x)
  "X, of the Internet's, says something: it needs a name."
  (unless (or (lxf-local x) (= 1 (lxf-family x)))
    (let ((port (lx-new-port lx x)) (ip (if (or (null (lxf-peer x)) (= 127 (first (first (lxf-peer x))))) '(127 0 0 1) '(10 0 2 15))))
      (if (lxf-dgram x) (lx-take-name lx x (lx-port-key x port) (lx-sockaddr (lxf-family x) ip port)) (setf (lxf-local x) (lx-sockaddr (lxf-family x) ip port))))))
(defun lx-whom (lx x v)
  "The socket in here that V names for X; an error; or NIL, it is one of outside."
  (cond ((< (length v) 2) -22)
        ((/= (aref v 0) (lxf-family x)) -22)
        ((= 1 (aref v 0))
         (let* ((key (lx-unix-name lx v)) (n (if (stringp key) (lx-lookup lx key) key)))
           (cond ((null key) -22) ((null n) -2) (t (let ((l (lx-named lx n))) (if (and l (or (stringp key) (= (lxf-type l) (lxf-type x)))) l -111))))))
        (t (let ((to (lx-inet v))) (cond ((null to) -22) ((member (first (first to)) '(0 127)) (lx-named lx (lx-port-key x (second to)))))))))

(defun lx-pair-end (other) (list 'lx-pair-say other))
(defun lx-pair-say (f what m other)
  (case what
    (:send (cond ((and (lxf-gone other) (lxf-dgram f)) -111) ((or (lxf-gone other) (lxf-shut f)) -32) ((lx-full-p other) -11)
                 (t (lx-give other m) (length (lx-said m)))))
    (:close (unless (or (lxf-dgram f) (lxf-eof other)) (lx-hang-up other)) nil)))
(defun lx-wed (x y) (setf (lxf-link x) (lx-pair-end y) (lxf-link y) (lx-pair-end x) (lxf-other x) y (lxf-other y) x))
(defun lx-connect (lx x to)
  "X to TO, (ip port), which is not in here."
  (let ((other (and to (lx-net lx) (funcall (lx-net lx) x (first to) (second to)))))
    (cond ((null to) -2) ((null other) -111) (t (setf (lxf-link x) other (lxf-peer x) to) (lx-outer lx x) (lx-news x) (lx-name-self lx x) 0))))
(defun lx-meet (lx x l)
  "X to L, which may listen: 0, or an error; -11, too many wait already."
  (cond ((lxf-link x) -106) ((/= (lxf-type x) (lxf-type l)) -91) ((null (lxf-room l)) -111)
        ((> (length (lxf-queue l)) (lxf-room l)) -11)
        (t (lx-name-self lx x)
           (let* ((in (and (/= 1 (lxf-family l)) (second (lx-inet (lxf-local l)))))
                  (mine (if in (lx-sockaddr (lxf-family l) '(127 0 0 1) (second (lx-inet (lxf-local x)))) (lxf-local x)))
                  (y (make-lxfile :path "socket:[4]" :kind :sock :family (lxf-family l) :type (lxf-type l) :flags 2 :cred (lx-me lx) :pass (lxf-pass l)
                                  :local (if in (lx-sockaddr (lxf-family l) '(127 0 0 1) in) (lxf-local l)) :remote mine)))
             (lx-wed x y)
             (setf (lxf-remote x) (if in (lx-sockaddr (lxf-family x) '(127 0 0 1) in) (lxf-local l)) (lxf-cred x) (lxf-cred l)
                   (lxf-queue l) (append (lxf-queue l) (list y)))
             (lx-news x) (lx-news l)
             0))))

(defun lx-gather (lx pieces)
  "The bytes of PIECES, or NIL."
  (let ((n 0) (at 0) (l nil))
    (dolist (p pieces) (let ((k (min (cdr p) (- +lx-much+ n)))) (when (> k 0) (push (cons (car p) k) l) (setq n (+ n k)))))
    (setq pieces (nreverse l))
    (let ((v (make-array n :element-type '(unsigned-byte 8))))
      (dolist (p pieces v) (unless (lx-get-into lx (car p) v at (cdr p)) (return nil)) (setq at (+ at (cdr p)))))))
(defun lx-scatter (lx pieces at b n)
  "The first N of B into PIECES from their byte AT on: whether they could be."
  (let ((k 0))
    (dolist (p pieces t)
      (when (>= k n) (return t))
      (if (>= at (cdr p)) (setq at (- at (cdr p)))
          (let ((m (min (- n k) (- (cdr p) at))))
            (unless (lx-put lx (+ (car p) at) b k m) (return nil))
            (setq k (+ k m) at 0))))))
(defun lx-say (lx x pieces to files)
  "PIECES, and open FILES, from the socket X to its other end, or to TO, a sockaddr's bytes."
  (let ((b (lx-gather lx pieces)) (whom (and to (not (and (lxf-link x) (null (lxf-other x)))) (lxf-dgram x) (lx-whom lx x to))))
    (when (and (lx-apart-p x) (> (let ((n 0)) (dolist (p pieces n) (setq n (+ n (cdr p))))) 212960)) (return-from lx-say -90))
    (flet ((mail (y) (list files b (lxf-local x) (lx-me lx))) (sent (r) (when (and files (>= r 0)) (setf (lx-flying (lx-top lx)) (append files (lx-flying (lx-top lx))))) r))
      (cond ((null b) -14) ((integerp whom) whom)
            (whom (lx-name-self lx x) (if (lx-full-p whom) -11 (progn (lx-give whom (mail whom)) (sent (length b)))))
            ((lxf-shut x) -32)
            ((lxf-other x) (sent (lx-do (lxf-link x) x :send (if (or files (lx-apart-p x)) (mail (lxf-other x)) b))))
            ((and (null (lxf-link x)) to (lxf-dgram x)) (let ((r (lx-connect lx x (lx-inet to)))) (if (zerop r) (lx-do (lxf-link x) x :send b) r)))
            ((null (lxf-link x)) (cond ((= 1 (lxf-family x)) -107) ((lxf-dgram x) -89) (t -32)))
            ((lxf-busy x) -11)
            (files (setf (lx-flying (lx-top lx)) (append files (lx-flying (lx-top lx))))        ; before it can let them go
                   (let ((r (lx-do (lxf-link x) x :send (mail nil)))) (when (< r 0) (lx-landed lx files)) r))
            (t (lx-do (lxf-link x) x :send b))))))
(defun lx-hear-message (lx x pieces flags)
  "What came for X, into PIECES: how many bytes or an error, the message if there was more to it, and
   whether some of it had no room.  FLAGS: 2, leave it there; #x20, say how long it was; #x100, wait for all."
  (let* ((d (lxf-data x)) (peek (logtest flags 2)) (had (length d)) (full (lx-full-p x)) (room 0))
    (dolist (p pieces) (setq room (+ room (cdr p))))
    (flet ((took (rest) (unless peek (setf (lxf-data x) rest) (when (and full (lxf-other x)) (lx-news (lxf-other x))))))
      (cond ((and (null d) (plusp (lxf-err x))) (prog1 (- (lxf-err x)) (setf (lxf-err x) 0)))
            ((null d) (cond ((lxf-eof x) 0) ((or (lxf-link x) (lxf-dgram x) (lxf-busy x)) -11) ((= 1 (lxf-family x)) -22) (t -107)))
            ((lx-apart-p x)
             (let* ((m (car d)) (b (lx-said m)) (k (min room (length b))))
               (cond ((not (lx-scatter lx pieces 0 b k)) -14)
                     (t (took (cdr d)) (values (if (logtest flags #x20) (length b) k) m (< k (length b)))))))
            ((and (logtest flags #x100) (not (lxf-eof x)) (not full) (notany #'consp d) (< (let ((n 0)) (dolist (b d n) (setq n (+ n (length b))))) room)) -11)
            (t (let ((done 0) (with nil))
                 (loop
                   (when (or (null d) (>= done room) (and (> done 0) (consp (car d)))) (return))
                   (let* ((m (car d)) (b (lx-said m)) (k (min (length b) (- room done))))
                     (unless (lx-scatter lx pieces done b k) (return-from lx-hear-message -14))
                     (setq done (+ done k) d (if (< k (length b)) (cons (subseq b k) (cdr d)) (cdr d)))
                     (when (consp m) (setq with m) (return))))
                 (took d)
                 (values done with nil)))))))
(defun lx-hear (lx x pieces flags &optional (va 0) (lenp 0))
  "The same where nobody asks for files; the sender's name goes to VA."
  (multiple-value-bind (r m) (lx-hear-message lx x pieces flags)
    (when (and (consp m) (not (logtest flags 2))) (lx-release lx (first m)))
    (when (and (>= r 0) (not (zerop va)))
      (cond ((not (lxf-dgram x)) (unless (zerop lenp) (lx-put lx lenp (lx-words (cons 32 0)))))
            ((consp m) (if (third m) (lx-put-name lx (third m) va lenp) (lx-put lx lenp (lx-words (cons 32 0)))))
            (t (lx-put-name lx (lx-name-of x (lx-peer-name x)) va lenp))))
    r))
(defun lx-hear-all (lx x h flags)
  "recvmsg: H is where the header is."
  (multiple-value-bind (r m cut) (lx-hear-message lx x (lx-iovs lx (lx-r64 lx (+ h 16)) (lx-r64 lx (+ h 24))) flags)
    (when (>= r 0)
      (let* ((files (and (consp m) (not (logtest flags 2)) (first m))) (va (lx-r64 lx (+ h 32))) (room (if (zerop va) 0 (lx-r64 lx (+ h 40)))) (o 0) (n (length files))
             (k (if (>= (- room (if (lxf-pass x) 32 0)) 20) (min n (floor (- room (if (lxf-pass x) 32 0) 16) 4) (- (lx-fd-most lx) (lx-fd-count lx))) 0)) (fl (logior (if cut #x20 0) (if (< k n) 8 0))) (name (lx-r64 lx h)))
        (when (and (lxf-pass x) (>= room 28))
          (let ((c (or (and (consp m) (fourth m)) (lxf-cred x) '(0 65534 65534)))) (lx-put lx va (lx-words 28 (cons 32 1) (cons 32 2) (cons 32 (first c)) (cons 32 (second c)) (cons 32 (third c)))) (setq o (min room 32))))
        (when (> k 0)
          (let ((mine (subseq files 0 k)))
            (lx-put lx (+ va o) (apply #'lx-words (+ 16 (* 4 k)) (cons 32 1) (cons 32 1) (mapcar (lambda (f) (cons 32 (lx-new-fd lx f (logtest flags #x40000000)))) mine)))
            (lx-landed lx mine) (setq o (min room (+ o 16 (logand (+ (* 4 k) 7) -8))))))
        (when (< k n) (lx-release lx (subseq files k)))
        (unless (zerop name)
          (cond ((not (lxf-dgram x)) (lx-put lx (+ h 8) (lx-words (cons 32 0))))
                ((consp m) (if (third m) (lx-put-name lx (third m) name (+ h 8)) (lx-put lx (+ h 8) (lx-words (cons 32 0)))))
                (t (lx-put-name lx (lx-name-of x (lx-peer-name x)) name (+ h 8)))))
        (lx-put lx (+ h 40) (lx-words o (cons 32 (logior fl (logand flags #x40000000)))))))
    r))
(defun lx-files-with (lx h)
  "The open files that the message header at H sends along, or an error."
  (let ((va (lx-r64 lx (+ h 32))) (end (lx-r64 lx (+ h 40))) (o 0) (l nil))
    (when (zerop va) (return-from lx-files-with nil))
    (loop
      (when (> (+ o 16) end) (return (nreverse l)))
      (let ((n (lx-r64 lx (+ va o))))
        (when (or (< n 16) (> (+ o n) end)) (return -22))
        (when (and (= 1 (lx-r32 lx (+ va o 8))) (= 1 (lx-r32 lx (+ va o 12))))
          (dotimes (i (floor (- n 16) 4)) (let ((f (lx-fd lx (lx-r32 lx (+ va o 16 (* 4 i)))))) (if f (push f l) (return-from lx-files-with -9)))))
        (setq o (+ o (logand (+ n 7) -8)))))))
(defun lx-say-all (lx x h)
  "sendmsg, as a function to call till it is not -11."
  (let ((files (lx-files-with lx h)) (pieces (lx-iovs lx (lx-r64 lx (+ h 16)) (lx-r64 lx (+ h 24)))) (to (and (not (zerop (lx-r64 lx h))) (lx-get lx (lx-r64 lx h) (min 128 (lx-r32 lx (+ h 8)))))))
    (lambda () (if (integerp files) files (lx-say lx x pieces to files)))))
(defmacro lx-with-socket (x &rest body) `(lx-with ,x (if (eq (lxf-kind ,x) :sock) (progn ,@body) -88)))

(lx-def 41 (lambda (lx a b c d e f)                                     ; socket
  (let ((type (logand b 15)))
    (if (and (member a '(1 2 10)) (member type (if (= a 1) '(1 2 5) '(1 2))))
        (lx-new-fd lx (make-lxfile :path "socket:[1]" :kind :sock :family a :type type :dgram (= 2 type) :flags (logior 2 (logand b #x800))) (logtest b #x80000)) -97))))
(lx-def 53 (lambda (lx a b c d e f)                                     ; socketpair
  (let* ((type (logand b 15)) (ce (logtest b #x80000)))
    (flet ((one (path) (make-lxfile :path path :kind :sock :family 1 :type type :dgram (= 2 type) :cred (lx-me lx) :flags (logior 2 (logand b #x800)))))
      (let ((x (one "socket:[2]")) (y (one "socket:[3]")))
        (cond ((/= a 1) -95)
              (t (lx-wed x y) (lx-put lx d (lx-words (cons 32 (lx-new-fd lx x ce)) (cons 32 (lx-new-fd lx y ce)))) 0)))))))
(lx-def 49 (lambda (lx a b c d e f)                                     ; bind
  (lx-with-socket x
    (let* ((v (lx-get lx b (min c 128))) (key (and v (= 1 (lxf-family x)) (lx-unix-name lx v))))
      (cond ((null v) -14) ((or (lxf-local x) (< (length v) 2) (/= (aref v 0) (lxf-family x))) -22)
            ((stringp key)
             (let* ((n (lx-new-node :kind :socket :mode (logior #o140000 (logand #o777 (lognot (lx-umask lx)))))) (r (lx-make lx key n)))
               (cond ((= r -17) -98) ((< r 0) r) (t (lx-take-name lx x n (concatenate 'vector (subseq v 0 (or (position 0 v :start 2) (length v))) (vector 0)))))))
            ((= 1 (lxf-family x))
             (let ((key (or key (list (format nil "~5,'0X" (lx-new-port lx x)))))) (if (lx-named lx key) -98 (lx-take-name lx x key (concatenate 'vector (vector 1 0 0) (map 'vector #'char-code (car key)))))))
            (t (let* ((to (lx-inet v)) (port (and to (if (zerop (second to)) (lx-new-port lx x) (second to)))))
                 (cond ((null to) -22) ((lx-named lx (lx-port-key x port)) -98)
                       (t (let ((v (copy-seq v))) (setf (aref v 2) (ash port -8) (aref v 3) (logand 255 port)) (lx-take-name lx x (lx-port-key x port) v)))))))))))
(lx-def 50 (lambda (lx a b c d e f)                                     ; listen
  (lx-with-socket x
    (cond ((lxf-dgram x) -95) ((or (lxf-link x) (and (null (lxf-local x)) (= 1 (lxf-family x)))) -22)
          (t (unless (lxf-local x) (let ((port (lx-new-port lx x))) (lx-take-name lx x (lx-port-key x port) (lx-sockaddr (lxf-family x) '(0 0 0 0) port))))
             (setf (lxf-room x) (min 4096 (max 0 (lx-int b))) (lxf-cred x) (lx-me lx)) 0)))))
;;; A door: a name of a Unix socket that Lisp answers, and no program listens on.
(defvar *lx-doors* nil "(PATH . FN) each: FN of the process and its socket gives the socket's other end, as LX-NET's do, or NIL.  With files, what it is sent is (files bytes name cred), and the files are its to LX-RELEASE.")
(defun lx-door (lx x v)
  "X connects to the door that V names, if there is one: whether it did."
  (let* ((key (and (= 1 (aref v 0)) (lx-unix-name lx v))) (d (and (stringp key) (cdr (assoc key *lx-doors* :test #'equal)))) (end (and d (funcall d lx x))))
    (when end (setf (lxf-link x) end (lxf-remote x) v (lxf-cred x) '(0 0 0)) (lx-outer lx x) (lx-news x) t)))
(lx-def 42 (lambda (lx a b c d e f)                                     ; connect
  (lx-with-socket x
    (let* ((v (lx-get lx b (min c 128))) (l (cond ((null v) -14) ((and (> (length v) 1) (zerop (aref v 0))) :none) ((lxf-room x) -22) (t (lx-whom lx x v)))))
      (cond ((and v (plusp (length v)) (= 1 (lxf-family x)) (null (lxf-link x)) (lx-door lx x v)) 0)
            ((integerp l) l)
            ((eq l :none) (if (lxf-dgram x) (progn (setf (lxf-link x) nil (lxf-other x) nil (lxf-remote x) nil (lxf-peer x) nil) 0) -22))
            ((and l (lxf-dgram x)) (lx-name-self lx x) (setf (lxf-link x) (lx-pair-end l) (lxf-other x) l (lxf-remote x) v) 0)
            (l (lx-later x (lambda () (if (lxf-gone l) -111 (lx-meet lx x l)))))
            ((and (lxf-link x) (not (lxf-dgram x))) (if (lxf-busy x) -114 -106))
            (t (let ((r (lx-connect lx x (lx-inet v))))
                 (cond ((or (/= r 0) (lxf-dgram x)) r) ((logtest #x800 (lxf-flags x)) -115)
                       ((lxf-busy x) (list :wait (lambda () (cond ((lxf-busy x) nil) ((plusp (lxf-err x)) (- (lxf-err x))) (t 0))) nil 0 (list x))) (t 0)))))))))
(lx-def 288 (lambda (lx a b c d e f)                                    ; accept4
  (lx-with-socket x
    (if (null (lxf-room x)) -22
        (lx-later x (lambda ()
          (cond ((null (lxf-queue x)) -11) ((not (lx-fd-room-p lx 1)) -24)
              (t (let ((y (pop (lxf-queue x))))
                (setf (lxf-flags y) (logior 2 (logand d #x800)))
                (lx-put-name lx (lx-name-of y (lxf-remote y)) b c)
                (lx-new-fd lx y (logtest d #x80000)))))))))))
(lx-def 43 (lambda (lx a b c d e f) (funcall (gethash 288 *lx-calls*) lx a b c 0 e f)))
(lx-def 48 (lambda (lx a b c d e f)                                     ; shutdown: 0 to hear, 1 to speak, 2 both
  (lx-with-socket x
    (cond ((null (lxf-link x)) -107)
          (t (unless (= b 1) (lx-hang-up x)) (unless (or (= b 0) (lxf-shut x)) (lx-do (lxf-link x) x :close nil) (when (lxf-other x) (setf (lxf-shut x) t))) 0)))))
(lx-def 54 (lambda (lx a b c d e f) (lx-with-socket x (when (and (= b 1) (= c 16)) (setf (lxf-pass x) (not (zerop (lx-r32 lx d))))) 0)))
(lx-def 55 (lambda (lx a b c d e f)                                     ; getsockopt
  (lx-with-socket x
    (let ((v (if (= b 1)
                 (case c (3 (lxf-type x)) (4 (prog1 (lxf-err x) (setf (lxf-err x) 0))) ((7 8) 212992) (16 (if (lxf-pass x) 1 0)) (30 (if (lxf-room x) 1 0)) (39 (lxf-family x))
                   (17 (mapcar (lambda (k) (cons 32 k)) (or (lxf-cred x) '(0 #xFFFFFFFF #xFFFFFFFF)))) ((31 59) nil) (38 (if (= 1 (lxf-family x)) 0 (if (lxf-dgram x) 17 6))) (t 0))
                 0)))
      (if (null v) -92 (let ((w (if (consp v) (apply #'lx-words v) (lx-words (cons 32 v)))) (room (lx-r32 lx e))) (lx-put lx d (subseq w 0 (min room (length w)))) (lx-put lx e (lx-words (cons 32 (min room (length w))))) 0))))))
(lx-def 51 (lambda (lx a b c d e f) (lx-with-socket x (lx-put-name lx (lx-name-of x (lxf-local x)) b c) 0)))
(lx-def 52 (lambda (lx a b c d e f) (lx-with-socket x (if (lxf-link x) (progn (lx-put-name lx (lx-name-of x (lx-peer-name x)) b c) 0) -107))))
(lx-def 44 (lambda (lx a b c d e f)                                     ; sendto
  (lx-with-socket x (let ((to (and (not (zerop e)) (lx-get lx e (min f 128))))) (lx-later x (lambda () (lx-say lx x (list (cons b c)) to nil)) d)))))
(lx-def 45 (lambda (lx a b c d e f) (lx-with-socket x (lx-later x (lambda () (lx-hear lx x (list (cons b c)) d e f)) d))))
(lx-def 46 (lambda (lx a b c d e f) (lx-with-socket x (lx-later x (lx-say-all lx x b) c))))
(lx-def 47 (lambda (lx a b c d e f) (lx-with-socket x (lx-later x (lambda () (lx-hear-all lx x b c)) c))))
(lx-def 307 (lambda (lx a b c d e f)                                    ; sendmmsg
  (lx-with-socket x
    (dotimes (i (min c 1024) c)
      (let* ((m (+ b (* 64 i))) (r (funcall (lx-say-all lx x m))))
        (when (< r 0) (return (if (zerop i) (if (= r -11) (lx-later x (lambda () (let ((r (funcall (lx-say-all lx x b)))) (if (< r 0) r (progn (lx-put lx (+ b 56) (lx-words (cons 32 r))) 1)))) d) r) i)))
        (lx-put lx (+ m 56) (lx-words (cons 32 r))))))))
(lx-def 299 (lambda (lx a b c d e f)                                    ; recvmmsg
  (lx-with-socket x
    (lx-later x (lambda ()
      (dotimes (i (min c 1024) c)
        (let* ((m (+ b (* 64 i))) (r (lx-hear-all lx x m d)))
          (when (or (< r 0) (and (zerop r) (lxf-eof x))) (return (if (zerop i) r i)))
          (lx-put lx (+ m 56) (lx-words (cons 32 r))))))
      d))))
(defvar *lx-outer* nil "(ENVIRONMENT . FILE) of each socket whose other end is not a program's, and of each timer that was set.")
(defun lx-outer (lx f) (unless (find f *lx-outer* :key #'cdr) (push (cons (lx-top lx) f) *lx-outer*)))
(defun lx-heard-p (lx)
  "Ask the terminal and the other ends of all connections for news: whether there are any."
  (let ((any nil) (gone nil))
    (dolist (y (lx-ttys lx)) (when (lxy-in y) (lx-keys lx y) (setq any t)))
    (dolist (x *lx-outer*)
      (when (eq (car x) lx)
        (let ((f (cdr x)))
          (cond ((zerop (lxf-uses f)) (unless (member f (lx-flying lx)) (setq gone t)))
                ((eq (lxf-kind f) :timer) (when (lxf-data f) (setq any t)))
                ((and (null (lxf-other f)) (lxf-link f) (not (lxf-eof f))) (when (lx-do (lxf-link f) f :poll nil) (setq any t)))))))
    (when gone (setq *lx-outer* (remove-if (lambda (x) (and (eq (car x) lx) (zerop (lxf-uses (cdr x))) (not (member (cdr x) (lx-flying lx))))) *lx-outer*)))
    any))

(flet ((three (lx a b c n) (dolist (p (list a b c) 0) (lx-put lx p (lx-words (cons 32 n))))))      ; getresuid, getresgid
  (lx-def 118 (lambda (lx a b c d e f) (three lx a b c (lx-who lx))))
  (lx-def 120 (lambda (lx a b c d e f) (three lx a b c (lx-set lx)))))
(lx-def 140 (lambda (lx a b c d e f) 20))                                ; getpriority: 20 is 0
(lx-ok '(141 142 144 145))                                          ; one scheduler, SCHED_OTHER
(lx-def 146 (lambda (lx a b c d e f) (case a ((1 2) 99) ((0 3 5 6) 0) (t -22)))) (lx-def 147 (lambda (lx a b c d e f) (case a ((1 2) 1) ((0 3 5 6) 0) (t -22))))      ; the first and the last priority there is
(lx-def 143 (lambda (lx a b c d e f) (if (lx-put lx b (lx-words (cons 32 0))) 0 -14)))
(lx-def '(188 189 190 191 192 193 194 195 196 197 198 199 303) (lambda (lx a b c d e f) -95))    ; extended attributes: this file system has none
(defun lx-memory () "(ALL FREE) bytes of the programs' memory." (list (- *sp-pool-hi* *sp-pool-lo*) (+ (ash (length *sp-chunks*) 21) (ash (length *sp-free*) 12))))
(defvar *lx-mounted* nil "A function of a process: which directories it is told are file systems of their own that nobody writes to.")
(defun lx-mounts (lx) (format nil "space / tmpfs rw 0 0~%proc /proc proc rw 0 0~%~{space ~A ext4 ro 0 0~%~}" (and *lx-mounted* (funcall *lx-mounted* lx))))
(lx-def 99 (lambda (lx a b c d e f)                                     ; sysinfo
  (lx-put lx a (lx-words (floor (lx-ns lx) 1000000000) 0 0 0 (first (lx-memory)) (second (lx-memory)) 0 0 0 0 1 0 0 1)) 0))
(lx-def 98 (lambda (lx a b c d e f) (lx-put lx b (make-array 144 :initial-element 0)) 0))
(lx-def 332 (lambda (lx a b c d e f)                                    ; statx
  (let ((x (lx-at lx a b c)))
    (cond ((null x) -2)
          ((lx-put lx e (concatenate 'vector
                         (lx-words (cons 32 #x7FF) (cons 32 4096) 0 (cons 32 (lx-links x)) (cons 32 (if (lxn-who x) (car (lxn-who x)) (lx-owner lx))) (cons 32 (if (lxn-who x) (cdr (lxn-who x)) (lx-owner lx))) (cons 32 (lxn-mode x))
                                   (lxn-ino x) (lx-size x) (ash (+ (lxn-size x) 511) -9) 0
                                   (lxn-mtime x) 0 (lxn-mtime x) 0 (lxn-mtime x) 0 (lxn-mtime x) 0)
                         (make-array 128 :initial-element 0))) 0)
          (t -14)))))
(lx-def 26 (lambda (lx a b c d e f)                                     ; msync, which also tells whether a page is mapped
  (if (lx-find lx a) (progn (lx-tell-disk-all lx a (+ a (lx-up b))) (when (and *lx-keeper* (logtest c 4)) (funcall *lx-keeper* :sync nil nil nil)) 0) -12)))
(dolist (n '(149 150 325))                                              ; mlock, munlock, mlock2: nothing here ever leaves memory for a disk
  (lx-def n (lambda (lx a b c d e f) (if (or (zerop b) (lx-find lx (logand a -4096))) 0 -12))))
(lx-ok '(151 152))
(lx-def 319 (lambda (lx a b c d e f)                                    ; memfd_create
  (if (lx-odd-p b 31) -22
  (lx-new-fd lx (make-lxfile :path (format nil "/memfd:~A (deleted)" (lx-string lx a)) :node (lx-new-node :mode #o100777 :data (vector) :mtime (lx-now lx) :seals (if (logtest b 2) 0 1)) :flags 2) (logtest b 1)))))
(lx-def 436 (lambda (lx a b c d e f)                                    ; close_range; flag 4 only marks them
  (dolist (x (copy-list (lx-fds lx))) (when (<= a (car x) b) (if (logtest c 4) (lx-mark lx (car x) t) (lx-close lx (car x))))) 0))
(setq *lx-made*
      (list (cons "/proc/self/statm" (lambda (lx) (let ((n (space-used (lx-space lx)))) (format nil "~D ~D 0 0 0 ~D 0~%" n n n))))
            (cons "/proc/self/maps" (lambda (lx)
              (with-output-to-string (o)
                (do-maps (v lx)
                  (format o "~(~8,'0X-~8,'0X~) ~A~A~A~A ~(~8,'0X~) 00:00 ~D~@[ ~A~]~%" (vma-lo v) (vma-hi v) (if (logtest 1 (vma-prot v)) "r" "-") (if (logtest 2 (vma-prot v)) "w" "-")
                          (if (logtest 4 (vma-prot v)) "x" "-") (if (vma-shared v) "s" "p") (vma-off v) (if (vma-node v) (lxn-ino (vma-node v)) 0) (vma-name v))))))
            (cons "/proc/net/dev" (lambda (lx) (declare (ignore lx))
                                    (format nil "Inter-|   Receive                                                |  Transmit~% face |bytes    packets errs drop fifo frame compressed multicast|bytes    packets errs drop fifo colls carrier compressed~%~{~6@A: 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0~%~}" (mapcar #'second *lx-ports*))))
            (cons "/proc/net/route" (lambda (lx) (declare (ignore lx))          ; everything by way of 10.0.2.2
                                      (format nil "Iface	Destination	Gateway	Flags	RefCnt	Use	Metric	Mask	MTU	Window	IRTT~%eth0	00000000	0202000A	0003	0	0	0	00000000	0	0	0~%eth0	0002000A	00000000	0001	0	0	0	00FFFFFF	0	0	0~%")))
            (cons "/proc/sys/vm/overcommit_memory" (lambda (lx) (format nil "1~%")))
            (cons "/proc/sys/kernel/random/boot_id" (lambda (lx) (or (lx-born (lx-top lx)) (setf (lx-born (lx-top lx)) (lx-uuid)))))
            (cons "/proc/sys/kernel/random/uuid" (lambda (lx) (lx-uuid)))
            (cons "/proc/sys/kernel/overflowuid" (lambda (lx) (format nil "65534~%")))
            (cons "/proc/sys/kernel/overflowgid" (lambda (lx) (format nil "65534~%")))
            (cons "/proc/sys/kernel/cap_last_cap" (lambda (lx) (format nil "40~%")))
            (cons "/proc/sys/vm/mmap_min_addr" (lambda (lx) (format nil "65536~%")))
            (cons "/sys/devices/system/cpu/online" (lambda (lx) (format nil "0~%")))
            (cons "/proc/version" (lambda (lx) (format nil "Linux version 6.1.0 (modus) #1~%")))
            (cons "/proc/self/stat" (lambda (lx)
              (format nil "~D (~A) R ~D ~D ~D 0 -1 0 0 0 0 0 0 0 0 0 20 0 ~D 0 0 ~D ~D 18446744073709551615 0 0 140737488342016 0 0 0 0 0 0 0 0 0 17 0 0 0 0 0 0 0 0 0 0 0 0 0 0~%"
                      (lx-pid lx) (lx-command lx) (lx-parent-id lx) (lx-group lx) (lx-group lx) (length (lx-threads lx)) (* 4096 (space-used (lx-space lx))) (space-used (lx-space lx)))))
            (cons "/proc/self/status" (lambda (lx)
              (format nil "Name:~C~A~%State:~CR (running)~%Tgid:~C~D~%Pid:~C~D~%PPid:~C~D~%TracerPid:~C0~%Uid:~C~A~%Gid:~C~A~%VmRSS:~C~D kB~%Threads:~C~D~%"
                      (code-char 9) (lx-command lx) (code-char 9) (code-char 9) (lx-pid lx) (code-char 9) (lx-pid lx) (code-char 9) (lx-parent-id lx) (code-char 9) (code-char 9) (lx-whose (lx-who lx)) (code-char 9) (lx-whose (lx-set lx))
                      (code-char 9) (* 4 (space-used (lx-space lx))) (code-char 9) (length (lx-threads lx)))))
            (cons "/proc/self/cmdline" (lambda (lx) (format nil "~{~A~C~}" (mapcan (lambda (a) (list a (code-char 0))) (copy-list (lx-args lx))))))
            (cons "/proc/self/comm" (lambda (lx) (format nil "~A~%" (lx-command lx))))
            (cons "/proc/cpuinfo" (lambda (lx)
              (format nil "processor	: 0~%vendor_id	: GenuineIntel~%cpu family	: 6~%model		: 15~%model name	: Modus space~%stepping	: 1~%physical id	: 0~%siblings	: 1~%core id		: 0~%cpu cores	: 1~%flags		: fpu tsc msr cx8 cmov mmx fxsr sse sse2 syscall nx lm pni cx16~%~%")))
            (cons "/sys/devices/system/cpu/possible" (lambda (lx) (format nil "0~%")))
            (cons "/sys/devices/system/cpu/present" (lambda (lx) (format nil "0~%")))
            (cons "/sys/devices/system/cpu/online" (lambda (lx) (format nil "0~%")))
            (cons "/proc/sys/fs/inotify/max_user_watches" (lambda (lx) (format nil "8192~%")))
            (cons "/proc/meminfo" (lambda (lx)
              (destructuring-bind (all free) (lx-memory) (format nil "~{~A:~C~D kB~%~}" (loop for (w n) in (list (list "MemTotal" all) (list "MemFree" free) (list "MemAvailable" free) '("Buffers" 0) '("Cached" 0) '("SwapTotal" 0) '("SwapFree" 0)) append (list w (code-char 9) (ash n -10)))))))
            (cons "/proc/uptime" (lambda (lx) (multiple-value-bind (s ns) (floor (lx-ns lx) 1000000000) (format nil "~D.~2,'0D 0.00~%" s (floor ns 10000000)))))
            (cons "/proc/loadavg" (lambda (lx) (format nil "0.00 0.00 0.00 1/~D ~D~%" (length (lx-all (lx-top lx))) (lx-pid lx))))
            (cons "/proc/stat" (lambda (lx) (format nil "cpu  0 0 0 ~D 0 0 0 0 0 0~%cpu0 0 0 0 ~D 0 0 0 0 0 0~%btime ~D~%processes ~D~%procs_running 1~%procs_blocked 0~%"
                                                    (floor (lx-ns lx) 10000000) (floor (lx-ns lx) 10000000) (lx-start lx) (length (lx-all (lx-top lx))))))
            (cons "/proc/filesystems" (lambda (lx) (format nil "nodev~Ctmpfs~%nodev~Cproc~%" (code-char 9) (code-char 9))))
            (cons "/proc/mounts" 'lx-mounts) (cons "/proc/self/mounts" 'lx-mounts) (cons "/etc/mtab" 'lx-mounts)
            (cons "/proc/self/mountinfo" (lambda (lx) (format nil "1 0 0:1 / / rw - tmpfs space rw~%2 1 0:2 / /proc rw - proc proc rw~%")))
            (cons "/proc/self/cgroup" (lambda (lx) (format nil "0::/~%")))))

;;; ---- signals ----
;;; A thread's fault goes to the program's own handler, and so do the signals its threads send each other.

(lx-def 13 (lambda (lx a b c d e f)                                     ; rt_sigaction
  (if (or (not (<= 1 a 64)) (and (member a '(9 19)) (not (zerop b)))) -22
  (let ((old (or (cdr (assoc a (lx-sigs lx))) (list 0 0 0 0))))
    (unless (zerop c) (lx-put lx c (apply #'lx-words old)))
    (unless (zerop b) (setf (lx-sigs lx) (cons (cons a (loop for i below 4 collect (lx-r64 lx (+ b (* 8 i))))) (remove a (lx-sigs lx) :key #'car))))
    0))))
(lx-def 131 (lambda (lx a b c d e f)                                    ; sigaltstack
  (unless (zerop b) (lx-put lx b (if (lxt-alt *lx-thread*) (lx-words (first (lxt-alt *lx-thread*)) 0 (second (lxt-alt *lx-thread*))) (lx-words 0 2 0))))
  (unless (zerop a) (setf (lxt-alt *lx-thread*) (if (logtest 2 (lx-r64 lx (+ a 8))) nil (list (lx-r64 lx a) (lx-r64 lx (+ a 16))))))
  0))
(defvar *lx-frame* '(:r8 :r9 :r10 :r11 :r12 :r13 :r14 :r15 :rdi :rsi :rbp :rbx :rdx :rax :rcx :rsp :rip :rflags))
(defun lx-signal (lx th sig code addr)
  "Enter the handler of SIG as Linux does: restorer, ucontext, siginfo, the FPU's state.  NIL without one."
  (let* ((act (cdr (assoc sig (lx-sigs lx)))) (h (if act (first act) 0)) (c (lxt-context th)))
    (when (> h 1)
      (let* ((alt (lxt-alt th)) (rsp (sp-reg c :rsp))
             (top (if (and alt (not (zerop (logand (second act) #x08000000))) (not (<= (first alt) rsp (+ (first alt) (second alt)))))
                      (+ (first alt) (second alt)) (- rsp 128)))
             (fp (logand (- top 512) (lognot 63))) (sp (- (logand (- fp 440) (lognot 15)) 8)) (uc (+ sp 8)) (info (+ uc 304)))
        (when (and (lx-spans lx fp 512 t (lambda (p o k) (sp-fpu-out c o p k)))
                   (lx-put lx sp (lx-words (third act) 6 0 (if alt (first alt) 0) (if alt 0 2) (if alt (second alt) 0)))
                   (lx-put lx (+ uc 40) (apply #'lx-words (mapcar (lambda (r) (sp-reg c r)) *lx-frame*)))
                   (lx-put lx (+ uc 184) (lx-words #x002B000000000033 (sp-reg c :error) (sp-reg c :vector) 0 (sp-reg c :cr2) fp 0 0 0 0 0 0 0 0 (or (lxt-saved th) (lxt-mask th))))
                   (lx-put lx info (concatenate 'vector (lx-words (cons 32 sig) (cons 32 0) (cons 32 code) (cons 32 0) addr) (make-array 104 :initial-element 0))))
          (setf (sp-reg c :rsp) sp (sp-reg c :rip) h (sp-reg c :rdi) sig (sp-reg c :rsi) info (sp-reg c :rdx) uc (sp-reg c :rax) 0
                (sp-reg c :rflags) #x202)
          (setf (lxt-saved th) nil (lxt-mask th) (logior (lxt-mask th) (fourth act) (if (logtest (second act) #x40000000) 0 (ash 1 (- sig 1)))))
          t)))))
(defun lx-sigreturn (lx th)
  (let* ((c (lxt-context th)) (uc (sp-reg c :rsp)) (fp (lx-r64 lx (+ uc 224))) (i 0))
    (setf (lxt-mask th) (lx-r64 lx (+ uc 296)))
    (dolist (r *lx-frame*) (setf (sp-reg c r) (lx-r64 lx (+ uc 40 (* 8 i)))) (setq i (+ i 1)))
    (unless (zerop fp) (lx-spans lx fp 512 nil (lambda (p o k) (sp-fpu-in c o p k))))
    nil))

(defun lx-stop (p sig)
  "P stops by SIG until SIGCONT; or, SIG being NIL, goes on.  Its parent is told."
  (unless (eq (null sig) (null (lx-stopped p)))
    (setf (lx-stopped p) sig (lx-tidings p) (if sig (logior #x7F (ash sig 8)) #xFFFF))
    (unless sig (setq *lx-soon* 0) (dolist (th (lx-threads p)) (if (lxt-wait th) (lx-rouse th) (lx-line-up th))))
    (lx-stamp)
    (when (and (lx-parent p) (not (lx-dead (lx-parent p)))) (lx-tell (lx-parent p) 17))) nil)
(defun lx-sent (lx th sig) "Who sent TH the signal SIG, as siginfo has it: pid and uid, and the code."
  (let ((x (cdr (assoc sig (lxt-sent th))))) (if x (values (logior (car x) (ash (lx-uid lx) 32)) (cdr x)) (values 0 128))))
(defun lx-send (lx th sig &optional (by '(0 . 128)))
  "Send TH the signal SIG: NIL, or how the program ended of it.  BY: the sender's pid, and the code (128: Linux itself)."
  (unless (eq by :known) (setf (lxt-sent th) (acons sig by (remove sig (lxt-sent th) :key #'car))))
  (when (= sig 18) (lx-stop (lxt-process th) nil))
  (let* ((act (cdr (assoc sig (lx-sigs lx)))) (h (if act (first act) 0)) (c (lxt-context th)))
    (cond ((= sig 9) (list :exit (list :signal 9 0 0)))
          ((and (plusp sig) (/= sig 19) (/= h 1) (logtest (lxt-mask th) (ash 1 (- sig 1)))) (pushnew sig (lxt-pending th)) (dolist (x (lx-threads (lxt-process th))) (when (functionp (lxt-wait x)) (lx-rouse x))) (lx-stamp) nil)      ; it waits, whatever would come of it
          ((or (= sig 19) (and (zerop h) (member sig '(20 21 22)))) (lx-stop (lxt-process th) sig))
          ((or (zerop sig) (= h 1) (and (zerop h) (member sig '(17 18 23 28)))) nil)
          ((zerop h) (list :exit (list :signal sig (sp-reg c :rip) 0)))
          (t (let ((r (and (functionp (lxt-wait th)) (lx-guarded :wait (catch 'lx-fail (funcall (lxt-wait th))))))) (when (integerp r) (lx-answer th r)))      ; it was over already
             (when (lxt-wait th)                                         ; EINTR, or the syscall again after the handler
               (if (and (logtest (second act) #x10000000) (null (lxt-until th)) (member (lxt-call th) '(0 1 19 20 44 45 46 47 61 72 73 202 247)))
                   (progn (lx-answer th (lxt-call th)) (setf (sp-reg c :rip) (- (sp-reg c :rip) 2)))
                   (lx-answer th -4)))
             (if (multiple-value-bind (who code) (lx-sent lx th sig) (lx-signal lx th sig code who)) nil (list :exit (list :signal sig (sp-reg c :rip) 0)))))))
(defun lx-unmasked (lx th)
  "Deliver what TH's mask no longer holds back."
  (dolist (sig (lxt-pending th) nil)
    (unless (logtest (lxt-mask th) (ash 1 (- sig 1)))
      (setf (lxt-pending th) (remove sig (lxt-pending th)))
      (return (lx-send lx th sig :known)))))
(lx-def 14 (lambda (lx a b c d e f)                                     ; rt_sigprocmask: 0 block, 1 unblock, 2 set
  (let* ((th *lx-thread*) (old (lxt-mask th)) (new (if (zerop b) 0 (lx-r64 lx b))))
    (unless (zerop c) (lx-put lx c (lx-words old)))
    (unless (zerop b) (setf (lxt-mask th) (logand (lognot #x40100) (case a (0 (logior old new)) (1 (logand old (lognot new))) (t new)))))
    0)))
(lx-def 130 (lambda (lx a b c d e f)                                    ; rt_sigsuspend
  (let ((th *lx-thread*)) (setf (lxt-saved th) (lxt-mask th) (lxt-mask th) (lx-r64 lx a)) (list :wait '(:sleep) nil 0))))
(defun lx-take-signal (lx set)
  "A signal of SET that waits for LX, which it now does no more, and the thread it was for; or NIL."
  (dolist (th (cons *lx-thread* (remove *lx-thread* (lx-threads lx))) nil)
    (when (member th (lx-threads lx))
      (let ((sig (find-if (lambda (sig) (logtest set (ash 1 (- sig 1)))) (lxt-pending th)))) (when sig (setf (lxt-pending th) (remove sig (lxt-pending th))) (return (values sig th)))))))
(lx-def 128 (lambda (lx a b c d e f)                                    ; rt_sigtimedwait
  (let ((set (lx-r64 lx a)) (th *lx-thread*))
    (flet ((try () (multiple-value-bind (sig for) (let ((*lx-thread* th)) (lx-take-signal lx set))
                     (when sig (unless (zerop b) (multiple-value-bind (who code) (lx-sent lx for sig) (lx-put lx b (concatenate 'vector (lx-words sig (cons 32 code) (cons 32 0) who) (make-array 104 :initial-element 0))))) sig))))
      (or (try) (list :wait #'try (lx-in lx c 1) -11 t))))))
(lx-def '(282 289) (lambda (lx a b c d e f)                             ; signalfd
  (let ((set (lx-r64 lx b)) (x (lx-fd lx (logand a #xFFFFFFFF))))
    (cond ((and x (eq :signals (lxf-kind x))) (setf (lxf-data x) set) (lx-stamp) a) (x -22) ((/= #xFFFFFFFF (logand a #xFFFFFFFF)) -9)
          (t (lx-new-fd lx (make-lxfile :path "anon_inode:[signalfd]" :kind :signals :data set :link lx :flags (logand d #x800)) (logtest d #x80000)))))))
(lx-driver :signals
  :ready (lambda (f) (if (some (lambda (th) (some (lambda (sig) (logtest (lxf-data f) (ash 1 (- sig 1)))) (lxt-pending th))) (lx-threads (lxf-link f))) 1 0))
  :read (lambda (lx f va n)
          (if (< n 128) -22
              (multiple-value-bind (sig for) (lx-take-signal lx (lxf-data f))
                (if (null sig) -11 (multiple-value-bind (who code) (lx-sent lx for sig) (if (lx-put lx va (concatenate 'vector (lx-words sig (cons 32 code) who) (make-array 108 :initial-element 0))) 128 -14)))))))
(defun lx-tell (p sig &optional (by '(0 . 128)))
  "Send the process P the signal SIG, at a thread that will have it; P ends of it, if it does."
  (unless (lx-dead p)
    (let* ((th (or (find-if (lambda (th) (not (logtest (lxt-mask th) (ash 1 (- sig 1))))) (lx-threads p)) (car (lx-threads p)))) (r (lx-send p th sig by)))
      (when r (lx-end p (second r))))))
(lx-def 62 (lambda (lx a b c d e f)                                     ; kill: a process, or a group
  (let* ((pid (lx-int a)) (g (if (zerop pid) (lx-group lx) (- pid)))
         (l (remove-if-not (lambda (p) (and (not (lx-dead p)) (if (> pid 0) (= pid (lx-pid p)) (if (= pid -1) (not (eq p lx)) (= g (lx-group p)))))) (lx-all (lx-top lx)))))
    (cond ((null l) -3)
          ((zerop b) 0)
          (t (dolist (p l) (unless (eq p lx) (lx-tell p b (cons (lx-pid lx) 0)))) (if (member lx l) (list :send *lx-thread* b 0 (cons (lx-pid lx) 0)) 0))))))
(defun lx-tkill (lx group tid sig)
  "Send the thread TID, of any process or of the process GROUP, the signal SIG."
  (let* ((sig (logand sig 127)) (own (find tid (lx-threads lx) :key #'lxt-tid))
         (p (if own lx (find-if (lambda (p) (and (not (lx-dead p)) (find tid (lx-threads p) :key #'lxt-tid))) (lx-all (lx-top lx))))))
    (cond ((or (null p) (and group (/= group (lx-pid p)))) -3)
          ((zerop sig) 0)
          (own (list :send own sig 0 (cons (lx-pid lx) -6)))
          (t (let ((r (lx-send p (find tid (lx-threads p) :key #'lxt-tid) sig (cons (lx-pid lx) -6)))) (when r (lx-end p (second r))) 0)))))
(lx-def 200 (lambda (lx a b c d e f) (lx-tkill lx nil a b)))
(lx-def '(234 297) (lambda (lx a b c d e f) (lx-tkill lx a b c)))

;;; ---- threads and processes ----

(defun lx-next-id (lx) (let ((top (lx-top lx))) (setf (lx-tids top) (+ 1 (lx-tids top)))))
(defun lx-add-thread (lx th)
  (setf (lxt-process th) lx (lx-threads lx) (append (lx-threads lx) (list th)))
  (let ((top (lx-top lx))) (setf (lx-queue top) (append (lx-queue top) (list th)))) (lx-line-up th) th)
(defun lx-drop-thread (lx th)
  (let ((top (lx-top lx))) (setf (lxt-wait th) '(:gone) (lx-queue top) (remove th (lx-queue top)) (lx-threads lx) (remove th (lx-threads lx)))))
(defun lx-copy-context (lx rsp)
  "A context in LX's space that goes on as the current thread does, with RAX 0 and, unless it is 0, RSP."
  (let ((k (sp-context (lx-space lx) (lx-frame lx) (lxt-context *lx-thread*))))
    (setf (sp-reg k :rax) 0) (unless (zerop rsp) (setf (sp-reg k :rsp) rsp))
    k))
(defun lx-new-space (lx limit)
  (let ((s (make-user-space))) (setf (space-limit s) limit (lx-space lx) s) s))
(defun lx-copy-memory (from to)
  "TO, new, gets a copy of all the pages FROM has of its own; what shows a file is mapped again when touched."
  (do-maps (v from) (sp-copy-own (lx-space from) (lx-space to) (vma-lo v) (vma-hi v) (vma-prot v))))
(defun lx-crowded-p (lx) (> (length (lx-queue (lx-top lx))) 4000))
(defun lx-fork (lx flags stack parent-tid child-tid)
  "A child process: with a copy of LX's memory, or, #x4000, in LX's own while the caller waits."
  (let* ((top (lx-top lx)) (k (copy-linux lx)) (s (lx-space lx)) (pid (lx-next-id lx)) (vfork (logtest flags #x4000)) (th nil))
    (if (or (lx-crowded-p lx) (and (not vfork) (< (+ (* 512 (length *sp-chunks*)) (length *sp-free*)) (+ (space-used s) 512)))) -11
        (progn
          (setf (lx-alarm k) nil (lx-orphan k) 0 (lx-stopped k) nil (lx-tidings k) nil (lx-guest k) nil (lx-pid k) pid (lx-parent k) lx (lx-children k) nil (lx-threads k) nil (lx-borrows k) vfork
                (lx-table k) (copy-lxtable (lx-table lx)) (lxt-of-files (lx-table k)) (copy-seq (lxt-of-files (lx-table lx))) (lxt-of-marks (lx-table k)) (copy-seq (lxt-of-marks (lx-table lx))) (lx-maps k) (subseq (lx-maps lx) 0 (lx-many lx)))
          (lx-each-fd k (lambda (n f) (declare (ignore n)) (setf (lxf-uses f) (+ 1 (lxf-uses f)))))
          (unless vfork (lx-new-space k (space-limit s)) (lx-copy-memory lx k) (lx-wipe k))
          (push k (lx-children lx)) (push k (lx-all top))
          (setq th (make-lxthread :context (lx-copy-context k stack) :tid pid :alt (lxt-alt *lx-thread*) :mask (lxt-mask *lx-thread*) :clear (if (logtest flags #x200000) child-tid 0)))
          (lx-add-thread k th)
          (when (logtest flags #x100000) (lx-put lx parent-tid (lx-words (cons 32 pid))))
          (when (logtest flags #x1000000) (lx-put k child-tid (lx-words (cons 32 pid))))
          (if vfork (list :wait (lambda () (if (or (lx-dead k) (not (lx-borrows k))) pid nil)) nil 0) pid)))))
(lx-def 57 (lambda (lx a b c d e f) (lx-fork lx 0 0 0 0)))
(lx-def 58 (lambda (lx a b c d e f) (lx-fork lx #x4100 0 0 0)))
(lx-def 56 (lambda (lx a b c d e f)                                     ; clone: flags stack parent-tid child-tid tls
  (cond ((logtest a +lx-namespaces+) -1)
        ((or (lx-crowded-p lx) (not (sp-room-p (lx-space lx)))) -11)
        ((and (logtest a #x80000) (>= e +sp-end+)) -1)
        ((/= #x10100 (logand a #x10100)) (if (= #x100 (logand a #x4100)) -38 (lx-fork lx a b c d)))
        (t (let ((k (lx-copy-context lx b)) (tid (lx-next-id lx)))
             (when (logtest a #x80000) (setf (sp-reg k :fs) e))
             (when (logtest a #x100000) (lx-put lx c (lx-words (cons 32 tid))))
             (when (logtest a #x1000000) (lx-put lx d (lx-words (cons 32 tid))))
             (lx-add-thread lx (make-lxthread :context k :tid tid :clear (if (logtest a #x200000) d 0) :mask (lxt-mask *lx-thread*)))
             tid)))))
(lx-def 60 (lambda (lx a b c d e f)                                     ; exit: this thread
  (let ((th *lx-thread*))
    (if (null (cdr (lx-threads lx))) (list :exit (logand a 255))
        (progn
          (lx-drop-thread lx th)
          (push (context-page (lxt-context th)) (space-spare (lx-space lx)))
          (unless (zerop (lxt-clear th)) (lx-put lx (lxt-clear th) (vector 0 0 0 0)) (lx-futex-wake lx (lxt-clear th) 1 #xFFFFFFFF))
          (list :gone))))))
(lx-def 231 (lambda (lx a b c d e f) (list :exit (logand a 255))))

(defun lx-leave-space (lx)
  "LX has done with its memory: back it goes, or to the parent it was borrowed from; or, if a child
   still borrows it (LX was killed, or another thread of its did an exec), it is that child's from now on."
  (let ((heir (and (not (lx-borrows lx))
                   (let ((l (remove-if-not (lambda (k) (and (lx-borrows k) (not (lx-dead k)) (eq (lx-space k) (lx-space lx)))) (lx-all (lx-top lx)))))
                     (or (find lx l :key #'lx-parent) (car l))))))
    (unless (lx-borrows lx) (lx-tell-disk-all lx 0 +sp-end+))
    (cond ((null (lx-space lx)))                              ; a session has none
          ((or heir (lx-borrows lx))
           (dolist (th (lx-threads lx)) (push (context-page (lxt-context th)) (space-spare (lx-space lx))))
           (setf (lx-borrows lx) nil)
           (when heir (setf (lx-borrows heir) nil)))
          (t (space-kill (lx-space lx))))
    (lx-forget-maps lx)))
(defun lx-end (lx how)
  "LX is over, of HOW: a number, or why; its parent may ask."
  (unless (lx-dead lx)
    (lx-leave-space lx)
    (setf (lx-dead lx) (list how))
    (dolist (th (lx-threads lx)) (lx-drop-thread lx th))
    (let ((fds (lx-fds lx))) (dolist (x fds) (lx-take-fd lx (car x))) (dolist (x fds) (lx-drop lx (cdr x))))
    (dolist (k (lx-children lx)) (setf (lx-parent k) nil) (cond ((lx-dead k) (lx-forget k)) ((plusp (lx-orphan k)) (lx-tell k (lx-orphan k)))))
    (when (lx-guest lx) (lx-tty-over lx) (setf (lx-ended (lx-top lx)) (append (lx-ended (lx-top lx)) (list lx))))
    (if (and (lx-parent lx) (not (lx-dead (lx-parent lx)))) (lx-tell (lx-parent lx) 17) (lx-forget lx)))
  nil)
(defun lx-tty-over (lx)
  "LX, whom a terminal of the desk's was made for, is over: who else has that hears of it, and it is no more."
  (let ((tty (lx-tty lx)) (top (lx-top lx)))
    (when (and tty (null (lxy-master tty)) (find tty (lx-ttys top)))
      (lx-hang-up (lxy-file tty)) (setf (lx-ttys top) (remove tty (lx-ttys top)) (lxy-out tty) (lambda (bytes) (declare (ignore bytes)) nil))
      (dolist (p (copy-list (lx-all top))) (when (and (eq tty (lx-ctty p)) (not (eq p lx))) (lx-tell p 1) (lx-tell p 18))))))
(defun lx-forget (lx) (let ((top (lx-top lx))) (unless (eq lx top) (setf (lx-all top) (remove lx (lx-all top))))))
(defun lx-status (how) "HOW a process ended as wait has it." (cond ((integerp how) (ash how 8)) ((and (consp how) (eq (car how) :signal)) (second how)) (t 9)))
(defun lx-reap (lx pid keep &optional (stops nil) (goes nil))
  "A child of LX that ended, or was stopped if STOPS or goes on if GOES, PID's or a group's or any: it and its
   status, NIL for not yet, or an error.  KEEP: it is asked for again."
  (let* ((l (remove-if-not (lambda (k) (cond ((> pid 0) (= pid (lx-pid k))) ((= pid -1) t) (t (= (lx-group k) (if (zerop pid) (lx-group lx) (- pid)))))) (lx-children lx)))
         (k (find-if #'lx-dead l)) (s (and (or stops goes) (find-if (lambda (k) (let ((c (lx-tidings k))) (and c (if (= c #xFFFF) goes stops)))) l))))
    (cond ((null l) -10)
          (k (unless keep (setf (lx-children lx) (remove k (lx-children lx))) (lx-forget k)) (values k (lx-status (car (lx-dead k)))))
          (s (let ((c (lx-tidings s))) (unless keep (setf (lx-tidings s) nil)) (values s c)))
          (t nil))))
(defun lx-wait-for (options fn) (or (funcall fn) (if (logtest options 1) 0 (list :wait fn nil 0))))
(lx-def 61 (lambda (lx a b c d e f)                                     ; wait4
  (lx-wait-for c (lambda () (multiple-value-bind (k status) (lx-reap lx (lx-int a) nil (logtest c 2) (logtest c 8))
    (if (not (linux-p k)) k (progn (unless (zerop b) (lx-put lx b (lx-words (cons 32 status)))) (unless (zerop d) (lx-put lx d (make-array 144 :initial-element 0))) (lx-pid k))))))))
(lx-def 247 (lambda (lx a b c d e f)                                    ; waitid: 0 any, 1 a process, 2 a group, 3 a pidfd
  (let ((pid (case a (0 -1) (1 b) (2 (- b)) (t (let ((x (lx-fd lx b))) (if (and x (eq (lxf-kind x) :pidfd)) (lx-pid (lxf-data x)) (lx-fail -9)))))))
    (lx-wait-for d (lambda () (multiple-value-bind (k s) (lx-reap lx pid (logtest d #x1000000) (logtest d 2) (logtest d 8))
      (if (not (linux-p k)) k
          (let ((code (cond ((= s #xFFFF) 6) ((= #x7F (logand s 255)) 5) ((logtest s 127) 2) (t 1))))
            (unless (zerop c) (lx-put lx c (concatenate 'vector (lx-words (cons 32 17) (cons 32 0) (cons 32 code) (cons 32 0) (cons 32 (lx-pid k)) (cons 32 0) (cons 32 (case code (6 18) (2 (logand s 127)) (t (ash s -8))))) (make-array 100 :initial-element 0))))
            0))))))))
(lx-def 434 (lambda (lx a b c d e f)                                    ; pidfd_open
  (let ((p (find a (lx-all (lx-top lx)) :key #'lx-pid))) (if p (lx-new-fd lx (make-lxfile :path "anon_inode:[pidfd]" :kind :pidfd :data p) t) -3))))
(lx-def 424 (lambda (lx a b c d e f) (lx-with-kind :pidfd -9 x (lx-tell (lxf-data x) b) 0)))
(lx-def 109 (lambda (lx a b c d e f)                                    ; setpgid
  (let ((p (if (zerop a) lx (find a (lx-all (lx-top lx)) :key #'lx-pid)))) (if p (progn (setf (lx-group p) (if (zerop b) (lx-pid p) b)) 0) -3))))
(lx-def 112 (lambda (lx a b c d e f)                                    ; setsid: not for a group's first
  (if (find (lx-pid lx) (lx-all (lx-top lx)) :key #'lx-group) -1 (setf (lx-ctty lx) nil (lx-session lx) (lx-pid lx) (lx-group lx) (lx-pid lx)))))
(lx-def 111 (lambda (lx a b c d e f) (lx-group lx)))
(lx-def '(121 124) (lambda (lx a b c d e f)                             ; getpgid, getsid
  (let ((p (if (zerop a) lx (find a (lx-all (lx-top lx)) :key #'lx-pid)))) (cond ((null p) -3) ((= 124 (lxt-call *lx-thread*)) (lx-session p)) (t (lx-group p))))))

(defun lx-strings (lx va)
  (let ((l nil) (n 0))
    (loop (let ((p (if (zerop va) 0 (lx-r64 lx va))))
            (when (zerop p) (return (nreverse l)))
            (push (lx-string lx p 131072 -7) l) (setq va (+ va 8) n (+ n 9 (length (car l)))) (when (> n #x100000) (lx-fail -7))))))
(defun lx-head (node n)
  "The first N bytes of NODE, a string."
  (let* ((s (make-string (min n (lxn-size node)))) (b (lx-node-bytes node 0 (length s))))
    (dotimes (i (length s) s) (setf (char s i) (code-char (aref b i))))))
(defun lx-program (lx path args)
  "The ELF file PATH is, or the one its first line names, its path and the arguments for it; or an error."
  (dotimes (i 4 -40)
    (let* ((n (lx-lookup lx path)) (h (if (and n (eq (lxn-kind n) :file)) (lx-head n 256) "")))
      (cond ((null n) (return -2))
            ((not (logtest #o111 (lxn-mode n))) (return -13))
            ((and (> (length h) 3) (string= "ELF" (subseq h 1 4))) (return (list n path args)))
            ((and (> (length h) 2) (string= "#!" (subseq h 0 2)))
             (let* ((line (string-trim " " (subseq h 2 (position #\Newline h)))) (k (position #\Space line)))
               (setq args (append (list (subseq line 0 k)) (if k (list (string-trim " " (subseq line k))) nil) (list path) (cdr args)) path (first args))))
            (t (return -8))))))
(defun lx-begin (lx program env)
  "Fill LX's new space with PROGRAM, and give it its first thread."
  (let* ((path (lx-norm (second program))) (path (if (string= path "/proc/self/exe") (lx-exe lx) path)) (main (progn (setf (lx-exe lx) path (lx-args lx) (third program) (lx-next lx) #x7F0000000000) (lx-forget-maps lx) (prog1 (lx-load lx (first program) #x555555554000) (lx-label lx 0 +sp-end+ path))))
         (ld (and (fourth main) (or (lx-lookup lx (fourth main)) (error "linux: no ~A" (fourth main))))) (interp (and ld (prog1 (lx-load lx ld #x7F8000000000) (lx-label lx 0 +sp-end+ (fourth main))))))
    (setf (lx-brk0 lx) (fifth main) (lx-brk lx) (fifth main))
    (make-user-context (lx-space lx) (first (or interp main)) (lx-stack lx (third program) env main interp))))
(lx-def 59 (lambda (lx a b c d e f)                                     ; execve
  (let ((program (lx-program lx (lx-path lx -100 a) (lx-strings lx b))) (env (lx-strings lx c)) (th *lx-thread*) (limit (space-limit (lx-space lx))))
    (if (integerp program) program
        (progn
          (lx-leave-space lx) (lx-new-space lx limit)
          (dolist (o (lx-threads lx)) (unless (eq o th) (lx-drop-thread lx o)))
          (dolist (x (lx-fds lx)) (when (lx-marked-p lx (car x)) (lx-close lx (car x))))
          (setf (lx-sigs lx) (remove-if-not (lambda (x) (= 1 (second x))) (lx-sigs lx)))        ; ignored stays ignored
          (setf (lxt-context th) (lx-begin lx program env) (lxt-tid th) (lx-pid lx) (lxt-clear th) 0 (lxt-alt th) nil)
          (list :next))))))

(defvar *lx-open* nil "The threads whose waits have to be asked whether they are over.")
(defvar *lx-seen* 0 "*LX-STAMP* when those last were.")
(defvar *lx-all-at* 0 "And when, whether or not there was news.")
(defvar *lx-sure-at* 0 "When all waits were looked at, though nobody was told of anything,")
(defvar *lx-missed* 0 "and how many of them were over: somebody forgot LX-NEWS.  *LX-MISTAKES* has the first ones' syscalls.")
(defun lx-line-up (th)
  "TH can go on, when it is its turn."
  (unless (lxt-lined th)
    (let ((top (lx-top (lxt-process th))) (c (list th)))
      (setf (lxt-lined th) t)
      (if (lx-line top) (setf (cdr (lx-line-end top)) c (lx-line-end top) c) (setf (lx-line top) c (lx-line-end top) c)))))
(defun lx-line-next (top)
  "The thread of TOP's whose turn it is, or NIL.  One that began to wait since it lined up leaves the line here."
  (loop
    (let ((c (lx-line top)))
      (when (null c) (return nil))
      (let ((th (car c)))
        (setf (lx-line top) (cdr c) (lxt-lined th) nil)
        (unless (or (lxt-wait th) (lx-dead (lxt-process th)) (lx-stopped (lxt-process th))) (lx-line-up th) (return th))))))
;;; A letter typed into a program can take sixty turns of that and of a server it talks with, a few hundred microseconds
;;; each.  One that computes takes a whole tick each time, and with a turn after every one of them makes that five times as
;;; slow.  So who waited comes before who last ran until the tick, in all environments; but those have one tick in four.
(defvar *lx-busy-at* 0 "When a thread that was BUSY last had a turn.")
(defconstant +lx-busy-wait+ 3000000 "How long all of them are passed by at most, in ns.")
(defun lx-line-first (tops now)
  "The thread whose turn it is and its first process, the first of TOPS being asked first; or NIL."
  (let ((late (not (< -1 (- now *lx-busy-at*) +lx-busy-wait+))) (any nil))
    (unless late
      (dolist (top tops)
        ;; the line is left as it is when its first is a busy one: then look for another behind it, and bring it forward
        (let ((c (lx-line top)) (before nil))
          (loop while c do
            (let ((th (car c)))
              (cond ((or (lxt-wait th) (lx-dead (lxt-process th)) (lx-stopped (lxt-process th)) (not (lxt-busy th)))
                     (if before (setf (cdr before) (cdr c)) (setf (lx-line top) (cdr c)))
                     (when (eq c (lx-line-end top)) (setf (lx-line-end top) before))
                     (setf (lxt-lined th) nil)
                     (unless (or (lxt-wait th) (lx-dead (lxt-process th)) (lx-stopped (lxt-process th)))
                       (lx-line-up th) (return-from lx-line-first (values th top)))
                     (setq c (if before (cdr before) (lx-line top))))
                    (t (setq any t before c c (cdr c)))))))))
    (when (or late any)
      (dolist (top tops) (let ((th (lx-line-next top))) (when th (when (lxt-busy th) (setq *lx-busy-at* now)) (return-from lx-line-first (values th top))))))
    nil))
(defun lx-answer (th rax) (setf (sp-reg (lxt-context th) :rax) rax (lxt-busy th) nil (lxt-wait th) nil (lxt-until th) nil (lxt-check th) nil) (lx-line-up th) t)
(defun lx-told-p (f)
  "Whether LX-NEWS is called whenever F becomes ready: then who waits for F need not ask."
  (case (lxf-kind f)
    ((:event :pipe-r :sock :timer :binder) t)
    (:epoll (and (< *lx-nested* 5) (let ((*lx-nested* (+ 1 *lx-nested*))) (every (lambda (w) (or (= (third w) #x40000000) (lx-told-p (second w)))) (lxf-data f)))))
    (t nil)))
(defun lx-rings (f now)
  "When F, a timer or an epoll that watches some, goes off next, after NOW; or NIL."
  (case (lxf-kind f)
    (:timer (let ((d (lxf-data f))) (if (and d (< now (first d))) (first d) nil)))      ; once it went off nothing is new till it is read
    (:epoll (and (< *lx-nested* 5)
                 (let ((*lx-nested* (+ 1 *lx-nested*)) (soon nil))
                   (dolist (w (lxf-data f) soon) (when (member (lxf-kind (second w)) '(:timer :epoll)) (let ((a (lx-rings (second w) now))) (when (and a (or (null soon) (< a soon))) (setq soon a))))))))
    (t nil)))
(defun lx-rang-p (f now)
  "Whether F, or a timer that it watches, has gone off by NOW."
  (case (lxf-kind f)
    (:timer (let ((d (lxf-data f))) (and d (>= now (first d)))))
    (:epoll (and (< *lx-nested* 5) (let ((*lx-nested* (+ 1 *lx-nested*))) (some (lambda (w) (lx-rang-p (second w) now)) (lxf-data f)))))
    (t nil)))
(defun lx-by-clock (at) (when (< at *lx-soon*) (setq *lx-soon* at)))
(defun lx-listen (th now)
  "TH goes on waiting, by a function: see that it is asked when that may be over."
  (let ((files (lxt-files th)))
    (setf (lxt-open th) nil (lxt-check th) nil)
    (cond ((eq files t))
          ((and files (every #'lx-told-p files))
           (dolist (f files)
             (when (nthcdr 64 (lxf-waits f)) (setf (lxf-waits f) (remove-if-not (lambda (x) (functionp (lxt-wait x))) (lxf-waits f))))
             (pushnew th (lxf-waits f))
             (let ((at (lx-rings f now))) (when (and at (or (null (lxt-check th)) (< at (lxt-check th)))) (setf (lxt-check th) at) (lx-by-clock at)))))
          (t (setf (lxt-open th) t) (unless (lxt-listed th) (setf (lxt-listed th) t) (push th *lx-open*))))))
(defun lx-park (th wait until late &optional files)
  "TH waits: WAIT is what for, a list, or a function that gives its RAX when that is over.  At UNTIL it is, with LATE.
   FILES: LXT-FILES."
  (setf (lxt-wait th) wait (lxt-until th) until (lxt-late th) late (lxt-files th) files (lxt-open th) nil (lxt-check th) nil)
  (when until (lx-by-clock until))
  (when (functionp wait)
    (let ((now (lx-ns (lx-top (lxt-process th)))))
      (lx-listen th now)
      ;; a timer that went off since it was asked would not be asked again
      (when (or (lxt-open th) (and (consp files) (some (lambda (f) (lx-rang-p f now)) files))) (lx-rouse th)))))
(defun lx-look-at (th now)
  "If TH's wait is over, it can go on, with its answer."
  (let ((w (lxt-wait th)) (p (lxt-process th)))
    (unless (or (null w) (lx-dead p) (lx-stopped p))
      (let ((r (and (functionp w) (lx-guarded :wait (catch 'lx-fail (funcall w))))))
        (cond ((or (lx-dead p) (not (eq w (lxt-wait th)))))
              ((and (consp r) (eq (car r) :exit)) (lx-end p (second r)))
              (r (lx-answer th r))
              ((and (lxt-until th) (>= now (lxt-until th))) (lx-answer th (lxt-late th)))
              ((functionp w) (lx-listen th now)))))))
(defun lx-look-told (now) (loop while *lx-look* do (dolist (th (shiftf *lx-look* nil)) (setf (lxt-looked th) nil) (lx-look-at th now))))
(defun lx-look-open (now)
  (let ((keep nil))
    (dolist (th (shiftf *lx-open* nil))
      (when (lxt-open th) (lx-look-at th now))
      (if (and (lxt-open th) (functionp (lxt-wait th)) (not (lx-dead (lxt-process th)))) (push th keep) (setf (lxt-listed th) nil)))
    (setq *lx-open* (nreconc keep *lx-open*))))
(defun lx-look-late (now)
  "The waits that are over by the clock."
  (setq *lx-soon* #xFFFFFFFFFFFFFF)
  (dolist (top *lx-tops*)
    (dolist (th (lx-queue top))
      (when (and (lxt-wait th) (not (lx-dead (lxt-process th))) (not (lx-stopped (lxt-process th))))
        (when (or (and (lxt-until th) (>= now (lxt-until th))) (and (lxt-check th) (>= now (lxt-check th)))) (lx-look-at th now))
        (when (lxt-until th) (lx-by-clock (lxt-until th))) (when (lxt-check th) (lx-by-clock (lxt-check th)))))))
(defun lx-look-sure (now)
  (dolist (top *lx-tops*)
    (dolist (th (lx-queue top))
      (when (and (functionp (lxt-wait th)) (not (lxt-open th)) (not (lxt-looked th)) (null (lxt-check th)))
        (lx-look-at th now)
        (when (null (lxt-wait th)) (when (< *lx-missed* 50) (setq *lx-missed* (+ 1 *lx-missed*)) (push (list :missed (lxt-call th)) *lx-mistakes*)))))))
(defun lx-alarms (lx now)
  "Tell the processes whose alarm rings by NOW: whether any may."
  (let ((any nil))
    (dolist (p (if (some #'lx-alarm (lx-all lx)) (copy-list (lx-all lx)) nil) any)
      (let ((a (lx-alarm p)))
        (when (and a (not (lx-dead p)))
          (setq any t)
          (when (>= now (first a)) (setf (lx-alarm p) (if (zerop (second a)) nil (list (max now (+ (first a) (second a))) (second a)))) (lx-tell p 14)))))))
(defvar *lx-rest* nil "What to do with the time when no thread can go on, a function of the ns that has lasted; NIL: halt.")
(defvar *lx-stop* nil "Set to T by another thread: LINUX-GO ends the program, (:EXIT :STOPPED); LINUX-GO-ON returns.")
(defvar *lx-tickers* nil "Functions of the time in ns that are called again and again while programs run or wait.")
(defun lx-next-thread (tops end)
  "The thread whose turn it is and which of TOPS, first processes, it belongs to, the first of them being asked
   first; after waiting for one if need be.  :STUCK and one of whose threads none will ever go on; :TIME at END.
   After 2 ms of waiting the processor rests between the timer's ticks."
  (loop with since = (lx-ns (first tops)) with all = nil do
    (when *lx-keeper* (funcall *lx-keeper* :tick nil nil nil))
    (let* ((now (lx-ns (first tops))) (heard nil))
      (dolist (f *lx-tickers*) (funcall f now))
      (dolist (lx tops) (let ((a (lx-alarms lx now)) (b (lx-heard-p lx))) (when (or a b) (push lx heard))))
      (when (or all (not (< -1 (- now *lx-all-at*) 2000000))) (setq all t *lx-all-at* now))
      (when (>= now *lx-soon*) (lx-look-late now))
      (lx-look-told now)
      (when (or all (/= *lx-seen* *lx-stamp*)) (setq *lx-seen* *lx-stamp*) (lx-look-open now))
      (unless (< -1 (- now *lx-sure-at*) 100000000) (setq *lx-sure-at* now) (lx-look-sure now))
      (multiple-value-bind (th lx) (lx-line-first tops now) (when th (return-from lx-next-thread (values th lx))))
      (cond ((or *lx-stop* (and end (>= now end))) (return :time))
            ((or *lx-look* (not all)) (setq all t))                      ; nobody by the news: look at everything
            (t (dolist (lx tops) (unless (or (lx-session-p lx) (member lx heard) (some #'lxt-until (lx-queue lx))) (return-from lx-next-thread (values :stuck lx))))
               (when (> (- now since) 2000000) (if *lx-rest* (funcall *lx-rest* (- now since)) (sp-stub #x540))))))))

;;; ---- the personality ----

(defvar *lx-check* nil "For tests: a number N; every Nth syscall the space's tables are looked at, SP-CHECK.")
(defvar *lx-heap* 0 "The part of the heap that was taken when last asked,")
(defvar *lx-live* 1 "and after the last collection: what cannot be more than doubled before the next one needs no other.")
(defun lx-heap-tight-p ()
  "Whether what programs made Lisp keep fills its heap: what is left of it after a collection."
  (let ((now (sp-heap-part)))
    (when (< now *lx-heap*) (setq *lx-live* now))
    (setq *lx-heap* now)
    (when (and (> now 7/8) (> *lx-live* 3/8))
      (gc) (setq *lx-heap* (sp-heap-part) *lx-live* *lx-heap*)
      (> *lx-live* 3/4))))
(defun lx-serve (c)
  (let ((top (lx-top *linux*)) (n (sp-reg c :rax)))
    (setf (lx-calls top) (+ 1 (lx-calls top)))
    (let ((r (lx-guarded n (lx-answer-call c))))
      (cond ((and (logtest (lx-calls top) 63) (not *lx-check*)) r)
            ((and *lx-check* (zerop (mod (lx-calls top) *lx-check*)) (not (lx-dead *linux*)) (sp-check (lx-space *linux*)))
             (push (list :tables n (sp-check (lx-space *linux*))) *lx-mistakes*) (list :exit (list :tables n)))
            ((and (zerop (logand (lx-calls top) 63)) (lx-heap-tight-p)) (list :exit (list :bug n "it fills Modus's heap")))
            (t r)))))
(defun lx-answer-call (c)
  "Answer C's syscall: NIL, :NEXT for another thread's turn, or how the program ended."
  (let* ((lx *linux*) (th *lx-thread*) (n (sp-reg c :rax)) (fn (gethash n *lx-calls*)))
    (setf (lxt-call th) n)
    (if (= n 15) (if (eql -14 (catch 'lx-fail (lx-sigreturn lx th))) (list :exit (list :signal 11 0 0)) (lx-unmasked lx th))
        (let ((r (if fn (catch 'lx-fail (funcall fn lx (sp-reg c :rdi) (sp-reg c :rsi) (sp-reg c :rdx) (sp-reg c :r10) (sp-reg c :r8) (sp-reg c :r9)))
                     (progn (pushnew n (lx-unknown (lx-top lx))) -38))))
          (when *linux-trace* (push (list n (sp-reg c :rdi) (sp-reg c :rsi) (sp-reg c :rdx) (if (consp r) (car r) r) (lxt-tid th)) *linux-trace*))
          (if (not (consp r))
              (progn (setf (sp-reg c :rax) r) (if (lxt-pending th) (lx-unmasked lx th) nil))
              (case (car r)
                (:set (setf (sp-reg c (second r)) (third r) (sp-reg c :rax) 0) nil)
                (:wait (lx-park th (second r) (third r) (fourth r) (fifth r))
                 (or (and (lxt-pending th) (lx-unmasked lx th)) :next))
                (:send (setf (sp-reg c :rax) (fourth r)) (lx-send lx (second r) (third r) (or (fifth r) '(0 . 128))))
                ((:gone :next) :next)
                (t r)))))))
;;; An instruction that programs for newer processors have, and this one may not: MOVBE, a number to or from memory the other way
;;; round (Intel's from Haswell on; those before, as Ivy Bridge, know all else of what Android's makers compile for).
(defvar *lx-registers* (vector :rax :rcx :rdx :rbx :rsp :rbp :rsi :rdi :r8 :r9 :r10 :r11 :r12 :r13 :r14 :r15) "As instructions number them.")
(defvar *lx-stood-in* 0 "How many instructions LX-STAND-IN did.")
(defun lx-stand-in (lx c)
  "Do the instruction that the processor does not know, if it is a MOVBE: T, the address that it could not reach, or NIL for another one."
  (let* ((rip (sp-reg c :rip)) (b (or (lx-get lx rip 15) (lx-get lx rip (- 4096 (logand rip 4095))))) (n (length b)) (at 0) (short nil) (base 0) (rex 0))
    (flet ((next () (if (< at n) (prog1 (aref b at) (setq at (+ at 1))) (return-from lx-stand-in nil)))
           (reg (i) (sp-reg c (svref *lx-registers* i))))
      (flet ((number (k) (let ((r 0)) (dotimes (i k) (setq r (logior r (ash (next) (* 8 i))))) (if (logbitp (- (* 8 k) 1) r) (- r (ash 1 (* 8 k))) r))))
        (let ((x (next)))
          (loop (case x (#x66 (setq short t)) (#x64 (setq base (sp-reg c :fs))) (#x65 (setq base (sp-reg c :gs))) ((#x26 #x2E #x36 #x3E)) (t (return))) (setq x (next)))
          (when (= #x40 (logand x #xF0)) (setq rex x x (next)))
          (unless (and (= x #x0F) (= (next) #x38)) (return-from lx-stand-in nil)))
        (let* ((op (next)) (m (next)) (mod (ash m -6)) (r (logior (logand 7 (ash m -3)) (if (logtest rex 4) 8 0))) (rm (logand m 7)) (to 0)
               (k (cond ((logtest rex 8) 8) (short 2) (t 4))))
          (when (or (not (<= #xF0 op #xF1)) (= mod 3)) (return-from lx-stand-in nil))
          (cond ((= rm 4)
                 (let* ((s (next)) (i (logior (logand 7 (ash s -3)) (if (logtest rex 2) 8 0))))
                   (unless (= i 4) (setq to (ash (reg i) (ash s -6))))
                   (if (and (= 5 (logand s 7)) (= mod 0)) (setq to (+ to (number 4)))
                       (setq to (+ to (reg (logior (logand s 7) (if (logtest rex 1) 8 0))))))))
                ((and (= rm 5) (= mod 0)) (let ((d (number 4))) (setq to (+ rip at d))))
                (t (setq to (reg (logior rm (if (logtest rex 1) 8 0))))))
          (case mod (1 (setq to (+ to (number 1)))) (2 (setq to (+ to (number 4)))))
          (setq to (logand (+ to base) #xFFFFFFFFFFFFFFFF))
          (if (= op #xF0)
              (let ((v (and (< to +sp-end+) (lx-get lx to k))) (x 0))
                (unless v (return-from lx-stand-in to))
                (dotimes (i k) (setq x (logior (ash x 8) (aref v i))))
                (setf (sp-reg c (svref *lx-registers* r)) (if (= k 2) (logior (logand (reg r) #xFFFFFFFFFFFF0000) x) x)))
              (let ((v (make-array k :element-type '(unsigned-byte 8))) (x (reg r)))
                (dotimes (i k) (setf (aref v (- k 1 i)) (logand 255 (ash x (* -8 i)))))
                (unless (and (< to +sp-end+) (lx-put lx to v)) (return-from lx-stand-in to))))
          (setf (sp-reg c :rip) (+ rip at))
          (setq *lx-stood-in* (+ 1 *lx-stood-in*))
          t)))))

(defun lx-fault (c)
  (let* ((lx *linux*) (v (sp-reg c :vector)) (cr2 (sp-reg c :cr2)) (err (sp-reg c :error)) (done (and (= v 6) (lx-stand-in lx c)))
         (r (and (= v 14) (< cr2 #x7FFFFFFFF000) (or (zerop (logand err 16)) (let ((m (lx-find lx cr2))) (and m (logtest 4 (vma-prot m)))))
                 (lx-page lx cr2 (logtest err 2))))
         (sig (case v ((13 14) 11) (0 8) (6 4) ((1 3) 5) (17 7) (t 8))))
    (when (member r '(:past :watched)) (setq sig 7))
    (cond ((or (eq r t) (eq done t)) nil)
          ((eq r :full) (list :exit :out-of-memory))
          (done (unless (lx-signal lx *lx-thread* 11 1 done) (list :exit (list :signal 11 (sp-reg c :rip) done))))
          ((lx-signal lx *lx-thread* sig (case v (14 (cond ((eq r :watched) 2) ((lx-find lx cr2) 2) (t 1))) (13 128) (t 1)) (if (= v 14) cr2 (sp-reg c :rip))) nil)
          (t (list :exit (list :signal sig (sp-reg c :rip) cr2))))))
(defun lx-turn (th)
  "Run TH until it waits, is gone or has had a tick: NIL, or how the program ended."
  (let ((c (lxt-context th)) (*lx-thread* th) (*linux* (lxt-process th)) (began (lx-ns (lx-top (lxt-process th)))) (enough nil))
    (loop
      (let ((l *sp-chunks*))                                    ; the same list as last time is as long
        (unless (and l (eq l enough)) (if (nthcdr *lxk-reserve* l) (setq enough l) (lxk-make-room))))
      (let ((r (case (sp-enter c) (:syscall (prog1 (lx-serve c) (when *lx-keeper* (funcall *lx-keeper* :tick nil nil nil)))) (:fault (lx-guarded :fault (lx-fault c))) (t (when (> (- (lx-ns (lx-top *linux*)) began) 600000) (setf (lxt-busy th) t)) :next))))
        (cond (r (return (if (eq r :next) nil r))) ((or (lx-dead *linux*) (lx-stopped *linux*)) (return nil)))))))       ; it may have ended itself
(defun linux-stop (lx) "End LX and all its children, and take their memory back."
  (dolist (p (copy-list (lx-all lx))) (lx-end p :stopped)) (when (lx-session-p lx) (lx-end lx :stopped)) (lx-settle lx) (setq *lx-tops* (remove lx *lx-tops*))
  (when (lx-frozen lx) (linux-thawed-over lx))
  (when *lx-keeper* (funcall *lx-keeper* :sync nil nil nil)))
(defun linux-go-on (tops &key seconds)
  "Run TOPS, first processes, and all their children, a turn each, until one of TOPS has ended: which, and
   (:EXIT how), which is its children's end too; or one that LINUX-ADD put in a session, and how: its children go on
   (unless LX-OVER, a function of it, says that it is all right).
   Or for SECONDS, or until *LX-STOP*: NIL and (:TIME).
   Those of one see nothing of another's: not its processes, names or files, but for directories put in both trees."
  (let ((end (and seconds (+ (lx-ns (first tops)) (* 1000000000 seconds)))) (tops (copy-list tops)))
    (loop
      (when (or *lx-stop* (and end (>= (lx-ns (first tops)) end))) (return (values nil (list :time))))
      (dolist (lx tops) (when (lx-ended lx) (let ((p (pop (lx-ended lx)))) (unless (and (lx-over p) (lx-do (lx-over p) p)) (return-from linux-go-on (values p (cons :exit (lx-dead p))))))))
      (multiple-value-bind (th lx) (lx-guarded :turns (lx-next-thread tops end))
        (unless (eq th :time)
          (let* ((lx (or lx (first tops))) (r (cond ((eq th :stuck) (list :exit :stuck)) ((consp th) th) (t (lx-guarded :turn (lx-turn th))))))
            (when (eq (car r) :exit) (lx-end (if (or (eq th :stuck) (consp th)) lx (lxt-process th)) (second r)))
            (when (lx-dead lx) (linux-stop lx) (return (values lx (cons :exit (lx-dead lx)))))
            (when (cdr tops) (setq tops (append (remove lx tops) (list lx))))))))))
(defun linux-go (lx &key seconds)
  "Run LX and its children to its end, (:EXIT how), which is theirs too; or for SECONDS, (:TIME)."
  (setq *lx-stop* nil)
  (multiple-value-bind (top r) (linux-go-on (list lx) :seconds seconds)
    (cond (top r)
          (*lx-stop* (setq *lx-stop* nil) (linux-stop lx) (list :exit :stopped))
          (t r))))

;;; ---- a program ----

(defun lx-load (lx f base)
  "Map the ELF file F, moved by BASE if it may be: (entry phdr phnum interpreter end base)."
  (unless (or (lxn-addr f) (lx-node-share lx f)) (error "linux: no memory for a program"))
  (labels ((at (off)                                          ; the address of its byte OFF
             (unless (< -1 off (lxn-size f)) (error "linux: a program with a piece missing"))
             (+ (or (lx-node-frame lx f (ash off -12) nil) (error "linux: no memory for a program")) (logand off 4095)))
           (u64 (off) (sp-get64 (at off)))
           (show (lo hi prot off) (if (lxn-addr f) (lx-map lx lo hi prot (+ (lxn-addr f) off)) (lx-map lx lo hi prot nil f off))))
    (unless (and (> (lxn-size f) 64) (= (sp-get32 (at 0)) #x464C457F) (= (sp-get16 (at 18)) 62) (<= (sp-get16 (at 56)) 64)) (error "linux: not an x86-64 program"))
    (let ((ph (u64 32)) (n (sp-get16 (at 56))) (interp nil) (end 0) (phdr 0))
      (when (= (sp-get16 (at 16)) 2) (setq base 0))
      (dotimes (i n)
        (let* ((p (+ ph (* 56 i))) (type (sp-get32 (at p))) (flags (sp-get32 (at (+ p 4)))) (off (u64 (+ p 8)))
               (va (+ base (u64 (+ p 16)))) (fs (u64 (+ p 32))) (ms (u64 (+ p 40)))
               (prot (logior (if (logtest flags 4) 1 0) (if (logtest flags 2) 2 0) (if (logtest flags 1) 4 0))))
          (unless (or (zerop fs) (<= (+ off fs) (lxn-size f)) (not (member type '(1 3)))) (error "linux: a program with a piece missing"))
          (when (= type 3) (when (> fs 4096) (error "linux: no such interpreter")) (setq interp (string-right-trim (list (code-char 0)) (map 'string #'code-char (lx-node-bytes f off fs)))))
          (when (and (= type 1) (> ms 0))
            (let* ((lo (logand va (lognot 4095))) (src (logand off (lognot 4095))) (fend (+ va fs)) (whole (logand fend (lognot 4095))) (hi (lx-up (+ va ms))))
              (when (<= off ph (+ off fs)) (setq phdr (+ va (- ph off))))
              (cond ((= ms fs) (show lo hi prot src))
                    (t (lx-map lx lo hi prot)
                       (when (> whole lo) (show lo whole prot src))
                       (when (> fend whole)                      ; the file's last bytes, zeroes after them
                         (let ((fr (lx-frame lx))) (sp-move fr (at (+ src (- whole lo))) (- fend whole)) (sp-show (lx-space lx) whole fr prot t)))))
              (setq end (max end hi))))))
      (list (+ base (u64 24)) phdr n interp end base))))

;;; The time without a syscall: what Linux calls the vDSO.  Some programs ask what time it is twenty thousand times a second, and a
;;; syscall here takes as long as hundreds of readings of the counter.  The C libraries find this page by the auxiliary vector.
;;; It divides the counter as GET-INTERNAL-REAL-TIME does.  Its bytes are test/x64-spaces/clock.c's, by gen-clock.sh.
(defparameter *lx-clock-hex*
  "7f454c4602010100000000000000000003003e0001000000000000000000000040000000000000000000000000000000
   000000004000380002004000000000000100000005000000000000000000000000000000000000000000000000000000
   001000000000000000100000000000000010000000000000020000000400000080020000000000008002000000000000
   800200000000000020010000000000002001000000000000080000000000000003000000080000000400000003000000
   060000000000000000000000070000000000000002000000010000000500000000000000000000000300000001000000
   010000000600000081343001044500810100000005000000070000007e55dd7100ca1bb0864b85e60d8e1e8294789e7c
   19a3436e8b2ac6260000000000000000000000000000000000000000000000000800000022000800a003000000000000
   95000000000000001600000012000800400400000000000083000000000000001d000000220008004004000000000000
   83000000000000002a00000012000800d00400000000000057000000000000003100000022000800d004000000000000
   57000000000000000100000012000800a0030000000000009500000000000000460000001100f1ff0000000000000000
   0000000000000000005f5f7664736f5f636c6f636b5f67657474696d65005f5f7664736f5f67657474696d656f666461
   79005f5f7664736f5f74696d65006c696e75782d7664736f2e736f2e31004c494e55585f322e36000000020002000200
   02000200020002000100010001000100a1bfee0d140000001c00000036000000000000000100000002000100f675ae03
   140000000000000046000000000000000e00000000000000360000000000000010000000000000000000000000000000
   0400000000000000b000000000000000f5feff6f00000000e8000000000000000500000000000000e801000000000000
   060000000000000028010000000000000a0000000000000050000000000000000b000000000000001800000000000000
   fcffff6f000000004802000000000000fdffff6f0000000002000000000000001e000000000000000200000000000000
   f0ffff6f0000000038020000000000000000000000000000000000000000000000000000000000000000000000000000
   000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   0000000000000000000000000000000083ff0b760b4863ffb8e40000000f05c389f941ba2109000053488d3d000c0000
   41d3fa4183e201660f1f840000000000488b0f0faee80f314c8b1de90b00004531c9488b1de70b00004585d274074c8b
   0de30b00004c8b074c39c175d383e10175ce48c1e22089c04809d031d249f7f34801d85b4a8d0c084869c240420f0031
   d248890e49f7f34869c0e80300004889460831c0c366662e0f1f8400000000004989fa4885ff7478488d35710b000090
   488b0e0faee80f314c8b0d690b00004c8b056a0b00004c8b1d6b0b0000488b3e4839f975db83e10175d648c1e22089c0
   4d01d84809d031d249f7f14901c04869c240420f0031d24d890249f7f14869c8e803000048b8cff753e3a59bc42048f7
   e948c1f93f48c1fa074829ca4989520831c0c366662e0f1f84000000000066904989f9488d35e60a0000660f1f440000
   488b0e0faee80f314c8b15d90a00004c8b05da0a00004c8b1ddb0a0000488b3e4839f975db83e10175d648c1e22089c0
   4d01d84809d031d249f7f24c01c04d85c97403498901c3")
(defvar *lx-clock-bytes* nil "Those, once they were needed.")
(defconstant +lx-clock-at+ #x7FFFFFFFE000)
(defun lx-clock-bytes ()
  (or *lx-clock-bytes*
      (let* ((n (floor (count-if (lambda (c) (>= (sp-hex c) 0)) *lx-clock-hex*) 2)) (v (make-array n :element-type '(unsigned-byte 8))) (i 0) (hi -1))
        (dotimes (k (length *lx-clock-hex*)) (let ((x (sp-hex (char *lx-clock-hex* k)))) (when (>= x 0) (if (< hi 0) (setq hi x) (setf (aref v i) (+ (* 16 hi) x) i (+ i 1) hi -1)))))
        (setq *lx-clock-bytes* v))))
(defun lx-set-clock (lx turn)
  "Write the numbers LX's clock page reckons with, as LX-NS and LX-START have them.  TURN is another even one each time."
  (let ((at (+ +lx-clock-at+ #xFC0)) (to (+ +lx-clock-at+ 4096)))
    (lx-protect lx +lx-clock-at+ to 3)
    (unless (lx-put lx at (lx-words turn (%pc-tsc-hz) (floor *lx-ahead* 1000000000) (lx-start lx))) (error "linux: no memory for the clock"))
    (lx-protect lx +lx-clock-at+ to 5)))
(defun lx-clock-page (lx)
  "Give LX its clock page: where it is, or NIL for a machine whose counter cannot be used."
  (when (> (%pc-tsc-hz) 0)
    (let ((end (+ +lx-clock-at+ 4096)))
      (lx-map lx +lx-clock-at+ end 3) (lx-label lx +lx-clock-at+ end "[vdso]")
      (unless (lx-put lx +lx-clock-at+ (lx-clock-bytes)) (error "linux: no memory for the clock"))
      (lx-set-clock lx 0) +lx-clock-at+)))
(defun lx-clock-again (lx)
  "LX's seconds are others now: its clock page is to know, if it has one.  It may have been stopped in the midst of reading it."
  (let ((v (lx-find lx +lx-clock-at+)))
    (when (and v (equal (vma-name v) "[vdso]")) (lx-set-clock lx (+ 2 (lx-r64 lx (+ +lx-clock-at+ #xFC0)))))))

(defun lx-stack (lx args env main interp)
  "The first stack: strings, then argc, argv, envp and the auxiliary vector.  Its RSP."
  (let ((p #x7FFFFFFFE000) (av nil) (ev nil) (rnd 0))
    (lx-map lx (- p 8388608) p 3)
    (lx-label lx (- p 8388608) p "[stack]") (setq p (- p 4096))                       ; Linux has something up here, and Modus's start-up reads a fixed length
    (flet ((str (s) (setq p (- p (length s) 1)) (lx-put lx p (concatenate 'vector (lx-ascii s) #(0))) p))
      (dolist (s (reverse args)) (push (str s) av))
      (dolist (s (reverse env)) (push (str s) ev))
      (setq p (logand (- p 32) (lognot 15)) rnd p)
      (lx-put lx rnd (or (sp-entropy 16) (let ((v (make-array 16))) (dotimes (i 16 v) (setf (aref v i) (random 256))))))
      (let* ((l (append (list (length av)) av '(0) ev '(0)
                        (list 3 (second main) 4 56 5 (third main) 6 4096 7 (if interp (sixth interp) 0) 8 0 9 (first main)
                              11 0 12 0 13 0 14 0 17 100 23 0 25 rnd 31 (car av))
                        (let ((clock (lx-clock-page lx))) (and clock (list 33 clock)))
                        '(0 0)))
             (sp (logand (- p (* 8 (length l))) (lognot 15))))
        (lx-put lx sp (apply #'lx-words l))
        sp))))

(defun linux-start (path args &key files (input "") (env '("PATH=/bin" "HOME=/" "TERM=dumb")) (cwd "/") net tty (limit 128))
  "A process that will run the program PATH with ARGS: LINUX-GO.  FILES is LINUX-ARCHIVE's list, or
   a LINUX-TREE, which then has what the program wrote.  TTY, (columns rows in out), is a terminal
   in place of INPUT and the output that is collected: LXTTY."
  (sp-init)
  (let* ((out (make-lxfile :path "pipe:[1]" :kind :out)) (in (make-lxfile :path "pipe:[0]" :kind :pipe-r :eof t))
         (lx (make-linux :root (if (listp files) (linux-tree files) files) :cwd cwd :net net :out out :pid 100 :group 100 :session 100
                         :start (max 0 (- (get-universal-time) 2208988800 (floor (get-internal-real-time) internal-time-units-per-second))))) (program nil))
    (lx-set-fds lx (list (cons 0 in) (cons 1 out) (cons 2 out)))
    (setf (lx-top lx) lx (lx-all lx) (list lx) (lxf-data in) (if (string= input "") nil (list (lx-ascii input))))
    (when tty
      (let ((y (make-lxtty :cols (first tty) :rows (second tty) :in (third tty) :out (fourth tty) :wide (or (fifth tty) 0) :high (or (sixth tty) 0) :group 100 :session 100)))
        (setf (lx-tty lx) y (lx-ctty lx) y)
        (let ((f (lx-add-tty lx y))) (lx-set-fds lx (list (cons 0 f) (cons 1 f) (cons 2 f))))))
    (setq program (lx-program lx path (cons path args)))
    (when (integerp program) (error "linux: ~A cannot be run: ~D" path program))
    (lx-new-space lx (* 256 limit))
    (lx-add-thread lx (make-lxthread :tid 100 :context (lx-begin lx program env)))
    (push lx *lx-tops*) lx))
(defun lx-nothing (&rest what) (declare (ignore what)) nil)
(defun linux-session (files)
  "What the programs that LINUX-ADD starts have in common, as those a first process starts do: the files, a tree;
   each other's names, sockets and the terminals; and their end, LINUX-STOP.  Itself it is no process: none sees it."
  (sp-init)
  (let ((lx (make-linux :root files :session-p t :start (max 0 (- (get-universal-time) 2208988800 (floor (get-internal-real-time) internal-time-units-per-second))))))
    (setf (lx-top lx) lx) (push lx *lx-tops*) lx))
(defun linux-add (top path args &key (env '("PATH=/bin" "HOME=/" "TERM=dumb")) (cwd "/") net tty out (limit 128))
  "A process in the session TOP that will run the program PATH with ARGS, the first of a session of its own in Linux's
   sense.  TTY as LINUX-START's; without one there is nothing to read, and OUT, a function of vectors, gets what
   it writes.  LINUX-GO-ON says when it ended."
  (let* ((pid (lx-next-id top)) (sink (make-lxfile :path "pipe:[1]" :kind :out :link (or out (list 'lx-nothing)))) (in (make-lxfile :path "pipe:[0]" :kind :pipe-r :eof t))
         (lx (copy-linux top)) (program nil))
    (setf (lx-session-p lx) nil (lx-guest lx) t (lx-over lx) nil (lx-pid lx) pid (lx-group lx) pid (lx-session lx) pid (lx-cwd lx) cwd (lx-net lx) (or net (lx-net top)) (lx-out lx) sink
          (lx-queue lx) nil (lx-line lx) nil (lx-line-end lx) nil (lx-all lx) nil (lx-ttys lx) nil (lx-ended lx) nil)
    (lx-set-fds lx (list (cons 0 in) (cons 1 sink) (cons 2 sink)))
    (setq program (lx-program lx path (cons path args)))
    (when (integerp program) (error "linux: ~A cannot be run: ~D" path program))
    (when tty
      (let* ((y (make-lxtty :cols (first tty) :rows (second tty) :in (third tty) :out (fourth tty) :wide (or (fifth tty) 0) :high (or (sixth tty) 0) :group pid :session pid)) (f (lx-add-tty top y)))
        (setf (lx-tty lx) y (lx-ctty lx) y) (lx-set-fds lx (list (cons 0 f) (cons 1 f) (cons 2 f)))))
    (lx-new-space lx (* 256 limit))
    (push lx (lx-all top))
    (let ((done nil))
      (unwind-protect (progn (lx-add-thread lx (make-lxthread :tid pid :context (lx-begin lx program env))) (setq done t))
        (unless done (setf (lx-guest lx) nil) (lx-end lx :stopped) (when (lx-tty lx) (setf (lx-ttys top) (remove (lx-tty lx) (lx-ttys top)))))))
    lx))
(defun linux-end (lx)
  "End LX, one that LINUX-ADD started, and all it started that did not leave its group or its terminal; LINUX-GO-ON has no word of it."
  (setf (lx-guest lx) nil)
  (dolist (p (copy-list (lx-all (lx-top lx)))) (when (or (eq p lx) (= (lx-session p) (lx-session lx))) (lx-end p :stopped)))
  (setf (lx-guest lx) t) (lx-tty-over lx) (setf (lx-ended (lx-top lx)) (remove lx (lx-ended (lx-top lx)))))
(defun linux-output (lx) (apply #'concatenate 'string (reverse (lxf-data (lx-out lx)))))
(defun linux-run (path args &rest keys &key seconds &allow-other-keys)
  "Run a program to its end: how it ended, its output, the syscalls it missed, how many it made and
   the KB it owned."
  (let* ((lx (apply #'linux-start path args :allow-other-keys t keys)) (r (linux-go lx :seconds seconds)))
    (linux-stop lx)
    (list r (linux-output lx) :missed (lx-unknown lx) :calls (lx-calls lx) :kb (* 4 (space-used (lx-space lx))))))
