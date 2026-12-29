;;;; x64-linux.lisp -- a Linux/x86-64 program in a space of its own (docs/spaces.md).
;;;;
;;;; A clean space: nothing of this image is mapped in it but the area S.  The Linux ABI is what
;;;; answers it (SPACE-SERVER, SPACE-FAULTER), ordinary Lisp all of it:
;;;;
;;;;   (linux-run "/bin/busybox" '("ls" "-l" "/etc") :files (linux-archive #x80000000))
;;;;     => (:exit 0), its output, and the syscalls it made that nothing here answers
;;;;
;;;; The program reaches what it is handed and no more: FILES, read-only and in memory, its
;;;; INPUT, a string, and its output, which is collected.  One process, one thread: no fork, no
;;;; clone, no socket; what is not here is ENOSYS and is recorded.

(in-package :modus-int)

(defstruct (linux (:conc-name lx-))
  (space nil) (vmas nil) (brk0 0) (brk 0) (next #x7F0000000000)
  (fds nil) (files nil) (input "") (inpos 0) (out nil)
  (sigs nil) (alt nil) (unknown nil) (calls 0) (args nil) (start 0) (exe ""))
(defstruct (vma (:conc-name vma-)) (lo 0) (hi 0) (prot 0) (src nil))   ; SRC: the frame LO shows, or NIL
(defstruct (lxfile (:conc-name lxf-)) (path "") (addr 0) (size 0) (mode 0) (pos 0) (kind :file)
  (data nil))                                      ; :TEXT: its bytes; :EVENT: its count; :EPOLL: ((fd events . datum) ...)

;;; ---- memory ----
;;; A page is mapped when it is first touched.  A page of a file shows the file's own frame until
;;; it is written; one that is the space's own has bit 9 of its entry set.

(defun lx-up (x) (logand (+ x 4095) (lognot 4095)))
(defun lx-find (lx va) (dolist (v (lx-vmas lx)) (when (and (<= (vma-lo v) va) (< va (vma-hi v))) (return v))))

(defun lx-pte (lx va) "The address of VA's entry, or 0." (sp-entry (lx-space lx) va 12 nil))
(defun lx-each-pte (lx lo hi fn)
  "FN of every entry there is for [LO, HI)."
  (let ((va lo))
    (loop
      (when (>= va hi) (return nil))
      (if (zerop (lx-pte lx va))
          (setq va (logand (+ va #x200000) (lognot #x1FFFFF)))
          (progn (funcall fn (lx-pte lx va)) (setq va (+ va 4096)))))))

(defun lx-unmap (lx lo hi)
  (let ((keep nil) (s (lx-space lx)))
    (dolist (v (lx-vmas lx))
      (let ((a (vma-lo v)) (b (vma-hi v)))
        (if (or (<= b lo) (<= hi a))
            (push v keep)
            (progn
              (when (< a lo) (push (make-vma :lo a :hi lo :prot (vma-prot v) :src (vma-src v)) keep))
              (when (< hi b) (push (make-vma :lo hi :hi b :prot (vma-prot v) :src (and (vma-src v) (+ (vma-src v) (- hi a)))) keep))
              (lx-each-pte lx (max a lo) (min b hi)
                           (lambda (e)
                             (let ((v (mem-ref e :u32)))
                               (unless (zerop (logand v #x200)) (push (logand v #xFFFFF000) (space-spare s)))
                               (sp-w e 0 0))))))))
    (setf (lx-vmas lx) keep)))
(defun lx-map (lx lo hi prot &optional src)
  (lx-unmap lx lo hi)
  (push (make-vma :lo lo :hi hi :prot prot :src src) (lx-vmas lx))
  lo)
(defun lx-set-pte (e frame prot own)
  "PROT as mmap has it: 1 read, 2 write, 4 execute.  A frame that is not the space's OWN is not written."
  (sp-w e (if (zerop (logand prot 4)) #x80000000 0)
        (logior frame (if (zerop prot) 0 5) (if (and own (not (zerop (logand prot 2)))) 2 0) (if own #x200 0))))
(defun lx-protect (lx lo hi prot)
  (let ((new nil))
    (dolist (v (lx-vmas lx))
      (let ((a (vma-lo v)) (b (vma-hi v)))
        (flet ((part (x y p) (when (< x y) (push (make-vma :lo x :hi y :prot p :src (and (vma-src v) (+ (vma-src v) (- x a)))) new))))
          (if (or (<= b lo) (<= hi a))
              (push v new)
              (progn (part a lo (vma-prot v)) (part (max a lo) (min b hi) prot) (part hi b (vma-prot v)))))))
    (setf (lx-vmas lx) new)
    (lx-each-pte lx lo hi
                 (lambda (e)
                   (let ((v (mem-ref e :u32)))
                     (unless (zerop v) (lx-set-pte e (logand v #xFFFFF000) prot (not (zerop (logand v #x200))))))))))

(defun lx-frame (lx)
  (let ((s (lx-space lx)))
    (if (space-spare s)
        (let ((f (pop (space-spare s)))) (sp-copy f 0 4096) f)
        (sp-own s))))
(defun lx-page (lx va write)
  "Give the program the page at VA, if it may have it: T, NIL, or :FULL."
  (let ((v (lx-find lx va)) (s (lx-space lx)))
    (cond ((or (null v) (zerop (logand (vma-prot v) (if write 2 7)))) nil)
          ((not (sp-room-p s)) :full)
          (t (let* ((page (logand va (lognot 4095))) (prot (vma-prot v)) (src (vma-src v)) (e (sp-entry s page 12 t)) (old (mem-ref e :u32)))
               (cond ((and src write)
                      (if (zerop (logand old #x200))
                          (let ((f (lx-frame lx))) (sp-copy f (+ src (- page (vma-lo v))) 4096) (lx-set-pte e f prot t) t)
                          nil))
                     ((not (zerop (logand old 1))) nil)
                     (t                                          ; and its neighbours, up to 16
                      (let ((n (if src 32 16)) (lo (logand page (if src #xFFFFFFFE0000 #xFFFFFFFF0000))))
                        (dotimes (i n t)
                          (let ((a (+ lo (* 4096 i))))
                            (when (and (<= (vma-lo v) a) (< a (vma-hi v)))
                              (let ((e (sp-entry s a 12 t)))
                                (when (zerop (mem-ref e :u32))
                                  (if src
                                      (lx-set-pte e (+ src (- a (vma-lo v))) prot nil)
                                      (lx-set-pte e (lx-frame lx) prot t)))))))))))))))

(defun lx-touch (lx va write)
  "The identity address of the program's byte VA, or NIL where it could not reach it itself."
  (and (< -1 va #x7FFFFFFFF000)
       (or (sp-walk (lx-space lx) va write)
           (and (eq t (lx-page lx va write)) (sp-walk (lx-space lx) va write)))))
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
(defun lx-put (lx va bytes)
  (lx-spans lx va (length bytes) t (lambda (p o k) (dotimes (i k) (setf (mem-ref (+ p i) :u8) (aref bytes (+ o i)))))))
(defun lx-get (lx va n)
  (let ((v (make-array n :element-type '(unsigned-byte 8))))
    (and (lx-spans lx va n nil (lambda (p o k) (dotimes (i k) (setf (aref v (+ o i)) (mem-ref (+ p i) :u8))))) v)))
(defun lx-put-from (lx va from n)
  "N bytes at the address FROM (a file's) to VA."
  (lx-spans lx va n t (lambda (p o k)
                        (if (and (zerop (logand 7 (logior p k (+ from o)))) (> k 64))
                            (sp-copy p (+ from o) k)
                            (dotimes (i k) (setf (mem-ref (+ p i) :u8) (mem-ref (+ from o i) :u8)))))))
(defun lx-string (lx va)
  (let ((l nil))
    (loop (let ((p (lx-touch lx va nil)))
            (when (or (null p) (zerop (mem-ref p :u8))) (return (coerce (nreverse l) 'string)))
            (push (code-char (mem-ref p :u8)) l) (setq va (+ va 1))))))
(defun lx-r64 (lx va) (let ((b (lx-get lx va 8)) (v 0)) (dotimes (i 8 v) (setq v (logior v (ash (aref b i) (* 8 i)))))))
(defun lx-ascii (s) (map 'vector #'char-code s))
(defun lx-words (&rest l)
  "Bytes of L, (bits . value) or a 64-bit value each, little end first."
  (let ((out nil))
    (dolist (x l) (let ((n (if (consp x) (ash (car x) -3) 8)) (v (if (consp x) (cdr x) x)))
                    (dotimes (i n) (push (logand 255 (ash v (* -8 i))) out))))
    (coerce (nreverse out) 'vector)))

;;; ---- files ----

(defun linux-archive (a)
  "The files QEMU's loader (or a boot loader) put at the address A: test/x64-spaces/archive.py."
  (unless (= (mem-ref a :u32) #x4152584C) (error "linux: no archive at ~X" a))
  (let ((p (+ a 8)))
    (loop repeat (mem-ref (+ a 4) :u32)
          collect (let ((n (mem-ref (+ p 12) :u32)) (s nil))
                    (dotimes (i n) (push (code-char (mem-ref (+ p 16 i) :u8)) s))
                    (prog1 (make-lxfile :path (coerce (nreverse s) 'string) :addr (+ a (mem-ref p :u32)) :size (mem-ref (+ p 4) :u32) :mode (mem-ref (+ p 8) :u32))
                      (setq p (+ p 16 (logand (+ n 3) (lognot 3)))))))))
(defun lx-norm (path)
  "PATH, absolute, without . and .. and doubled slashes."
  (let ((parts nil) (cur nil))
    (dolist (c (append (coerce path 'list) (list #\/)))
      (if (char= c #\/)
          (let ((w (coerce (reverse cur) 'string)))
            (cond ((or (string= w "") (string= w "."))) ((string= w "..") (pop parts)) (t (push w parts)))
            (setq cur nil))
          (push c cur)))
    (if parts (apply #'concatenate 'string (loop for w in (reverse parts) collect "/" collect w)) "/")))
(defun lx-under (dir path)
  "The name in DIR that leads to PATH, or NIL."
  (let ((d (if (string= dir "/") "/" (concatenate 'string dir "/"))))
    (when (and (> (length path) (length d)) (string= d (subseq path 0 (length d))))
      (let ((r (subseq path (length d)))) (subseq r 0 (or (position #\/ r) (length r)))))))
(defvar *lx-made* nil "((path . function of the process) ...): files that are the string it gives.")
(defun lx-lookup (lx path)
  (let* ((p (lx-norm path)) (p (if (string= p "/proc/self/exe") (lx-exe lx) p)) (f (find p (lx-files lx) :key #'lxf-path :test #'string=)) (m (assoc p *lx-made* :test #'string=)))
    (cond (f (copy-lxfile f))
          (m (let ((d (lx-ascii (funcall (cdr m) lx)))) (make-lxfile :path p :kind :text :mode #o100444 :data d :size (length d))))
          ((or (string= p "/") (some (lambda (g) (lx-under p (lxf-path g))) (lx-files lx)))
           (make-lxfile :path p :kind :dir :mode #o40755)))))
(defun lx-fd (lx n) (cdr (assoc n (lx-fds lx))))
(defun lx-new-fd (lx f)
  (let ((n 0)) (loop (if (assoc n (lx-fds lx)) (setq n (+ n 1)) (return))) (push (cons n f) (lx-fds lx)) n))
(defun lx-stat (f)
  (let ((ino (+ 1 (logand #xFFFFFF (sxhash (lxf-path f))))) (n (lxf-size f)))
    (lx-words 1 ino 1 (cons 32 (lxf-mode f)) (cons 32 0) (cons 32 0) (cons 32 0) (if (eq (lxf-kind f) :file) 0 #x8800)
              n 4096 (ash (+ n 511) -9) 0 0 0 0 0 0 0 0 0)))

;;; ---- syscalls ----

(defvar *lx-calls* (make-hash-table) "Number -> a function of (process a b c d e f), giving RAX.")
(defun lx-def (n fn) (dolist (n (if (consp n) n (list n))) (setf (gethash n *lx-calls*) fn)))
(defun lx-ok (n) (lx-def n (lambda (lx a b c d e f) 0)))

(defun lx-read (lx f va n)
  "Up to N bytes of F to VA: how many, or an error."
  (case (lxf-kind f)
    (:in (let* ((s (lx-input lx)) (k (min n (- (length s) (lx-inpos lx)))))
           (cond ((zerop k) 0)
                 ((lx-put lx va (lx-ascii (subseq s (lx-inpos lx) (+ k (lx-inpos lx))))) (setf (lx-inpos lx) (+ k (lx-inpos lx))) k)
                 (t -14))))
    (:file (let ((k (max 0 (min n (- (lxf-size f) (lxf-pos f))))))
             (if (lx-put-from lx va (+ (lxf-addr f) (lxf-pos f)) k) (progn (setf (lxf-pos f) (+ k (lxf-pos f))) k) -14)))
    (:text (let ((k (max 0 (min n (- (lxf-size f) (lxf-pos f))))))
             (if (lx-put lx va (subseq (lxf-data f) (lxf-pos f) (+ k (lxf-pos f)))) (progn (setf (lxf-pos f) (+ k (lxf-pos f))) k) -14)))
    (:event (let ((v (or (lxf-data f) 0))) (cond ((zerop v) -11) ((lx-put lx va (lx-words v)) (setf (lxf-data f) 0) 8) (t -14))))
    (:null 0) (:dir -21) (t -9)))
(defun lx-write (lx f va n)
  (case (lxf-kind f)
    (:out (let ((b (lx-get lx va n))) (if b (progn (push (map 'string #'code-char b) (lx-out lx)) n) -14)))
    (:event (setf (lxf-data f) (+ (or (lxf-data f) 0) (lx-r64 lx va))) 8)
    (:null n) (t -9)))
(defun lx-iov (lx fd va n fn)
  (let ((f (lx-fd lx fd)) (sum 0))
    (if (null f) -9
        (dotimes (i n sum)
          (let* ((k (lx-r64 lx (+ va 8 (* 16 i)))) (r (if (zerop k) 0 (funcall fn lx f (lx-r64 lx (+ va (* 16 i))) k))))
            (when (< r 0) (return (if (> sum 0) sum r)))
            (setq sum (+ sum r))
            (when (< r k) (return sum)))))))
(defun lx-open (lx path flags)
  (let ((f (if (string= path "/dev/null") (make-lxfile :path path :kind :null :mode #o20666) (lx-lookup lx path))))
    (cond ((null f) (if (zerop (logand flags #o100)) -2 -30))
          ((and (eq (lxf-kind f) :file) (not (zerop (logand flags 3)))) -30)     ; EROFS
          (t (lx-new-fd lx f)))))
(defun lx-put-stat (lx f va) (cond ((null f) -2) ((lx-put lx va (lx-stat f)) 0) (t -14)))

(lx-def 0 (lambda (lx a b c d e f) (let ((x (lx-fd lx a))) (if x (lx-read lx x b c) -9))))
(lx-def 1 (lambda (lx a b c d e f) (let ((x (lx-fd lx a))) (if x (lx-write lx x b c) -9))))
(lx-def 19 (lambda (lx a b c d e f) (lx-iov lx a b c #'lx-read)))
(lx-def 20 (lambda (lx a b c d e f) (lx-iov lx a b c #'lx-write)))
(lx-def 17 (lambda (lx a b c d e f) (let ((x (lx-fd lx a))) (if x (let ((x (copy-lxfile x))) (setf (lxf-pos x) d) (lx-read lx x b c)) -9))))
(lx-def 2 (lambda (lx a b c d e f) (lx-open lx (lx-string lx a) b)))
(lx-def 257 (lambda (lx a b c d e f) (lx-open lx (lx-string lx b) c)))
(lx-def 3 (lambda (lx a b c d e f) (if (lx-fd lx a) (progn (setf (lx-fds lx) (remove a (lx-fds lx) :key #'car)) 0) -9)))
(lx-def '(4 6) (lambda (lx a b c d e f) (lx-put-stat lx (lx-lookup lx (lx-string lx a)) b)))
(lx-def 5 (lambda (lx a b c d e f) (if (lx-fd lx a) (lx-put-stat lx (lx-fd lx a) b) -9)))
(lx-def 262 (lambda (lx a b c d e f)                                    ; newfstatat; AT_EMPTY_PATH: the fd itself
              (let ((p (lx-string lx b))) (lx-put-stat lx (if (string= p "") (lx-fd lx a) (lx-lookup lx p)) c))))
(lx-def '(21) (lambda (lx a b c d e f) (if (lx-lookup lx (lx-string lx a)) 0 -2)))
(lx-def '(269 439) (lambda (lx a b c d e f) (if (lx-lookup lx (lx-string lx b)) 0 -2)))
(lx-def 8 (lambda (lx a b c d e f)
            (let ((x (lx-fd lx a)))
              (cond ((null x) -9) ((not (member (lxf-kind x) '(:file :text :dir))) -29)
                    (t (when (>= b #x8000000000000000) (setq b (- b #x10000000000000000)))
                       (let ((p (+ b (case c (0 0) (1 (lxf-pos x)) (t (lxf-size x)))))) (if (< p 0) -22 (setf (lxf-pos x) p))))))))
(lx-def '(32) (lambda (lx a b c d e f) (if (lx-fd lx a) (lx-new-fd lx (lx-fd lx a)) -9)))
(lx-def '(33 292) (lambda (lx a b c d e f)
            (let ((x (lx-fd lx a))) (if x (progn (setf (lx-fds lx) (cons (cons b x) (remove b (lx-fds lx) :key #'car))) b) -9))))
(lx-def 72 (lambda (lx a b c d e f)                                     ; fcntl: dup, flags
             (cond ((null (lx-fd lx a)) -9) ((member b '(0 1030)) (let ((n c)) (loop (if (lx-fd lx n) (setq n (+ n 1)) (return))) (push (cons n (lx-fd lx a)) (lx-fds lx)) n))
                   ((= b 3) (if (eq (lxf-kind (lx-fd lx a)) :out) 1 0)) (t 0))))
(lx-def 7 (lambda (lx a b c d e f)                                      ; poll: nothing here ever waits
  (let ((n 0))
    (dotimes (i b n)
      (let* ((p (+ a (* 8 i))) (v (lx-get lx p 8)))
        (when (null v) (return -14))
        (let ((r (if (lx-fd lx (logior (aref v 0) (ash (aref v 1) 8))) (logand 5 (aref v 4)) 32)))
          (lx-put lx (+ p 6) (vector r 0))
          (unless (zerop r) (setq n (+ n 1)))))))))
(lx-def 16 (lambda (lx a b c d e f) -25))                               ; ioctl: not a terminal
(defun lx-readlink (lx path va n)
  (cond ((string= path "/proc/self/exe") (let ((v (lx-ascii (lx-exe lx)))) (if (lx-put lx va (subseq v 0 (min n (length v)))) (min n (length v)) -14)))
        ((lx-lookup lx path) -22) (t -2)))
(lx-def 89 (lambda (lx a b c d e f) (lx-readlink lx (lx-string lx a) b c)))
(lx-def 267 (lambda (lx a b c d e f) (lx-readlink lx (lx-string lx b) c d)))
(lx-def 79 (lambda (lx a b c d e f) (if (lx-put lx a (lx-words (cons 16 47))) 2 -14)))     ; getcwd: "/"
(lx-def 217 (lambda (lx a b c d e f)                                    ; getdents64
  (let ((x (lx-fd lx a)) (names nil) (n 0))
    (cond ((null x) -9) ((not (eq (lxf-kind x) :dir)) -20)
          (t (dolist (g (lx-files lx)) (let ((w (lx-under (lxf-path x) (lxf-path g)))) (when w (pushnew w names :test #'string=))))
             (dolist (w (nthcdr (lxf-pos x) (append '("." "..") (sort names #'string<))) n)
               (let* ((k (logand (+ 19 (length w) 8) (lognot 7)))
                      (y (lx-lookup lx (concatenate 'string (lxf-path x) "/" w)))
                      (r (lx-words 1 (+ 1 (lxf-pos x)) (cons 16 k) (cons 8 (if (eq (lxf-kind y) :dir) 4 8)))))
                 (when (> (+ n k) c) (return n))
                 (lx-put lx (+ b n) (concatenate 'vector r (lx-ascii w) (make-array (- k 19 (length w)) :initial-element 0)))
                 (setf (lxf-pos x) (+ 1 (lxf-pos x))) (setq n (+ n k)))))))))

(lx-def 9 (lambda (lx a b c d e f)                                      ; mmap
  (let* ((n (lx-up b)) (file (and (zerop (logand d #x20)) (lx-fd lx (logand e #xFFFFFFFF))))
         (at (if (or (not (zerop (logand d #x100010))) (and (not (zerop a)) (not (some (lambda (v) (and (< (vma-lo v) (+ a n)) (< a (vma-hi v)))) (lx-vmas lx)))))
                 a (setf (lx-next lx) (- (lx-next lx) n #x1000)))))
    (cond ((or (zerop n) (/= 0 (logand at 4095)) (> (+ at n) #x7FFFFFFFF000)) -22)
          ((not (zerop (logand d #x20))) (lx-map lx at (+ at n) c))
          ((or (null file) (not (eq (lxf-kind file) :file))) -19)
          (t (let ((k (min n (max 0 (- (lx-up (lxf-size file)) f)))))   ; past the file: zeroes, where Linux has SIGBUS
               (lx-map lx at (+ at n) c)
               (when (> k 0) (lx-map lx at (+ at k) c (+ (lxf-addr file) f)))
               at))))))
(lx-def 10 (lambda (lx a b c d e f) (lx-protect lx a (+ a (lx-up b)) c) 0))
(lx-def 11 (lambda (lx a b c d e f) (lx-unmap lx a (+ a (lx-up b))) 0))
(lx-def 12 (lambda (lx a b c d e f)                                     ; brk
  (when (>= a (lx-brk0 lx))
    (let ((old (lx-up (lx-brk lx))) (new (lx-up a)))
      (cond ((> new old) (lx-map lx old new 3)) ((< new old) (lx-unmap lx new old))))
    (setf (lx-brk lx) a))
  (lx-brk lx)))
(lx-def 28 (lambda (lx a b c d e f)                                     ; madvise: DONTNEED drops an anonymous range
  (when (= c 4)
    (dolist (v (lx-vmas lx))
      (let ((lo (max a (vma-lo v))) (hi (min (+ a (lx-up b)) (vma-hi v))))
        (when (and (< lo hi) (null (vma-src v))) (lx-map lx lo hi (vma-prot v)) (return)))))
  0))

(defun lx-ns (lx) (floor (* (get-internal-real-time) 1000000000) internal-time-units-per-second))
(lx-def 228 (lambda (lx a b c d e f)
  (multiple-value-bind (s ns) (floor (lx-ns lx) 1000000000)
    (if (lx-put lx b (lx-words (if (= a 0) (+ s (lx-start lx)) s) ns)) 0 -14))))
(lx-def 96 (lambda (lx a b c d e f)
  (multiple-value-bind (s ns) (floor (lx-ns lx) 1000000000) (if (lx-put lx a (lx-words (+ s (lx-start lx)) (floor ns 1000))) 0 -14))))
(lx-def 229 (lambda (lx a b c d e f) (unless (zerop b) (lx-put lx b (lx-words 0 1000000))) 0))
(lx-def 201 (lambda (lx a b c d e f) (+ (lx-start lx) (floor (lx-ns lx) 1000000000))))
(lx-def 63 (lambda (lx a b c d e f)                                     ; uname
  (let ((l nil))
    (dolist (w '("Linux" "space" "6.1.0" "modus" "x86_64" "")) (dotimes (i 65) (push (if (< i (length w)) (char-code (char w i)) 0) l)))
    (if (lx-put lx a (coerce (nreverse l) 'vector)) 0 -14))))
(lx-def '(39 186 218) (lambda (lx a b c d e f) 100))
(lx-def '(102 104 107 108 110) (lambda (lx a b c d e f) 0))
(defun lx-limit (lx what va)                                            ; stack, files, memory, else none
  (let ((n (case what (3 8388608) (7 1024) (t #xFFFFFFFFFFFFFFFF)))) (if (or (zerop va) (lx-put lx va (lx-words n n))) 0 -14)))
(lx-def 97 (lambda (lx a b c d e f) (lx-limit lx a b)))
(lx-def 302 (lambda (lx a b c d e f) (lx-limit lx b d)))
(lx-def 318 (lambda (lx a b c d e f) (let ((v (make-array b))) (dotimes (i b) (setf (aref v i) (random 256))) (if (lx-put lx a v) b -14))))
(lx-def 204 (lambda (lx a b c d e f) (lx-put lx c (lx-words 1)) 8))      ; one CPU
(lx-ok '(14 24 35 95 202 273 230))
(lx-def 157 (lambda (lx a b c d e f) (if (= a 15) 0 -22)))                                   ; masks, yield, sleeps, umask, prctl, futex, robust list
(lx-def '(76 77 82 83 84 86 87 88 90 92 258 263 264 316) (lambda (lx a b c d e f) -30))      ; what changes a file system: EROFS
(lx-def 334 (lambda (lx a b c d e f) -38))                              ; rseq: known, and not here
(lx-def 158 (lambda (lx a b c d e f) (case a (#x1002 (list :set :fs b)) (#x1001 (list :set :gs b)) (t -22))))
(lx-def '(60 231) (lambda (lx a b c d e f) (list :exit (logand a 255))))

;;; ---- waiting ----
;;; Nothing outside sends the program anything, so what is not ready now never will be: a wait with
;;; an end is slept out, and one without ends the program, as :STUCK.

(defun lx-ready (f events)
  "Those of EVENTS (1 to read, 4 to write) F is ready for."
  (logand events (case (lxf-kind f) ((:in :file :text :null) 5) (:out 4) (:event (if (zerop (or (lxf-data f) 0)) 4 5)) (t 0))))
(defun lx-sleep (ms) (let ((end (+ (get-internal-real-time) (floor (* ms internal-time-units-per-second) 1000)))) (loop (when (>= (get-internal-real-time) end) (return 0)))))
(lx-def '(213 291) (lambda (lx a b c d e f) (lx-new-fd lx (make-lxfile :path "epoll" :kind :epoll))))
(lx-def '(284 290) (lambda (lx a b c d e f) (lx-new-fd lx (make-lxfile :path "event" :kind :event :data (logand a #xFFFFFFFF)))))
(lx-def 233 (lambda (lx a b c d e f)                                    ; epoll_ctl: 1 add, 2 delete, 3 modify
  (let* ((ep (lx-fd lx a)) (x (lx-fd lx c)) (old (and ep (assoc c (lxf-data ep)))))
    (cond ((or (null ep) (null x)) -9) ((not (eq (lxf-kind ep) :epoll)) -22) ((member (lxf-kind x) '(:file :text :dir)) -1)
          ((and (= b 1) old) -17) ((and (/= b 1) (null old)) -2)
          (t (setf (lxf-data ep) (remove old (lxf-data ep)))
             (unless (= b 2) (push (cons c (coerce (lx-get lx d 12) 'list)) (lxf-data ep)))
             0)))))
(lx-def '(232 281 441) (lambda (lx a b c d e f)                         ; epoll_wait and _pwait; 441 has a timespec
  (let ((ep (lx-fd lx a)) (n 0) (ms (logand d #xFFFFFFFF)))
    (if (null ep) -9
        (progn
          (dolist (w (lxf-data ep))
            (let* ((x (lx-fd lx (car w))) (ev (cdr w)) (r (if x (lx-ready x (first ev)) 0)))
              (when (and (< n c) (not (zerop r)))
                (lx-put lx (+ b (* 12 n)) (coerce (append (list r 0 0 0) (nthcdr 4 ev)) 'vector)) (setq n (+ n 1)))))
          (cond ((> n 0) n) ((= ms #xFFFFFFFF) (list :exit :stuck)) (t (lx-sleep ms) 0)))))))
(lx-def 99 (lambda (lx a b c d e f)                                     ; sysinfo: 1 GB
  (lx-put lx a (lx-words (floor (lx-ns lx) 1000000000) 0 0 0 1073741824 805306368 0 0 0 0 1 0 0 1)) 0))
(lx-def 98 (lambda (lx a b c d e f) (lx-put lx b (make-array 144 :initial-element 0)) 0))
(lx-def 332 (lambda (lx a b c d e f)                                    ; statx
  (let* ((p (lx-string lx b)) (x (if (string= p "") (lx-fd lx a) (lx-lookup lx p))))
    (cond ((null x) -2)
          ((lx-put lx e (concatenate 'vector
                         (lx-words (cons 32 #x7FF) (cons 32 4096) 0 (cons 32 1) (cons 32 0) (cons 32 0) (cons 32 (lxf-mode x))
                                   (+ 1 (logand #xFFFFFF (sxhash (lxf-path x)))) (lxf-size x) (ash (+ (lxf-size x) 511) -9) 0)
                         (make-array 192 :initial-element 0))) 0)
          (t -14)))))
(lx-def 26 (lambda (lx a b c d e f) (if (lx-find lx a) 0 -12)))         ; msync, which asks whether a page is mapped
(lx-def 436 (lambda (lx a b c d e f)                                    ; close_range; flag 4 only marks them
  (when (zerop (logand c 4)) (setf (lx-fds lx) (remove-if (lambda (x) (<= a (car x) b)) (lx-fds lx)))) 0))
(lx-def '(62 200 234) nil)                                              ; kill, tkill, tgkill: LX-SERVE's
(setq *lx-made*
      (list (cons "/proc/self/statm" (lambda (lx) (let ((n (space-used (lx-space lx)))) (format nil "~D ~D 0 0 0 ~D 0~%" n n n))))
            (cons "/proc/sys/vm/overcommit_memory" (lambda (lx) (format nil "1~%")))
            (cons "/proc/sys/vm/mmap_min_addr" (lambda (lx) (format nil "65536~%")))
            (cons "/sys/devices/system/cpu/online" (lambda (lx) (format nil "0~%")))
            (cons "/proc/version" (lambda (lx) (format nil "Linux version 6.1.0 (modus) #1~%")))
            (cons "/proc/self/cgroup" (lambda (lx) (format nil "0::/~%")))))

;;; ---- signals: a fault of its own, to its own handler ----

(lx-def 13 (lambda (lx a b c d e f)                                     ; rt_sigaction
  (let ((old (or (cdr (assoc a (lx-sigs lx))) (list 0 0 0 0))))
    (unless (zerop c) (lx-put lx c (apply #'lx-words old)))
    (unless (zerop b) (push (cons a (loop for i below 4 collect (lx-r64 lx (+ b (* 8 i))))) (lx-sigs lx)))
    0)))
(lx-def 131 (lambda (lx a b c d e f)                                    ; sigaltstack
  (unless (zerop b) (lx-put lx b (if (lx-alt lx) (lx-words (first (lx-alt lx)) 0 (second (lx-alt lx))) (lx-words 0 2 0))))
  (unless (zerop a) (setf (lx-alt lx) (list (lx-r64 lx a) (lx-r64 lx (+ a 16)))))
  0))
(defvar *lx-frame* '(:r8 :r9 :r10 :r11 :r12 :r13 :r14 :r15 :rdi :rsi :rbp :rbx :rdx :rax :rcx :rsp :rip :rflags))
(defun lx-signal (lx c sig code addr)
  "Enter the handler of SIG as Linux does: restorer, ucontext, siginfo, the FPU's state.  NIL without one."
  (let* ((act (cdr (assoc sig (lx-sigs lx)))) (h (if act (first act) 0)))
    (when (> h 1)
      (let* ((alt (lx-alt lx)) (rsp (sp-reg c :rsp))
             (top (if (and alt (not (zerop (logand (second act) #x08000000))) (not (<= (first alt) rsp (+ (first alt) (second alt)))))
                      (+ (first alt) (second alt)) (- rsp 128)))
             (fp (logand (- top 512) (lognot 63))) (sp (- (logand (- fp 440) (lognot 15)) 8)) (uc (+ sp 8)) (info (+ uc 304)))
        (when (and (lx-spans lx fp 512 t (lambda (p o k) (dotimes (i k) (setf (mem-ref (+ p i) :u8) (mem-ref (+ (context-page c) o i) :u8)))))
                   (lx-put lx sp (lx-words (third act) 6 0 (if alt (first alt) 0) (if alt 0 2) (if alt (second alt) 0)))
                   (lx-put lx (+ uc 40) (apply #'lx-words (mapcar (lambda (r) (sp-reg c r)) *lx-frame*)))
                   (lx-put lx (+ uc 184) (lx-words #x002B000000000033 (sp-reg c :error) (sp-reg c :vector) 0 (sp-reg c :cr2) fp 0 0 0 0 0 0 0 0 0))
                   (lx-put lx info (concatenate 'vector (lx-words (cons 32 sig) (cons 32 0) (cons 32 code) (cons 32 0) addr) (make-array 104 :initial-element 0))))
          (setf (sp-reg c :rsp) sp (sp-reg c :rip) h (sp-reg c :rdi) sig (sp-reg c :rsi) info (sp-reg c :rdx) uc (sp-reg c :rax) 0
                (sp-reg c :rflags) #x202)
          t)))))
(defun lx-sigreturn (lx c)
  (let* ((uc (sp-reg c :rsp)) (fp (lx-r64 lx (+ uc 224))) (i 0))
    (dolist (r *lx-frame*) (setf (sp-reg c r) (lx-r64 lx (+ uc 40 (* 8 i)))) (setq i (+ i 1)))
    (setf (sp-reg c :rflags) (logior #x202 (logand (sp-reg c :rflags) #xCD5)))
    (unless (zerop fp)
      (lx-spans lx fp 512 nil (lambda (p o k) (dotimes (i k) (setf (mem-ref (+ (context-page c) o i) :u8) (mem-ref (+ p i) :u8)))))
      (setf (mem-ref (+ (context-page c) 24) :u32) (logand #xFFBF (mem-ref (+ (context-page c) 24) :u32))))
    nil))

;;; ---- the personality ----

(defvar *linux* nil "The process that runs.")
(defvar *linux-trace* nil "True: a list of the syscalls made, newest first, is kept in it.")
(defun lx-serve (c)
  (let* ((lx *linux*) (n (sp-reg c :rax)) (fn (gethash n *lx-calls*)))
    (setf (lx-calls lx) (+ 1 (lx-calls lx)))
    (cond ((= n 15) (lx-sigreturn lx c))
          ((member n '(62 200 234))                                   ; to itself
           (let ((sig (if (= n 234) (sp-reg c :rdx) (sp-reg c :rsi))))
             (setf (sp-reg c :rax) 0)
             (if (or (zerop sig) (lx-signal lx c sig -6 0)) nil (list :exit (list :signal sig (sp-reg c :rip) 0)))))
          (t
        (let ((r (if fn (funcall fn lx (sp-reg c :rdi) (sp-reg c :rsi) (sp-reg c :rdx) (sp-reg c :r10) (sp-reg c :r8) (sp-reg c :r9))
                     (progn (pushnew n (lx-unknown lx)) -38))))
          (when *linux-trace* (push (list n (sp-reg c :rdi) (sp-reg c :rsi) (sp-reg c :rdx) r) *linux-trace*))
          (cond ((not (consp r)) (setf (sp-reg c :rax) r) nil)
                ((eq (car r) :set) (setf (sp-reg c (second r)) (third r) (sp-reg c :rax) 0) nil)
                (t r)))))))
(defun lx-fault (c)
  (let* ((lx *linux*) (v (sp-reg c :vector)) (cr2 (sp-reg c :cr2)) (err (sp-reg c :error))
         (r (and (= v 14) (< cr2 #x7FFFFFFFF000) (or (zerop (logand err 16)) (let ((m (lx-find lx cr2))) (and m (logtest 4 (vma-prot m)))))
                 (lx-page lx cr2 (logtest err 2))))
         (sig (case v ((13 14) 11) (0 8) (6 4) (3 5) (17 7) (t 8))))
    (cond ((eq r t) nil)
          ((eq r :full) (list :exit :out-of-memory))
          ((lx-signal lx c sig (case v (14 (if (lx-find lx cr2) 2 1)) (13 128) (t 1)) (if (= v 14) cr2 (sp-reg c :rip))) nil)
          (t (list :exit (list :signal sig (sp-reg c :rip) cr2))))))

;;; ---- a program ----

(defun lx-u16 (a) (mem-ref a :u16))
(defun lx-name-at (a)
  (let ((l nil)) (loop (when (zerop (mem-ref a :u8)) (return (coerce (nreverse l) 'string))) (push (code-char (mem-ref a :u8)) l) (setq a (+ a 1)))))
(defun lx-load (lx f base)
  "Map the ELF file F, moved by BASE if it may be: (entry phdr phnum interpreter end base)."
  (let* ((a (lxf-addr f)) (ph (+ a (sp-r64 (+ a 32)))) (n (lx-u16 (+ a 56))) (interp nil) (end 0) (phdr 0))
    (unless (and (= (mem-ref a :u32) #x464C457F) (= (lx-u16 (+ a 18)) 62)) (error "linux: ~A is not an x86-64 program" (lxf-path f)))
    (when (= (lx-u16 (+ a 16)) 2) (setq base 0))
    (dotimes (i n)
      (let* ((p (+ ph (* 56 i))) (type (mem-ref p :u32)) (flags (mem-ref (+ p 4) :u32)) (off (sp-r64 (+ p 8)))
             (va (+ base (sp-r64 (+ p 16)))) (fs (sp-r64 (+ p 32))) (ms (sp-r64 (+ p 40)))
             (prot (logior (if (logtest flags 4) 1 0) (if (logtest flags 2) 2 0) (if (logtest flags 1) 4 0))))
        (when (= type 3) (setq interp (lx-name-at (+ a off))))
        (when (and (= type 1) (> ms 0))
          (let* ((lo (logand va (lognot 4095))) (src (+ a (logand off (lognot 4095)))) (fend (+ va fs)) (whole (logand fend (lognot 4095))) (hi (lx-up (+ va ms))))
            (when (<= off (- ph a) (+ off fs)) (setq phdr (+ va (- (- ph a) off))))
            (cond ((= ms fs) (lx-map lx lo hi prot src))
                  (t (lx-map lx lo hi prot)
                     (when (> whole lo) (lx-map lx lo whole prot src))
                     (when (> fend whole)                        ; the file's last bytes, zeroes after them
                       (let ((fr (lx-frame lx)) (from (+ src (- whole lo))))
                         (dotimes (i (- fend whole)) (setf (mem-ref (+ fr i) :u8) (mem-ref (+ from i) :u8)))
                         (lx-set-pte (sp-entry (lx-space lx) whole 12 t) fr prot t)))))
            (setq end (max end hi))))))
    (list (+ base (sp-r64 (+ a 24))) phdr n interp end base)))

(defun lx-stack (lx args env main interp)
  "The first stack: strings, then argc, argv, envp and the auxiliary vector.  Its RSP."
  (let ((p #x7FFFFFFFE000) (av nil) (ev nil) (rnd 0))
    (lx-map lx (- p 8388608) p 3)
    (setq p (- p 4096))                       ; Linux has something up here, and Modus's start-up reads a fixed length
    (flet ((str (s) (setq p (- p (length s) 1)) (lx-put lx p (concatenate 'vector (lx-ascii s) #(0))) p))
      (dolist (s (reverse args)) (push (str s) av))
      (dolist (s (reverse env)) (push (str s) ev))
      (setq p (logand (- p 32) (lognot 15)) rnd p)
      (lx-put lx rnd (let ((v (make-array 16))) (dotimes (i 16 v) (setf (aref v i) (random 256)))))
      (let* ((l (append (list (length av)) av '(0) ev '(0)
                        (list 3 (second main) 4 56 5 (third main) 6 4096 7 (if interp (sixth interp) 0) 8 0 9 (first main)
                              11 0 12 0 13 0 14 0 17 100 23 0 25 rnd 31 (car av) 0 0)))
             (sp (logand (- p (* 8 (length l))) (lognot 15))))
        (lx-put lx sp (apply #'lx-words l))
        sp))))

(defun linux-start (path args &key files (input "") (env '("PATH=/bin" "HOME=/" "TERM=dumb")) (limit 128))
  "A context that will run the program PATH of FILES with ARGS, and its process."
  (sp-init)
  (let* ((s (make-space :limit (* 256 limit) :server 'lx-serve :faulter 'lx-fault)) (lx (make-linux :space s :files files :input input)))
    (setf (space-pml4 s) (sp-own s) (lx-exe lx) (lx-norm path) (lx-start lx) (max 0 (- (get-universal-time) 2208988800)))
    (sp-w64 (+ (space-pml4 s) 4088) (sp-r64 (+ (sp-kernel-pml4) 4088)))
    (setf (lx-fds lx) (list (cons 0 (make-lxfile :path "in" :kind :in :mode #o10600)) (cons 1 (make-lxfile :path "out" :kind :out :mode #o10600))
                            (cons 2 (make-lxfile :path "err" :kind :out :mode #o10600))))
    (let* ((f (or (lx-lookup lx path) (error "linux: no ~A" path))) (main (lx-load lx f #x555555554000))
           (interp (and (fourth main) (lx-load lx (or (lx-lookup lx (fourth main)) (error "linux: no ~A" (fourth main))) #x7F8000000000))))
      (setf (lx-brk0 lx) (fifth main) (lx-brk lx) (fifth main))
      (values (make-user-context s (first (or interp main)) (lx-stack lx (cons path args) env main interp)) lx))))
(defun linux-output (lx) (apply #'concatenate 'string (reverse (lx-out lx))))
(defun linux-run (path args &rest keys &key ticks &allow-other-keys)
  "Run a program to its end: how it ended, its output, the syscalls it missed, and how many it made and
   the KB it owned."
  (multiple-value-bind (c lx) (apply #'linux-start path args :allow-other-keys t keys)
    (let* ((*linux* lx) (r (space-run c :ticks ticks)))
      (unless (eq (car r) :exit) (space-kill (lx-space lx)))
      (list r (linux-output lx) :missed (lx-unknown lx) :calls (lx-calls lx) :kb (* 4 (space-used (lx-space lx)))))))
