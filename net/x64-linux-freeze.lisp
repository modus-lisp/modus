;;;; x64-linux-freeze.lisp -- an environment as it is at one moment, in two files, and from there again.
;;;;
;;;; Programs that take a minute to get ready need that once.  LINUX-FREEZE writes down all that there is of an environment:
;;;; its pages to one file, each that is different from all others once; and to another what Modus knows of it: processes,
;;;; threads, mappings, open files, and what else hangs on those.  LINUX-THAW makes an environment of the two that goes on
;;;; where the other was.  No page is read before it is touched: a program's tables say which page of the file it is owed
;;;; (SP-OWE), and it sees that page itself, as all others do that have the same one, until it writes there.
;;;;
;;;; A thread that waits is taken back to just before the syscall in which it does, and asks again: so nothing has to be
;;;; known of what it waited for.  That cannot be done to all: an environment that starts a process at that moment is
;;;; not frozen (LX-NOT-NOW), and somebody has to try again.
;;;;
;;;; What is written is what this image's structures and functions are, not a format: ID says which image that was, and
;;;; the slots of each structure are looked at.  A file that another image wrote is refused, and only that.

(in-package :modus-int)

(defconstant +fz-magic+ #x315A5246)
(define-condition lx-not-now (error) ((why :initarg :why :reader lx-why)) (:report (lambda (c s) (format s "linux: it cannot be frozen now: ~A" (lx-why c)))))
(defun fz-not-now (why &rest args) (error 'lx-not-now :why (apply #'format nil why args)))

(defvar *fz-theirs*
  (list (cons '*bn-managers* (lambda (x) (caar x))) (cons '*an-houses* (lambda (x) (bp-lx x))) (cons '*an-services* (lambda (x) (car x))) (cons '*an-props* (lambda (x) (pr-top x))) (cons '*an-timers* (lambda (x) (lx-top (at-lx x))))
        (cons '*bpf-attached* (lambda (x) (caar x))) (cons '*bpf-held* (lambda (x) (car x))) (cons '*droids* (lambda (x) (dr-top x))) (cons '*in-all* (lambda (x) (in-top x))) (cons '*lx-outer* (lambda (x) (car x))))
  "(list . function) each: where something is kept for each environment, and whose an element of it is.")
(defvar *fz-counts* '(*lx-ino* *lx-stamp* *an-made* *bpf-ids*) "What only ever grows, so that nothing has the number of another.")

;;; ---- numbers in a row ----
(defstruct (fzw (:constructor make-fzw ())) (v (make-array 65536 :element-type '(unsigned-byte 32))) (n 0))
(defun fz-put (w x)
  (let ((n (fzw-n w)))
    (when (= n (length (fzw-v w))) (setf (fzw-v w) (replace (make-array (* 2 n) :element-type '(unsigned-byte 32)) (fzw-v w))))
    (setf (aref (fzw-v w) n) x (fzw-n w) (+ n 1)) nil))
(defun fz-put-bytes (w b n) "N numbers under 256, B's, four in one."
  (loop for i from 0 below n by 4 do (let ((x 0)) (loop for j from (min 3 (- n i 1)) downto 0 do (setq x (logior (ash x 8) (let ((c (aref b (+ i j)))) (if (characterp c) (char-code c) c))))) (fz-put w x))))

;;; ---- the pages ----
(defstruct (fz) top by file warm (hot 0) (count 0) (sums (make-hash-table)) (index (make-hash-table :test 'eq)) (objects (make-array 65536 :initial-element nil)) (from (make-array 65536 :initial-element 0)) (n 0) (at 0)
  (heads (make-fzw)) (body (make-fzw)) (symbols (make-hash-table :test 'eq)) (names nil) (kept nil) (spaces (make-hash-table :test 'eq)) (types nil))
(defun fz-room () (unless (nthcdr *lxk-reserve* *sp-chunks*) (lxk-make-room)))
(defun fz-new-page (z)
  "The frame of one more page of the file, and its number."
  (let* ((n (fz-file z)) (i (fz-count z)))
    (when (>= (* 4096 i) (lxn-size n)) (when (minusp (lx-resize (fz-by z) n (* 4096 (+ i 1024)))) (error "linux: no room for a freeze")))
    (setf (fz-count z) (+ i 1))
    (values (or (lx-node-frame (fz-by z) n i t) (error "linux: no memory for a freeze")) i)))
(defun fz-page (z f zero)
  "The number of a page as that in the frame F; NIL for one of zeroes, unless ZERO."
  (let ((sum (sp-page-sum f)))
    (if (and (zerop sum) (not zero)) nil
        (or (find-if (lambda (i) (sp-page-same-p f (lxn-page (fz-file z) i))) (gethash sum (fz-sums z)))
            (multiple-value-bind (g i) (fz-new-page z)
              (sp-move g f 4096) (lx-kept :data (fz-file z) (* 4096 i) 4096) (push i (gethash sum (fz-sums z))) i)))))
(defun fz-space (z p)
  "What the process P has of its own, as (page high, low, how many, their first number in the file) each."
  (let ((w (make-fzw)) (n 0) (first 0) (start 0) (frozen (lx-frozen p)))
    (flet ((say () (when (plusp n) (fz-put w (ash start -32)) (fz-put w (logand start #xFFFFFFFF)) (fz-put w n) (fz-put w first)) (setq n 0)))
      (do-maps (v p)
        (let ((zero (and (or (vma-node v) (vma-watch v) (vma-src v)) t)))
          (lx-each-page p (vma-lo v) (vma-hi v)
            (lambda (e va)
              (when (logtest e #xA00)
                (fz-room)
                (let ((i (fz-page z (if (sp-owed-p e) (lxn-page frozen (ash (sp-page-of e) -12)) (sp-page-of e)) zero)) (page (ash va -12)))
                  (when i
                    (unless (and (plusp n) (= page (+ start n)) (= i (+ first n))) (say) (setq start page first i))
                    (setq n (+ n 1)))))))))
      (say))
    w))

;;; What will be wanted first when it is thawed is what was used last: from LINUX-WATCH on, till it is frozen.  Those pages come
;;; first in the file, one after another, an archive's too, which are packed there and all over the disk; and LINUX-THAW reads
;;; them all at once.
(defun linux-watch (top &key new)
  "What the programs of TOP use of their memory from now on will be at hand when it is thawed.  NEW: they did nothing yet."
  (unless new (dolist (p (lx-all top)) (unless (lx-dead p) (do-maps (v p) (lx-each-page p (vma-lo v) (vma-hi v) (lambda (w va) (when (logtest w #x20) (sp-unused (lx-space p) va))))))))
  (setq *lx-noted* (cons top (make-hash-table :test 'eq))))
(defun fz-used (z p)
  "The pages that P used are the file's next."
  (do-maps (v p)
    (let* ((n (vma-node v)) (lo (vma-lo v)) (off (vma-off v))
           (seen (and n (lxn-pages n) (progn (lx-note n 0) (gethash n (fz-warm z))))))
      (lx-each-page p lo (vma-hi v)
        (lambda (w va)
          (when (= #x21 (logand w #x21))
            (fz-room) (fz-page z (sp-page-of w) nil)
            (let ((i (ash (+ off (- va lo)) -12))) (when (and seen (< -1 i (length seen))) (setf (aref seen i) 1)))))))))

;;; ---- what Modus knows ----
(defun fz-trail (z i) "By way of what the object I was found, for who has to look why." (let ((l nil)) (loop repeat 12 do (let ((x (aref (fz-objects z) i))) (push (cond ((%struct-instance-p x) (%struct-type-name x)) ((consp x) :list) ((hash-table-p x) :table) (t (type-of x))) l) (when (zerop i) (return)) (setq i (aref (fz-from z) i)))) l))
(defun fz-ref (z x)
  "X as one number: itself, if it is small, or which object it is.  1: an object, 2: a symbol, 3: a character, 5: NIL, 13: T, 0: a number."
  (cond ((null x) 5) ((eq x t) 13)
        ((and (integerp x) (<= -268435456 x 268435455)) (ash (+ x 268435456) 3))
        ((characterp x) (logior 3 (ash (char-code x) 3)))
        ((symbolp x)
         (let ((i (or (gethash x (fz-symbols z)) (progn (unless (symbol-package x) (fz-not-now "the symbol ~A is in no package" x)) (push x (fz-names z)) (setf (gethash x (fz-symbols z)) (hash-table-count (fz-symbols z))))))) (logior 2 (ash i 3))))
        (t (let ((i (and (not (integerp x)) (gethash x (fz-index z)))))
             (unless i
               (setq i (fz-n z))
               (when (= i (length (fz-objects z)))
                 (setf (fz-objects z) (replace (make-array (* 2 i) :initial-element nil) (fz-objects z)) (fz-from z) (replace (make-array (* 2 i) :initial-element 0) (fz-from z))))
               (setf (aref (fz-objects z) i) x (aref (fz-from z) i) (fz-at z) (fz-n z) (+ i 1))
               (unless (integerp x) (setf (gethash x (fz-index z)) i)))
             (logior 1 (ash i 3))))))
(defun fz-runs (v)
  "The slots V as how many and the first, again and again: they rise by one, or away from 0, or all are 0."
  (let ((l nil) (i 0) (n (length v)))
    (loop while (< i n)
          do (let* ((x (aref v i)) (step (cond ((eql x 0) 0) ((minusp x) -1) (t 1))) (k 1))
               (loop while (and (< (+ i k) n) (= (aref v (+ i k)) (+ x (* k step)))) do (setq k (+ k 1)))
               (push k l) (push x l) (setq i (+ i k))))
    (nreverse l)))
(defun fz-node (z n)
  "The file N as it is to be found again: with its pages in the freeze, but for those that are an archive's anyway.  Of these
   those that some program used while LINUX-WATCH watched (FZ-WARM) are there too."
  (let ((c (copy-lxnode n)))
    (setf (lxn-mark c) nil (lxn-dirty c) nil (lxn-listed c) nil (lxn-keep c) (if (eq (lxn-keep n) :no) :no nil))
    (when (lxn-pages n)
      (let* ((k (ash (lx-up (lxn-size n)) -12)) (v (make-array k :initial-element 0)) (some nil) (row t) (warm (gethash n (fz-warm z))))
        (dotimes (i k)
          (let ((s (lxn-slot n i)))
            (setf (aref v i)
                  (cond ((and (<= +lxs-base+ s (- (* +fz-base+ +lxs-base+) 1)) (not (and warm (< i (length warm)) (eql 1 (aref warm i)) (< i (length (lxn-pages n))) (aref (lxn-pages n) i)))) s)
                        ((or (plusp s) (and (< i (length (lxn-pages n))) (aref (lxn-pages n) i))) (fz-room) (let ((p (fz-page z (lxn-page n i) nil))) (if p (- -1 p) 0)))
                        (t 0)))
            (unless (eql 0 (aref v i)) (setq some t))
            (when (and row (plusp i)) (setq row (= (abs (aref v i)) (+ 1 (abs (aref v (- i 1)))))))))
        (setf (lxn-pages c) (vector) (lxn-data c) nil (lxn-slots c) (cond ((not some) nil) ((and row (not (eql 0 (aref v 0)))) (cons (aref v 0) k)) (t (cons nil (fz-runs v)))))))
    c))
(defun fz-as (z x)
  "The structure X without what is only so while it runs."
  (cond ((lxnode-p x) (fz-node z x))
        ((lxthread-p x) (let ((c (copy-lxthread x))) (setf (lxt-files c) nil (lxt-check c) nil (lxt-open c) nil (lxt-listed c) nil (lxt-looked c) nil (lxt-lined c) nil) c))
        ((linux-p x) (let ((c (copy-linux x))) (setf (lx-line c) nil (lx-line-end c) nil (lx-paged c) nil (lx-fresh c) 0 (lx-net c) nil (lx-frozen c) nil (lx-maps c) (subseq (lx-maps x) 0 (lx-many x))) (when (lx-dead x) (setf (lx-space c) nil (lx-out c) nil (lx-over c) nil)) c))
        ((lxfile-p x) (let ((c (copy-lxfile x))) (setf (lxf-waits c) nil) c))
        ((and (fboundp 'droid-p) (droid-p x)) (let ((c (copy-droid x))) (setf (dr-show c) nil) c))
        (t x)))
(defun fz-write (z x)
  "What X is, and what is in it."
  (let ((h (fz-heads z)) (b (fz-body z)))
    (flet ((head (type n) (fz-put h type) (fz-put h n)) (in (x) (fz-put b (fz-ref z x))))
      (cond ((consp x) (head 1 0) (in (car x)) (in (cdr x)))
            ((integerp x) (let* ((a (abs x)) (n (ceiling (integer-length a) 32))) (head (if (minusp x) 10 9) n) (dotimes (i n) (fz-put b (ldb (byte 32 (* 32 i)) a)))))
            ((stringp x) (let ((n (length x))) (if (every (lambda (c) (< (char-code c) 256)) x) (progn (head 4 n) (fz-put-bytes b x n)) (progn (head 5 n) (dotimes (i n) (fz-put b (char-code (char x i))))))))
            ((functionp x) (fz-not-now "a function in ~S" (fz-trail z (fz-at z))))
            ((hash-table-p x) (head 8 (hash-table-count x)) (in (hash-table-test x)) (maphash (lambda (k v) (in k) (in v)) x))
            ((space-p x) (let ((w (or (gethash x (fz-spaces z)) (fz-not-now "memory that is no process's")))) (head 11 (fzw-n w)) (fz-put b (space-limit x)) (dotimes (i (fzw-n w)) (fz-put b (aref (fzw-v w) i)))))
            ((context-p x) (multiple-value-bind (f i) (fz-new-page z) (sp-context-out x f) (lx-kept :data (fz-file z) (* 4096 i) 4096) (head 12 0) (in (context-space x)) (fz-put b i)))
            ((and (lxnode-p x) (gethash x (fz-kept z))) (let ((path (gethash x (fz-kept z)))) (head 13 (length path)) (fz-put-bytes b path (length path))))
            ((%struct-instance-p x)
             (let* ((c (fz-as z x)) (n (%prim-array-length c)) (name (%struct-type-name x)))
               (unless (member name (fz-types z)) (push name (fz-types z)))
               (head 3 n) (in name) (loop for i from 2 below n do (in (%prim-aref c i)))))
            ((simple-vector-p x) (head 2 (length x)) (dotimes (i (length x)) (in (svref x i))))
            ((and (vectorp x) (equal (array-element-type x) '(unsigned-byte 8))) (head 6 (length x)) (fz-put-bytes b x (length x)))
            ((and (vectorp x) (equal (array-element-type x) '(unsigned-byte 32))) (head 7 (length x)) (dotimes (i (length x)) (fz-put b (aref x i))))
            (t (fz-not-now "a ~S in ~S" (type-of x) (fz-trail z (fz-at z))))))))

(defun fz-rewind (top)
  "Each thread of TOP's that waits is just before the syscall it waits in.  Those that sleep until some time go on to."
  (dolist (p (lx-all top))
    (when (and (not (lx-dead p)) (lx-borrows p)) (fz-not-now "~D runs in its parent's memory" (lx-pid p))))
  (dolist (th (lx-queue top))
    (when (and (functionp (lxt-wait th)) (member (lxt-call th) '(2 42 56 57 58 257 435))) (fz-not-now "~D waits in the syscall ~D" (lxt-tid th) (lxt-call th))))
  (dolist (th (lx-queue top))
    (let ((w (lxt-wait th)))
      (when (or (functionp w) (and (consp w) (member (car w) '(:futex :lock))))
        (let ((c (lxt-context th))) (lx-answer th (lxt-call th)) (setf (sp-reg c :rip) (- (sp-reg c :rip) 2)))))))

(defun fz-tree (root path live)
  "Which files of the kept directory ROOT, that is PATH, are not to be in a freeze: a table of file -> path.  LIVE, of a path, says which."
  (let ((all (make-hash-table :test 'eq)) (seen (make-hash-table :test 'eq)))
    (labels ((look (n path) (unless (gethash n seen)
                              (setf (gethash n seen) t)
                              (when (and (integerp (lxn-keep n)) (funcall live path)) (setf (gethash n all) path))      ; one in a directory that was thawed too, which is not kept itself
                              (when (lxn-kids n) (loop for k being the hash-keys of (lxn-kids n) using (hash-value v) do (look v (concatenate 'string path "/" k)))))))
      (when root (look root path)))
    all))
(defun linux-freeze (top pages state &key (id "") (by top) kept (at "") (live (constantly t)))
  "Write all of the environment TOP, which goes on afterwards, to the files PAGES and STATE, empty ones: how many pages and
   objects.  KEPT, a directory that is AT in it, has files that are kept: those for whose path LIVE is true are not
   written, and are what they are by then when it is thawed.  BY: the environment whose the two files are, if they are not kept.  They are to be
   in a directory of BY afterwards.  Signals LX-NOT-NOW if it has to be tried later."
  (let ((held *lx-held*) (noted *lx-noted*))
    (setq *lx-held* (list* pages state held))
    (unwind-protect (fz-freeze top pages state id by kept at live) (setq *lx-held* held *lx-noted* noted))))        ; it is watched still
(defun fz-freeze (top pages state id by kept at live)
  (fz-rewind top)
  (dolist (p (lx-all top)) (unless (lx-dead p) (lx-tell-disk-all p 0 +sp-end+)))
  (let ((z (make-fz :top top :by by :file pages :kept (fz-tree kept at live))) (state-words (make-fzw)))
    (lx-node-share by pages) (lx-node-share by state)
    (setf (fz-warm z) (make-hash-table :test 'eq))
    (when (eq top (car *lx-noted*))
      (setf (fz-warm z) (cdr *lx-noted*))
      (dolist (p (lx-all top)) (unless (lx-dead p) (fz-used z p)))
      (setq *lx-noted* nil)
      ;; and what programs used that have ended, or only read
      (maphash (lambda (n seen) (dotimes (i (min (length seen) (length (lxn-pages n)))) (when (and (eql 1 (aref seen i)) (aref (lxn-pages n) i)) (fz-room) (when (aref (lxn-pages n) i) (fz-page z (aref (lxn-pages n) i) nil))))) (fz-warm z))
      (setf (fz-hot z) (fz-count z)))
    (dolist (p (lx-all top)) (unless (or (lx-dead p) (null (lx-space p)) (gethash (lx-space p) (fz-spaces z))) (setf (gethash (lx-space p) (fz-spaces z)) (fz-space z p))))
    (let ((now (lx-ns top)))
      (fz-ref z (list top (mapcar (lambda (c) (cons c (if (boundp c) (symbol-value c) 0))) *fz-counts*)
                      (loop for (name . whose) in *fz-theirs* when (boundp name) collect (cons name (remove-if-not (lambda (x) (eq top (funcall whose x))) (symbol-value name))))
                      now (fz-hot z)))
      (loop while (< (fz-at z) (fz-n z)) do (fz-write z (aref (fz-objects z) (fz-at z))) (setf (fz-at z) (+ 1 (fz-at z)))))
    ;; the state: how long its parts are; the names; the structures' slots; heads; bodies
    (let* ((said (with-output-to-string (o)
                   (let ((*print-base* 10) (*print-radix* nil))
                     (format o "~A~%~D ~D~%" id (length (fz-names z)) (length (fz-types z)))
                     (dolist (s (reverse (fz-names z))) (format o "~A~%~A~%" (package-name (symbol-package s)) (symbol-name s)))
                     (dolist (n (fz-types z)) (format o "~A~%" (fz-slots n)))))))
      (dolist (x (list +fz-magic+ (length said) (fz-n z) (fzw-n (fz-body z)) (fz-count z))) (fz-put state-words x))
      (fz-put-bytes state-words said (length said))
      (let* ((parts (list state-words (fz-heads z) (fz-body z))) (at 0) (all (reduce #'+ (mapcar #'fzw-n parts))))
        (when (minusp (lx-resize by state (* 4 all))) (error "linux: no room for a freeze"))
        (dolist (w parts)
          (let ((i 0))
            (loop while (< i (fzw-n w))
                  do (let* ((o (logand at 1023)) (k (min (- 1024 o) (- (fzw-n w) i))) (f (or (lx-node-frame by state (ash at -10) t) (error "linux: no memory for a freeze"))))
                       (fz-room) (sp-words-out (fzw-v w) i (+ f (* 4 o)) k) (setq at (+ at k) i (+ i k))))))
        (lx-kept :data state 0 (* 4 all))
        (lx-resize by pages (* 4096 (fz-count z)))
        (list :pages (fz-count z) :used (fz-hot z) :objects (fz-n z) :bytes (* 4 all))))))
(defun fz-slots (name) (let ((d (%find-struct-type name))) (format nil "~A:~{~A~^,~}" name (and d (mapcar #'symbol-name (%struct-type-desc-slots d))))))

;;; ---- and back ----
(defvar *fz-bases* nil "(environment . number) each: the base that has its freeze's pages.")
(defun linux-thawed-over (top) (let ((x (assoc top *fz-bases*))) (when x (setq *fz-bases* (remove x *fz-bases*) *lxs-bases* (remove (cdr x) *lxs-bases* :key #'car)))))
(defun fz-read (node)
  "All of the file as 32-bit numbers."
  (let* ((n (ash (lxn-size node) -2)) (v (make-array n :element-type '(unsigned-byte 32))))
    (loop for at from 0 below n by 1024 do (sp-words-in (or (lxn-page node (ash at -10)) (error "linux: a freeze with a hole")) v at (min 1024 (- n at))))
    v))
(defun fz-base (node)
  "NODE's pages, as a base has them."
  (lambda (what &optional lba n address)
    (ecase what
      (:size (* 8 (ash (lx-up (lxn-size node)) -12)))
      (:read
        (let ((i (ash lba -3)) (end (ash (+ lba n 7) -3)))
          (loop while (< i end)
                do (let ((s (lxn-slot node i)) (f (let ((p (lxn-pages node))) (and (< i (length p)) (aref p i)))) (k 1))
                     (cond ((or f (zerop s)) (if f (sp-move address f 4096) (sp-clear-page address)))
                           (t (loop while (and (< (+ i k) end) (= (+ s k) (lxn-slot node (+ i k)))) do (setq k (+ k 1))) (lxs-io s k address nil)))
                     (setq i (+ i k) address (+ address (* 4096 k))))))
        t))))
(defun fz-strings (v at n)
  (let ((s (make-string n))) (dotimes (i n s) (setf (char s i) (code-char (logand 255 (ash (aref v (+ at (ash i -2))) (* -8 (logand i 3)))))))))
(defun fz-lines (s) (let ((l nil) (at 0)) (loop (let ((e (position #\Newline s :start at))) (if e (progn (push (subseq s at e) l) (setq at (+ e 1))) (return (coerce (nreverse l) 'simple-vector)))))))
(defun linux-frozen-p (state id)
  "Whether the file STATE is a freeze that this image can thaw, one that was given ID."
  (and state (> (lxn-size state) 20)
       (let* ((v (fz-read state)) (lines (and (= +fz-magic+ (aref v 0)) (<= (+ 5 (ceiling (aref v 1) 4)) (length v)) (fz-lines (fz-strings v 5 (aref v 1))))))
         (and lines (string= id (svref lines 0)) (fz-fits-p lines) t))))
(defun fz-fits-p (lines)
  (let* ((two (read-from-string (concatenate 'string "(" (svref lines 1) ")"))) (at (+ 2 (* 2 (first two)))))
    (loop for i from at repeat (second two)
          always (let* ((l (svref lines i)) (name (subseq l 0 (position #\: l))) (d (fz-type-named name))) (and d (string= l (fz-slots d)))))))
(defun fz-clock (top then)
  "TOP was frozen when it was THEN.  Its programs never see the clock go back: if need be it is put ahead, for all; and all have the right time of day."
  (let* ((lag (- then (lx-ns top))) (ahead (if (> lag 0) (ceiling lag 1000000000) 0)) (start (max 0 (- (get-universal-time) 2208988800 (floor (lx-ns top) 1000000000) ahead))))
    (flet ((begin (top start)
             (let ((more (* 1000000000 (- start (lx-start top)))))
               (dolist (p (adjoin top (lx-all top)))
                 (setf (lx-start p) start)
                 (unless (lx-dead p)
                   (lx-clock-again p)
                   (lx-each-fd p (lambda (n f) (declare (ignore n))
                     (when (and (eq :timer (lxf-kind f)) (plusp (lxf-pos f)) (/= (lxf-pos f) (* 1000000000 start)))
                       (setf (lxf-pos f) (* 1000000000 start)) (when (lxf-data f) (setf (lxf-data f) (cons (max 0 (- (first (lxf-data f)) more)) (rest (lxf-data f)))))))))))))
      (setq *lx-ahead* (+ *lx-ahead* (* 1000000000 ahead)))
      (when (plusp ahead) (dolist (x *lx-tops*) (begin x (max 0 (- (lx-start x) ahead)))))
      (begin top start))))
(defun fz-type-named (s) (or (find-symbol s :modus-int) (find-symbol s :cl-user)))
(defun linux-thaw (pages state &key (id "") kept)
  "The environment that LINUX-FREEZE wrote to PAGES and STATE, as it was; its first process, or session.  KEPT, of a path as
   LINUX-FREEZE's LIVE has it, gives the file that is there now, or NIL if it is no more.  PAGES has to stay as it is while it runs."
  (sp-init)
  (let* ((v (fz-read state)) (lines (progn (unless (= +fz-magic+ (aref v 0)) (error "linux: this is no freeze")) (fz-lines (fz-strings v 5 (aref v 1))))) (ns 0) (syms nil)
         (n (aref v 2)) (heads (+ 5 (ceiling (aref v 1) 4))) (body (+ heads (* 2 n))) (objects (make-array n :initial-element nil)) (marker (%prim-aref (make-lxnode) 0)) (node-type (%struct-type-name (make-lxnode))) (nodes nil) (spaces nil) (tables nil)
         (base (loop for i from +fz-base+ unless (assoc i *lxs-bases*) return i)) (last (* 4096 (aref v 4))) (ok nil))
    (declare (type fixnum n heads body))
    (unless (and (string= id (svref lines 0)) (fz-fits-p lines) (= (length v) (+ body (aref v 3))) (<= last (lxn-size pages))) (error "linux: another Modus froze this"))
    (setq ns (parse-integer (svref lines 1) :junk-allowed t) syms (make-array ns))
    (dotimes (i ns) (setf (svref syms i) (intern (svref lines (+ 3 (* 2 i))) (or (find-package (svref lines (+ 2 (* 2 i)))) (error "linux: no package ~A" (svref lines (+ 2 (* 2 i))))))))
    (flet ((ref (w) (declare (type fixnum w))
             (case (logand w 7) (0 (- (ash w -3) 268435456)) (1 (svref objects (ash w -3))) (2 (svref syms (ash w -3))) (3 (code-char (ash w -3))) (t (if (= w 13) t nil)))))
      (unwind-protect
           (progn
             ;; first all objects, those that are only numbers with what they are; then what is in the others
             (dotimes (pass 2)
               (let ((at body))
                 (declare (type fixnum at))
                 (dotimes (i n)
                   (let ((type (aref v (+ heads (* 2 i)))) (k (aref v (+ heads (* 2 i) 1))) (first (= pass 0)))
                     (declare (type fixnum k))
                     (case type
                       (1 (if first (setf (svref objects i) (cons nil nil)) (let ((x (svref objects i))) (setf (car x) (ref (aref v at)) (cdr x) (ref (aref v (+ at 1)))))) (setq at (+ at 2)))
                       (2 (if first (setf (svref objects i) (make-array k :initial-element nil)) (let ((x (svref objects i))) (dotimes (j k) (setf (svref x j) (ref (aref v (+ at j))))))) (setq at (+ at k)))
                       (3 (if first (setf (svref objects i) (make-array k :initial-element nil))
                              (let ((x (svref objects i)) (name (ref (aref v at))))
                                (%prim-aset x 0 marker) (%prim-aset x 1 name)
                                (loop for j from 2 below k do (%prim-aset x j (ref (aref v (+ at j -1)))))
                                (when (eq name node-type) (push x nodes))))
                          (setq at (+ at k -1)))
                       (4 (when first (setf (svref objects i) (fz-strings v at k))) (setq at (+ at (ash (+ k 3) -2))))
                       (5 (when first (let ((s (make-string k))) (dotimes (j k) (setf (char s j) (code-char (aref v (+ at j))))) (setf (svref objects i) s))) (setq at (+ at k)))
                       (6 (when first (let ((s (make-array k :element-type '(unsigned-byte 8)))) (dotimes (j k) (setf (aref s j) (logand 255 (ash (aref v (+ at (ash j -2))) (* -8 (logand j 3)))))) (setf (svref objects i) s))) (setq at (+ at (ash (+ k 3) -2))))
                       (7 (when first (setf (svref objects i) (replace (make-array k :element-type '(unsigned-byte 32)) v :start2 at :end2 (+ at k)))) (setq at (+ at k)))
                       (8 (if first (setf (svref objects i) (make-hash-table :test (ref (aref v at)))) (push (list* (svref objects i) (+ at 1) k) tables)) (setq at (+ at 1 k k)))
                       ((9 10) (when first (let ((x 0)) (dotimes (j k) (setq x (logior x (ash (aref v (+ at j)) (* 32 j))))) (setf (svref objects i) (if (= type 10) (- x) x)))) (setq at (+ at k)))
                       (11 (when first
                             (let ((s (make-user-space)))
                               (push s spaces) (setf (space-limit s) (aref v at) (svref objects i) s)
                               (loop for j from (+ at 1) below (+ at 1 k) by 4
                                     do (let ((page (logior (ash (aref v j) 32) (aref v (+ j 1)))) (p (aref v (+ j 3)))) (dotimes (m (aref v (+ j 2))) (sp-owe s (ash (+ page m) 12) (+ p m)))))))
                           (setq at (+ at 1 k)))
                       (12 (if first (setf (svref objects i) (make-context))
                               (let* ((c (svref objects i)) (s (ref (aref v at))) (x (sp-context-in s (sp-own s) (lxn-page pages (aref v (+ at 1)))))) (setf (context-space c) s (context-page c) (context-page x))))
                           (setq at (+ at 2)))
                       (13 (when first (setf (svref objects i) (or (and kept (funcall kept (fz-strings v at k))) (lx-new-node :data (vector) :keep :no)))) (setq at (+ at (ash (+ k 3) -2))))
                       (t (error "linux: this is no freeze")))))))
             (dolist (x (nreverse tables)) (let ((h (car x)) (at (cadr x))) (dotimes (j (cddr x)) (setf (gethash (ref (aref v (+ at (* 2 j)))) h) (ref (aref v (+ at (* 2 j) 1)))))))
             (destructuring-bind (top counts theirs then hot) (svref objects 0)
               (loop for (c . x) in counts do (when (boundp c) (setf (symbol-value c) (max x (symbol-value c)))))
               (lx-stamp)
               (setq *lxs-bases* (append *lxs-bases* (list (list* base (fz-base pages)))) *fz-bases* (acons top base *fz-bases*))
               (flet ((slot (s) (if (minusp s) (+ (* base +lxs-base+) (- -1 s)) s)))
                 (dolist (x nodes)
                   (let ((s (lxn-slots x)) (own nil))
                     (when (and (consp s) (null (car s)))
                       (let ((v (make-array (loop for k in (cdr s) by #'cddr sum k) :initial-element 0)) (i 0))
                         (loop for (k x) on (cdr s) by #'cddr do (unless (eql x 0) (when (minusp x) (setq own t)) (let ((a (slot x))) (dotimes (j k) (setf (aref v (+ i j)) (+ a j))))) (setq i (+ i k)))
                         (setf (lxn-slots x) v s nil)))
                     (cond ((consp s) (setq own (minusp (car s))) (setf (car s) (slot (car s)))) (s (dotimes (i (length s)) (when (minusp (aref s i)) (setq own t) (setf (aref s i) (slot (aref s i)))))))
                     (when (and (lxn-pages x) (or own (null (lxn-slots x)))) (push x (lx-paged top))))))
               (dolist (p (cons top (lx-all top))) (setf (lx-frozen p) pages))      ; before the clock: that is on a page of theirs
               (fz-clock top then)
               (dolist (p (lx-all top)) (unless (or (lx-dead p) (null (lx-space p))) (lx-wipe p)))
               (push top *lx-tops*)
               (loop for (name . l) in theirs do (when (boundp name) (setf (symbol-value name) (append l (symbol-value name)))))
               (dolist (th (lx-queue top)) (unless (lxt-wait th) (lx-line-up th)))
               (let ((i 0)) (loop while (and (< i hot) (nthcdr *lxk-reserve* *sp-chunks*)) do (unless (let ((p (lxn-pages pages))) (and (< i (length p)) (aref p i))) (lxs-fetch pages i 512)) (setq i (+ i 1))))
               (setq *lx-soon* 0 ok t) top))
        (unless ok (dolist (s spaces) (space-kill s)) (setq *lxs-bases* (remove base *lxs-bases* :key #'car)))))))
