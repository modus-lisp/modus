;;;; x64-linux-android.lisp -- what Android's programs need of a Linux beyond x64-linux.lisp (docs/spaces.md).
;;;;
;;;; Binder: a program calls an object of another through a file, /dev/binder.  Who opens it is a BPROC, each
;;;; of its threads that talks a BTHREAD.  An object is a BNODE of the process it lives in, which knows it by
;;;; two numbers of its own; others have a BREF to it, by a handle, a small number that means nothing elsewhere.
;;;; A call is a BCALL: its bytes go into the memory the callee mapped from the file, a BBUF there, with the
;;;; objects among them made handles, handles objects or other handles, and descriptors new ones; the caller
;;;; waits for the answer, but for a one-way call.  Handle 0 is the context manager, Android's servicemanager.
;;;; Each environment, a first process and all that came of it, has binders of its own, one for each name.
;;;;
;;;; Properties: names and values that all can read, in a file they map, /dev/__properties__; and that are
;;;; set through the door /dev/socket/property_service.  On Android its first process, init, does this.
;;;;
;;;; A tree has these things only if ANDROID-FILES are in it: other programs never see them.

(in-package :modus-int)

;;; ---- bytes ----

(defun an-32 (v at) (logior (aref v at) (ash (aref v (+ at 1)) 8) (ash (aref v (+ at 2)) 16) (ash (aref v (+ at 3)) 24)))
(defun an-64 (v at) (logior (an-32 v at) (ash (an-32 v (+ at 4)) 32)))
(defun an-set (v at n bytes) (dotimes (i bytes v) (setf (aref v (+ at i)) (logand 255 (ash n (* -8 i))))))
(defun an-poke (lx node pos bytes)
  "BYTES go into NODE, a file of frames, at POS, whoever may write there: T, or NIL when memory is out."
  (let ((done 0) (n (length bytes)))
    (loop while (< done n)
          do (let* ((p (+ pos done)) (i (ash p -12)) (o (logand p 4095)) (k (min (- n done) (- 4096 o))) (new (null (lxn-page node i))) (f (lx-node-frame lx node i t)))
               (unless f (return-from an-poke nil))
               (when new (pushnew node (lx-paged (lx-top lx)) :test #'eq))      ; it may have been swept since
               (sp-poke bytes done (+ f o) k) (setq done (+ done k))))
    t))

;;; ---- binder ----

(defstruct (bproc (:conc-name bp-))
  lx key (base 0) (size 0) mem                     ; its environment's binder; the memory calls come in by
  (nodes (make-hash-table)) (refs (make-hash-table)) (by-node (make-hash-table :test 'eq))       ; its own number -> BNODE; handle -> BREF; BNODE -> BREF
  (todo nil) (threads nil) (most 0) (asked 0) (started 0)             ; how many threads it may be asked to start; were asked for; came
  (bufs nil) (gone nil) (told nil))                ; TOLD: (cookie . whether it was taken back) of deaths it was told and has not acknowledged
(defstruct (bthread (:conc-name bt-)) proc (tid 0) (looper nil) (todo nil) (stack nil) (idle nil))     ; STACK: the BCALL it is in, as caller or callee
(defstruct (bnode (:conc-name bn-)) proc (ptr 0) (cookie 0) (flags 0) (refs nil)
  (strong 0)                                       ; how many buffers of its own process have it
  (has-strong nil) (has-weak nil) (owes-strong 0) (owes-weak 0) (queued nil)     ; what its process was told; what it has yet to confirm
  (busy nil) (later nil))                          ; one-way calls come one after the other: whether one is out, and the rest
(defstruct (bref (:conc-name br-)) proc (handle 0) node (strong 0) (weak 0) (death nil))
(defstruct (bcall (:conc-name bc-)) from from-up proc thread up (code 0) (flags 0) buf node (reply nil) (pid 0) (uid 0) (files nil))       ; FILES: (position . file)
(defstruct (bbuf (:conc-name bb-)) (at 0) (room 0) (size 0) (offsets 0) (things nil) call (secctx nil))   ; THINGS: a BNODE, or (BREF . strong), each of which it holds

(defvar *bn-managers* nil "((environment . name) . BNODE) each: the context managers.")
(defvar *an-context* "u:r:su:s0" "Who everyone is, for those that ask SELinux.")
(defconstant +bn-most+ 65536)                      ; objects, or handles, of a process
(defun bn-io (dir type n size) (logior (ash dir 30) (ash size 16) (ash (char-code type) 8) n))
(defun bn-r (n size) (bn-io (if (zerop size) 0 2) #\r n size))
(defun bn-w (n size) (bn-io (if (zerop size) 0 1) #\c n size))
(defconstant +bn-object+ #x73622A85) (defconstant +bn-weak-object+ #x77622A85) (defconstant +bn-handle+ #x73682A85) (defconstant +bn-weak-handle+ #x77682A85) (defconstant +bn-fd+ #x66642A85)
(defconstant +bn-failed+ 17) (defconstant +bn-dead+ 5)

(defun bn-give (who item)
  "ITEM is for WHO, a BPROC or a BTHREAD, to read: (:CALL c) (:SAY n . bytes) (:NODE n) (:DEAD cookie)."
  (if (bproc-p who) (setf (bp-todo who) (append (bp-todo who) (list item))) (setf (bt-todo who) (append (bt-todo who) (list item))))
  (lx-stamp) nil)
(defun bn-strong-p (n) (or (plusp (bn-strong n)) (some (lambda (r) (plusp (br-strong r))) (bn-refs n)) (plusp (bn-owes-strong n))))
(defun bn-weak-p (n) (or (bn-refs n) (plusp (bn-owes-weak n)) (bn-strong-p n)))
(defun bn-tell (n &optional thread)
  "N's process is to hear that others have N now, or no longer do.  THREAD, if it is that process's, hears it, before what it is told next."
  (let ((p (bn-proc n)))
    (unless (or (bp-gone p) (bn-queued n))
      (let ((s (and (bn-strong-p n) t)) (w (and (bn-weak-p n) t)))
        (cond ((or (not (eq s (bn-has-strong n))) (not (eq w (bn-has-weak n)))) (setf (bn-queued n) t) (bn-give (if (and thread (eq p (bt-proc thread))) thread p) (list :node n)))
              ((not w) (remhash (bn-ptr n) (bp-nodes p))))))))
(defun bn-ref (p n)
  "P's BREF to N, made if need be."
  (or (gethash n (bp-by-node p))
      (let ((h (if (eq n (bn-manager p)) 0 1)))
        (when (>= (hash-table-count (bp-refs p)) +bn-most+) (throw 'bn-failed +bn-failed+))
        (loop while (gethash h (bp-refs p)) do (setq h (+ h 1)))
        (let ((r (make-bref :proc p :handle h :node n))) (setf (gethash h (bp-refs p)) r (gethash n (bp-by-node p)) r) (push r (bn-refs n)) r))))
(defun bn-count (r strong k)
  "K more, or fewer, hold R; one that nobody holds goes."
  (let ((n (br-node r)))
    (if strong (setf (br-strong r) (max 0 (+ k (br-strong r)))) (setf (br-weak r) (max 0 (+ k (br-weak r)))))
    (when (and (zerop (br-strong r)) (zerop (br-weak r)))
      (remhash (br-handle r) (bp-refs (br-proc r))) (remhash n (bp-by-node (br-proc r))) (setf (bn-refs n) (remove r (bn-refs n))))
    (bn-tell n)))
(defun bn-manager (p) (cdr (assoc (bp-key p) *bn-managers* :test (lambda (a b) (and (eq (car a) (car b)) (string= (cdr a) (cdr b)))))))
(defun bn-own (p ptr cookie flags)
  "P's object PTR."
  (or (gethash ptr (bp-nodes p))
      (progn (when (>= (hash-table-count (bp-nodes p)) +bn-most+) (throw 'bn-failed +bn-failed+))
             (setf (gethash ptr (bp-nodes p)) (make-bnode :proc p :ptr ptr :cookie cookie :flags flags)))))

;;; Buffers lie in their process's memory in the order of their addresses, each a multiple of 8 long.
(defun bn-room (p n one-way)
  "Where N bytes are free in P's memory.  One-way calls, which nobody waits for, get no more than half."
  (when (and one-way (> (+ n (loop for b in (bp-bufs p) when (and (bb-call b) (logtest 1 (bc-flags (bb-call b)))) sum (bb-room b))) (ash (bp-size p) -1))) (throw 'bn-failed +bn-failed+))
  (let ((at 0))
    (dolist (b (bp-bufs p)) (if (<= (+ at n) (bb-at b)) (return) (setq at (+ (bb-at b) (bb-room b)))))
    (if (<= (+ at n) (bp-size p)) at (throw 'bn-failed +bn-failed+))))
(defun bn-free (p b)
  "P has done with the buffer B: what it held is let go, and the next one-way call to the same object may come."
  (setf (bp-bufs p) (remove b (bp-bufs p)))
  (dolist (x (shiftf (bb-things b) nil)) (if (consp x) (bn-count (car x) (cdr x) -1) (progn (setf (bn-strong x) (- (bn-strong x) 1)) (bn-tell x))))
  (let* ((c (bb-call b)) (n (and c (bc-node c))))
    (when (and n (logtest 1 (bc-flags c))) (if (bn-later n) (bn-give p (list :call (pop (bn-later n)))) (setf (bn-busy n) nil)))))

(defun bn-translate (from to data offsets thread)
  "The objects in DATA, at the OFFSETS, are said as TO knows them: what the buffer holds, and the files that come with it."
  (let ((things nil) (files nil) (after 0) (ok nil))
    (unwind-protect
         (progn
           (dolist (at offsets)
             (unless (and (<= after at) (<= (+ at 24) (length data)) (zerop (logand at 3))) (throw 'bn-failed +bn-failed+))
             (setq after (+ at 24))
             (let ((type (an-32 data at)) (v (an-64 data (+ at 8))))
               (flet ((say (n strong)
                        (if (eq (bn-proc n) to)
                            (progn (setf (bn-strong n) (+ 1 (bn-strong n))) (push n things)
                                   (an-set data at (if strong +bn-object+ +bn-weak-object+) 4) (an-set data (+ at 8) (bn-ptr n) 8) (an-set data (+ at 16) (bn-cookie n) 8))
                            (let ((r (bn-ref to n)))
                              (bn-count r strong 1) (push (cons r strong) things) (bn-tell n thread)
                              (an-set data at (if strong +bn-handle+ +bn-weak-handle+) 4) (an-set data (+ at 8) (br-handle r) 8) (an-set data (+ at 16) 0 8)))))
                 (cond ((or (= type +bn-object+) (= type +bn-weak-object+))
                        (let ((n (bn-own from v (an-64 data (+ at 16)) (an-32 data (+ at 4))))) (unless (= (bn-cookie n) (an-64 data (+ at 16))) (throw 'bn-failed +bn-failed+)) (say n (= type +bn-object+))))
                       ((or (= type +bn-handle+) (= type +bn-weak-handle+))
                        (let ((r (gethash (logand v #xFFFFFFFF) (bp-refs from)))) (unless r (throw 'bn-failed +bn-failed+)) (say (br-node r) (= type +bn-handle+))))
                       ((= type +bn-fd+)
                        (let ((f (lx-fd (bp-lx from) (logand v #xFFFFFFFF)))) (unless f (throw 'bn-failed +bn-failed+)) (push f (lx-flying (lx-top (bp-lx from)))) (push (cons (+ at 8) f) files)))
                       (t (throw 'bn-failed +bn-failed+))))))
           (setq ok t) (values things (nreverse files)))
      (unless ok
        (bn-lose files (bp-lx from))
        (dolist (x things) (if (consp x) (bn-count (car x) (cdr x) -1) (progn (setf (bn-strong x) (- (bn-strong x) 1)) (bn-tell x))))))))
(defun bn-lose (files lx) (lx-release lx (mapcar #'cdr files)))

(defun bn-call (th b reply)
  "TH calls, or answers, as the 64 bytes B say.  Leaves by BN-FAILED with what went wrong."
  (let* ((p (bt-proc th)) (lx (bp-lx p)) (flags (an-32 b 20)) (one-way (and (not reply) (logtest 1 flags))) (size (an-64 b 32)) (osize (an-64 b 40)) (node nil) (to nil) (thread nil))
    (if reply
        (setq thread (bc-from reply) to (if thread (bt-proc thread) (throw 'bn-failed +bn-dead+)))
        (let* ((h (an-32 b 0)) (r (gethash h (bp-refs p))))
          (setq node (cond (r (br-node r)) ((zerop h) (or (bn-manager p) (throw 'bn-failed +bn-dead+))) (t (throw 'bn-failed +bn-failed+))) to (bn-proc node))
          (when (bp-gone to) (throw 'bn-failed +bn-dead+))
          (when (eq to p) (throw 'bn-failed +bn-failed+))
          (unless one-way                                               ; it goes to the thread that waits for one further down, if there is one
            (do ((c (bt-stack th) (bc-from-up c))) ((null c)) (when (and (bc-from c) (eq to (bt-proc (bc-from c)))) (setq thread (bc-from c)))))))
    (when (or (null (bp-mem to)) (logtest osize 7) (> (+ size osize) (min (bp-size to) +lx-much+))) (throw 'bn-failed +bn-failed+))
    (let* ((data (or (lx-get lx (an-64 b 48) size) (throw 'bn-failed +bn-failed+))) (offs (or (lx-get lx (an-64 b 56) osize) (throw 'bn-failed +bn-failed+)))
           (up (lambda (n) (logand (+ n 7) (lognot 7)))) (sec (and node (logtest #x1000 (bn-flags node)) (lx-ascii (format nil "~A~C" *an-context* (code-char 0)))))
           (room (max 8 (+ (funcall up size) osize (if sec (funcall up (length sec)) 0)))) (at (bn-room to room one-way)))
      (multiple-value-bind (things files) (bn-translate p to data (loop for i from 0 below osize by 8 collect (an-64 offs i)) th)
        (let* ((buf (make-bbuf :at at :room room :size size :offsets osize :things things :secctx (and sec (+ at (funcall up size) osize))))
               (c (make-bcall :from (if (or one-way reply) nil th) :from-up (if (or one-way reply) nil (bt-stack th)) :proc to :thread thread :code (an-32 b 16) :flags flags :buf buf :node node
                              :reply (and reply t) :pid (if one-way 0 (lx-pid lx)) :uid (lx-who lx) :files files)))
          (when node (setf (bn-strong node) (+ 1 (bn-strong node))) (push node (bb-things buf)))
          (setf (bb-call buf) c (bp-bufs to) (merge 'list (list buf) (bp-bufs to) #'< :key #'bb-at))
          (unless (and (an-poke (bp-lx to) (bp-mem to) at data) (an-poke (bp-lx to) (bp-mem to) (+ at (funcall up size)) offs) (or (null sec) (an-poke (bp-lx to) (bp-mem to) (bb-secctx buf) sec)))
            (bn-lose files lx) (bn-free to buf) (throw 'bn-failed +bn-failed+))
          (bn-give th (list :say 6))
          (cond (reply (setf (bt-stack thread) (bc-from-up reply)) (bn-give thread (list :call c)))
                (one-way (if (bn-busy node) (setf (bn-later node) (append (bn-later node) (list c))) (progn (setf (bn-busy node) t) (bn-give to (list :call c)))))
                (t (setf (bt-stack th) c) (bn-give (or thread to) (list :call c)))))))))
(defun bn-unanswered (c how)
  "Nobody will answer the call C: who made it hears so."
  (let ((th (bc-from c)))
    (when (and th (not (bc-reply c)) (not (bp-gone (bt-proc th))))
      (when (eq c (bt-stack th)) (setf (bt-stack th) (bc-from-up c)))
      (setf (bc-from c) nil) (bn-give th (list :say how)))))
(defun bn-send (th b answer)
  (if (not answer)
      (let ((e (catch 'bn-failed (bn-call th b nil) nil))) (when e (bn-give th (list :say e))))
      (let ((c (bt-stack th)))
        (if (or (null c) (not (eq th (bc-thread c)))) (bn-give th (list :say +bn-failed+))
            (progn
              (setf (bt-stack th) (bc-up c))
              (let ((e (catch 'bn-failed (bn-call th b c) nil))) (when e (bn-unanswered c e) (bn-give th (list :say 6)))))))))

(defun bn-command (th cmd b)
  "One command of a program's, with its bytes B."
  (let ((p (bt-proc th)) (n (logand cmd 255)))
    (case n
      ((0 1) (bn-send th b (= n 1)))
      (3 (let* ((at (- (an-64 b 0) (bp-base p))) (f (find at (bp-bufs p) :key #'bb-at))) (when f (bn-free p f))))
      ((4 5 6 7)
       (let* ((h (an-32 b 0)) (r (or (gethash h (bp-refs p)) (and (zerop h) (< n 6) (bn-manager p) (not (eq p (bn-proc (bn-manager p)))) (bn-ref p (bn-manager p))))) (strong (or (= n 5) (= n 6))))
         (when (and r (or (< n 6) (plusp (if strong (br-strong r) (br-weak r))))) (bn-count r strong (if (< n 6) 1 -1)))))
      ((8 9) (let ((x (gethash (an-64 b 0) (bp-nodes p))))
               (when x (if (= n 8) (setf (bn-owes-weak x) (max 0 (- (bn-owes-weak x) 1))) (setf (bn-owes-strong x) (max 0 (- (bn-owes-strong x) 1)))) (bn-tell x th))))
      (11 (setf (bt-looper th) t (bp-asked p) (max 0 (- (bp-asked p) 1)) (bp-started p) (+ 1 (bp-started p))))
      (12 (setf (bt-looper th) t)) (13 (setf (bt-looper th) nil))
      (14 (let ((r (gethash (an-32 b 0) (bp-refs p))) (cookie (an-64 b 4))) (when (and r (null (br-death r))) (setf (br-death r) cookie) (when (bp-gone (bn-proc (br-node r))) (bn-give p (list :dead cookie))))))
      (15 (let* ((r (gethash (an-32 b 0) (bp-refs p))) (cookie (an-64 b 4)) (told (assoc cookie (bp-told p))))
            (when (and r (eql cookie (br-death r)))
              (setf (br-death r) nil)
              (if told (setf (cdr told) t) (progn (setf (bp-todo p) (remove-if (lambda (x) (and (eq :dead (car x)) (eql cookie (second x)))) (bp-todo p))) (bn-give (if (bt-looper th) th p) (list :said 16 cookie)))))))
      (16 (let ((told (assoc (an-64 b 0) (bp-told p)))) (when told (setf (bp-told p) (remove told (bp-told p))) (when (cdr told) (bn-give (if (bt-looper th) th p) (list :said 16 (car told)))))))
      (t (lx-fail -22)))))
(defun bn-write (th va n)
  "TH's commands, N bytes at VA: how many were done."
  (let ((b (or (lx-get (bp-lx (bt-proc th)) va n) (lx-fail -14))) (at 0))
    (loop while (<= (+ at 4) n)
          do (let* ((cmd (an-32 b at)) (k (logand #x3FFF (ash cmd -16))))
               (unless (and (= 99 (logand 255 (ash cmd -8))) (<= (+ at 4 k) n)) (lx-fail -22))
               (bn-command th cmd (subseq b (+ at 4) (+ at 4 k))) (setq at (+ at 4 k))))
    at))

(defun bn-deliver (th c)
  "The bytes that tell TH of the call, or the answer, C, which is its now."
  (let* ((p (bt-proc th)) (lx (bp-lx p)) (b (bc-buf c)) (n (bc-node c)) (va (+ (bp-base p) (bb-at b))) (files (shiftf (bc-files c) nil)))
    (dolist (x files)
      (lx-landed lx (list (cdr x)))
      (let ((fd (catch 'lx-fail (lx-new-fd lx (cdr x) t)))) (an-poke lx (bp-mem p) (+ (bb-at b) (car x)) (lx-words32 (logand #xFFFFFFFF fd))) (when (< fd 0) (lx-drop lx (cdr x)))))
    (when (and (not (bc-reply c)) (not (logtest 1 (bc-flags c)))) (setf (bc-thread c) th (bc-up c) (bt-stack th) (bt-stack th) c))
    (apply #'concatenate 'vector (lx-words (cons 32 (if (bc-reply c) (bn-r 3 64) (bn-r 2 (if (bb-secctx b) 72 64)))) (if n (bn-ptr n) 0) (if n (bn-cookie n) 0) (cons 32 (bc-code c)) (cons 32 (bc-flags c)) (cons 32 (bc-pid c)) (cons 32 (bc-uid c))
                                         (bb-size b) (bb-offsets b) va (+ va (logand (+ 7 (bb-size b)) (lognot 7))))
           (if (bb-secctx b) (list (lx-words (+ (bp-base p) (bb-secctx b)))) nil))))
(defun bn-news (n)
  "The bytes that tell N's process who has N."
  (setf (bn-queued n) nil)
  (let ((s (and (bn-strong-p n) t)) (w (and (bn-weak-p n) t)) (out nil))
    (flet ((say (k) (push (lx-words (cons 32 (bn-r k 16)) (bn-ptr n) (bn-cookie n)) out)))
      (when (and w (not (bn-has-weak n))) (setf (bn-has-weak n) t (bn-owes-weak n) (+ 1 (bn-owes-weak n))) (say 7))
      (when (and s (not (bn-has-strong n))) (setf (bn-has-strong n) t (bn-owes-strong n) (+ 1 (bn-owes-strong n))) (say 8))
      (when (and (not s) (bn-has-strong n)) (setf (bn-has-strong n) nil) (say 9))
      (when (and (not w) (bn-has-weak n)) (setf (bn-has-weak n) nil) (say 10)))
    (unless w (remhash (bn-ptr n) (bp-nodes (bn-proc n))))
    (apply #'concatenate 'vector (nreverse out))))
(defun bn-free-p (th) "Whether TH may take what is for any thread of its process." (and (null (bt-stack th)) (null (bt-todo th))))
(defun bn-read (th va n)
  "What there is for TH goes to VA, up to N bytes: how many, or NIL if there is nothing yet."
  (let ((p (bt-proc th)) (out nil) (size 4))
    (loop
      (let* ((own (bt-todo th)) (x (car (or own (and (null (bt-stack th)) (bp-todo p))))))
        (when (or (null x) (> (+ size 80) n)) (return))
        (if own (pop (bt-todo th)) (pop (bp-todo p)))
        (let ((b (case (car x)
                   (:say (lx-words (cons 32 (bn-r (second x) 0)))) (:said (lx-words (cons 32 (bn-r (second x) 8)) (third x)))
                   (:node (bn-news (second x))) (:call (bn-deliver th (second x)))
                   (:dead (push (cons (second x) nil) (bp-told p)) (lx-words (cons 32 (bn-r 15 8)) (second x))))))
          (push b out) (setq size (+ size (length b))))
        (when (eq :call (car x)) (return))))
    (when out
      (setf (bt-idle th) nil)
      (let ((more (and (zerop (bp-asked p)) (bt-looper th) (< (bp-started p) (bp-most p)) (notany #'bt-idle (bp-threads p)))))
        (when more (setf (bp-asked p) 1))
        (unless (lx-put (bp-lx p) va (apply #'concatenate 'vector (lx-words (cons 32 (bn-r (if more 13 12) 0))) (nreverse out))) (lx-fail -14)))
      size)))

(defun bn-thread (p) (or (find (lxt-tid *lx-thread*) (bp-threads p) :key #'bt-tid) (let ((th (make-bthread :proc p :tid (lxt-tid *lx-thread*)))) (push th (bp-threads p)) th)))
(defun bn-leave (th)
  "TH ends: who waits for its answers hears so."
  (let ((p (bt-proc th)) (c (bt-stack th)))
    (setf (bp-threads p) (remove th (bp-threads p)) (bt-stack th) nil)
    (loop while c do (if (eq th (bc-thread c)) (progn (bn-unanswered c +bn-dead+) (setq c (bc-up c))) (progn (setf (bc-from c) nil) (setq c (bc-from-up c)))))
    (bn-dropped p (shiftf (bt-todo th) nil))))
(defun bn-dropped (p items)
  "Nobody of P's will read the ITEMS."
  (dolist (x items)
    (case (car x)
      (:call (let ((c (second x))) (bn-lose (shiftf (bc-files c) nil) (bp-lx p)) (bn-unanswered c +bn-dead+) (bn-free p (bc-buf c))))
      (:node (unless (bp-gone p) (bn-give p x))))))
(defun bn-close (p)
  "Nobody has P's file open any more: its objects are dead."
  (setf (bp-gone p) t)
  (dolist (th (copy-list (bp-threads p))) (bn-leave th))
  (bn-dropped p (shiftf (bp-todo p) nil))
  (loop for n being the hash-values of (bp-nodes p)
        do (dolist (c (shiftf (bn-later n) nil)) (bn-lose (shiftf (bc-files c) nil) (bp-lx p)) (bn-free p (bc-buf c)))
           (setq *bn-managers* (remove n *bn-managers* :key #'cdr))
           (dolist (r (bn-refs n)) (when (br-death r) (bn-give (br-proc r) (list :dead (br-death r))))))
  (dolist (b (copy-list (bp-bufs p))) (bn-free p b))
  (dolist (r (loop for r being the hash-values of (bp-refs p) collect r)) (setf (br-strong r) 0 (br-weak r) 0) (bn-count r nil 0)))

(defun bn-ioctl (lx f b c)
  (let* ((p (or (lxf-data f) (lx-fail -22))) (th (bn-thread p)))
    (setf (bt-idle th) nil)
    (cond ((= b (bn-io 3 #\b 1 48))
           (let* ((v (or (lx-get lx c 48) (lx-fail -14))) (wn (an-64 v 0)) (wd (an-64 v 8)) (rn (an-64 v 24)) (rd (an-64 v 32)))
             (when (< wd wn) (setq wd (+ wd (bn-write th (+ (an-64 v 16) wd) (- wn wd)))) (lx-put lx (+ c 8) (lx-words wd)))
             (if (>= rd rn) 0
                 (flet ((try () (let ((k (bn-read th (+ (an-64 v 40) rd) (- rn rd)))) (if k (progn (lx-put lx (+ c 32) (lx-words (+ rd k))) 0) nil))))
                   (cond ((try)) ((logtest #x800 (lxf-flags f)) -11)
                         (t (setf (bt-idle th) (bn-free-p th)) (list :wait #'try nil 0)))))))
          ((= b (bn-io 1 #\b 5 4)) (setf (bp-most p) (min 1024 (lx-r32 lx c))) 0)
          ((or (= b (bn-io 1 #\b 7 4)) (= b (bn-io 1 #\b 13 24)))
           (if (bn-manager p) -16
               (let ((n (if (= b (bn-io 1 #\b 13 24)) (let ((o (or (lx-get lx c 24) (lx-fail -14)))) (make-bnode :proc p :ptr (an-64 o 8) :cookie (an-64 o 16) :flags (an-32 o 4))) (make-bnode :proc p))))
                 (setf (bn-has-strong n) t (bn-has-weak n) t (bn-strong n) 1 (gethash (bn-ptr n) (bp-nodes p)) n) (push (cons (bp-key p) n) *bn-managers*) (lx-stamp) 0)))
          ((= b (bn-io 1 #\b 8 4)) (bn-leave th) 0)
          ((= b (bn-io 3 #\b 9 4)) (if (lx-put lx c (lx-words32 8)) 0 -14))
          ((= b (bn-io 3 #\b 12 24))                                    ; who has the object of a handle; the context manager may ask
           (let* ((r (gethash (lx-r32 lx c) (bp-refs p))) (n (and r (br-node r))))
             (cond ((null n) -22) (t (lx-put lx (+ c 4) (concatenate 'vector (lx-words32 (count-if (lambda (r) (plusp (br-strong r))) (bn-refs n))) (lx-words32 (length (bn-refs n))))) 0))))
          ((= b (bn-io 1 #\b 16 4)) 0)                                  ; tell of too many one-way calls: never too many here
          ((= b (bn-io 3 #\b 17 12)) (lx-put lx c (make-array 12 :initial-element 0)) 0)
          (t -22))))
(defun bn-map (lx f at n prot offset)
  "The memory in which F's process gets its calls: once, and only to read."
  (let ((p (or (lxf-data f) (lx-fail -22))) (n (min n #x400000)))
    (when (or (bp-mem p) (logtest prot 2)) (lx-fail -1))
    (let ((x (lx-new-node :data (vector))))
      (unless (lx-node-share lx x) (lx-fail -12))
      (lx-resize lx x n) (setf (bp-mem p) x (bp-base p) at (bp-size p) n)
      (lx-map lx at (+ at n) prot nil x 0 t) (lx-seal lx at))))
(defun bn-ready (f)
  (let ((p (lxf-data f))) (if (and p (or (bp-todo p) (some #'bt-todo (bp-threads p)))) 1 0)))
(lx-driver :binder
  :open (lambda (lx f) (setf (lxf-data f) (make-bproc :lx lx :key (cons (lx-top lx) (car (last (lx-parts (lxf-path f))))))))
  :ioctl 'bn-ioctl :map 'bn-map :ready 'bn-ready
  :drop (lambda (lx f) (let ((p (lxf-data f))) (when p (setf (lxf-data f) nil) (bn-close p)))))

;;; ---- userfaultfd ----
;;; A program fills the missing pages of a range itself: Android's garbage collector moves objects so, while
;;; the program runs.  Here only the way with a signal is offered: who touches such a page gets SIGBUS, and
;;; its handler has the page filled.  What the kernel is asked to read there is -EFAULT.

(defun uf-blank-p (f) (dotimes (i 512 t) (unless (and (zerop (mem-ref (+ f (* 8 i)) :u32)) (zerop (mem-ref (+ f (* 8 i) 4) :u32))) (return nil))))
(defun uf-watch (lx a b file)
  "Missing pages of [A, B) are FILE's from now on, or, FILE being NIL, nobody's.  Those that LX-PAGE only showed along with a neighbour, and nobody touched, are missing."
  (let ((new nil))
    (dolist (v (lx-vmas lx))
      (let ((x (max a (vma-lo v))) (y (min b (vma-hi v))))
        (if (or (>= x y) (eq file (vma-watch v))) (push v new)
            (let ((m (lx-part v x y)))
              (when (< (vma-lo v) x) (push (lx-part v (vma-lo v) x) new)) (when (< y (vma-hi v)) (push (lx-part v y (vma-hi v)) new))
              (setf (vma-watch m) file) (push m new)))))
    (setf (lx-vmas lx) new)
    (when file
      (lx-each-page lx a b (lambda (w va) (when (and (= #x201 (logand w #x221)) (uf-blank-p (sp-page-of w))) (sp-hide (lx-space lx) va) (push (sp-page-of w) (space-spare (lx-space lx)))))))))
(defun uf-fill (lx f to n from)
  "Fill the N bytes of missing pages at TO with what is at FROM, or zeroes: how many were filled, and an error or NIL."
  (let ((done 0) (*lx-filling* t))
    (loop while (< done n)
          do (let* ((va (+ to done)) (v (lx-find lx va)))
               (cond ((or (null v) (not (eq f (vma-watch v)))) (return-from uf-fill (values done -2)))
                     ((if (vma-node v) (lxn-page (vma-node v) (ash (+ (vma-off v) (- va (vma-lo v))) -12)) (not (zerop (or (sp-seen (lx-space lx) va) 0)))) (return-from uf-fill (values done -17))))
               (let ((b (if from (or (let ((*lx-filling* nil)) (lx-get lx (+ from done) 4096)) (return-from uf-fill (values done -14))) nil)) (p (lx-touch lx va t)))
                 (unless p (return-from uf-fill (values done -12)))
                 (when b (sp-poke b 0 p 4096)) (setq done (+ done 4096)))))
    (values done nil)))
(defun uf-ioctl (lx f b c)
  (let ((v (or (lx-get lx c (min 64 (logand #x3FFF (ash b -16)))) (lx-fail -14))))
    (flet ((range (at) (let ((a (an-64 v at)) (n (an-64 v (+ at 8)))) (if (or (zerop n) (logtest (logior a n) 4095) (not (lx-range-p a n))) (lx-fail -22) (values a n))))
           (filled (done error at n)                                    ; as Linux has it: how far it came, and to try again if that is not all
             (lx-put lx (+ c at) (lx-words (logand #xFFFFFFFFFFFFFFFF (if (and error (zerop done)) error done)))) (cond ((null error) (lx-stamp) 0) ((zerop done) error) (t -11))))
      (case b
        (#xC018AA3F (let ((want (an-64 v 8))) (if (or (/= #xAA (an-64 v 0)) (logtest want (lognot #x1A0))) (progn (lx-put lx c (make-array 24 :initial-element 0)) -22) (progn (setf (lxf-data f) (logior 1 want)) (lx-put lx c (lx-words #xAA #x1A0 #x8000000000000003)) 0))))
        (#xC020AA00 (multiple-value-bind (a n) (range 0)
                      (cond ((or (null (lxf-data f)) (/= 1 (an-64 v 16))) -22)       ; only missing pages can be watched
                            ((some (lambda (x) (and (< (vma-lo x) (+ a n)) (< a (vma-hi x)) (vma-watch x) (not (eq f (vma-watch x))))) (lx-vmas lx)) -16)
                            ((notany (lambda (x) (and (< (vma-lo x) (+ a n)) (< a (vma-hi x)))) (lx-vmas lx)) -22)
                            (t (uf-watch lx a (+ a n) f) (lx-put lx (+ c 24) (lx-words #x1C)) 0))))
        (#x8010AA01 (multiple-value-bind (a n) (range 0) (uf-watch lx a (+ a n) nil) 0))
        (#x8010AA02 0)
        (#xC028AA03 (let ((a (an-64 v 0)) (n (an-64 v 16)))
                      (when (or (zerop n) (logtest (logior a n) 4095) (not (lx-range-p a n))) (lx-fail -22))
                      (multiple-value-bind (done error) (uf-fill lx f a n (an-64 v 8)) (filled done error 32 n))))
        (#xC020AA04 (multiple-value-bind (a n) (range 0) (multiple-value-bind (done error) (uf-fill lx f a n nil) (filled done error 24 n))))
        (t -22)))))
(lx-driver :uffd :ioctl 'uf-ioctl :ready (lambda (f) 0) :read (lambda (lx f va n) -11)
  :drop (lambda (lx f) (dolist (p (lx-all (lx-top lx))) (dolist (v (lx-vmas p)) (when (eq f (vma-watch v)) (setf (vma-watch v) nil))))))
(lx-def 323 (lambda (lx a b c d e f)
  (if (logtest a (lognot #x80801)) -22 (lx-new-fd lx (make-lxfile :path "anon_inode:[userfaultfd]" :kind :uffd :flags (logand a #x800)) (logtest a #x80000)))))

;;; ---- properties ----
;;; The file is a header of 128 bytes, how much is used, a serial, two marks; then a tree with a level for
;;; each part of a name, a.b.c, each level a tree by length and then letters.  A node is the length of its
;;; name and where its property, those less than it, those greater, and its next level are; a property a
;;; serial, whose highest byte is the value's length, 92 bytes for the value, and the name.

(defvar *an-properties* nil "What a new environment starts with: (name . value) each.")
(defconstant +an-props+ #x40000)
(defstruct (props (:conc-name pr-)) top node (used 112) (tree nil) (all (make-hash-table :test 'equal)))      ; ALL: name -> (value where . serial); TREE: a PRN
(defstruct (prn) (name "") (at 0) (prop nil) (left nil) (right nil) (kids nil))
(defvar *an-props* nil "The PROPS of each environment.")
(defun pr-put (r at bytes) (an-poke (pr-top r) (pr-node r) at bytes))
(defun pr-new (r n) (let ((at (pr-used r)) (n (logand (+ n 3) (lognot 3)))) (when (> (+ 128 at n) +an-props+) (error "android: no room for more properties")) (setf (pr-used r) (+ at n)) (pr-put r 0 (lx-words32 (+ at n))) at))
(defun pr-parts (name) (let ((l nil) (at 0)) (loop (let ((d (position #\. name :start at))) (push (subseq name at d) l) (if d (setq at (+ d 1)) (return (nreverse l)))))))
(defun pr-find (r name)
  "The tree's node for NAME, made if need be."
  (let ((up (pr-tree r)))
    (dolist (w (pr-parts name) up)
      (flet ((make (where) (let ((at (pr-new r (+ 21 (length w))))) (pr-put r (+ 128 at) (concatenate 'vector (lx-words (cons 32 (length w)) 0 0) (lx-ascii w) #(0))) (pr-put r where (lx-words32 at)) (make-prn :name w :at at))))
        (let ((n (or (prn-kids up) (setf (prn-kids up) (make (+ 128 (prn-at up) 16))))))
          (loop
            (let ((s (prn-name n)))
              (cond ((string= w s) (return))
                    ((or (< (length w) (length s)) (and (= (length w) (length s)) (string< w s))) (setq n (or (prn-left n) (setf (prn-left n) (make (+ 128 (prn-at n) 8))))))
                    (t (setq n (or (prn-right n) (setf (prn-right n) (make (+ 128 (prn-at n) 12)))))))))
          (setq up n))))))
(defun pr-wake (r at) "Who waits for the word at AT to change goes on." (let ((f (lxn-page (pr-node r) (ash at -12)))) (when f (dolist (th (lx-sleepers (pr-top r) (- 0 f (logand at 4095)))) (lx-answer th 0)))))
(defun android-get (top name) (let ((r (find top *an-props* :key #'pr-top))) (and r (car (gethash name (pr-all r))))))
(defun android-set (top name value)
  "The property NAME of the environment TOP is VALUE: 0, or Android's number for why not."
  (let* ((r (find top *an-props* :key #'pr-top)) (old (gethash name (pr-all r))) (n (length value)))
    (cond ((or (string= name "") (> (length name) 200) (find "" (pr-parts name) :test #'string=) (notevery (lambda (c) (or (alphanumericp c) (find c "._-@:"))) name)) #x10)
          ((and old (>= (length name) 3) (string= "ro." (subseq name 0 3))) #xB)
          ((> n 91) #x18)                                               ; a long one would have to be read-only, and in another place
          (t (let* ((node (if old nil (pr-find r name))) (at (if old (second old) (+ 128 (pr-new r (+ 97 (length name)))))) (serial (if old (logand #xFFFFFF (+ 2 (cddr old))) 0)))
               (pr-put r (+ at 4) (concatenate 'vector (lx-ascii value) (make-array (- 92 n) :initial-element 0)))
               (pr-put r at (lx-words32 (logior serial (ash n 24))))
               (unless old (pr-put r (+ at 96) (concatenate 'vector (lx-ascii name) #(0))) (pr-put r (+ 128 (prn-at node) 4) (lx-words32 (- at 128))))
               (setf (gethash name (pr-all r)) (list* value at serial))
               (pr-put r 4 (lx-words32 (logand #xFFFFFFFF (+ 1 (setf (prn-prop (pr-tree r)) (+ 1 (or (prn-prop (pr-tree r)) 0)))))))
               (pr-wake r at) (pr-wake r 4) (lx-stamp) 0)))))
(defun android-begin (top)
  "TOP, a first process that has not run yet, or a session, gets its properties, and is root: nobody else's are believed."
  (setf (lx-uid top) 0)
  (setq *an-props* (remove-if (lambda (r) (or (eq top (pr-top r)) (not (member (pr-top r) *lx-tops*)))) *an-props*))
  (let* ((node (lx-new-node :mode #o100444 :data (vector))) (r (make-props :top top :node node :tree (make-prn))))
    (unless (lx-node-share top node) (error "android: no memory"))
    (lx-resize top node +an-props+)
    (setf (gethash "__properties__" (lxn-kids (linux-directory (lx-root top) "/dev" #o755))) node)
    (pr-put r 0 (lx-words (cons 32 (pr-used r)) (cons 32 0) (cons 32 #x504F5250) (cons 32 #xFC6ED0AB)))
    (push r *an-props*)
    (dolist (p *an-properties*) (android-set top (car p) (cdr p)))
    top))
(defvar *an-order* nil "A function of (environment name value) for the names that begin with ctl., which are orders: 0, or why not.")
(defun an-door (lx x)
  "Properties are set here: a number, then a name and a value with their lengths.  The answer is a number."
  (let ((top (lx-top lx)) (got nil))
    (when (find top *an-props* :key #'pr-top)
      (lambda (f what m)
        (case what
          (:send
           (when (consp m) (lx-release top (first m)))
           (setq got (concatenate 'vector got (lx-said m)))
           (when (> (length got) 20000) (setq got nil) (lx-hang-up x))
           (let ((n (length got)))
             (when (and (>= n 8) (= #x00020001 (an-32 got 0)))
               (let* ((k (an-32 got 4)) (v (if (>= n (+ 12 k)) (an-32 got (+ 8 k)) nil)))
                 (when (and v (>= n (+ 12 k v)))
                   (let ((name (map 'string #'code-char (subseq got 8 (+ 8 k)))) (value (map 'string #'code-char (subseq got (+ 12 k) (+ 12 k v)))))
                     (setq got nil)
                     (lx-give x (lx-words32 (if (and (> (length name) 4) (string= "ctl." (subseq name 0 4))) (if *an-order* (funcall *an-order* top name value) #x20) (android-set top name value)))))))))
           (length (lx-said m)))
          (:poll t) (:close nil))))))
(setq *lx-doors* (append (list (cons "/dev/socket/property_service" 'an-door) (cons "/dev/socket/property_service_for_system" 'an-door)) (remove-if (lambda (d) (eq 'an-door (cdr d))) *lx-doors*)))

;;; ---- the log ----
;;; What programs say goes to /dev/socket/logdw, a message each: which log, the thread, the time, how bad
;;; it is (2 to 7), who says it and what.  Here it is kept, the latest of it.
(defvar *an-log* nil "(environment thread level tag text) each, the latest first.")
(defvar *an-log-most* 2000)
(defun an-log-door (lx x)
  (let ((top (lx-top lx)))
    (when (= 2 (lxf-type x))
      (lambda (f what m)
        (case what
          (:send
           (when (consp m) (lx-release top (first m)))
           (let* ((b (lx-said m)) (n (length b)) (tag (and (> n 12) (position 0 b :start 12))) (end (and tag (or (position 0 b :start (+ 1 tag)) n))))
             (when (and end (member (aref b 0) '(0 1 3 4 6)))           ; the others are not text
               (an-log top (logior (aref b 1) (ash (aref b 2) 8)) (aref b 11) (map 'string #'code-char (subseq b 12 tag)) (map 'string #'code-char (subseq b (+ 1 tag) end))))
             n))
          (:poll t) (:close nil))))))
(defun an-log (top thread level tag text)
  (push (list top thread level tag text) *an-log*)
  (when (nthcdr (* 2 *an-log-most*) *an-log*) (setf (cdr (nthcdr (- *an-log-most* 1) *an-log*)) nil)))
(lx-driver :kmsg                                   ; the kernel's log, where the first services write: <level>text
  :write (lambda (lx f va n) (let ((b (lx-get lx va (min n 4096)))) (if b (progn (an-log (lx-top lx) (lx-pid lx) 6 "kernel" (string-right-trim (list (code-char 10)) (map 'string #'code-char b))) n) -14)))
  :read (lambda (lx f va n) -11) :ready (lambda (f) 4))
(setq *lx-doors* (append (list (cons "/dev/socket/logdw" 'an-log-door)) (remove-if (lambda (d) (eq 'an-log-door (cdr d))) *lx-doors*)))

;;; ---- SELinux ----
;;; Android's services ask it whether a caller may do what it wants.  It is here, and forbids nothing:
;;; its rules would be about users and programs that are kept apart by environments instead.
(lx-driver :context                                ; whose context a thread has: read, or changed, which is heard
  :open (lambda (lx f) (setf (lxf-data f) (lx-ascii (format nil "~A~C" *an-context* (code-char 0)))))
  :read (lambda (lx f va n) (let ((b (shiftf (lxf-data f) nil))) (if b (if (lx-put lx va b 0 (min n (length b))) (min n (length b)) -14) 0)))
  :write (lambda (lx f va n) n) :ready (lambda (f) 5))
(lx-driver :access                                 ; a question is written, the answer read: all is allowed
  :read (lambda (lx f va n) (let ((b (lx-ascii "ffffffff ffffffff 0 0 1 0"))) (if (lx-put lx va b 0 (min n (length b))) (min n (length b)) -14)))
  :write (lambda (lx f va n) n) :ready (lambda (f) 5))
(defun an-selinux ()
  (flet ((file (name bytes) (cons (concatenate 'string "/sys/fs/selinux/" name) (lx-new-node :mode #o100666 :data bytes :size (length bytes)))))
    (append (list (file "enforce" (lx-ascii "0")) (file "policyvers" (lx-ascii "33")) (file "mls" (lx-ascii "1")) (file "deny_unknown" (lx-ascii "0")) (file "reject_unknown" (lx-ascii "0"))
                  (file "checkreqprot" (lx-ascii "0")) (file "context" (vector)) (file "status" (concatenate 'vector (lx-words (cons 32 1) (cons 32 0) (cons 32 0) (cons 32 1) (cons 32 0)) (make-array 4076 :initial-element 0)))
                  (cons "/sys/fs/selinux/access" (lx-new-node :kind :access :mode #o100666)))
            (mapcar (lambda (p) (cons p (lx-new-node :kind :context :mode #o100666))) '("/proc/thread-self/attr/current" "/proc/thread-self/attr/prev" "/proc/self/attr/current" "/proc/self/attr/prev"
                                                                                      "/proc/thread-self/attr/exec" "/proc/thread-self/attr/fscreate" "/proc/thread-self/attr/sockcreate")))))
(setq *lx-magic* (cons '("/sys/fs/selinux" . #xF97CFF8C) (remove "/sys/fs/selinux" *lx-magic* :key #'car :test #'string=)))

(defun android-files ()
  "What to put into a tree for Android's programs, as LINUX-TREE takes it."
  (append (an-selinux)
          (mapcar (lambda (n) (cons (concatenate 'string "/dev/" n) (lx-new-node :kind :binder :mode #o20666))) '("binder" "hwbinder" "vndbinder"))
          (list (cons "/dev/kmsg" (lx-new-node :kind :kmsg :mode #o20600)) (cons "/dev/socket/." nil))
          (mapcar (lambda (d) (cons (concatenate 'string d "/.") nil)) '("/linkerconfig" "/data/dalvik-cache/x86_64" "/data/local/tmp" "/data/system" "/data/misc" "/metadata" "/mnt" "/storage"))))
(defun android-properties (text)
  "The (name . value) of a build.prop's TEXT."
  (let ((at 0) (n (length text)) (l nil))
    (loop
      (when (>= at n) (return (nreverse l)))
      (let* ((end (or (position (code-char 10) text :start at) n)) (line (string-trim " " (subseq text at end))) (e (position #\= line)))
        (when (and e (plusp e) (char/= #\# (char line 0))) (push (cons (subseq line 0 e) (subseq line (+ e 1))) l))
        (setq at (+ end 1))))))

;;; ---- what root may do ----
;;; Zygote gives every application mounts of its own.  There are none here: in an environment of Android's, its root hears
;;; that it was done, and all see the same files; in any other the answer is Linux's to someone without the right, as before.
(defun android-p (lx) "Whether LX is of an environment that ANDROID-BEGIN made one." (and (find (lx-top lx) *an-props* :key #'pr-top) t))
;;; The same for the rights that its children keep or give up, their groups and their filters: nothing here goes by them.
(defvar *an-refused* (mapcar (lambda (n) (cons n (gethash n *lx-calls*))) '(116 126 157 165 166 272 317)) "What these do elsewhere.")
(dolist (x (list (cons '(165 166) (lambda (lx a) (zerop (lx-who lx))))                               ; mount, umount
                 (cons '(272) (lambda (lx a) (and (zerop (lx-who lx)) (zerop (logand a (lognot #x20200))))))      ; unshare: mounts, the directory
                 (cons '(116) (lambda (lx a) (zerop (lx-who lx))))                                   ; setgroups
                 (cons '(126 317) (lambda (lx a) t))                                                 ; capset, seccomp
                 (cons '(157) (lambda (lx a) (member a '(8 22 24 28 47))))))                         ; prctl: capabilities kept or dropped, a filter
  (dolist (n (car x))
    (let ((n n) (p (cdr x)))
      (lx-def n (lambda (lx a b c d e f)
        (if (and (android-p lx) (funcall p lx a)) 0
            (let ((old (cdr (assoc n *an-refused*)))) (if old (funcall old lx a b c d e f) -38))))))))
