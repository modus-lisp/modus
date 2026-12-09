;;;; ppcmac-actors.lisp -- modus's actor runtime (MODUS:ACTORS-*) on the bare
;;;; PowerPC Mac's threads (net/ppcmac-threads.lisp).
;;;;
;;;; THE CONTRACT IS HOSTED x86-64'S (net/hosted-actor-runtime.lisp), the one
;;;; bobbin's :MODUS-ACTORS backend drives: ACTORS-START, ACTORS-SPAWN (a
;;;; function of no arguments -> an id), ACTORS-SEND (copied), ACTORS-RECEIVE
;;;; (with a timeout in ms), ACTORS-RECEIVE-IF, ACTORS-SELF, ACTORS-YIELD,
;;;; ACTORS-STOP.
;;;;
;;;; THE MODEL (docs/actors-on-coroutines.md): an actor is a coroutine sharing
;;;; its thread's heap -- here, one CPU and one heap, so an actor is a thread of
;;;; net/ppcmac-threads.lisp (a small, 256 KB stack when one is free), preempted
;;;; at its loops' safepoints after a time slice.  Isolation is by COPY: a
;;;; message is copied as it is sent (lists, strings, vectors, hash tables; atoms
;;;; as they are), so no two actors share structure through one.
;;;;
;;;; IDS.  Actor 1 is the thread that started the runtime (bobbin's main thread:
;;;; the serial REPL's thread 0, or the SSH server's thread 1 for a session
;;;; there); thread K is actor K+2 otherwise.  So ids run 1..65.
;;;;
;;;; A MAILBOX is a FIFO of copies in the heap, per thread; RECEIVE on an empty
;;;; one parks the thread (CO-WAKE ends the wait when a message comes), so an
;;;; idle actor costs no turn.  It holds +AC-MAILBOX-BYTES+ of messages (an
;;;; estimate of each copy's size, at least one message whatever its size): a
;;;; SEND to a full one waits, as hosted's staging does, and gives up after its
;;;; TIMEOUT.  A mailbox is emptied when its thread is spawned
;;;; anew; a message to an actor that has ended is dropped.
;;;;
;;;; Kernel DEFVARs' initforms do not run: ACTORS-START sets these.

(defvar *ac-started*)        ; T once ACTORS-START ran
(defvar *ac-main*)           ; the thread that is actor 1
(defvar *ac-mbox*)           ; per thread: (head . tail) of its messages, or NIL
(defvar *ac-deferred*)       ; per thread: what ACTORS-RECEIVE-IF set aside
(defvar *ac-bytes*)          ; per thread: the estimated bytes in its mailbox

(defconstant +ac-mailbox-bytes+ 262144)

(defun %ac-up-p () (and (%co-active-p) (eq *ac-started* t)))

(defvar *ac-limit* 60)
(defvar *ac-actor* nil)

(defun actors-start (&optional nthreads nslots region-bytes)
  "Bring the actor runtime up on this thread's machine: this thread becomes
   actor 1.  NSLOTS is how many actors may run at once besides actor 1, as the
   hosted runtime's is (at most 60 here, the small threads); NTHREADS and
   REGION-BYTES are the hosted runtime's and change nothing (one CPU, one heap).
   Once; T."
  nthreads region-bytes
  (unless (%ac-up-p)
    (co-init)
    (setq *ac-main* *co-current*)
    (setq *ac-limit* (if (and (integerp nslots) (< 0 nslots 60)) nslots 60))
    (setq *ac-mbox* (make-array (%co-max) :initial-element nil))
    (setq *ac-deferred* (make-array (%co-max) :initial-element nil))
    (setq *ac-bytes* (make-array (%co-max) :initial-element 0))
    (setq *ac-actor* (make-array (%co-max) :initial-element nil))
    (setq *ac-started* t))
  t)

(defun actors-stop ()
  "Nothing to stop: the actors are threads of this CPU.  T."
  t)

(defun %ac-id (slot)
  "Actor 1 is the thread ACTORS-START ran on; the small threads 4..63 are
   actors 2..61, the ids the hosted runtime hands out."
  (cond ((= slot *ac-main*) 1)
        ((>= slot 4) (- slot 2))
        (t nil)))
(defun %ac-slot (id)
  "The thread actor ID is, or NIL for no such id."
  (cond ((not (integerp id)) nil)
        ((= id 1) *ac-main*)
        ((and (<= 2 id 61) (/= (+ id 2) *ac-main*)) (+ id 2))
        (t nil)))

(defun actors-self ()
  "This actor's id."
  (if (%ac-up-p) (%ac-id *co-current*) 1))

(defun %ac-need-up (op)
  (unless (%ac-up-p) (error "~A: the actor runtime is not started (ACTORS-START)." op)))

(defun actors-spawn (fn)
  "Start an actor running FN (a function or a symbol naming one, called with no
   arguments); its id.  Signals when every thread is in use -- after letting
   actors that are on their way out finish (up to 200 ms): an actor's last
   message (its exit, to a monitor) goes before its thread ends, so a slot the
   caller has just been told is free may still be held for a turn or two."
  (%ac-need-up "actors-spawn")
  (let ((k nil) (n 0) (dl (%co-deadline 200)))
    (loop
      (setq k (%co-free-slot :small) n 0)
      (dotimes (i (%co-max))
        (when (and (svref *ac-actor* i) (= (svref *co-state* i) 1)) (setq n (+ n 1))))
      (when (and (< n *ac-limit*) k (>= k 4)) (return nil))
      (when (%co-passed-p dl)
        (if (>= n *ac-limit*)
            (error "actors-spawn: all ~D actors are running." *ac-limit*)
            (error "actors-spawn: all the small threads are in use.")))
      (co-yield))
    (setf (svref *ac-actor* k) t)
    (setf (svref *ac-mbox* k) nil)
    (setf (svref *ac-deferred* k) nil)
    (setf (svref *ac-bytes* k) 0)
    (let ((got (co-spawn (lambda () (unwind-protect (funcall fn) (setf (svref *ac-actor* k) nil))) t :small)))
      (unless (eql got k) (error "actors-spawn: thread ~D was not the one free." k))
      (%ac-id k))))

;;; THE COPY.  What bobbin calls plain data, deeply: conses (along the CDR
;;; without recursion), strings and other vectors, hash tables.  Anything else
;;; -- numbers, characters, symbols, and what bobbin refuses before it gets here
;;; -- is passed as it is.  Circular structure is not supported (bobbin refuses it).
(defun %ac-copy (x)
  (cond ((consp x)
         (let* ((head (cons (%ac-copy (car x)) nil)) (tail head) (p (cdr x)))
           (loop (cond ((consp p)
                        (let ((c (cons (%ac-copy (car p)) nil)))
                          (setf (cdr tail) c) (setq tail c p (cdr p))))
                       (t (setf (cdr tail) (%ac-copy p)) (return head))))))
        ((stringp x) (copy-seq x))
        ((simple-vector-p x)
         (let ((v (make-array (length x))))
           (dotimes (i (length x) v) (setf (svref v i) (%ac-copy (svref x i))))))
        ((vectorp x) (copy-seq x))
        ((hash-table-p x)
         (let ((h (make-hash-table :test (hash-table-test x))))
           (maphash (lambda (k v) (setf (gethash (%ac-copy k) h) (%ac-copy v))) x)
           h))
        (t x)))

(defun %ac-size (x)
  "An estimate of X's size in bytes, as copied (atoms 8)."
  (cond ((consp x)
         (let ((n 0) (p x))
           (loop (if (consp p)
                     (progn (setq n (+ n 8 (%ac-size (car p)))) (setq p (cdr p)))
                     (return (+ n (if p (%ac-size p) 0)))))))
        ((stringp x) (+ 16 (length x)))
        ((simple-vector-p x)
         (let ((n 16)) (dotimes (i (length x) n) (setq n (+ n 4 (%ac-size (svref x i)))))))
        ((vectorp x) (+ 16 (* 4 (length x))))
        ((hash-table-p x)
         (let ((n 64)) (maphash (lambda (k v) (setq n (+ n 16 (%ac-size k) (%ac-size v)))) x) n))
        (t 8)))

(defun actors-send (target message &key (timeout nil timeout-p))
  "Copy MESSAGE to actor TARGET's mailbox: MESSAGE.  While the mailbox is full
   it waits: with TIMEOUT (seconds; NIL = for ever) that long, then returns NIL;
   without one, 10 s, then signals.  A message to an actor that has ended is
   dropped (MESSAGE).  *FEATURES* has :MODUS-ACTOR-SEND-TIMEOUT."
  (%ac-need-up "actors-send")
  (let ((slot (%ac-slot target)))
    (when (and slot (= (svref *co-state* slot) 1))
      (let* ((copy (%ac-copy message))
             (size (%ac-size copy))
             (ms (cond ((not timeout-p) 10000)
                       ((null timeout) nil)
                       (t (max 0 (round (* timeout 1000))))))
             (start (%co-now)))
        ;; room: a message fits, or the mailbox is empty (one message always goes)
        (loop
          (when (or (/= (svref *co-state* slot) 1)
                    (null (svref *ac-mbox* slot))
                    (<= (+ (svref *ac-bytes* slot) size) +ac-mailbox-bytes+))
            (return nil))
          (when (and ms (>= (floor (* (logand (- (%co-now) start) #x3FFFFFFF) 1000)
                                   internal-time-units-per-second)
                            ms))
            (if timeout-p
                (return-from actors-send nil)
                (error "actors-send: actor ~D has not drained its mailbox in 10 s." target)))
          (co-sleep-ms 2))
        (when (= (svref *co-state* slot) 1)
          (let ((cell (cons (cons size copy) nil))
                (box (svref *ac-mbox* slot)))
            (if box
                (progn (setf (cdr (cdr box)) cell) (setf (cdr box) cell))
                (setf (svref *ac-mbox* slot) (cons cell cell)))
            (setf (svref *ac-bytes* slot) (+ (svref *ac-bytes* slot) size)))
          (co-wake slot)))))
  message)

(defun %ac-pop (slot)
  "The oldest message in SLOT's mailbox: (values m t), or (values nil nil)."
  (let ((box (svref *ac-mbox* slot)))
    (if box
        (let ((e (car (car box))))
          (if (eq (car box) (cdr box))
              (setf (svref *ac-mbox* slot) nil)
              (setf (car box) (cdr (car box))))
          (setf (svref *ac-bytes* slot) (max 0 (- (svref *ac-bytes* slot) (car e))))
          (values (cdr e) t))
        (values nil nil))))

(defun %ac-raw-receive (timeout-ms)
  (let* ((slot *co-current*)
         (deadline (if timeout-ms (%co-deadline (max 1 timeout-ms)) 0))
         (left timeout-ms))
    (loop
      (when (svref *ac-mbox* slot) (return (%ac-pop slot)))
      (when (and timeout-ms (<= left 0)) (return (values nil nil)))
      ;; parked until a send's CO-WAKE, or the deadline (long timeouts in steps)
      (if timeout-ms
          (let ((step (min left 60000)))
            (setq deadline (%co-deadline step))
            (unless (%co-wait :wake 0 0 deadline) (setq left (- left step))))
          (%co-wait :wake 0 0 0)))))

(defun actors-receive (&optional timeout-ms)
  "The next message for this actor: (values message t), or (values nil nil)
   when TIMEOUT-MS milliseconds pass first (NIL: wait for ever).  Messages
   ACTORS-RECEIVE-IF set aside come first, in order.  The thread is parked
   while it waits."
  (%ac-need-up "actors-receive")
  (let ((slot *co-current*))
    (if (svref *ac-deferred* slot)
        (let ((q (svref *ac-deferred* slot)))
          (setf (svref *ac-deferred* slot) (cdr q))
          (values (car q) t))
        (%ac-raw-receive timeout-ms))))

(defun actors-receive-if (predicate &optional timeout-ms)
  "The first message satisfying PREDICATE (selective receive): (values message
   t), or (values nil nil) on timeout.  The others are kept, in order."
  (%ac-need-up "actors-receive-if")
  (let* ((slot *co-current*) (prev nil) (q (svref *ac-deferred* slot)))
    (loop (unless q (return nil))
          (when (funcall predicate (car q))
            (if prev (setf (cdr prev) (cdr q)) (setf (svref *ac-deferred* slot) (cdr q)))
            (return-from actors-receive-if (values (car q) t)))
          (setq prev q q (cdr q)))
    (let ((start (%co-now)))
      (loop
        (let ((left (and timeout-ms
                         (- timeout-ms (floor (* (logand (- (%co-now) start) #x3FFFFFFF) 1000)
                                              internal-time-units-per-second)))))
          (when (and left (<= left 0)) (return (values nil nil)))
          (multiple-value-bind (m ok) (%ac-raw-receive left)
            (unless ok (return (values nil nil)))
            (if (funcall predicate m)
                (return (values m t))
                (setf (svref *ac-deferred* slot)
                      (append (svref *ac-deferred* slot) (list m))))))))))

(defun actors-yield ()
  "Let the other actors run."
  (co-yield)
  nil)

(defun actors-status ()
  "(id thread state queued) for each live actor."
  (let ((out nil))
    (when (%ac-up-p)
      (dotimes (i (%co-max))
        (when (= (svref *co-state* i) 1)
          (let ((box (svref *ac-mbox* i)) (n 0))
            (when box (let ((p (car box))) (loop (unless p (return)) (setq n (+ n 1) p (cdr p)))))
            (setq out (cons (list (%ac-id i) i (if (svref *co-wait-on* i) :waiting :ready) n) out))))))
    (reverse out)))
