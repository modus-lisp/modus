;;;; hosted-arena-room.lisp -- NOTHING LIVE LIES WHERE REGION 0'S COPIES OR ALLOCATIONS CAN RUN PAST ITS END.
;;;;
;;;;   ./modus --dynamic-space-size 256MB --script test/hosted-arena-room.lisp                       (": PASS")
;;;;   ARENA_ROOM_FILL=0 ./modus --dynamic-space-size 256MB --script test/hosted-arena-room.lisp     (exit 137)
;;;;   ARENA_ROOM_FILL=1 ./modus --dynamic-space-size 256MB --script test/hosted-arena-room.lisp     (exit 137)
;;;;
;;;; The lock arena was cut from the top of one of region 0's semispaces, and two things ran into it.
;;;;
;;;; A float is allocated after a check that does not know its size, so it may run a little past the
;;;; limit.  Shrinking region 0 for the arena put the limit at the very end, so until the next
;;;; collection a float there overwrote the header of the arena's first object.
;;;;
;;;; A collection that empties the arena copies its live objects and region 0's into one semispace,
;;;; and x86-64's looks for the end when all is copied.  With more live than fits, the copies ran on
;;;; into what lies above.  Every second collection that was the arena itself, not copied yet: a
;;;; memory fault inside the collection (exit 71) for "heap exhausted" (exit 137).  FILL=0 and 1 are
;;;; the two directions: region 0 nearly full of live lists, at the end of them live vectors in the
;;;; arena, whose elements are no sizes for a header to have.

(defvar *fill* (let ((v (sb-ext:posix-getenv "ARENA_ROOM_FILL"))) (and v (plusp (length v)) v)))
(sb-thread:join-thread (sb-thread:make-thread (lambda () 1)))      ; the arena is made here

(in-package :modus-int)

(defvar *kept* nil)
(defvar *ok* t)
(defun note (ok what)
  (unless ok (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] ~a~%" ok what)
  (finish-output))

;;; ---- a float at the limit ----
(defun fill-to-the-limit ()
  "Conses until one more reaches the limit."
  (let ((l nil))
    (loop (when (<= (- (get-alloc-limit) (get-alloc-ptr)) 16) (return nil))
          (setq l (cons 1 l)))
    (setq *kept* l)))
(defun float-at-the-limit (x)
  "The arena's first word before and after, read with no allocation between; a list."
  (let ((a (%rt-arena-base)) (before 0) (after 0) (f nil))
    (fill-to-the-limit)
    (setq before (%gc-read64 a))
    (setq f (* x 2.5d0))
    (setq after (%gc-read64 a))
    (setq *kept* nil)
    (list before after f)))

;;; ---- what lies above each semispace ----
(defun room-words ()
  "Region 0's from, to and size."
  (let ((k (%gc-meta-scale)) (r (%gc-region-0)))
    (list (%gc-meta-read r k) (%gc-meta-read (+ r 8) k) (%gc-meta-read (+ r 16) k))))
(defun clear-of-p (lo n)
  "Is [LO, LO+N) clear of the arena, the band, the threads' regions and region 0?"
  (let ((ranges (list (cons (%rt-arena-base) (%rt-arena-end))
                      (cons *ha-band* (+ *ha-band* *ha-bandsize*))
                      (cons *ha-rbase-from* (+ *ha-rbase-from* (%ha-roff *ha-nregions*)))
                      (cons *ha-rbase-to* (+ *ha-rbase-to* (%ha-roff *ha-nregions*)))
                      (cons (first (room-words)) (+ (first (room-words)) (third (room-words))))
                      (cons (second (room-words)) (+ (second (room-words)) (third (room-words)))))))
    (when (> *ar-ctl* 0)
      (dolist (at '(#x18 #x20))
        (push (cons (%ar-get at) (+ (%ar-get at) (* (%ar-get 8) (%ar-get #x10)))) ranges)))
    (every (lambda (r) (or (<= (cdr r) lo) (>= (car r) (+ lo n)))) ranges)))
(defun slack-ok-p ()
  (let ((n (- (%rt-arena-end) (%rt-arena-base))) (w (room-words)))
    (and (clear-of-p (+ (first w) (third w)) n) (clear-of-p (+ (second w) (third w)) n))))

;;; ---- more live than fits ----
(defmacro locked (&body body)
  `(progn (%rt-enter) (unwind-protect (progn ,@body) (%rt-leave))))
(defun vectors-in-the-arena ()
  (let ((v nil))
    (locked (setq v (make-array 100000 :initial-element nil)))
    ;; the first made is copied last: it lies where the copies run in first
    (dotimes (j 100)
      (locked (dotimes (i 1000)
                (setf (svref v (- 99999 (+ (* j 1000) i))) (make-array 14 :initial-element #xFFFFFFFFFFFFFF)))))
    (setq *kept* (list v)))
  nil)
(defun lists-before-them ()
  "Until region 0 is full: the collection that starts here has all of it to keep."
  (let ((l *kept*))
    (setq *kept* nil)
    (loop (push (list 1) l))))
(defun fill-and-collect (up)
  (sb-ext:gc)
  (let ((w (room-words)))                       ; the direction: copy up, or down
    (unless (eq up (> (second w) (first w))) (sb-ext:gc)))
  (vectors-in-the-arena)
  (format t "~d bytes in the arena, ~d free of ~d; copying ~:[down~;up~]~%"
          (- (%rt-arena-alloc) (%rt-arena-base)) (- (get-alloc-limit) (get-alloc-ptr))
          (third (room-words)) (> (second (room-words)) (first (room-words))))
  (finish-output)
  (lists-before-them))

(mapc #'compile '(fill-to-the-limit float-at-the-limit vectors-in-the-arena lists-before-them fill-and-collect))
(cond
  (*fill* (fill-and-collect (equal *fill* "1")))
  (t
   (let ((r (float-at-the-limit 1.5d0)))
     (note (eql (first r) (second r)) (format nil "the arena's first word, before and after a float at the limit: ~{~x ~x~}" (butlast r)))
     (note (eql (third r) 3.75d0) "the float"))
   (when (find :x86-64 *features*)
     (note (slack-ok-p) "above each semispace, as much as the arena holds is free")
     (when (> (third (room-words)) #x10000000)
       (funcall 'actors-start 1 4 #x1000000)
       (note (slack-ok-p) "and with the actors' regions too")
       (funcall 'actors-stop)))
   (format t "hosted-arena-room, ~d MB semispaces: ~a~%" (floor (third (room-words)) 1000000) (if *ok* "PASS" "FAIL"))))
(sb-ext:exit :code (if *ok* 0 1) :abort t)
