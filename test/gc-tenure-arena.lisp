;;;; gc-tenure-arena.lisp -- A TENURED HEAP TAKES WHATEVER THE LOCK ARENA HOLDS.
;;;;
;;;;   ./modus --script test/gc-tenure-arena.lisp                                          (": PASS")
;;;;   ./modus --dynamic-space-size 256MB --script test/gc-tenure-arena.lisp               (": PASS")
;;;;   TENURE_ARENA=young:32|lock|nopromote ./modus --script test/gc-tenure-arena.lisp     (": PASS")
;;;;   TENURE_ARENA=full ./modus --dynamic-space-size 256MB --script test/gc-tenure-arena.lisp   (exit 137)
;;;;
;;;; GC-TENURE leaves region 0 two small young halves cut from one semispace.  Every later
;;;; stop-the-world collection empties the lock arena (up to 64 MB, what threads made under the
;;;; runtime lock) into one of them, after region 0's own live objects, and x86-64's collector
;;;; compares with the end only when all is copied.  Two things went wrong (AArch64 compares on
;;;; every copy: there only the second did):
;;;;
;;;;   - copying into the LOWER half, the copies ran into the upper one, over objects not copied
;;;;     yet: a memory fault inside the collection (exit 71);
;;;;   - or the arena's objects alone overfilled the half: "heap exhausted" (exit 137), with
;;;;     hundreds of megabytes free in the old space.
;;;;
;;;; Each round here fills the young half with live lists and the arena with live vectors, whose
;;;; elements are no sizes for a header to have, collects, and looks at every one.  Rounds copy
;;;; down and up in turn.  Then the same after each of three major collections, which move the young
;;;; pair, and after GC-UNTENURE.
;;;;
;;;; TENURE_ARENA: young:N = halves of at most N MB (default 8); lock = a worker holds the runtime
;;;; lock and has filled the arena when GC-TENURE runs, so its collection cannot empty the arena and
;;;; a later one does; nopromote = :PROMOTE NIL; full = more is live, the arena's with it, than the
;;;; old space can take.  GC-TENURE went on with that, its card tables too short for the old space,
;;;; and filling them wrote over other objects: "heap exhausted" is the answer.  oldfull = the old
;;;; space has 6 MB left, less than what survives: the rest must stay in the young half, all of which
;;;; is then used.  (No major can follow: its first phase needs room there; docs/generational-gc.md.)

(defvar *mode* (or (sb-ext:posix-getenv "TENURE_ARENA") ""))
(sb-thread:join-thread (sb-thread:make-thread (lambda () 1)))      ; the arena is made here

(in-package :modus-int)

(defvar *mode* cl-user::*mode*)
(defvar *lists* nil)
(defvar *vectors* (make-array 150000 :initial-element nil)
  "Made before GC-TENURE, so old: its cards must stay dirty while a slot names a young object, also
   one copied past the half's end.")
(defvar *ok* t)
(defun note (ok what)
  (unless ok (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] ~a~%" ok what)
  (finish-output))

(defmacro locked (&body body)
  `(progn (%rt-enter) (unwind-protect (progn ,@body) (%rt-leave))))

(defun region-words ()
  "Region 0's from, to and size."
  (let ((k (%gc-meta-scale)) (r (%gc-region-0)))
    (list (%gc-meta-read r k) (%gc-meta-read (+ r 8) k) (%gc-meta-read (+ r 16) k))))

(defun halves-apart-p ()
  "Is as much as the arena holds free above each young half?  AArch64 needs only that they are apart."
  (let* ((w (region-words)) (n (- (%rt-arena-end) (%rt-arena-base)))
         (lo (min (first w) (second w))) (hi (max (first w) (second w)))
         (top (+ hi (third w))))
    (when (%layout-if :a64-threads t nil) (return-from halves-apart-p (>= hi (+ lo (third w)))))
    (and (>= hi (+ lo (third w) n))
         (or (>= (%rt-arena-base) (+ top n)) (<= (%rt-arena-end) top))
         (or (>= (%gc-old-lo) (+ top n)) (<= (%gc-old-hi) lo)))))

(defun fill-arena (thousands seed)
  "THOUSANDS x 1000 live vectors of 128 bytes, made under the lock."
  (let ((n (* 1000 thousands)) (v *vectors*))
    (dotimes (j thousands)
      (locked (dotimes (i 1000)
                (let ((x (make-array 14 :initial-element #x2FFFFFFFFFFFFFF)) (at (+ (* j 1000) i)))
                  (setf (svref x 0) (+ at seed))
                  (setf (svref v (- n 1 at)) x))))))
  nil)

(defun fill-young (bytes seed)
  "Live lists, two conses each, for BYTES or until the half is nearly full."
  (let ((l nil) (n 0))
    (loop
      (when (or (>= (* n 32) bytes) (< (- (get-alloc-limit) (get-alloc-ptr)) #x10000)) (return nil))
      (push (list (+ n seed)) l)
      (setq n (+ n 1)))
    (setq *lists* (cons n l)))
  nil)

(defun in-use-p (a)
  "Is the address A where live objects are: the old space, region 0 up to its frontier, the arena?"
  (or (and (>= a (%gc-old-lo)) (< a (%gc-old-hi)))
      (and (>= a (first (region-words))) (< a (get-alloc-ptr)))
      (and (>= a (%rt-arena-base)) (< a (%rt-arena-alloc)))))

(defun wrong-vectors (thousands seed)
  "How many are not what was stored, or lie in memory a collection gave back."
  (let ((bad 0) (n (* 1000 thousands)) (scratch (%conv-addr #x10000C90)))
    (dotimes (i n)
      (let ((x (svref *vectors* i)))
        (unless (and (simple-vector-p x) (= (length x) 14) (eql (svref x 0) (+ (- n 1 i) seed))
                     (eql (svref x 13) #x2FFFFFFFFFFFFFF)
                     (in-use-p (%gc-word-of x scratch)))
          (setq bad (+ bad 1)))))
    (%gc-write64 scratch 0)
    bad))

(defun wrong-lists (seed)
  (let ((bad 0) (i (- (car *lists*) 1)))
    (dolist (e (cdr *lists*))
      (unless (and (consp e) (eql (car e) (+ i seed)) (null (cdr e))) (setq bad (+ bad 1)))
      (setq i (- i 1)))
    (if (= i -1) bad (+ bad 1))))

(defun collect () (%gc-collect-here))

(defun cut-lists ()
  "Take the last round's list apart.  The stack is scanned conservatively, so one stale word there
   can name a cons in the middle of it, and kept 1.4 MB of tail alive: at 256MB there was not that
   much to spare, and the test failed or not by the length of the directory's name."
  (let ((l *lists*))
    (loop
      (when (atom l) (return nil))
      (let ((d (cdr l))) (setf (cdr l) nil) (setq l d)))))

(defun round-of (seed thousands)
  "Drop the last round's data, fill, collect; how many objects are wrong."
  (cut-lists)
  (setq *lists* nil)
  (fill *vectors* nil)
  (collect)
  (fill-arena thousands seed)
  (fill-young most-positive-fixnum seed)
  (let ((down (< (second (region-words)) (first (region-words)))))
    (collect)
    (let ((bad (+ (wrong-lists seed) (wrong-vectors thousands seed))))
      (collect)
      (list down (+ bad (wrong-lists seed) (wrong-vectors thousands seed))))))

(defun tenure-too-much ()
  (setq *lists* nil)
  (fill *vectors* nil)
  (collect)
  (fill-arena 150 3)
  (fill-young (- (third (region-words)) (- (get-alloc-ptr) (first (region-words))) 16000000) 3)
  (format t "~d bytes live and ~d in the arena, for ~d~%" (- (get-alloc-ptr) (first (region-words)))
          (- (%rt-arena-alloc) (%rt-arena-base)) (third (region-words)))
  (finish-output)
  (gc-tenure)
  (note nil (format nil "GC-TENURE took ~d bytes; wrong objects ~d ~d" (- (%gc-old-hi) (%gc-old-lo))
                    (wrong-lists 3) (wrong-vectors 150 3))))

(defun rounds (what thousands)
  "One round copying down and one copying up."
  (dolist (down '(t nil))
    ;; ROUND-OF collects once before it fills
    (unless (eq down (< (first (region-words)) (second (region-words)))) (collect))
    (let ((r (round-of (if down 3 4) thousands)))
      (note (and (eq (first r) down) (= 0 (second r)))
            (format nil "~a, copying ~:[up~;down~]: ~d wrong objects" what (first r) (second r))))))

(defvar *ballast* nil)
(defun ballast-to-tenure ()
  "Live vectors of bytes, all but 48 MB of what the old space can take.  (The allocator keeps 16 MB
   free at the end of a semispace, and the card vector comes on top.)"
  (loop
    (let ((n (- (+ (first (region-words)) (third (%gc-tenure-layout nil (%gc-meta-scale)))) (get-alloc-ptr)
                (* 48 1048576))))
      (when (< n 1048576) (return nil))
      (push (make-array (min n 33554432) :element-type '(unsigned-byte 8)) *ballast*))))
(defun ballast-to-room (left)
  "More of them, promoted, until the old space can take LEFT bytes."
  (gc-gen-reserve 1)                    ; not a major for each
  (loop
    (let ((n (- (%gc-old-room) left)))
      (when (< n 65536) (return nil))
      (push (make-array (min n 1048576) :element-type '(unsigned-byte 8)) *ballast*)
      (collect) (collect)))
  (gc-gen-reserve 0))
(defun old-full-round (seed thousands bytes)
  "More survives than the old space takes."
  (gc-major)
  (let ((room (%gc-old-room)))
    (fill-arena thousands seed)
    (fill-young bytes seed)
    (collect)
    (let ((left (%gc-old-room)) (kept (- (get-alloc-ptr) (first (region-words))))
          (bad (+ (wrong-lists seed) (wrong-vectors thousands seed))))
      (dotimes (i 3) (collect) (setq bad (+ bad (wrong-lists seed) (wrong-vectors thousands seed))))
      (note (and (= bad 0) (> room 1048576) (< left 65536) (> kept 0))
            (format nil "old space with ~d bytes left, then ~d; ~d kept young; ~d wrong objects" room left kept bad)))))

(defvar *held* 0)
(defvar *go* nil)
(defun fill-and-hold (thousands seed)
  "On a worker: THOUSANDS x 1000 vectors, and the runtime lock kept until *GO*."
  (fill-arena thousands seed)
  (%rt-enter)
  (setq *held* 1)
  (loop (when *go* (return nil)) (%sleep-ms 1))
  (%rt-leave)
  0)
(defun tenure-while-held (young thousands seed)
  (setq *held* 0 *go* nil)
  (let ((th (sb-thread:make-thread (lambda () (fill-and-hold thousands seed)))))
    (loop (when (= *held* 1) (return nil)) (%sleep-ms 1))
    (let ((used (- (%rt-arena-alloc) (%rt-arena-base))))
      (gc-tenure :young young)
      (setq *go* t)
      (sb-thread:join-thread th)
      used)))

(mapc #'compile '(region-words fill-arena fill-young in-use-p wrong-vectors wrong-lists collect cut-lists round-of tenure-too-much
                  fill-and-hold tenure-while-held ballast-to-tenure ballast-to-room old-full-round))

(let* ((young (* 1048576 (if (search "young:" *mode*)
                             (parse-integer *mode* :start (+ 6 (search "young:" *mode*)) :junk-allowed t)
                             8)))
       (n (if (> (- (%rt-arena-end) (%rt-arena-base)) #x2000000) 120 80)))   ; 15 or 10 MB
  (cond
    ((search "oldfull" *mode*)
     (ballast-to-tenure)
     (gc-tenure :young young)
     (ballast-to-room (* 6 1048576))
     (old-full-round 6 40 (* 6 1048576))
     (format t "gc-tenure-arena oldfull ~s: ~a~%" (gc-gen-report) (if *ok* "PASS" "FAIL"))
     (sb-ext:exit :code (if *ok* 0 1) :abort t))
    ((search "full" *mode*) (tenure-too-much) (sb-ext:exit :code 1 :abort t))
    ((search "lock" *mode*)
     (let ((used (tenure-while-held young n 5)))
       (note (> used (* n 1000 128)) (format nil "~d bytes in the arena when tenuring, the lock held" used))
       (note (= 0 (wrong-vectors n 5)) "its vectors after GC-TENURE")
       (collect) (collect)
       (note (= 0 (wrong-vectors n 5)) "and after two collections")))
    ((search "nopromote" *mode*) (gc-tenure :young young :promote nil))
    (t (gc-tenure :young young)))
  (note (halves-apart-p) (format nil "the young pair ~{~x ~x, ~d bytes each~}" (region-words)))
  (rounds "tenured" n)
  (dotimes (i 3)
    (let ((majors (getf (gc-gen-report) :majors)))
      (gc-major)
      (note (and (> (getf (gc-gen-report) :majors) majors) (= 0 (wrong-lists 4)) (= 0 (wrong-vectors n 4)))
            (format nil "a major ~s" (gc-gen-report))))
    (note (halves-apart-p) (format nil "the young pair ~{~x ~x, ~d bytes each~}" (region-words)))
    (rounds "after it" n))
  (let ((a (%gc-old-audit)) (c (%gc-card-audit)))
    (note (and (= 0 (second a)) (= 0 (third a)) (= 0 (second c)))
          (format nil "old space ~s, cards ~s" a c)))
  (gc-untenure)
  (note (and (not (%gc-old-space-p)) (= 0 (wrong-lists 4)) (= 0 (wrong-vectors n 4)))
        (format nil "un-tenured: ~{~x ~x, ~d bytes~}" (region-words)))
  (format t "gc-tenure-arena ~a, young ~d MB: ~a~%" *mode* (ash young -20) (if *ok* "PASS" "FAIL")))
(sb-ext:exit :code (if *ok* 0 1) :abort t)
