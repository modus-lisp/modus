;;;; test/prof.lisp — tools/prof's sampler, end to end, on hosted x86-64 and
;;;; AArch64 Linux.  Run from the repo root: ./modus --load test/prof.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.
;;;;
;;;; Two functions, one doing three times the other's work, are profiled; the
;;;; samples file is parsed here and each PC named through the JIT map PROF-STOP
;;;; wrote.  Most samples must name them, and in roughly that proportion.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(load "tools/prof/prof.lisp")

(defvar *xp-path* (format nil "/tmp/modus-prof-test-~d.samples" (get-universal-time)))
(defvar *xp-thread-path* (format nil "/tmp/modus-prof-test-~d-thread.samples" (get-universal-time)))
(defvar *xp-wall-path* (format nil "/tmp/modus-prof-test-~d-wall.samples" (get-universal-time)))
(defvar *xp-arch-code* (if (member :arm64 *features*) 2 1))
(defvar *sink* 0)
(defun xp-spin-heavy (n) (let ((s 0)) (dotimes (i (* 3 n) s) (setq s (logxor s (* i 7))))))
(defun xp-spin-light (n) (let ((s 0)) (dotimes (i n s) (setq s (logxor s (* i 7))))))

(modus-int::prof-start *xp-path* :usec 2000)
(check "a second PROF-START is refused while one runs"
       (handler-case (progn (modus-int::prof-start "/tmp/prof-never") nil) (error () t)))
(let ((t0 (get-internal-run-time)))
  (loop while (< (- (get-internal-run-time) t0) (* 2 internal-time-units-per-second))
        do (setq *sink* (+ (xp-spin-heavy 20000) (xp-spin-light 20000)))))
(modus-int::prof-stop)

(defun read-octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence v s)
      v)))
(defun u64 (v i) (let ((x 0)) (dotimes (k 8 x) (setq x (logior x (ash (aref v (+ i k)) (* 8 k)))))))

(defun read-records (path)
  "(WELL-FORMED HEADER-WORD RECORDS): the file's header word, and its sample
   records as (tid word ...), when the file is whole records."
  (let* ((v (read-octets path)) (off 0) (len (length v)) (recs nil) (head nil))
    (loop
      (when (>= off len) (return (list t head (nreverse recs))))
      (when (> (+ off 16) len) (return (list nil head nil)))
      (let ((tid (u64 v off)) (n (u64 v (+ off 8))))
        (when (or (< n 1) (> n 128) (> (+ off 16 (* 8 n)) len)) (return (list nil head nil)))
        (let ((words (loop for k below n collect (u64 v (+ off 16 (* 8 k))))))
          (if (and (zerop tid) (= off 0)) (setq head (car words)) (push (cons tid words) recs)))
        (setq off (+ off 16 (* 8 n)))))))

(defvar *read* (read-records *xp-path*))
(defvar *records* (third *read*))
(check (format nil "the samples file is whole records (~d of them)" (length *records*)) (first *read*))
(check "the header names this architecture"
       (eql (second *read*) (logior (ash #x4D4F4450524F46 8) *xp-arch-code*)))
(check "at least 100 samples in two seconds of CPU at 2 ms" (>= (length *records*) 100))

(defvar *jit* ; (start size name)
  (with-open-file (s (concatenate 'string *xp-path* ".jitmap"))
    (loop for line = (read-line s nil) while line
          unless (char= (char line 0) #\#)
            collect (let* ((t1 (position #\Tab line)) (t2 (position #\Tab line :start (1+ t1)))
                           (t3 (position #\Tab line :start (1+ t2))))
                      (list (parse-integer line :end t1 :radix 16)
                            (parse-integer line :start (1+ t1) :end t2)
                            (subseq line (1+ t3)))))))
(check "the JIT map is in MODUS_SYMMAP's format and names both functions"
       (and (find "XP-SPIN-HEAVY" *jit* :key #'third :test #'string-equal)
            (find "XP-SPIN-LIGHT" *jit* :key #'third :test #'string-equal)))

(defun name-of (pc)
  (let ((e (find-if (lambda (e) (and (<= (first e) pc) (< pc (+ (first e) (second e))))) *jit*)))
    (and e (string-upcase (third e)))))
(let* ((tops (mapcar (lambda (r) (name-of (second r))) *records*))
       (heavy (count "XP-SPIN-HEAVY" tops :test #'equal))
       (light (count "XP-SPIN-LIGHT" tops :test #'equal))
       (n (length tops)))
  (format t "~&  (~d samples: ~d in XP-SPIN-HEAVY, ~d in XP-SPIN-LIGHT)~%" n heavy light)
  (check "most samples name one of the two functions" (> (+ heavy light) (* 1/2 n)))
  (check "the heavy one has between 2x and 4.5x the light one's samples"
         (and (> light 0) (<= 2 (/ heavy light) 9/2))))

(check "every sample's thread id is a positive integer"
       (every (lambda (r) (plusp (car r))) *records*))

;;; :THREAD T -- a timer on this thread's own CPU clock: every sample is ours.
(modus-int::prof-start *xp-thread-path* :usec 2000 :thread t)
(let ((t0 (get-internal-run-time)))
  (loop while (< (- (get-internal-run-time) t0) internal-time-units-per-second)
        do (setq *sink* (xp-spin-heavy 20000))))
(modus-int::prof-stop)
(let* ((r (read-records *xp-thread-path*))
       (recs (third r))
       (tids (remove-duplicates (mapcar #'car recs))))
  (check (format nil ":THREAD T samples this thread alone (~d samples, ~d thread~:p)"
                 (length recs) (length tids))
         (and (first r) (>= (length recs) 50) (= (length tids) 1)))
  (check "and most of them name the function it ran"
         (> (count "XP-SPIN-HEAVY" recs :key (lambda (x) (name-of (second x))) :test #'equal)
            (* 1/2 (length recs)))))

;;; :WALL T -- real time: a thread asleep for a second is still sampled, where its CPU clock
;;; would not have moved.
(modus-int::prof-start *xp-wall-path* :usec 4000 :thread t :wall t)
(sleep 1)
(modus-int::prof-stop)
(let* ((r (read-records *xp-wall-path*))
       (recs (third r)))
  (check (format nil ":WALL T samples a sleeping thread (~d samples in a second's sleep)" (length recs))
         (and (first r) (>= (length recs) 50))))

(dolist (p (list *xp-path* *xp-thread-path* *xp-wall-path*))
  (ignore-errors (delete-file p))
  (ignore-errors (delete-file (concatenate 'string p ".jitmap"))))
(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
