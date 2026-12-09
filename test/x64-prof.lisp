;;;; test/x64-prof.lisp — tools/x64-prof's sampler, end to end, on hosted x86-64.
;;;; Run from the repo root: ./modus --load test/x64-prof.lisp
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

(load "tools/x64-prof/x64-prof.lisp")

(defvar *xp-path* (format nil "/tmp/modus-x64-prof-test-~d.samples" (get-universal-time)))
(defvar *sink* 0)
(defun xp-spin-heavy (n) (let ((s 0)) (dotimes (i (* 3 n) s) (setq s (logxor s (* i 7))))))
(defun xp-spin-light (n) (let ((s 0)) (dotimes (i n s) (setq s (logxor s (* i 7))))))

(modus-int::prof-start *xp-path* :usec 2000)
(check "a second PROF-START is refused while one runs"
       (handler-case (progn (modus-int::prof-start "/tmp/x64-prof-never") nil) (error () t)))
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

(defvar *records* nil)
(defvar *well-formed*
  (let* ((v (read-octets *xp-path*)) (off 0) (len (length v)))
    (loop
      (when (>= off len) (return t))
      (when (> (+ off 16) len) (return nil))
      (let ((tid (u64 v off)) (n (u64 v (+ off 8))))
        (when (or (< n 1) (> n 128) (> (+ off 16 (* 8 n)) len)) (return nil))
        (push (cons tid (loop for k below n collect (u64 v (+ off 16 (* 8 k))))) *records*)
        (setq off (+ off 16 (* 8 n)))))))

(check (format nil "the samples file is whole records (~d of them)" (length *records*)) *well-formed*)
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

(ignore-errors (delete-file *xp-path*))
(ignore-errors (delete-file (concatenate 'string *xp-path* ".jitmap")))
(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
