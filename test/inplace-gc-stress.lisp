;;;; test/inplace-gc-stress.lisp -- what an in-place collector (ppc32, arm32, riscv32, i386, 68k) can get wrong: a mark
;;;; stack that overflows, objects slid under EQ tables, closures and boxed floats, big objects
;;;; taken off runs ahead of the sweep.  A graph is built, half of it dropped, and all that is
;;;; left read back, after plain collections and after compactions.  On a copying collector the
;;;; request word is not looked at, and the rest holds as well.
;;;;   IMAGE --dynamic-space-size 24 --non-interactive --load test/inplace-gc-stress.lisp
(defvar *igs-fails* 0)
(defun igs-check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~] ~a~%" ok name)
  (unless ok (incf *igs-fails*)))
(defun igs-inplace-p ()                          ; to_start is from_start
  (= (modus-int::mem-ref #x10000040 :u32) (modus-int::mem-ref #x10000048 :u32)))
(defun igs-collect (compact)
  (when (and compact (igs-inplace-p)) (setf (modus-int::mem-ref (+ #x10000E50 44) :u32) 1))
  (modus-int::%gc-collect-here))

;; nested in the CAR with a pointer in every CDR: a word of mark stack a level
(defun igs-deep (n) (let ((l nil)) (dotimes (i n l) (setq l (cons l (list i))))))
(defun igs-deep-ok (l n)
  (loop (when (= n 0) (return (null l)))
        (setq n (- n 1))
        (unless (and (consp l) (equal (cdr l) (list n))) (return nil))
        (setq l (car l))))

(defun igs-node (i)
  (case (mod i 7)
    (0 (list i (format nil "n~d" i)))
    (1 (vector i (list i i) (* i 1.5d0)))
    (2 (let ((k (* i 3))) (lambda (x) (+ x k))))
    (3 (make-array (+ 1 (mod (* i 37) 900)) :initial-element i))
    (4 (let ((v (make-array (+ 1 (mod (* i 101) 3000)) :element-type '(unsigned-byte 8))))
         (fill v (logand i 255))))
    (5 (* (+ i 1) 123456789012345678901))
    (t (let ((h (make-hash-table :test 'equal))) (setf (gethash (format nil "~d" i) h) (list i)) h))))
(defun igs-node-ok (x i)
  (case (mod i 7)
    (0 (equal x (list i (format nil "n~d" i))))
    (1 (and (eql (aref x 0) i) (equal (aref x 1) (list i i)) (= (aref x 2) (* i 1.5d0))))
    (2 (= (funcall x 1) (+ 1 (* i 3))))
    (3 (and (= (length x) (+ 1 (mod (* i 37) 900))) (every (lambda (e) (eql e i)) x)))
    (4 (and (= (length x) (+ 1 (mod (* i 101) 3000))) (every (lambda (e) (= e (logand i 255))) x)))
    (5 (= x (* (+ i 1) 123456789012345678901)))
    (t (equal (gethash (format nil "~d" i) x) (list i)))))

(defun igs-round (n compact seed)
  (let ((v (make-array n)) (eqt (make-hash-table :test 'eq)))
    (dotimes (i n) (setf (aref v i) (igs-node i)))
    (dotimes (i n)
      (if (= (mod (* (+ i seed) 7919) 5) 0)
          (setf (gethash (aref v i) eqt) i)
          (when (oddp (truncate (* (+ i seed) 31) 3)) (setf (aref v i) nil))))
    (dotimes (r 3)
      (igs-collect compact)
      (dotimes (i 4000) (make-array (mod (* i 13) 300))))       ; into the gaps
    (dotimes (i n t)
      (let ((x (aref v i)))
        (when x (unless (igs-node-ok x i) (return (values nil i))))
        (when (= (mod (* (+ i seed) 7919) 5) 0)
          (unless (eql (gethash x eqt) i) (return (values nil (list :eq i)))))))))

(let ((d (igs-deep 60000)))
  (igs-collect nil) (igs-check "deep, collected" (igs-deep-ok d 60000))
  (igs-collect t) (igs-check "deep, compacted" (igs-deep-ok d 60000))
  (igs-collect nil) (igs-check "deep, collected again" (igs-deep-ok d 60000)))
(dotimes (s 3)
  (igs-check (format nil "graph ~d, collected" s) (igs-round 2100 nil s))
  (igs-check (format nil "graph ~d, compacted" s) (igs-round 2100 t s)))
(igs-check "collections were counted" (> (modus-int::mem-ref #x10000060 :u32) 20))
(format t "~&inplace-gc-stress (~:[copying~;in place~]): ~:[~d FAILED~;PASS~]~%"
        (igs-inplace-p) (= *igs-fails* 0) *igs-fails*)
(sb-ext:exit :code (if (= *igs-fails* 0) 0 1))
