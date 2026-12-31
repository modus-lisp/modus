;;;; test/gc-budget.lisp -- a big heap is collected before it is full (hosted x64: *X64-GC-BUDGET*), and
;;;; an object larger than the budget is still made: only the heap's real end exhausts it.
(defvar *bad* 0) (defvar *n* 0) (defvar *keep* nil) (defvar *junk* nil)
(defun is (what want got) (incf *n*) (unless (equal got want) (incf *bad*) (format t "FAIL ~a => ~s, not ~s~%" what got want)))
(defun megabytes ()                     ; the heap's size; modus: both semispaces, from region 0's block
  #+modus (if (fboundp 'modus-int::%gc-read64) (floor (modus-int::%gc-read64 (+ (modus-int::%gc-region-0) 16)) 524288) 0)
  #-modus (floor (sb-ext:dynamic-space-size) 1048576))
(defun marked (n tag) (let ((v (make-array n :initial-element nil))) (setf (svref v 0) tag (svref v (1- n)) (list tag) (svref v (floor n 2)) tag) v))
(defun marked-p (v n tag) (and (= (length v) n) (eql (svref v 0) tag) (equal (svref v (1- n)) (list tag)) (eql (svref v (floor n 2)) tag) (null (svref v 1))))
;; 720 MB of slots where the budget is and there is room; the other ports have none, and less heap
(defparameter *roomy* (and (member :x86-64 *features*) (member :linux *features*) (> (megabytes) 3000)))
(defparameter *big* (if *roomy* 90000000 200000))
;; the point: 2 GB of garbage, the first thing done, in a heap with room for all of it is collected on the way
#+modus
(is "collected before it is full" t
    (or (not *roomy*)
        (progn (dotimes (i 250000) (setq *junk* (make-array 1000))) (>= (modus-int::%gc-count) 2))))
#-modus (is "collected" t t)
(let ((a (marked *big* :a))) (is "one object past the budget" t (marked-p a *big* :a)))
(is "again and again" '(t t t t) (loop for i below 4 collect (marked-p (marked *big* i) *big* i)))
(setq *keep* (marked *big* :kept))
(is "a string and bytes past it" '(#\x #\y 7 9) (let ((s (make-string *big* :initial-element #\x)) (b (make-array *big* :element-type '(unsigned-byte 8) :initial-element 7))) (setf (char s (1- *big*)) #\y (aref b (1- *big*)) 9) (list (char s 5) (char s (1- *big*)) (aref b 5) (aref b (1- *big*)))))
(is "the kept one is whole" t (marked-p *keep* *big* :kept)) (setq *keep* nil)
;; live data that grows among garbage: every cell is there after the collections
(let ((n (if *roomy* 60000 3000)))
  (dotimes (i n) (push (cons i (format nil "~d" i)) *keep*) (setq *junk* (make-array 8000)))
  (is "a list grown among garbage" (list n t) (list (length *keep*) (loop for i downfrom (1- n) for x in *keep* always (and (eql (car x) i) (string= (cdr x) (format nil "~d" i)))))))
#+(or sbcl modus)
(is "threads, each past its share" '(t t t)
    (if #+modus (fboundp 'modus-int::%ha-carve) #-modus t
        (mapcar #'sb-thread:join-thread (loop for k below 3 collect (let ((k k)) (sb-thread:make-thread (lambda () (let ((l nil)) (dotimes (i 20000) (push i l) (make-array 500)) (and (= (length l) 20000) (eql (car l) 19999) (>= k 0))))))))
        '(t t t)))
(is "and main's data after them" t (string= (cdr (first *keep*)) (format nil "~d" (car (first *keep*)))))
(format t "~d checks, ~d failed~%" *n* *bad*)
(when (/= *n* 8) (error "expected 8 checks, not ~d" *n*))
(if (= 0 *bad*) (format t "GC-BUDGET PASS~%") (error "GC-BUDGET FAIL"))
