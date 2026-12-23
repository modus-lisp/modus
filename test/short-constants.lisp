;;;; test/short-constants.lisp -- constants at the edges of their encodings, a left operand
;;;; kept while the right one loads, T and NIL as inner tests, argument counts, and one hash
;;;; for equal strings of every kind.  Compiled code; every answer is checked against EVAL'd
;;;; data or arithmetic done on values the compiler cannot see.
;;;; Run: ./modus --load test/short-constants.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defparameter *edges*
  (remove-duplicates
   (loop for p in '(0 1 2 6 7 8 29 30 31 32 33 47 60 61)
         append (loop for d in '(-2 -1 0 1 2) append (list (+ (expt 2 p) d) (- (+ (expt 2 p) d)))))))
(defvar *zero* 0)
(defun digits (n) (parse-integer (format nil "~d" n)))    ; N by another road

(let ((bad nil))
  (dolist (k *edges*)
    (let ((v (digits k))
          (f (compile nil `(lambda (x) (declare (ignorable x))
                             (list ,k (eql x ,k) (= x ,k) (- x ,k) (+ *zero* ,k)
                                   (if (< x ,k) 1 2) (if (>= x ,k) 3 4)))))
          ;; many live locals, so constants reach the high registers
          (g (compile nil `(lambda (a b c d)
                             (let* ((e (+ a ,k)) (f (- b ,k)) (g (+ c ,k)) (h (- d ,k)) (i (+ e f)) (j (+ g h)))
                               (list e f g h i j (+ (+ e ,k) (+ (+ f ,k) (+ (+ g ,k) (+ h ,k))))))))))
      (unless (and (equal (funcall f v) (list v t t 0 v 2 3))
                   (equal (funcall g 1 2 3 4)
                          (list (+ 1 v) (- 2 v) (+ 3 v) (- 4 v) 3 7 (+ 10 (* 4 v)))))
        (push k bad))))
  (check (format nil "~d constants, edges of 32 and 64 bits both ways ~@[: ~s~]" (length *edges*) bad) (null bad)))

(defun masks (x) (list (logand x #xFFFFFFFF) (logand x #x7FFFFFFF) (logand x #x80000000) (logior x #x80000000) (logxor x #xFFFFFFFF) (logand x -2147483648)))
(dotimes (i 50) (masks i))
(check "masks at 32 bits"
       (equal (masks (digits (+ (expt 2 40) (expt 2 31) 5)))
              (list 2147483653 5 2147483648 (+ (expt 2 40) (expt 2 31) 5) (+ (expt 2 40) 2147483642) (+ (expt 2 40) (expt 2 31)))))

;; the left operand in the value register, a load on the right
(defvar *k* :hash) (defvar *n* 10)
(defun which (x) (cond ((eq (car x) :alpha) 1) ((eq (car x) 'beta) 2) ((eq (car x) *k*) 3) ((eql (car x) #\q) 4) ((eq (cdr x) (car x)) 5) (t 6)))
(defun mixed (a b c) (let ((p (* a 3)) (q (* b 5))) (list (- (* a b) p) (- (* a b) (- q c)) (- (- (* c a) q) p) (cons (* a b) p) (list (- c a) q p))))
(dotimes (i 50) (which '(:alpha)) (mixed 1 2 3))
(check "a call's value kept while the other side loads" (equal '(1 2 3 4 5 6) (mapcar #'which '((:alpha) (beta) (:hash) (#\q) (nil) (7 . 8)))))
(check "products kept across loads" (equal (mixed 7 11 13) '(56 35 15 (77 . 21) (6 55 21))))

;; T and NIL as inner tests
(defun inner (a b) (list (if (cond (a b) (t t)) 1 2) (if (cond (a b) (t nil)) 1 2) (if (if a t nil) 1 2) (if (if a nil t) 1 2)
                         (if (and a t) 1 2) (if (or a nil) 1 2) (if (or nil b) 1 2) (if (not (and t a)) 1 2)
                         (let ((n 0)) (loop (when (cond ((> n 3) t) (t nil)) (return n)) (incf n)))))
(dotimes (i 50) (inner nil t))
(check "T and NIL as inner tests"
       (equal (list (inner nil nil) (inner t nil) (inner nil t) (inner t t))
              '((1 2 2 1 2 2 2 1 4) (2 2 1 2 1 1 2 2 4) (1 2 2 1 2 2 1 1 4) (1 1 1 2 1 1 1 2 4))))

;; argument counts
(defun r0 (&rest r) r) (defun r2 (a b &rest r) (list a b r)) (defun o3 (a &optional (b :b) (c :c cp)) (list a b c cp))
(defun k2 (a &key (x 1) y) (list a x y)) (defun f0 () 0) (defun f6 (a b c d e f) (list f e d c b a)) (defun o6 (a b c d e &optional f g) (list a b c d e f g))
(defun signals (f &rest a) (handler-case (progn (apply f a) nil) (error () t)))
(check "&REST, 0 to 40 arguments" (loop for n from 0 to 40 always (let ((l (loop for i below n collect i))) (equal l (apply #'r0 l)))))
(check "&REST after two" (loop for n from 2 to 40 always (let ((l (loop for i below n collect i))) (equal (list 0 1 (cddr l)) (apply #'r2 l)))))
(check "direct calls" (equal (list (r0) (r0 1) (r0 1 2 3 4 5 6) (r2 1 2) (r2 1 2 3) (o3 1) (o3 1 2) (o3 1 2 nil) (k2 1) (k2 1 :y 2) (f0) (f6 1 2 3 4 5 6) (o6 1 2 3 4 5) (o6 1 2 3 4 5 6 7))
                             '(nil (1) (1 2 3 4 5 6) (1 2 nil) (1 2 (3)) (1 :b :c nil) (1 2 :c nil) (1 2 nil t) (1 1 nil) (1 1 2) 0 (6 5 4 3 2 1) (1 2 3 4 5 nil nil) (1 2 3 4 5 6 7))))
(check "too few and too many signal" (and (signals #'f0 1) (signals #'f6 1 2 3 4 5) (signals #'f6 1 2 3 4 5 6 7) (signals #'r2 1) (signals #'o3) (signals #'o3 1 2 3 4) (signals #'o6 1 2 3 4)))
(check "FUNCALL of a symbol, a closure, a name set later" (let ((c (let ((n 5)) (lambda (x) (+ x n))))) (and (equal '(1 2) (funcall 'r0 1 2)) (eql 8 (funcall c 3)) (eql 9 (apply c '(4))) (signals 'no-such-fn 1))))

;; one hash for equal strings
(let ((h (make-hash-table :test 'equal)) (ok t))
  (dotimes (n 40)
    (let* ((s (let ((s (make-string n))) (dotimes (i n s) (setf (char s i) (code-char (+ 33 (mod (* 7 (+ i n)) 90)))))))
           (b (coerce s 'base-string)) (v (make-array n :element-type 'character :fill-pointer n :initial-contents s)))
      (setf (gethash s h) n)
      (unless (and (= (sxhash s) (sxhash b)) (eql n (gethash b h)) (eql n (gethash (copy-seq v) h))) (setq ok nil))))
  (dotimes (n 40)
    (let ((s (make-string n :initial-element (code-char 955)))) (setf (gethash s h) (- n)) (unless (eql (- n) (gethash (copy-seq s) h)) (setq ok nil))))
  (check "equal strings of every kind and length, one hash" ok))
(let ((l nil)) (dotimes (i 300000) (setq l (cons (cons i (vector i)) (if (zerop (mod i 1000)) nil l))))
  (check "conses and vectors across collections" (loop for (a . b) in l always (eql a (svref b 0)))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
