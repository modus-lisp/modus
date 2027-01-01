;;;; bignum-kernel.lisp -- integer arithmetic at every size and sign the limb kernel treats
;;;; differently, folded into one checksum per operation; the expected ones are SBCL's.  Sizes sit
;;;; on both sides of a fixnum, of one to four limbs of 62 and of 30 bits, and of the Karatsuba split.
(defvar *seed* 1)
(defun next () (setq *seed* (mod (+ (* *seed* 1103515245) 12345) 2147483648)) (ash *seed* -7))
(defun bits (n) (let ((r 0) (k 0)) (loop (when (>= k n) (return (mod r (expt 2 n)))) (setq r (+ (* r 16777216) (next))) (incf k 24))))
(defvar *sizes* '(1 15 29 30 31 32 59 60 61 62 63 64 89 91 92 120 123 124 125 126 155 186 187 248 249 400 1500))
(defun number-of (size kind)
  (let ((p (ecase kind (0 (+ (expt 2 (1- size)) (bits (1- size))))    ; any
                       (1 (1- (expt 2 size)))                         ; all ones
                       (2 (expt 2 (1- size)))                         ; one bit
                       (3 (* (expt 2 (floor size 2)) (1+ (bits (ceiling size 2))))))))  ; low zeros
    (if (evenp (next)) p (- p))))
(defvar *sums* nil)
(defvar *count* 0)
(defun note (op r)
  (incf *count*)
  (let ((e (or (assoc op *sums*) (car (push (cons op 7) *sums*)))))
    (setf (cdr e) (mod (+ (* (cdr e) 31) (mod r 1000003)) 1000003))))
(defvar *bad* 0)
(defun must (op a b ok) (unless ok (incf *bad*) (when (< *bad* 6) (format t "~&FAIL ~a of ~x ~x~%" op a b))))

(dolist (sa *sizes*)
  (dolist (sb *sizes*)
    (dotimes (k (if (and (< sa 130) (< sb 130)) 4 2))
      (let* ((a (number-of sa (mod (+ k (next)) 4))) (b (number-of sb (mod (next) 4))) (p (* a b)) (s (+ a b)) (d (- a b)))
        (note '+ s) (note '- d) (note '* p)
        (must "+ -" a b (and (= (- s b) a) (= (+ d b) a) (eql (- s a) b)))
        (multiple-value-bind (q r) (truncate a b)
          (note 'truncate q) (note 'rem r)
          (must 'truncate a b (and (= (+ (* q b) r) a) (< (abs r) (abs b)))))
        (must "* /" a b (and (eql (truncate p a) b) (eql (truncate p b) a) (= (rem p b) 0)))
        (note 'mod (mod a b)) (note 'gcd (gcd a b))
        (note 'logand (logand a b)) (note 'logior (logior a b)) (note 'logxor (logxor a b))
        (must 'logic a b (and (= (+ (logand a b) (logior a b)) s) (eql (logxor (logxor a b) b) a)
                              (= (lognot a) (- -1 a)) (= (logandc2 a b) (- a (logand a b)))))
        (note 'compare (+ (if (< a b) 1 0) (if (> a b) 2 0) (if (= a b) 4 0) (if (<= a b) 8 0) (if (>= a b) 16 0)))
        (must 'compare a b (and (eq (< a b) (minusp d)) (eq (> a b) (plusp d)) (= a a) (eql a (- (- a)))
                                (not (< a a)) (= (- a a) 0)))
        (note 'integer-length (integer-length a))
        (let ((n (mod (next) 200)))
          (dolist (c (list n 1 30 31 62 124))
            (let ((l (ash a c)) (r (ash a (- c))))
              (note 'ash l) (note 'ash- r)
              (must 'ash a c (and (= l (* a (expt 2 c))) (eql (ash l (- c)) a) (= r (floor a (expt 2 c))))))))))))

;; every pair of numbers beside a power of two where a limb, a fixnum (both towers) or a pair of
;; limbs ends, both signs
(let ((edges nil))
  (dolist (k '(0 29 30 31 60 61 62 63 92 123 124 125 186 187 248))
    (dolist (d '(-1 0 1))
      (push (+ (expt 2 k) d) edges) (push (- (+ (expt 2 k) d)) edges)))
  (dolist (a edges)
    (dolist (b edges)
      (note 'edge-pairs (+ a b)) (note 'edge-pairs (- a b)) (note 'edge-pairs (* a b))
      (must 'edge-pairs a b (and (= (- (+ a b) b) a) (= (- a b) (- (- b a))) (= (+ (- a b) b) a)
                                 (or (= b 0) (= (truncate (* a b) b) a)))))))

;; division's rare steps (Knuth's D3 and D6), which random numbers reach once in 2^60: a divisor
;; of a one bit, a gap and low ones makes the estimated digit too large by what only the lowest
;; limbs show; a dividend just below B^k divisors makes the estimate overflow a digit.
(dolist (sb '(61 93 124 125 150 186 187 248 310 620))
  (dolist (low '(1 30 31 61 62 90))
    (when (< low (- sb 2))
      (let ((b (+ (expt 2 (1- sb)) (1- (expt 2 low)))))
        (dolist (q (list 3 (1- (expt 2 30)) (1- (expt 2 62)) (bits 62) (bits 200)))
          (dolist (a (list (* q (expt 2 (1- sb))) (1- (* q b)) (+ (* q b) b -1) (1- (* b (expt 2 62))) (1- (* b (expt 2 30)))
                           (- (* q (expt 2 (1- sb))) 1) (* (1- (expt 2 62)) (expt 2 sb))))
            (multiple-value-bind (qq r) (truncate a b)
              (note 'divide-edges qq) (note 'divide-edges r)
              (must 'divide-edges a b (and (= (+ (* qq b) r) a) (<= 0 r) (< r b))))))))))

;; long ones: Karatsuba, balanced and not
(dolist (x '((3000 3000) (3100 9000) (6200 6300) (20000 2900) (20000 20000)))
  (let* ((a (number-of (first x) 0)) (b (number-of (second x) 0)) (c (number-of (second x) 1)) (p (* a b)))
    (note 'long p) (note 'long (* a c)) (note 'long (* a a))
    (must 'long a b (and (eql (truncate p a) b) (= (* (+ a 1) b) (+ p b)) (= (- (* a a) (* b b)) (* (+ a b) (- a b)))))))
(note 'print (let ((h 0)) (loop for c across (princ-to-string (- (bits 2500))) do (setq h (mod (+ (* h 31) (char-code c)) 1000003))) h))
(note 'parse (parse-integer (princ-to-string (bits 2500))))
(note 'isqrt (isqrt (bits 1000)))
(let ((p 1)) (dotimes (k 200) (setq p (* p (1+ k)))) (note 'factorial p)
  (dotimes (k 200) (setq p (truncate p (- 200 k)))) (must 'factorial 200 p (eql p 1)))

(defvar *want* '((+ . 669530) (- . 478535) (* . 305126) (truncate . 264647) (rem . 665311) (mod . 90467)
                 (gcd . 730480) (logand . 898790) (logior . 704599) (logxor . 739668) (compare . 735441)
                 (integer-length . 130870) (ash . 953148) (ash- . 896211) (edge-pairs . 168985)
                 (divide-edges . 740802) (long . 689750) (print . 489017) (parse . 145552) (isqrt . 981447)
                 (factorial . 396971)))
(defvar *got* (reverse *sums*))
(unless (equal *got* *want*)
  (incf *bad*)
  (format t "~&FAIL checksums differ: ~s~%" (remove nil (mapcar (lambda (g w) (unless (equal g w) (list (car g) (cdr g) (cdr w)))) *got* *want*))))
(format t "~&bignum-kernel: ~d results of 82501, ~d bad~%" *count* *bad*)
(unless (and (= *count* 82501) (= *bad* 0)) (error "bignum-kernel failed"))
