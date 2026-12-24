;;;; test/a64-homes.lisp -- frame slots with register homes (translate-aarch64.lisp, %A64-HOMES-PLAN).
;;;;
;;;;   IMAGE --non-interactive --load test/a64-homes.lisp        MODUS_A64_HOMES=0: the same without them
;;;;
;;;; Compiles in the portable shape, which keeps every local in a frame slot, then runs what a slot in a
;;;; register can get wrong: more than four parameters, more locals than registers, a collection while the
;;;; only reference is in a home, a callee with homes of its own, a throw through such a callee, a landing
;;;; in the same function, closures, and a slot stored while an earlier load of it is still in use.
;;;; The expected values are SBCL's.  Every image runs it; only an aarch64 one must have given homes.

(in-package :modus-int)
(setq *mvm-portable-shape* t)
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want) (setq *bad* (+ *bad* 1)) (format t "~&FAIL ~a: ~s, want ~s~%" name got want)))

(defun h-params (a b c d e f g h)
  (let ((s 0)) (dotimes (i 10 (list s a b c d e f g h)) (setq s (+ s (* i e) (- f g) h)))))

(defun h-many (n)
  (let ((a 1) (b 2) (c 3) (d 4) (e 5) (f 6) (g 7) (h 8) (i 9) (j 10))
    (dotimes (k n) (setq a (+ b k) b (+ c 1) c (logxor d k) d (+ e 1) e (- f 1) f (+ g k) g (+ h 1) h (+ i 1) i (- j 1) j (+ a 1)))
    (list a b c d e f g h i j)))

(defun h-swap (n) (let ((a 1) (b 2)) (dotimes (i n) (let ((old a)) (setq a b) (setq b old))) (list a b)))

(defun h-gc (n)
  (let ((keep (list 1 2 3)) (str (make-string 5 :initial-element #\x)) (v (vector 'a 'b)) (junk nil))
    (dotimes (i n) (setq junk (make-array 100 :initial-element i)) (when (= 0 (mod i 1000)) (setq keep (cons i keep))))
    (list (length keep) (last keep 3) str (coerce v 'list) (aref junk 99))))

(defun h-inner (x) (let ((p x) (q (* x 2)) (r 3) (s 4) (u 5)) (dotimes (i 5) (setq p (+ p q) q (+ q r) r (+ r s) s (+ s u))) (if (> x 90) (throw 'h-out (list p q r s)) (+ p q r s))))
(defun h-outer (n) (let ((a 11) (b 22) (c 33) (d 44) (e 55) (sum 0)) (dotimes (i n) (setq sum (+ sum (h-inner i)))) (list a b c d e sum)))
(defun h-catch (n) (catch 'h-out (h-outer n) :none))
(defun h-around (n) (let ((a 1) (b 2) (c 3) (d 4) (r nil)) (dotimes (i 3) (setq r (h-catch n) a (+ a i) b (+ b a))) (list a b c d r)))

(defun h-land (n)
  (let ((a 0) (b 100) (hits 0))
    (dotimes (i n) (setq a (+ a 1)) (handler-case (when (oddp i) (setq b (+ b 1)) (error "x")) (error () (setq hits (+ hits 1)))))
    (list a b hits)))

(defun h-closure (n) (let ((x 0) (y 5)) (let ((f (lambda (k) (setq x (+ x k y))))) (dotimes (i n) (funcall f i)) (list x y))))
(defun h-nest (n) (let ((s 0)) (dotimes (i n) (dotimes (j i) (dotimes (k 3) (setq s (+ s (* i j) k))))) s))
(defun h-float (n) (let ((x 0d0) (c 0)) (declare (double-float x)) (dotimes (i n) (setq c (+ c 1)) (setq x (+ x (* 0.5d0 i)))) (list x c)))
(defun h-rest (a b &rest r) (let ((n 0)) (dolist (x r) (setq n (+ n x a b))) (list n (length r))))
(defun h-opt (a &optional (b (+ a 1)) &key (c 7)) (let ((s 0)) (dotimes (i 3) (setq s (+ s a b c))) s))
(defun h-exit (n) (dotimes (i n :end) (let ((j (* i i))) (when (> j 50) (return-from h-exit (list i j))))))

(dotimes (round 3)                      ; the first call may run interpreted
  (check "params" (h-params 1 2 3 4 5 6 7 8) '(295 1 2 3 4 5 6 7 8))
  (check "many" (h-many 0) '(1 2 3 4 5 6 7 8 9 10))
  (check "many 3" (h-many 3) '(7 8 4 7 9 13 11 3 5 8))
  (check "swap" (h-swap 7) '(2 1))
  (check "gc" (h-gc 60000) (list 63 '(1 2 3) "xxxxx" '(a b) 59999))
  (check "around" (h-around 95) '(4 9 3 4 (1096 287 73 29)))
  (check "outer" (subseq (h-outer 50) 0 5) '(11 22 33 44 55))
  (check "land" (h-land 11) '(11 105 5))
  (check "closure" (h-closure 4) '(26 5))
  (check "nest" (h-nest 6) 300)
  (check "float" (h-float 5) '(5d0 5))
  (check "rest" (h-rest 1 2 3 4 5 6) '(30 4))
  (check "opt" (h-opt 1) 30)
  (check "exit" (h-exit 100) '(8 64)))

(let* ((count (if (boundp '*a64-homes-count*) (symbol-value '*a64-homes-count*) 0))
       (wanted (and (boundp '*aarch64-jit-mode*) (symbol-value '*aarch64-jit-mode*)
                    (not (equal (%cli-getenv "MODUS_A64_HOMES") "0")))))
  (when (and wanted (= 0 count)) (setq *bad* (+ *bad* 1)) (format t "~&FAIL no function was given homes~%"))
  (format t "~&~a a64-homes: ~d bad, ~d functions with homes~%" (if (= *bad* 0) "PASS" "FAIL") *bad* count))
(sb-ext:exit :code (if (= *bad* 0) 0 1) :abort t)
