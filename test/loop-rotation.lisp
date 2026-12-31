;;;; test/loop-rotation.lisp -- loop tests moved to the back edge (compiler.lisp, %IR-TAIL-DUP-1).
;;;;
;;;;   IMAGE --non-interactive --load test/loop-rotation.lisp
;;;;
;;;; First the pass itself: a loop whose test starts with two frame-slot loads, as every loop does in the
;;;; portable shape, must be rotated in a run-time compile, and one whose test is long must not.  Then
;;;; loops of each kind in both shapes: no iteration, nested, two exits, a bound that moves, a bignum or
;;;; ratio counter (the test's slow path), closures over the variable, a throw out of the body.  The
;;;; expected values are SBCL's.

(in-package :modus-int)
(setq *rt-ir-passes-all* t)   ; the loops below declare no SPEED
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want) (setq *bad* (+ *bad* 1)) (format t "~&FAIL ~a: ~s, want ~s~%" name got want)))

(defun rot-ir (test)
  "A loop with TEST, instructions ending in a conditional branch to its exit, at the top; the
   exit is not next to the back edge."
  (append '((:label 1)) test '((:stack-store 3 4) (:br 1) (:label 3) (:ret) (:label 2) (:ret))))
(defun rotated-p (test)
  (let ((*mvm-eval-runtime-p* t))
    ;; the back edge's copy: the conditional branch twice
    (= 2 (count :bge (%ir-tail-dup-1 (rot-ir test)) :key #'car))))
(check "slot loads not counted" (rotated-p '((:stack-load 4 1) (:stack-load 5 2) (:cmp 4 5) (:bge 2))) t)
(check "register test" (rotated-p '((:cmp 4 5) (:bge 2))) t)
(check "long test stays" (rotated-p '((:mov 4 1) (:mov 5 2) (:mov 6 3) (:mov 7 3) (:cmp 4 5) (:bge 2))) nil)
(check "many loads stay"
       (rotated-p '((:stack-load 4 1) (:stack-load 5 2) (:stack-load 6 3) (:stack-load 7 4) (:stack-load 8 5) (:cmp 4 5) (:bge 2)))
       nil)

(check "exit next to the back edge: inverted"
       (let ((*mvm-eval-runtime-p* t))
         (mapcar #'car (%ir-tail-dup-1 '((:label 1) (:cmp 4 5) (:bge 2) (:label 3) (:stack-store 3 4) (:br 1) (:label 2) (:ret)))))
       '(:label :cmp :bge :label :stack-store :cmp :blt :label :ret))

(defvar *loops*
  '((defun r-zero (n) (let ((s 7)) (dotimes (i n s) (setq s (+ s i)))))
    (defun r-nest (n m) (let ((s 0)) (dotimes (i n s) (dotimes (j m) (when (evenp (+ i j)) (setq s (+ s (* i j))))))))
    (defun r-find (l x) (do ((p l (cdr p)) (k 0 (+ k 1))) ((or (null p) (eql (car p) x)) (list k p))))
    (defun r-lim (n lim) (let ((i 0)) (loop (when (>= i n) (return (list :end i))) (when (> i lim) (return (list :lim i))) (setq i (+ i 3)))))
    (defun r-moving (n) (let ((i 0) (k 0)) (loop while (< i n) do (setq i (+ i 1) k (+ k 1)) (when (= 0 (mod i 3)) (setq n (- n 1)))) (list i k n)))
    (defun r-big (a b) (let ((c 0)) (do ((i a (+ i 1))) ((> i b) (list c i)) (setq c (+ c 1)))))
    (defun r-float (x) (let ((k 0)) (loop while (< x 10) do (setq x (+ x 1/2) k (+ k 1))) (list x k)))
    (defun r-down (n) (let ((l nil)) (do ((i n (- i 1))) ((< i 0) l) (push i l))))
    (defun r-bytes (v) (let ((h 5381)) (dotimes (i (length v) h) (setq h (logand #xFFFFFF (+ (* h 33) (aref v i)))))))
    (defun r-closed (n) (let ((fs nil)) (dotimes (i n) (let ((j i)) (push (lambda () (setq j (+ j 1))) fs))) (mapcar #'funcall fs)))
    (defun r-throw (n) (let ((i 0) (c 0)) (loop while (< i n) do (setq i (+ i 1)) (handler-case (when (= 0 (mod i 4)) (error "x")) (error () (setq c (+ c 1))))) (list i c)))
    (defun r-both (a b) (let ((i 0)) (loop while (and (< i a) (< i b)) do (setq i (+ i 1))) i))))

(dolist (shape '(nil t))
  (setq *mvm-portable-shape* shape)
  (dolist (f *loops*) (eval f))
  (check (list "zero" shape) (eval '(list (r-zero 0) (r-zero 1) (r-zero 10)))
         '(7 7 52))
  (check (list "nest" shape) (eval '(list (r-nest 0 5) (r-nest 5 0) (r-nest 7 9)))
         '(0 0 384))
  (check (list "find" shape) (eval '(list (r-find nil 1) (r-find '(1 2 3) 1) (r-find '(1 2 3) 3) (r-find '(1 2 3) 9)))
         '((0 NIL) (0 (1 2 3)) (2 (3)) (3 NIL)))
  (check (list "lim" shape) (eval '(list (r-lim 0 5) (r-lim 20 100) (r-lim 100 20)))
         '((:END 0) (:END 21) (:LIM 21)))
  (check (list "moving" shape) (eval '(list (r-moving 0) (r-moving 10) (r-moving 31)))
         '((0 0 0) (8 8 8) (24 24 23)))
  (check (list "big" shape) (eval '(list (r-big (- (expt 2 61) 3) (+ (expt 2 61) 3)) (r-big (expt 2 80) (+ (expt 2 80) 5)) (r-big 5 1)))
         '((7 2305843009213693956) (6 1208925819614629174706182) (0 5)))
  (check (list "float" shape) (eval '(list (r-float 1) (r-float 9.25) (r-float 10) (r-float 19/2)))
         '((10 18) (10.25 2) (10 0) (10 1)))
  (check (list "down" shape) (eval '(list (r-down -1) (r-down 5)))
         '(NIL (0 1 2 3 4 5)))
  (check (list "bytes" shape) (eval '(list (r-bytes (vector)) (r-bytes (vector 1 2 3 250))))
         '(5381 6137285))
  (check (list "closed" shape) (eval '(r-closed 5))
         '(5 4 3 2 1))
  (check (list "throw" shape) (eval '(list (r-throw 0) (r-throw 17)))
         '((0 0) (17 4)))
  (check (list "both" shape) (eval '(list (r-both 5 9) (r-both 9 5) (r-both 0 5)))
         '(5 5 0)))

;; A looping toplevel form's values, counted: a tier that runs the form natively (68k's
;; %NATIVE-THUNK-RUN) returned one NIL for none.
(check "no values" (multiple-value-list (eval '(do ((i 0 (1+ i))) ((> i 10) (values))))) nil)
(check "one value" (multiple-value-list (eval '(do ((i 0 (1+ i))) ((> i 10) nil)))) '(nil))
(check "two values" (multiple-value-list (eval '(do ((i 0 (1+ i))) ((> i 10) (values i 5))))) '(11 5))

(format t "~&~a loop-rotation: ~d bad~%" (if (= *bad* 0) "PASS" "FAIL") *bad*)
(sb-ext:exit :code (if (= *bad* 0) 0 1) :abort t)
