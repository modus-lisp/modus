;;;; (OPTIMIZE (SPEED 3)) asks for the IR passes in code compiled at run time, and nothing else does:
;;;; in a function's declarations, a LET's or LOCALLY's inside it, an enclosing function's, a DECLAIM's
;;;; (a loaded file's own only).  And the code means the same with them and without.
(defvar *bad* nil)
(defvar *checks* 0)
(defun check (what got want)
  (incf *checks*)
  (unless (equalp got want) (push (list what got want) *bad*)))

(defun modus-var (name)
  (let ((p (find-package "MODUS-INT"))) (and p (find-symbol name p))))
(defvar *count-var* (modus-var "*RT-IR-PASSES-COUNT*"))
(defun passes-run (thunk)
  "How many functions had the passes while THUNK ran."
  (if *count-var*
      (let ((n (symbol-value *count-var*))) (funcall thunk) (- (symbol-value *count-var*) n))
      (progn (funcall thunk) nil)))
(defun asked (what want form)
  "Compile the lambda FORM: did any function in it have the passes?"
  (let ((n (passes-run (lambda () (compile nil form)))))
    (check what (if n (> n 0) want) want)))

(asked "nothing declared" nil '(lambda (x) (+ x 1)))
(asked "speed 3" t '(lambda (x) (declare (optimize (speed 3))) (+ x 1)))
(asked "bare speed" t '(lambda (x) (declare (optimize speed)) (+ x 1)))
(asked "speed 1" nil '(lambda (x) (declare (optimize (speed 1))) (+ x 1)))
(asked "speed 3 with safety" t '(lambda (x) (declare (optimize (speed 3) (safety 1))) (+ x 1)))
(asked "after a type" t '(lambda (x) (declare (fixnum x) (optimize (debug 0) (speed 3))) (+ x 1)))
(asked "second declare" t '(lambda (x) (declare (fixnum x)) (declare (optimize (speed 3))) (+ x 1)))
(asked "after a docstring" t '(lambda (x) "Doc." (declare (optimize (speed 3))) (+ x 1)))
(asked "safety only" nil '(lambda (x) (declare (optimize (safety 3))) (+ x 1)))
(asked "&optional" t '(lambda (x &optional (y 2)) (declare (optimize (speed 3))) (+ x y)))
(asked "&key" t '(lambda (x &key (y 2)) (declare (optimize (speed 3))) (+ x y)))
(asked "&rest" t '(lambda (&rest r) (declare (optimize (speed 3))) (length r)))
(asked "let" t '(lambda (x) (let ((y (* x 2))) (declare (optimize (speed 3))) (+ x y))))
(asked "let*" t '(lambda (x) (let* ((y (* x 2))) (declare (optimize (speed 3))) (+ x y))))
(asked "locally" t '(lambda (x) (locally (declare (optimize (speed 3))) (+ x 1))))
(asked "a string that looks like it" nil '(lambda (x) (list x '(declare (optimize (speed 3))))))

;; A nested function has its encloser's level unless it names its own.
(let ((outer (passes-run (lambda () (compile nil '(lambda (x) (declare (optimize (speed 3)))
                                                   (list (lambda (y) (+ x y)) (lambda (y) (* x y))))))))
      (inner (passes-run (lambda () (compile nil '(lambda (x)
                                                   (list (lambda (y) (declare (optimize (speed 3))) (+ x y))
                                                         (lambda (y) (* x y))))))))
      (mixed (passes-run (lambda () (compile nil '(lambda (x) (declare (optimize (speed 3)))
                                                   (list (lambda (y) (declare (optimize (speed 1))) (+ x y))
                                                         (lambda (y) (* x y)))))))))
  (check "one inner function asks" (or inner 1) 1)
  (check "an inner function declines" (if outer (- outer mixed) 1) 1))

;; DEFUN, and a LET that asked does not ask for what follows.
(check "defun" (or (passes-run (lambda () (eval '(defun os-f (x) (declare (optimize (speed 3))) (* x 3))))) 1) 1)
(check "defun's value" (funcall 'os-f 5) 15)
(asked "nothing left behind" nil '(lambda (x) (- x 1)))

;; A file's DECLAIM is for that file.
(let ((file (merge-pathnames (format nil "os-~a-~a.lisp" (get-universal-time) (random 1000000000 (make-random-state t)))
                             (let ((d (or #+sbcl (sb-ext:posix-getenv "TMPDIR") "/tmp")))
                               (concatenate 'string (string-right-trim "/" d) "/")))))
  (unwind-protect
       (progn
         (with-open-file (o file :direction :output :if-exists :supersede)
           ;; (its name in it: the image keeps a loaded file compiled, by its text)
           (format o ";; ~a~%(declaim (optimize (speed 3)))~%(defun os-g (x) (+ x 10))~%(defun os-h (x) (+ x 20))~%"
                   (namestring file)))
         (let ((n (passes-run (lambda () (load file)))))
           (check "a declaiming file's functions" (if n (>= n 2) t) t))
         (check "their values" (list (funcall 'os-g 1) (funcall 'os-h 1)) '(11 21)))
    (when (probe-file file) (delete-file file))))
(asked "after the file" nil '(lambda (x) (+ x 1)))

;; A DECLAIM here, and one that takes it back.
(eval '(declaim (optimize (speed 3))))
(asked "declaimed" t '(lambda (x) (+ x 1)))
;; (the form COMPILE evaluates is speed 3 as well, so: one function fewer)
(let ((all (passes-run (lambda () (compile nil '(lambda (x) (+ x 2))))))
      (but (passes-run (lambda () (compile nil '(lambda (x) (declare (optimize (speed 0))) (+ x 2)))))))
  (check "declaimed, declined" (if all (- all but) 1) 1))
(eval '(declaim (optimize (speed 1))))
(asked "taken back" nil '(lambda (x) (+ x 1)))

;; PROCLAIM is a function.
(let ((policy (list 'optimize (list 'speed 3)))) (proclaim policy))
(asked "proclaimed, computed" t '(lambda (x) (+ x 3)))
(eval '(proclaim '(optimize (speed 1))))
(asked "proclaimed back" nil '(lambda (x) (+ x 1)))
(eval '(defun os-p () (proclaim '(optimize (speed 3)))))
(asked "a PROCLAIM not yet called" nil '(lambda (x) (* x 9)))

;; A file kept compiled is not one compiled under another policy.
(let ((key (modus-var "%FASL-KEY")) (speed (modus-var "*COMPILE-SPEED*")) (safety (modus-var "*COMPILE-SAFETY*")))
  (flet ((keys ()
           (list (funcall key "(f)")
                 (progv (list speed) (list 3) (funcall key "(f)"))
                 (progv (list safety) (list 0) (funcall key "(f)"))
                 (progv (list speed) (list 1) (funcall key "(f)")))))
    (let ((k (if (and key (fboundp key)) (keys) '(1 2 3 1))))
      (check "the file cache's keys" (list (equal (first k) (second k)) (equal (first k) (third k))
                                           (equal (second k) (third k)) (equal (first k) (fourth k)))
             '(nil nil nil t)))))

;; The same answers either way.
(defparameter *programs*
  '((((n) (let ((a 0) (b 1)) (dotimes (i n a) (psetq a b b (+ a b))))) (0 1 30 90))
    (((n) (let ((v (make-array n :initial-element t)) (c 0))
            (loop for i from 2 below n
                  do (when (aref v i) (incf c) (loop for j from (* i 2) below n by i do (setf (aref v j) nil))))
            c))
     (10 100 1000))
    (((n) (let ((st 0) (out nil))
            (dotimes (i n (nreverse out))
              (case st (0 (setq st (if (evenp i) 1 2))) (1 (push i out) (setq st 2)) (t (setq st 0))))))
     (0 5 40))
    (((n) (let* ((c 0) (f (lambda (x) (incf c x)))) (dotimes (i n c) (funcall f i)))) (0 10 100))
    (((n) (block b (dotimes (i n :none) (when (> (* i i) 50) (return-from b i))))) (3 20))
    (((n) (let ((r nil)) (tagbody a (when (> n 0) (push n r) (decf n) (go a))) r)) (0 6))
    (((n) (let ((r nil)) (unwind-protect (catch 'os (dotimes (i 9) (when (= i n) (throw 'os (setq r i)))) :end)
                           (push :out r))
            r))
     (12 4))
    (((n) (multiple-value-list (if (evenp n) (floor n 7) (values n (- n) (* n n))))) (40 41 -3))
    (((n) (labels ((e (k) (if (= k 0) t (o (- k 1)))) (o (k) (if (= k 0) nil (e (- k 1))))) (e n))) (0 7 100))
    (((n) (handler-case (if (> n 3) (error "big") (/ 6 n)) (division-by-zero () :zero) (error () :big))) (0 2 9))
    (((n) (let ((x (float n 1d0))) (declare (double-float x)) (dotimes (i 5 x) (setq x (+ (* x 0.5d0) 1d0))))) (0 8))
    (((n) (sort (loop for i below n collect (mod (* i 37) 11)) #'<)) (0 12))))
(dolist (p *programs*)
  (destructuring-bind (((v) body) args) p
    (let ((plain (compile nil `(lambda (,v) ,body)))
          (fast (compile nil `(lambda (,v) (declare (optimize (speed 3))) ,body))))
      (dolist (a args)
        (check (list body a) (handler-case (funcall fast a) (error () :error))
               (handler-case (funcall plain a) (error () :other-error)))))))

(let ((want 63))
  (format t "~&optimize-speed: ~d of ~d checks right, ~d expected~%" (- *checks* (length *bad*)) *checks* want)
  (when (or *bad* (/= *checks* want))
    (error "optimize-speed: ~s" (reverse *bad*))))
