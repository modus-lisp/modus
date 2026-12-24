;;;; worker-compile.lisp -- COMPILE, LAMBDA, FLET AND MACROLET ON A THREAD THAT IS NOT MAIN.
;;;;
;;;;   ./modus --script test/worker-compile.lisp     (sbcl --script answers the same)
;;;;
;;;; (COMPILE NIL '(LAMBDA () 3)) on a worker was "interp-closure compile failed", and EVAL of any
;;;; form with a LAMBDA, FLET or MACROLET in it "a thread stored one of its own objects into shared
;;;; memory": the compiler noted the function it was on in a global (net/hosted-sync.lisp's
;;;; per-thread bindings have it now).  Then main and four workers compile at once, each its own
;;;; functions, and every answer is checked.

(defvar *bad* 0)
(defun check (what got want)
  (unless (equal got want) (incf *bad*) (format t "  FAIL ~A: ~S, not ~S~%" what got want)))
(defun on-worker (thunk)
  (sb-thread:join-thread
   (sb-thread:make-thread
    (lambda () (handler-case (funcall thunk) (error (c) (list :error (princ-to-string c))))))))

(dolist (c '(("compile" (funcall (compile nil '(lambda () 3))) 3)
             ("compile, an argument" (funcall (compile nil '(lambda (x) (+ x 1))) 4) 5)
             ("compile, optional and key" (funcall (compile nil '(lambda (a &optional (b 2) &key (c 3)) (list a b c))) 1 5 :c 6) (1 5 6))
             ("compiled-function-p" (compiled-function-p (compile nil '(lambda () 3))) t)
             ("coerce" (funcall (coerce '(lambda (x) (* x 2)) 'function) 4) 8)
             ("lambda" (funcall (lambda (x) (+ x 1)) 4) 5)
             ("closure" (let ((n 0)) (let ((f (lambda () (incf n)))) (funcall f) (funcall f) n)) 2)
             ("mapcar" (mapcar (lambda (x) (+ x 1)) '(1 2)) (2 3))
             ("flet" (flet ((f (x) (* x x))) (f 5)) 25)
             ("labels" (labels ((f (n) (if (< n 2) 1 (* n (f (- n 1)))))) (f 5)) 120)
             ("macrolet" (macrolet ((m (x) `(+ ,x 1))) (m 4)) 5)
             ("symbol-macrolet" (let ((l (list 1 2))) (symbol-macrolet ((a (car l))) (setf a 7) l)) (7 2))
             ("floats" (let ((x 1.5d0) (y 2.0d0)) (declare (double-float x y)) (+ (* x y) x)) 4.5d0)
             ("words" (let ((x 4000000000)) (declare (type (unsigned-byte 32) x)) (logand (+ x x) #xffffffff)) 3705032704)))
  (let ((form (second c)))
    (check (first c) (on-worker (lambda () (eval form))) (third c))))

(defun compile-many (k n)
  "How many of N functions compiled here answer wrong."
  (let ((wrong 0))
    (dotimes (i n wrong)
      (let ((f (compile nil `(lambda (x)
                               (flet ((g (y) (logand (+ y ,k) #xffff)))
                                 (macrolet ((m (z) `(* ,z ,,i)))
                                   (list ,k (g x) (m x) (mapcar (lambda (e) (+ e ,i)) (list x ,k)))))))))
        (unless (equal (funcall f 10) (list k (logand (+ 10 k) #xffff) (* 10 i) (list (+ 10 i) (+ k i))))
          (incf wrong))))))

(let ((ths (loop for k from 1 to 4
                 collect (let ((k k))
                           (sb-thread:make-thread
                            (lambda () (handler-case (compile-many k 25) (error (c) (princ-to-string c)))))))))
  (check "main, compiling beside four workers" (compile-many 0 25) 0)
  (check "the workers" (mapcar #'sb-thread:join-thread ths) '(0 0 0 0)))

(format t "worker-compile: ~A~%" (if (zerop *bad*) "PASS" "FAIL"))
(sb-ext:exit :code (if (zerop *bad*) 0 1))
