;;;; native-tier-threads.lisp -- FUNCTIONS TRANSLATED ON FIRST CALL, CALLED FIRST BY THREADS.
;;;;
;;;;   ./modus --script test/native-tier-threads.lisp
;;;;
;;;; Starting a thread translates what is defined by then.  A function defined while a thread
;;;; runs is translated at its first call, by whichever thread makes it: the translation's
;;;; tables are the process's, its working memory the caller's.  So: a thread is kept alive,
;;;; functions are defined, and four threads call all of them at once, collecting meanwhile;
;;;; then the functions are redefined and called again; then the threads COMPILE and EVAL.

(defvar *bad* 0)
(defun chk (name got want)
  (unless (equal got want) (incf *bad*))
  (format t "  ~A ~A~@[: got ~S~]~@[, expected ~S~]~%" (if (equal got want) "ok  " "FAIL") name
          (if (equal got want) nil (list got)) (if (equal got want) nil want)))

(defvar *stop* nil)
(defvar *parked* (sb-thread:make-thread (lambda () (loop until *stop* do (sleep 0.01)) :parked)))

(defmacro def-family (prefix n k)
  "N functions PREFIX-i, a module each: a literal list, a string, a callee, a closure."
  `(progn
     ,@(loop for i below n
             collect `(defun ,(intern (format nil "~A-~D" prefix i)) (x)
                        (let* ((l '(,i ,(+ i 1) "lit" :key))
                               (f (lambda (y) (+ y x (first l) ,k))))
                          (list (funcall f (second l)) (third l) (length (symbol-name (fourth l)))
                                ,(if (> i 0)
                                     `(first (,(intern (format nil "~A-~D" prefix (- i 1))) x))
                                     0)))))))

(defun want (i x k)
  (flet ((v (i) (+ i 1 x i k)))
    (list (v i) "lit" 3 (if (> i 0) (v (- i 1)) 0))))

(defun wrong-answers (names k)
  "Call every one of NAMES, garbage in between: how many answers were wrong."
  (let ((wrong 0))
    (loop for nm in names for i from 0
          do (let ((junk (loop for j below 200 collect (list j))))
               (unless (equal (funcall nm 5) (want i 5 k)) (incf wrong))
               (unless (= (length junk) 200) (incf wrong))))
    wrong))

(defun on-threads (n thunk)
  (mapcar (lambda (th) (sb-thread:join-thread th))
          (loop repeat n collect (sb-thread:make-thread thunk))))

(defun names (prefix n) (loop for i below n collect (intern (format nil "~A-~D" prefix i))))

(def-family "FA" 24 100)
(chk "first calls by four threads at once"
     (on-threads 4 (lambda () (wrong-answers (names "FA" 24) 100))) '(0 0 0 0))
(chk "the main thread after them" (wrong-answers (names "FA" 24) 100) 0)

(def-family "FA" 24 1000)
(chk "redefined: the new definitions, on threads"
     (on-threads 4 (lambda () (wrong-answers (names "FA" 24) 1000))) '(0 0 0 0))

;; the caller is native before its callee is redefined
(defun callee (x) (* 2 x))
(defun caller (x) (+ 1 (callee x)))
(chk "a caller made native on a thread" (on-threads 1 (lambda () (caller 10))) '(21))
(defun callee (x) (* 3 x))
(chk "it calls the new callee" (list (caller 10) (first (on-threads 1 (lambda () (caller 10)))))
     '(31 31))

;; a big one: its translation is megabytes, in the caller's heap
(defmacro def-big (name n)
  `(defun ,name (x) (let ((s 0)) ,@(loop for i below n collect `(setq s (logxor (+ s x) ,i))) s)))
(def-big big-1 400)
(def-big big-2 400)
(let ((want (let ((s 0)) (dotimes (i 400 s) (setq s (logxor (+ s 7) i))))))
  (chk "a big function, first called by a thread" (on-threads 2 (lambda () (big-1 7)))
       (list want want))
  (chk "a big function, first called by the main thread" (big-2 7) want))

;; main collects its heap while threads make first calls
(def-family "FB" 24 7)
(let ((ths (loop repeat 3 collect
                 (sb-thread:make-thread (lambda () (wrong-answers (names "FB" 24) 7))))))
  (dotimes (i 4) (sb-ext:gc))
  (chk "first calls while the main thread collects"
       (mapcar (lambda (th) (sb-thread:join-thread th)) ths) '(0 0 0)))
(sb-ext:gc)
(chk "their literals after a collection" (wrong-answers (names "FB" 24) 7) 0)

;; COMPILE and EVAL on a thread.  (A DEFUN on a thread or an EVAL that makes a closure is
;; refused, on every architecture: it would put that thread's objects in the shared tables.)
(defun lazy (x) (list x "lit" 'lazy))
(chk "a thread compiles the main thread's function"
     (on-threads 2 (lambda () (compile 'lazy) (first (lazy 3)))) '(3 3))
(chk "a thread evaluates a form" (on-threads 2 (lambda () (eval '(let ((n 4)) (+ n 3))))) '(7 7))

(setq *stop* t)
(chk "the parked thread" (sb-thread:join-thread *parked*) :parked)
(format t "native-tier-threads: ~A~%" (if (zerop *bad*) "PASS" "FAIL"))
(sb-ext:exit :code (if (zerop *bad*) 0 1))
