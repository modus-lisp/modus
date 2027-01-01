;;;; save-after-threads.lisp -- THREADS, THEN A CORE, THEN THREADS AGAIN.
;;;; Both phases of test/run-save-after-threads.sh, which says what is run and why:
;;;;   SAT_CORE=FILE SAT=CASE modus --script test/save-after-threads.lisp       writes FILE
;;;;   SAT=CASE modus --core FILE --script test/save-after-threads.lisp         prints "SAT: PASS"
;;;; SAT_THREADS=1 for a heap with room for one thread's.  With SAT_NEXT=FILE2 the restored
;;;; process writes a core of its own when it is done.

(defvar *case* (sb-ext:posix-getenv "SAT"))
(defvar *core* (sb-ext:posix-getenv "SAT_CORE"))
(defvar *restored* nil "Set in the process that saves, so true in the one its core starts.")
(defvar *ok* t)
(defvar *kept* nil "What the saving process's threads made.")
(defvar *mutex* nil)
(defvar *count* 0)
(defvar *unjoined* nil)

(defun note (ok what)
  (unless ok (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] ~a~%" ok what)
  (finish-output))

;;; ---- work ----
(defclass thing () ((n :initarg :n :reader thing-n) (s :initarg :s :reader thing-s)))
(defun things (n)
  "A list with one of everything a thread can hand back, and symbols it interned."
  (let ((h (make-hash-table :test 'equal)) (l nil))
    (dotimes (i 200)
      (setf (gethash (format nil "k~d-~d" n i) h) (* i n))
      (push (list i (format nil "s~d-~d" n i) (intern (format nil "SAT-~d-~d" n i))) l))
    (list n l h (expt 3 (+ 100 n)) (/ (+ n 1) 7) (* n 1.5d0)
          (make-instance 'thing :n n :s (format nil "thing ~d" n)))))
(defun things-ok-p (x n)
  (destructuring-bind (m l h big ratio float thing) x
    (and (= m n) (= (length l) 200) (= (hash-table-count h) 200)
         (every (lambda (e)
                  (let ((i (first e)))
                    (and (string= (second e) (format nil "s~d-~d" n i))
                         (eq (third e) (find-symbol (format nil "SAT-~d-~d" n i)))
                         (= (gethash (format nil "k~d-~d" n i) h) (* i n)))))
                l)
         (= big (expt 3 (+ 100 n))) (= ratio (/ (+ n 1) 7)) (= float (* n 1.5d0))
         (= (thing-n thing) n) (string= (thing-s thing) (format nil "thing ~d" n)))))
(defun churn (n)
  "Garbage enough to collect a thread's own heap a few times; N if none of it went wrong."
  (let ((keep nil))
    (dotimes (i 40)
      (setq keep (make-list 40000 :initial-element i))
      (unless (and (= (length keep) 40000) (eql (car (last keep)) i)) (return-from churn :wrong)))
    n))
(defun counted (n)
  (dotimes (i n n)
    (sb-thread:with-mutex (*mutex*) (setq *count* (+ *count* 1)))))
(defun call-in-threads (k fn &optional (start 0))
  "FN of START .. K-1, each on a thread of its own, up to SAT_THREADS (8) at once; the results in
   order."
  (when (< start k)
    (let ((ts nil)
          (end (min k (+ start (parse-integer (or (sb-ext:posix-getenv "SAT_THREADS") "8"))))))
      (loop for i from start below end
            do (push (sb-thread:make-thread fn :arguments (list i)) ts))
      (append (mapcar #'sb-thread:join-thread (nreverse ts)) (call-in-threads k fn end)))))
(defun threads-work ()
  (note (equal (sb-thread:join-thread (sb-thread:make-thread #'list :arguments '(1 2))) '(1 2))
        "a thread runs and is joined")
  (setq *count* 0)
  (note (equal (call-in-threads 4 (lambda (i) i 500 (counted 500))) '(500 500 500 500))
        "four threads take one mutex")
  (note (= *count* 2000) "and lose no count")
  (note (equal (call-in-threads 4 #'churn) '(0 1 2 3)) "four threads collect their heaps")
  (dotimes (i 3) (modus-int::%gc-force))
  (note (every #'things-ok-p (call-in-threads 3 (lambda (i) (things (+ 1000 i)))) '(1000 1001 1002))
        "three threads intern, and hand back what they made")
  (dotimes (i 3) (modus-int::%gc-force))
  (note (every (lambda (n) (things-ok-p (things n) n)) '(1000 2000)) "main goes on"))

;;; The actor runtime and the coroutines have mappings of their own; not every image has them.
(defun actors-work ()
  (when (fboundp 'modus-int::actors-start)
    (funcall 'modus-int::actors-start 2 4 #x1000000)
    (funcall 'modus-int::actors-spawn
             (lambda () (funcall 'modus-int::actors-send 1 (loop for i below 1000 collect i))))
    (note (eql (length (funcall 'modus-int::actors-receive 20000)) 1000) "an actor sends a message")
    (funcall 'modus-int::actors-stop)))
(defun coroutines-work ()
  (when (fboundp 'modus-int::coroutine-create)
    (note (equal (funcall 'modus-int::coroutine-transfer
                          (funcall 'modus-int::coroutine-create
                                   (lambda (x) (funcall 'modus-int::coroutine-transfer 0 (list :back x))))
                          7)
                 '(:back 7))
          "a coroutine is entered and left")
    (note (sb-ext:posix-getenv "SAT") "the environment is still found")))

;;; ---- the restored process ----
(defun check-restored ()
  (note (zerop (modus-int::%rt-threads-live-p)) "the process starts without threads")
  (note (every (lambda (x) (things-ok-p x (car x))) *kept*) (format nil "~d kept results are whole" (length *kept*)))
  (when *unjoined*
    ;; its slot is the first the new threads take
    (note (not (sb-thread:thread-alive-p *unjoined*)) "the thread nobody joined has ended")
    (let ((new (sb-thread:make-thread (lambda () (sleep 0.3) :new))))
      (note (not (sb-thread:thread-alive-p *unjoined*)) "also while a new one runs")
      (note (things-ok-p (sb-thread:join-thread *unjoined*) 9) "joined now, it gives its result")
      (note (eq (sb-thread:join-thread new) :new) "and the new thread gives its own")))
  (cond ((string= *case* "actors") (actors-work))
        ((string= *case* "coroutines") (coroutines-work)))
  (threads-work)
  (note (every (lambda (x) (things-ok-p x (car x))) *kept*) "the kept results are still whole"))

;;; ---- the saving process ----
(defun refused-p (fn)
  "FN signals an error that is SAVE-IMAGE's own."
  (let ((text (handler-case (progn (funcall fn) nil) (error (e) (princ-to-string e)))))
    (format t "  ~a~%" text)
    (and text (search "save-image: " text) t)))
(defun before-save ()
  (cond
    ((string= *case* "none"))
    ((string= *case* "one") (setq *kept* (call-in-threads 1 #'things)))
    ((string= *case* "several")
     (setq *kept* (append (call-in-threads 8 #'things) (call-in-threads 3 (lambda (i) (things (+ 20 i))))))
     (threads-work))
    ((string= *case* "unjoined")
     (setq *unjoined* (sb-thread:make-thread #'things :arguments '(9)))
     (loop while (sb-thread:thread-alive-p *unjoined*) do (sleep 0.01)))
    ((string= *case* "gc")
     (setq *kept* (call-in-threads 2 #'things))
     (dotimes (i 5) (modus-int::%gc-force)))
    ((string= *case* "actors") (actors-work) (setq *kept* (call-in-threads 1 #'things)))
    ((string= *case* "coroutines") (coroutines-work) (setq *kept* (list (things 1))))
    ((string= *case* "twice")
     (setq *kept* (call-in-threads 2 #'things))
     (modus-int::%save-image *core*)
     (setq *kept* (append *kept* (call-in-threads 2 (lambda (i) (things (+ 30 i)))))))
    ((string= *case* "running")
     (let* ((stop nil)
            (th (sb-thread:make-thread
                 (lambda () (loop until (sb-thread:with-mutex (*mutex*) stop) do (sleep 0.01)) 5))))
       (note (refused-p (lambda () (modus-int::%save-image *core*))) "a save is refused while a thread runs")
       (note (not (probe-file *core*)) "and writes no file")
       (sb-thread:with-mutex (*mutex*) (setq stop t))
       (note (= (sb-thread:join-thread th) 5) "the thread is unharmed")
       (note (search "main thread"
                     (sb-thread:join-thread
                      (sb-thread:make-thread
                       (lambda () (handler-case (progn (modus-int::%save-image *core*) "saved")
                                    (error (e) (princ-to-string e)))))))
             "a save on a thread is refused"))
     (setq *kept* (call-in-threads 1 #'things)))
    (t (note nil (format nil "no such case: ~s" *case*)))))

(defun finish (next)
  "The verdict -- and, all being well, a core in the file NEXT."
  (format t "SAT: ~:[FAIL~;PASS~]~%" *ok*)
  (finish-output)
  (when (and *ok* next)
    (setq *restored* t)
    (save-and-die next))
  (sb-ext:exit :code (if *ok* 0 1) :abort t))

(cond (*restored* (check-restored) (finish (sb-ext:posix-getenv "SAT_NEXT")))
      (t (setq *mutex* (sb-thread:make-mutex :name "sat"))
         (before-save)
         (finish *core*)))
