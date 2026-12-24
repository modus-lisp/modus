;;;; stw-waking-sleeper.lisp -- THREADS WAKE FROM A SLEEP WHILE MAIN COLLECTS.
;;;;
;;;;   ./modus --script test/stw-waking-sleeper.lisp
;;;;
;;;; A thread in a blocking call lets others collect without it.  Waking, it stored the
;;;; system call's result in a frame the collector was rewriting, and the collector wrote a heap
;;;; pointer over it (translate-x64, EMIT-X64-GC-SAFE-TRAP): SLEEP failed with "The value
;;;; #<FD-STREAM> is not of type REAL", or the thread was gone without a word.
;;;; The sleeps are short and of several lengths, so that wakes fall inside collections; the
;;;; locals of the sleeping function's callers are checked after every one.

(defvar *stop* nil)
(defvar *shared* (loop for i below 50 collect (list i (format nil "s~D" i))))

(defun sleeper (k)
  (let ((mine (list k "local" :key)) (n 0))
    (loop until *stop*
          do (sleep (* k 0.0003))
             (incf n)
             (unless (and (eql (first mine) k) (equal (second mine) "local") (eq (third mine) :key)
                          (equal (second (nth (mod n 50) *shared*)) (format nil "s~D" (mod n 50))))
               (return-from sleeper (list :wrong mine n))))
    (if (> n 10) :ok (list :slept-only n))))

(let ((ths (loop for k from 1 to 8 collect (let ((k k)) (sb-thread:make-thread (lambda () (sleeper k)))))))
  (sleep 0.05)
  (dotimes (i 300) (sb-ext:gc) (sleep 0.0005))
  (setq *stop* t)
  (let ((r (mapcar (lambda (th) (handler-case (sb-thread:join-thread th) (error (c) (princ-to-string c)))) ths)))
    (unless (every (lambda (x) (eq x :ok)) r) (format t "  FAIL ~S~%" r))
    (format t "stw-waking-sleeper: ~A~%" (if (every (lambda (x) (eq x :ok)) r) "PASS" "FAIL"))
    (sb-ext:exit :code (if (every (lambda (x) (eq x :ok)) r) 0 1))))
