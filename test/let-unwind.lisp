;;;; test/let-unwind.lisp -- a LET of specials left by an error, a THROW or a RETURN-FROM puts every
;;;; variable back: before any thread, when the body starts the first one, on an armed main, and on
;;;; a worker.  That path's restore is a call (%LET-UNWIND), not the code the normal path runs.
;;;;   modus --non-interactive --load test/let-unwind.lisp   => LET-UNWIND PASS
(defvar *bad* 0)
(defvar *checks* 0)
(defvar *a* :a0) (defvar *b* :b0) (defvar *c* :c0) (defvar *unbound*)
(defun check (name got want)
  (setq *checks* (1+ *checks*))
  (unless (equal got want) (setq *bad* (1+ *bad*)) (format t "FAIL ~a: ~s, want ~s~%" name got want)))
(defun now () (list *a* *b* *c* (boundp '*unbound*)))

(defun by-error (x) (handler-case (let ((*a* x) (*b* (list x))) (error "out ~a" *a*)) (error (e) (princ-to-string e))))
(defun by-throw (x) (catch 'tag (let ((*a* x)) (let ((*b* *a*) (*c* 3)) (throw 'tag (list *a* *b* *c*))))))
(defun by-return (x) (block b (mapc (lambda (y) (let ((*c* y)) (when (eql *c* x) (return-from b (list :at *c*))))) '(1 2 3)) :none))
(defun by-unbound () (handler-case (let ((*unbound* 1)) (error "u")) (error () (boundp '*unbound*))))
(defun set-inside (x) (handler-case (let ((*a* x)) (setq *a* (list *a*)) (setq *b* :kept) (error "s")) (error () (prog1 *b* (setq *b* :b0)))))
(defun nested (n) (if (= n 0) (throw 'deep (list *a* *b*)) (let ((*a* n) (*b* (- n))) (nested (1- n)))))
(defun cleanup-sees () (let ((seen nil)) (catch 'k (let ((*a* 1)) (unwind-protect (let ((*a* 2)) (throw 'k nil)) (push *a* seen)))) (push *a* seen) seen))
(defun same-twice () (handler-case (let ((*a* 1)) (handler-case (let ((*a* 2)) (error "i")) (error () (list *a* (error "o"))))) (error () *a*)))
(defun sequential () (handler-case (let* ((*a* 5) (*b* *a*) (*c* (error "init ~a" *b*))) *c*) (error (e) (list (princ-to-string e) (now)))))

(defun round-of (where)
  (dotimes (i 3)
    (check (list where :error) (by-error i) (format nil "out ~a" i)) (check (list where :error :after) (now) '(:a0 :b0 :c0 nil))
    (check (list where :throw) (by-throw i) (list i i 3)) (check (list where :throw :after) (now) '(:a0 :b0 :c0 nil))
    (check (list where :return) (by-return 2) '(:at 2)) (check (list where :return :after) (now) '(:a0 :b0 :c0 nil))
    (check (list where :unbound) (by-unbound) nil)
    (check (list where :set) (set-inside i) :kept) (check (list where :set :after) (now) '(:a0 :b0 :c0 nil))
    (check (list where :nested) (catch 'deep (nested 40)) '(1 -1)) (check (list where :nested :after) (now) '(:a0 :b0 :c0 nil))
    ;; more bindings than main's log holds (896)
    (check (list where :full) (catch 'deep (nested 700)) '(1 -1)) (check (list where :full :after) (now) '(:a0 :b0 :c0 nil))
    (check (list where :cleanup) (cleanup-sees) '(:a0 1))
    (check (list where :twice) (same-twice) :a0)
    (check (list where :sequential) (sequential) '("init 5" (:a0 :b0 :c0 nil)))))

(round-of :alone)
;; the 32-bit images have no hosted threads
(defvar *threads* #+modus (fboundp 'modus-int::%ha-carve) #-modus t)
(unless *threads* (format t "no threads in this image: only the cases before any~%"))
(when *threads*
  ;; the first thread starts inside the binding an error then leaves
  (check :arming (handler-case (let ((*a* :inner) (*b* 2))
                                 (sb-thread:join-thread (sb-thread:make-thread (lambda () (+ 1 1))))
                                 (error "armed ~a" *a*))
                   (error (e) (list (princ-to-string e) (now))))
         '("armed INNER" (:a0 :b0 :c0 nil)))
  (round-of :armed-main)
  (let ((before *checks*))
    (check :worker (sb-thread:join-thread
                    (sb-thread:make-thread (lambda () (list (by-error 7) (by-throw 8) (by-return 3) (catch 'deep (nested 30)) (same-twice) (now)))))
           '("out 7" (8 8 3) (:at 3) (1 -1) :a0 (:a0 :b0 :c0 nil)))
    (check :worker-ran (- *checks* before) 1))
  (check :main-after (now) '(:a0 :b0 :c0 nil)))
(format t "~d checks, ~d failed~%" *checks* *bad*)
(if (zerop *bad*) (format t "LET-UNWIND PASS~%") (error "LET-UNWIND: ~d failed" *bad*))
