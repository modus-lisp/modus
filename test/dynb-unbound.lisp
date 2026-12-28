;;;; test/dynb-unbound.lisp -- a thread that has not bound a special reads the global, and one that
;;;; has reads its binding, whatever it read before: %DYNB-LOOKUP remembers both answers.  The
;;;; variables are chosen to share the filter's counters and the index cache's slots.  Random
;;;; bindings, reads and stores are held against a list that says what each must be.
;;;;   modus --non-interactive --load test/dynb-unbound.lisp   => DYNB-UNBOUND PASS
(defvar *bad* 0) (defvar *checks* 0)
(defun key (s) #+modus (modus-int::%sym-global-key s) #-modus (sxhash s))
;; 4 groups: 5 equal mod 4096 (one counter, one slot), and 3 more equal to them mod 512, 3 mod 64
(defun pick ()
  (let ((names (loop for i below 30000 collect (intern (format nil "*V~d*" i)))) (out nil))
    (dolist (seed (subseq names 0 4))
      (flet ((take (n m &optional not) (let ((c 0)) (dolist (s names) (when (>= c n) (return)) (when (and (= (mod (key s) m) (mod (key seed) m)) (or (null not) (/= (mod (key s) not) (mod (key seed) not))) (not (member s out))) (push s out) (incf c))))))
        (take 5 4096) (take 3 512 4096) (take 3 64 512)))
    (coerce (nreverse out) 'vector)))
(defvar *vars* (pick))
(defvar *globals* (make-hash-table :test 'eq))
(loop for s across *vars* for i from 0 do (proclaim (list 'special s)) (set s (list :global i)) (setf (gethash s *globals*) (symbol-value s)))
;; compiled readers and writers: the paths a program takes, beside SYMBOL-VALUE
(defvar *readers* (map 'vector (lambda (s) (compile nil `(lambda () ,s))) *vars*))
(defvar *writers* (map 'vector (lambda (s) (compile nil `(lambda (v) (setq ,s v)))) *vars*))
(defvar *binders* (map 'vector (lambda (s) (compile nil `(lambda (v f) (let ((,s v)) (funcall f))))) *vars*))

(defun run (seed steps maxdepth)
  "Random operations; a list of what went wrong (at most 5)."
  (let ((x seed) (bad nil) (n 0) (nv (length *vars*)) (reads 0) (deepest 0))
    (labels ((rnd (k) (setq x (mod (+ (* x 1103515245) 12345) 2147483648)) (mod (floor x 65536) k))
             (want (i model) (let ((b (assoc i model))) (if b (cdr b) (gethash (aref *vars* i) *globals*))))
             (look (i model)
               (incf reads)
               (let ((w (want i model)) (a (funcall (aref *readers* i))) (b (symbol-value (aref *vars* i))))
                 (unless (and (eq a w) (eq b w)) (when (< (length bad) 5) (push (list (aref *vars* i) a b w (length model)) bad)))))
             (go-on (model depth)
               (when (> depth deepest) (setq deepest depth))
               (loop
                 (when (>= n steps) (return))
                 (incf n)
                 (let ((i (rnd nv)) (what (rnd 100)))
                   (cond ((< what 62) (look i model) (look i model))
                         ((< what 80)
                          (when (< depth maxdepth)
                            (let* ((v (list :bound n)) (m (acons i v model)))
                              (case (rnd 3)
                                (0 (funcall (aref *binders* i) v (lambda () (look i m) (go-on m (1+ depth)))))
                                (1 (progv (list (aref *vars* i)) (list v) (look i m) (go-on m (1+ depth))))
                                (t (catch 'out (funcall (aref *binders* i) v (lambda () (go-on m (1+ depth)) (throw 'out nil))))))
                              (look i model))))
                         ((< what 88)      ; a store goes to the binding, when there is one
                          (let ((b (assoc i model))) (when b (let ((v (list :set n))) (funcall (aref *writers* i) v) (setf (cdr b) v) (look i model)))))
                         (t (when (> depth 0) (return))))))))
      (loop while (< n steps) do (go-on nil 0))
      (dotimes (i nv) (look i nil)))
    (list bad reads deepest)))
(defun tell (where r)
  (setq *checks* (1+ *checks*))
  (format t "~a: ~d reads, ~d deep~%" where (second r) (third r))
  (when (or (first r) (< (second r) 1000)) (setq *bad* (1+ *bad*)) (format t "FAIL ~a: (variable, read, SYMBOL-VALUE, expected, depth) ~s~%" where (first r))))
(defun deep (n i) (if (= n 0) (loop for k below (length *vars*) count (not (eq (symbol-value (aref *vars* k)) (gethash (aref *vars* k) *globals*)))) (progv (list (aref *vars* i)) (list n) (symbol-value (aref *vars* (1+ i))) (deep (1- n) i))))

(tell "main, no thread" (run 1 6000 40))
(when #+modus (fboundp 'modus-int::%ha-carve) #-modus t
  (flet ((on (f) (sb-thread:join-thread (sb-thread:make-thread f))))
    (tell "worker" (on (lambda () (run 2 6000 40))))
    (tell "worker, long" (on (lambda () (run 3 6000 300))))
    (tell "main after threads" (run 4 6000 40))
    ;; past the first extension (959 bindings), and back
    (setq *checks* (1+ *checks*))
    (let ((r (on (lambda () (list (deep 1500 0) (run 5 2000 40))))) )
      (unless (and (= (first r) 1) (null (first (second r)))) (setq *bad* (1+ *bad*)) (format t "FAIL deep: ~s~%" r)))
    (tell "two at once" (let* ((a (sb-thread:make-thread (lambda () (run 6 6000 40)))) (b (sb-thread:make-thread (lambda () (run 7 6000 40)))) (x (sb-thread:join-thread a)) (y (sb-thread:join-thread b))) (list (append (first x) (first y)) (+ (second x) (second y)) (max (third x) (third y)))))))
#+modus
(let ((start (find-symbol "COROUTINES-START" "MODUS-INT")) (create (find-symbol "COROUTINE-CREATE" "MODUS-INT")) (transfer (find-symbol "COROUTINE-TRANSFER" "MODUS-INT")))
  (when (and start (fboundp start) (fboundp 'modus-int::%ha-carve))
    (funcall start)
    (let* ((r nil) (co (funcall create (lambda (x) x (setq r (run 8 6000 60)) (funcall transfer 0 :done)))))
      (funcall transfer co nil)
      (tell "coroutine" r))))
(format t "~d checks, ~d failed~%" *checks* *bad*)
(if (zerop *bad*) (format t "DYNB-UNBOUND PASS~%") (error "DYNB-UNBOUND: ~d failed" *bad*))
