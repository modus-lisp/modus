;;;; test/hosted-coroutines.lisp — net/hosted-coroutines.lisp, stage 1
;;;; (docs/coroutines.md).  Run: ./modus --load test/hosted-coroutines.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *main* 0)
(defvar *probe* :global)
(defvar *log* nil)

;; 1. A coroutine that answers every value with its double, forever.
(defun doubler (v)
  (loop (setq v (coroutine-transfer *main* (* 2 v)))))

(coroutines-start)
(setq *main* (coroutine-current))
(check "the main computation is coroutine 0" (eql *main* 0))
(let ((d (coroutine-create #'doubler)))
  (check "a first transfer hands the coroutine its argument and returns its answer"
         (eql (coroutine-transfer d 21) 42))
  (check "and a later transfer resumes it where it transferred out"
         (equal (loop for i from 1 to 50 collect (coroutine-transfer d i))
                (loop for i from 1 to 50 collect (* 2 i)))))

;; 2. Objects held only on a PARKED stack survive collections made elsewhere.
;; Reading the list back intact is not enough on its own: a copying collector
;; leaves an unrooted object readable in the old space until something reuses
;; it (measured: with the parked entry cleared the list still "read intact").
;; What tells a root from a stale pointer is that the collector MOVED the list
;; and updated the parked stack's slot, so its address changes.
(defun holder (n)
  (let ((mine (loop for i below n collect (list i (format nil "s~d" i)))))
    (loop
      (let ((cmd (coroutine-transfer *main* (%val->word mine))))
        (when (eq cmd :check)
          (coroutine-transfer *main*
                              (list (%val->word mine)
                                    (and (= (length mine) n)
                                         (loop for (i s) in mine
                                               always (string= s (format nil "s~d" i)))))))))))

(let* ((h (coroutine-create #'holder))
       (before (coroutine-transfer h 2000)))
  ;; churn and collect from MAIN while H is parked holding its list
  (dotimes (round 4)
    (dotimes (k 30) (let ((junk (make-list 20000 :initial-element (list k round)))) (setq *log* (length junk))))
    (sb-ext:gc :full t))
  (let ((after (coroutine-transfer h :check)))
    (check "a list only a parked coroutine's stack holds is moved by a collection made by another"
           (/= before (first after)))
    (check "and the parked stack's slot names it, intact, where it went" (eq (second after) t))))

;; 3. A collection made INSIDE a coroutine keeps main's parked stack.
(defun collector (v)
  (declare (ignore v))
  (dotimes (k 30) (let ((junk (make-list 20000 :initial-element k))) (setq *log* (length junk))))
  (sb-ext:gc :full t)
  (coroutine-transfer *main* :collected)
  :finished)

(let* ((mine (loop for i below 3000 collect (cons i (* i i))))
       (before (%val->word mine)))
  (let ((c (coroutine-create #'collector)))
    (check "a coroutine can cons and collect" (eq (coroutine-transfer c nil) :collected))
    (check "and main's parked locals were moved by it, not left behind" (/= before (%val->word mine)))
    (check "and came through it intact"
           (loop for (i . sq) in mine always (= sq (* i i))))
    (check "a coroutine that returns hands its value to its resumer"
           (eq (coroutine-transfer c nil) :finished))
    (check "and is then done" (coroutine-done-p c))))

;; 4. Dynamic bindings belong to the computation that made them.
(defun binder (v)
  (declare (ignore v))
  (let ((*probe* :inside))
    (coroutine-transfer *main* *probe*)
    (coroutine-transfer *main* *probe*))
  (coroutine-transfer *main* *probe*))

(let ((b (coroutine-create #'binder)))
  (check "a coroutine sees its own binding" (eq (coroutine-transfer b nil) :inside))
  (check "and main does not see it while the coroutine is parked inside it" (eq *probe* :global))
  (check "and the coroutine still does when resumed" (eq (coroutine-transfer b nil) :inside))
  (check "and once it unbinds it sees the global value" (eq (coroutine-transfer b nil) :global)))

;; 5. Conditions and non-local exits stay inside the coroutine.
(defun thrower (v)
  (declare (ignore v))
  (coroutine-transfer *main*
                      (list (handler-case (error "inside") (error (e) (princ-to-string e)))
                            (catch :tag (throw :tag :thrown))
                            (block b (unwind-protect (return-from b :returned) (push :cleaned *log*)))))
  (coroutine-transfer *main* :again))

(setq *log* nil)
(let ((th (coroutine-create #'thrower)))
  (check "HANDLER-CASE, CATCH/THROW and UNWIND-PROTECT work inside a coroutine"
         (equal (coroutine-transfer th nil) '("inside" :thrown :returned)))
  (check "and its cleanup ran" (equal *log* '(:cleaned)))
  (check "and main's own HANDLER-CASE around a transfer still works"
         (eq (handler-case (coroutine-transfer th nil) (error () :wrong)) :again)))

;; 5b. NO exit leaves a coroutine's function: whatever ends it ends the
;; coroutine, with a message, NIL for its resumer, and main as it was.  An exit
;; that %CO-ENTRY's HANDLER-CASE did not take used to reach the error path of
;; the LET of specials around it, which wrote the exit's state into main's
;; globals and longjmped to address 0: the process stopped.
(defvar *said* nil)
(defun ends (name says fn)
  "Run FN in a coroutine from here.  It must be done, answer NIL, say SAYS on
   standard output, and leave main's exit and condition state alone."
  (let ((out *standard-output*) (s (make-string-output-stream))
        (co (coroutine-create fn)) (r :unset)
        (cc modus-int::*current-condition*))
    ;; the global value: a coroutine does not see main's bindings
    (unwind-protect (progn (setq *standard-output* s) (setq r (coroutine-transfer co nil)))
      (setq *standard-output* out))
    (setq *said* (get-output-stream-string s))
    (check (format nil "~a ends its coroutine: NIL, and done" name)
           (and (null r) (coroutine-done-p co)))
    (check (format nil "  and says so: ~a" says) (search says *said*))
    (check "  and main's own state is untouched"
           (and (eq cc modus-int::*current-condition*) (null modus-int::*catch-active*)
                (null modus-int::*catch-tag*) (null modus-int::*catch-value*)
                (null modus-int::*catch-values*)))
    (check "  and main's handlers and exits still work"
           (and (equal (handler-case (error "mine") (error (e) (princ-to-string e))) "mine")
                (eq (catch :m (throw :m :caught)) :caught)
                (eq (block b (funcall (lambda () (return-from b :left)))) :left)))))

(define-condition report-errs (error) ()
  (:report (lambda (c s) (declare (ignore c s)) (error "in the report"))))
(define-condition report-throws (error) ()
  (:report (lambda (c s) (declare (ignore c s)) (throw :nowhere 1))))
(define-condition report-recurses (error) ()
  (:report (lambda (c s) (princ c s))))
(define-condition no-error (condition) ())
(defvar *leave* nil)
(define-condition report-leaves (error) ()
  (:report (lambda (c s) (declare (ignore c s)) (funcall *leave*))))

(check "a block whose coroutine tries to leave it goes on"
       (eq :went-on
           (block out
             (ends "RETURN-FROM to main's block" "a RETURN-FROM or GO out of its function"
                   (lambda (v) (declare (ignore v)) (return-from out :left)))
             :went-on)))
(check "and so does a TAGBODY"
       (let ((n 0))
         (tagbody
            (ends "GO to main's tag" "a RETURN-FROM or GO out of its function"
                  (lambda (v) (declare (ignore v)) (go away)))
            (setq n 1)
          away)
         (eql n 1)))
(ends "THROW to main's CATCH" "an unhandled error"
      (lambda (v) (declare (ignore v)) (throw :main-tag 1)))
(ends "an unhandled error" "an unhandled error: plain"
      (lambda (v) (declare (ignore v)) (error "plain")))
(ends "ERROR on a condition that is no error" "an unhandled error: "
      (lambda (v) (declare (ignore v)) (error 'no-error)))
(ends "an error whose report signals one" "REPORT-ERRS (and its report failed)"
      (lambda (v) (declare (ignore v)) (error 'report-errs)))
(ends "an error whose report throws" "REPORT-THROWS (and its report failed)"
      (lambda (v) (declare (ignore v)) (error 'report-throws)))
(ends "an error whose report never ends" "REPORT-RECURSES (and its report failed)"
      (lambda (v) (declare (ignore v)) (error 'report-recurses)))
(check "a report that leaves for main's block does not get there"
       (eq :went-on
           (block out
             (setq *leave* (lambda () (return-from out :left)))
             (ends "an error whose report leaves" "REPORT-LEAVES (and its report failed)"
                   (lambda (v) (declare (ignore v)) (error 'report-leaves)))
             :went-on)))
(check "main's restart is not a way out either"
       (eq :went-on
           (restart-case
               (let ((r (find-restart 'main-restart)))
                 (ends "invoking main's restart" "the use of a restart outside its function"
                       (lambda (v) (declare (ignore v)) (invoke-restart r)))
                 :went-on)
             (main-restart () :restarted))))

;; On its way out the exit runs the coroutine's own cleanups and unbinds.
(let ((seen nil))
  (block out
    (ends "RETURN-FROM through a cleanup and a binding" "a RETURN-FROM or GO"
          (lambda (v)
            (declare (ignore v))
            (unwind-protect
                 (let ((*probe* :inside))
                   (unwind-protect (return-from out :left) (push *probe* seen)))
              (push *probe* seen)))))
  (check "  after running its cleanups, each in its own bindings" (equal seen '(:global :inside))))

;; Control goes to whoever last resumed it: here another coroutine.
(check "a coroutine that ends so returns to the coroutine that resumed it"
       (equal '(:inner nil t)
              (block out
                (let ((outer (coroutine-create
                              (lambda (inner)
                                (let ((r (coroutine-transfer inner nil)))
                                  (list :inner r (coroutine-done-p inner))))))
                      (inner (coroutine-create
                              (lambda (v) (declare (ignore v)) (return-from out :left)))))
                  (coroutine-transfer outer inner)))))

;; 6. Code EVAL runs in a coroutine (the interpreter) sees the coroutine's own
;; window: its HANDLER-CASE dispatches on the condition it signalled, not on
;; the last one MAIN handled.  The interpreter used to read window slots at
;; main's address, take the "main binds shallowly" fast path of a special read,
;; and see main's *CURRENT-CONDITION*: an ERROR clause bound main's old
;; condition and a SIMPLE-ERROR clause missed its own SIMPLE-ERROR.
(handler-case (car (eval 1)) (error () nil))   ; main's last handled condition: a TYPE-ERROR
(let ((ev (coroutine-create
           (lambda (v)
             (declare (ignore v))
             (list (eval '(handler-case (error "fresh") (error (e) (princ-to-string e))))
                   (handler-case
                       (eval '(handler-case (error 'simple-error :format-control "typed")
                               (simple-error (e) (princ-to-string e))))
                     (error () :escaped))
                   (eval '(let ((*probe* :bound-in-eval)) (list *probe*))))))))
  (check "EVAL'd code in a coroutine sees its own condition, its own clause, its own binding"
         (equal (coroutine-transfer ev nil) '("fresh" "typed" (:bound-in-eval)))))

;; 7. The process environment reads the same inside a coroutine.  A transfer
;; re-points region 0's stack base, which GETENV used to find argv and envp
;; from: in a coroutine it walked the coroutine's own stack and answered NIL,
;; or faulted on a word it took for a pointer.
(let* ((name (if (sb-ext:posix-getenv "HOME") "HOME" "PATH"))
       (on-main (sb-ext:posix-getenv name))
       (en (coroutine-create (lambda (v) (declare (ignore v))
                               (list (sb-ext:posix-getenv name) (uiop:getenv name))))))
  (check "GETENV in a coroutine answers what it answers on main"
         (and on-main (equal (coroutine-transfer en nil) (list on-main on-main)))))

(defun deep (n) (if (zerop n) 0 (+ 1 (deep (- n 1)))))
(let ((dp (coroutine-create (lambda (n) (deep n)))))
  (check "a coroutine recurses 100000 deep on its own stack" (eql (coroutine-transfer dp 100000) 100000)))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
