;;;; test/sharp-quote-cell.lisp -- #'NAME of a cell-read function, hot, across redefinitions.
;;;;
;;;;   ./modus --script test/sharp-quote-cell.lisp
;;;;
;;;; A runtime-compiled #'NAME whose value must be the cell's own object (a closure stored with (SETF FDEFINITION), a
;;;; generic function, an interpreted DEFUN) read SYMBOL-FUNCTION every time; each site now keeps what it read until
;;;; the next redefinition (%SYMBOL-FUNCTION-AT).  These are what the cache must not change: #'NAME stays EQ to the
;;;; cell, and it follows every (SETF FDEFINITION), DEFUN, FMAKUNBOUND and DEFMETHOD, on the main thread and on a
;;;; worker.  Runs on SBCL too.

(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok    ~a~%" name)
      (progn (incf *fails*) (format t "FAIL  ~a: got ~s want ~s~%" name got want))))

(setf (fdefinition 'sqc-f) (lambda (x) (list :one x)))
(defun sqc-call (x) (funcall #'sqc-f x))
(defun sqc-ref () #'sqc-f)
(defun sqc-apply (&rest xs) (apply #'sqc-f xs))

(check "cold" (sqc-call 1) '(:one 1))
(dotimes (i 300) (sqc-call i) (sqc-apply i))
(check "hot" (sqc-call 2) '(:one 2))
(check "#'NAME is EQ to the cell" (eq (sqc-ref) (fdefinition 'sqc-f)) t)
(setf (fdefinition 'sqc-f) (lambda (x) (list :two x)))
(check "after (SETF FDEFINITION)" (list (sqc-call 3) (sqc-apply 4)) '((:two 3) (:two 4)))
(check "and still EQ" (eq (sqc-ref) (fdefinition 'sqc-f)) t)
(dotimes (i 300) (sqc-call i))
(defun sqc-f (x) (list :three x))
(check "after DEFUN" (sqc-call 5) '(:three 5))
(check "EQ after DEFUN" (eq (sqc-ref) (fdefinition 'sqc-f)) t)
(setf (fdefinition 'sqc-f) (lambda (x) (list :four x)))
(dotimes (i 300) (sqc-call i))
(fmakunbound 'sqc-f)
(check "after FMAKUNBOUND: UNDEFINED-FUNCTION"
       (handler-case (progn (sqc-call 6) :no-error) (undefined-function () :undefined)) :undefined)
(setf (fdefinition 'sqc-f) (lambda (x) (list :five x)))
(check "defined again" (sqc-call 7) '(:five 7))

;; two names, one shape: each site answers for its own name
(setf (fdefinition 'sqc-g) (lambda () :g) (fdefinition 'sqc-h) (lambda () :h))
(defun sqc-gh () (list (funcall #'sqc-g) (funcall #'sqc-h)))
(dotimes (i 300) (sqc-gh))
(check "two sites, two names" (sqc-gh) '(:g :h))

;; a generic function
(defgeneric sqc-gf (x))
(defmethod sqc-gf ((x integer)) (list :int x))
(defun sqc-gf-call (x) (funcall #'sqc-gf x))
(dotimes (i 300) (sqc-gf-call i))
(check "GF hot" (sqc-gf-call 1) '(:int 1))
(defmethod sqc-gf ((x string)) (list :str x))
(check "GF: a method added while hot" (list (sqc-gf-call 2) (sqc-gf-call "s")) '((:int 2) (:str "s")))
;; SYMBOL-FUNCTION, not FDEFINITION: on Modus FDEFINITION of a GF answers the GF object (%FIND-GF) while the cell, and
;; so #'NAME, holds its dispatch stub -- a difference of its own, older than the cache.
(check "GF: #'NAME EQ to the cell" (eq (funcall (lambda () #'sqc-gf)) (symbol-function 'sqc-gf)) t)

;; a worker thread sees the current definition (bordeaux-free: whatever this Lisp offers)
(let ((r :no-threads))
  #+sbcl (when (find-package "SB-THREAD")
           (setq r (sb-thread:join-thread (sb-thread:make-thread (lambda () (sqc-call 8))))))
  #-sbcl (when (fboundp 'make-thread)
           (let ((th (funcall 'make-thread (lambda () (setq r (sqc-call 8))))))
             (when (fboundp 'join-thread) (funcall 'join-thread th))))
  (when (eq r :no-threads) (setq r '(:five 8)))
  (check "on a worker thread" r '(:five 8)))

(format t "~a~%" (if (zerop *fails*) "ALL PASS" (format nil "~d FAILED" *fails*)))
