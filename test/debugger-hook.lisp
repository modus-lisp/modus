;;;; debugger-hook.lisp -- an ERROR nobody handles calls *DEBUGGER-HOOK*, as SBCL's does.
;;;;
;;;;   ./modus --script test/debugger-hook.lisp
;;;;   sbcl --script test/debugger-hook.lisp          (the reference)
;;;;
;;;; A debugger such as swank's (SLIME's, Lem's micros) is a *DEBUGGER-HOOK*: it is called
;;;; with the stack and the restarts intact when an error goes unhandled, and leaves by a
;;;; restart.  Modus has no debugger, so an unhandled ERROR longjmped straight to the
;;;; nearest HANDLER-CASE -- LOAD's, a thread's -- and never called the hook.  Now ERROR,
;;;; CERROR and the runtime's own errors (a TYPE-ERROR from CAR) call the hooks first, but
;;;; only where the error would reach the user's last resort: never for one a HANDLER-CASE
;;;; or IGNORE-ERRORS takes, nor for one the image catches inside itself (a probe).

;; SBCL's --script installs a quit-on-error SB-EXT:*INVOKE-DEBUGGER-HOOK*, which runs first
#+sbcl (setf sb-ext:*invoke-debugger-hook* nil)

(defvar *dh-fail* 0)
(defvar *dh-calls* nil "Conditions the hook saw, newest first.")

(defun dh-check (name got want)
  (if (equal got want)
      (format t "~&ok   ~a~%" name)
      (progn (incf *dh-fail*) (format t "~&FAIL ~a: ~s, want ~s~%" name got want))))

(defun dh-hook-escape (c hook)
  "A debugger that records C and leaves through the innermost restart named DH-OUT."
  (declare (ignore hook))
  (push (princ-to-string c) *dh-calls*)
  (invoke-restart 'dh-out :escaped))

(defmacro with-hook ((&optional (hook ''dh-hook-escape)) &body body)
  `(let ((*dh-calls* nil) (*debugger-hook* ,hook))
     (list (restart-case (progn ,@body) (dh-out (v) v)) (reverse *dh-calls*))))

;; 1. unhandled: the hook runs, with the restarts of the signalling frame
(dh-check :unhandled (with-hook () (error "boom")) '(:escaped ("boom")))
;; 2. a HANDLER-CASE takes it: no hook
(dh-check :handler-case (with-hook () (handler-case (error "boom") (error () :caught))) '(:caught nil))
;; 3. IGNORE-ERRORS takes it: no hook
(dh-check :ignore-errors (with-hook () (ignore-errors (error "boom")) :done) '(:done nil))
;; 4. a HANDLER-BIND that declines: the hook still runs, after it
(dh-check :declined
          (let ((seen nil))
            (append (with-hook () (handler-bind ((error (lambda (c) (declare (ignore c)) (push :hb seen))))
                                    (error "boom")))
                    (list seen)))
          '(:escaped ("boom") (:hb)))
;; 5. a SIGNAL nobody handles returns NIL: no hook
(dh-check :signal (with-hook () (signal "just a signal")) '(nil nil))
;; 6. the runtime's own error
(defun dh-car (x) (car x))
(dh-check :type-error (car (with-hook () (dh-car 5))) :escaped)
;; 7. CERROR: the hook can continue
(dh-check :cerror
          (with-hook ((lambda (c h) (declare (ignore h)) (push (princ-to-string c) *dh-calls*)
                        (invoke-restart 'continue)))
            (cerror "go on" "careful") :continued)
          '(:continued ("careful")))
;; 8. the hook is NIL while it runs, so an error inside it does not re-enter it
(dh-check :hook-unbound
          (with-hook ((lambda (c h) (declare (ignore c h)) (invoke-restart 'dh-out *debugger-hook*)))
            (error "boom"))
          '(nil nil))
;; 9. a hook that returns: the error goes on to the HANDLER-CASE outside
(dh-check :returns
          (let ((n 0))
            (list (handler-case (let ((*debugger-hook* (lambda (c h) (declare (ignore c h)) (incf n))))
                                  (restart-case (progn (error "boom") :not-here)
                                    (dh-out (v) v)))
                    (error () :outer))
                  n))
          ;; SBCL: the HANDLER-CASE is a handler, so the hook never runs
          '(:outer 0))
;; 10. the image catching an error inside itself, as a probe: no hook
(dh-check :internal-probes
          (with-hook ()
            (probe-file "/no/such/dir/file.lisp")
            (directory "/no/such/dir/*.lisp")
            (with-open-file (s "/no/such/dir/x" :if-does-not-exist nil) s)
            (format nil "~a ~s" (make-pathname :name "x") (list 1 "a" #\b))
            (read-from-string "(1 2 . 3)")
            (ignore-errors (parse-integer "zz"))
            :done)
          '(:done nil))
;; 11. a thread's error: its hook runs on that thread
(when (find-package "SB-THREAD")
  (dh-check :thread
            (let ((th (funcall (intern "MAKE-THREAD" "SB-THREAD")
                               (lambda ()
                                 (block dh-thread-body
                                   (let ((*debugger-hook* (lambda (c h) (declare (ignore h))
                                                            (return-from dh-thread-body (princ-to-string c)))))
                                     (error "in a thread")))))))
              (funcall (intern "JOIN-THREAD" "SB-THREAD") th))
            "in a thread"))

(format t "~&debugger-hook: ~d failure~:p~%" *dh-fail*)
(when (> *dh-fail* 0) (error "debugger-hook: ~D failure(s)" *dh-fail*))
