;;;; test/uwp-cleanup-state.lisp -- an UNWIND-PROTECT cleanup that signals and
;;;; handles an error of its own (or does its own CATCH/THROW) must not change
;;;; what the exit in flight delivers: the enclosing HANDLER-CASE gets the
;;;; original condition, the enclosing CATCH the original values.
;;;;   modus --script test/uwp-cleanup-state.lisp   => UWP-CLEANUP-STATE PASS
;;;; The in-flight state lives in globals (*CURRENT-CONDITION*, the *CATCH-*
;;;; words); the cleanup's own handler-case overwrote them, so case 1 gave "b"
;;;; and case 6 died ("MVM LONGJMP ... with no active handler-case").  Every
;;;; expected value is SBCL's.
(defvar *fails* 0)
(defvar *x* nil)
(defun check (name got want)
  (if (equal got want)
      (format t "ok   ~A~%" name)
      (progn (setq *fails* (+ *fails* 1)) (format t "FAIL ~A: ~S, want ~S~%" name got want))))

(check "1 ignore-errors in the cleanup"
       (handler-case (unwind-protect (error "a") (ignore-errors (error "b")))
         (error (e) (princ-to-string e)))
       "a")
(check "2 handler-case in the cleanup"
       (handler-case (unwind-protect (error "a") (handler-case (error "b") (error () :inner)))
         (error (e) (princ-to-string e)))
       "a")
(check "3 handler-bind outside"
       (block out
         (handler-bind ((error (lambda (e) (return-from out (princ-to-string e)))))
           (unwind-protect (error "a") (ignore-errors (error "b")))))
       "a")
(check "4 the rest of the cleanup still runs"
       (handler-case (unwind-protect (error "a") (ignore-errors (error "b")) (setq *x* :after))
         (error (e) (list (princ-to-string e) *x*)))
       '("a" :after))
(check "5 a throw through it"
       (catch 'tg (unwind-protect (throw 'tg :thrown) (ignore-errors (error "b"))))
       :thrown)
(check "6 a throw through a cleanup with its own catch/throw"
       (catch 'tg (unwind-protect (throw 'tg :outer) (catch 'other (throw 'other :x))))
       :outer)
(check "7 all the values thrown"
       (multiple-value-list
        (catch 'tg (unwind-protect (throw 'tg (values 1 2 3)) (ignore-errors (error "b")))))
       '(1 2 3))
(defun uwp-f () (unwind-protect (error "a") (ignore-errors (error "b"))))
(check "8 compiled in a DEFUN" (handler-case (uwp-f) (error (e) (princ-to-string e))) "a")
(check "9 an unhandled cleanup error replaces it (as in SBCL)"
       (handler-case (unwind-protect (error "a") (error "c")) (error (e) (princ-to-string e)))
       "c")
(check "10 a RETURN-FROM through it"
       (block b (unwind-protect (return-from b :ret) (ignore-errors (error "x"))))
       :ret)

;; and once the hot-function JIT has made UWP-F native
(dotimes (i 200) (handler-case (uwp-f) (error () nil)))
(check "11 native after the hot JIT" (handler-case (uwp-f) (error (e) (princ-to-string e))) "a")

(if (zerop *fails*)
    (format t "UWP-CLEANUP-STATE PASS~%")
    (progn (format t "UWP-CLEANUP-STATE FAIL (~D)~%" *fails*) (sb-ext:exit :code 1)))
