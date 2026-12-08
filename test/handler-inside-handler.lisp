;;;; test/handler-inside-handler.lisp — handlers established inside a handler come first
;;;; Run: ./modus --load test/handler-inside-handler.lisp   (and sbcl --script, for parity)
;;;; Prints one line per check and ALL PASS or N FAILED last.
;;;;
;;;; CLHS 9.1.4.1: while a handler runs, the handlers already considered for its condition are
;;;; inhibited.  Modus hid them by skipping the first N frames of the handler stack -- counted
;;;; from the top at the NEXT signal, where a handler the body itself establishes is the top.
;;;; So inside a handler an IGNORE-ERRORS (or HANDLER-CASE) was the frame skipped, and outer
;;;; HANDLER-BIND handlers ran first; one that took the condition stole it.  cortez's resolver
;;;; took an error HOST-LAMBDA-LIST's IGNORE-ERRORS was there to catch, and gave up loading TI's
;;;; ucl/window.lisp.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *log* nil)
;; Conditions of the test's own, not WARNING: LOAD (and SBCL's --script) muffle signalled
;; warnings from a handler outside the test, which would answer these checks instead.
(define-condition hih-signal (condition) ())
(define-condition hih-other (condition) ())
(defun inner () (ignore-errors (error "x")) :inner-returned)

(defmacro inside-a-handler (&body body)
  "BODY run inside a HIH-SIGNAL handler, its value returned."
  `(block hh
     (handler-bind ((hih-signal (lambda (w) w (return-from hh (progn ,@body)))))
       (signal 'hih-signal))))

(check "outside a handler: IGNORE-ERRORS shadows an outer HANDLER-BIND"
       (progn (setq *log* nil)
              (handler-bind ((error (lambda (c) c (push :outer *log*)))) (inner))
              (null *log*)))

(check "inside a handler: an outer HANDLER-BIND the body made is shadowed by IGNORE-ERRORS"
       (progn (setq *log* nil)
              (inside-a-handler (handler-bind ((error (lambda (c) c (push :outer *log*)))) (inner)))
              (null *log*)))

(check "inside a handler: one outside the signal is shadowed too"
       (progn (setq *log* nil)
              (handler-bind ((error (lambda (c) c (push :outermost *log*))))
                (inside-a-handler (inner)))
              (null *log*)))

(check "an outer handler that takes the condition does not steal it from IGNORE-ERRORS"
       (eq (block steal
             (handler-bind ((error (lambda (c) c (return-from steal :stolen))))
               (inside-a-handler (inner))))
           :inner-returned))

(check "the same with HANDLER-CASE"
       (eq (inside-a-handler
             (handler-bind ((error (lambda (c) c (push :outer *log*))))
               (handler-case (error "y") (error () :caught))))
           :caught))

(check "a handler's own HANDLER-BIND sees a signal from its body"
       (eq (inside-a-handler
             (block b (handler-bind ((error (lambda (c) c (return-from b :seen))))
                        (error "z"))))
           :seen))

(check "the running handler is inhibited: re-signalling does not reach it again"
       (let ((n 0))
         (block b
           (handler-bind ((hih-signal (lambda (w) w
                                        (incf n)
                                        (when (> n 3) (return-from b nil))
                                        (signal 'hih-signal))))
             (signal 'hih-signal)))
         (= n 1)))

(check "a handler below the running one still sees what inner ones decline"
       (eq (block b
             (handler-bind ((error (lambda (c) c (return-from b :below))))
               (inside-a-handler
                 (handler-bind ((error (lambda (c) c nil)))    ; declines
                   (error "w")))))
           :below))

(check "nested: a handler inside a handler inside a handler"
       (eq (block b
             (handler-bind ((error (lambda (c) c (return-from b :stolen))))
               (inside-a-handler
                 (block h2
                   (handler-bind ((hih-other (lambda (w) w (return-from h2 (inner)))))
                     (signal 'hih-other))))))
           :inner-returned))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
