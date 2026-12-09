;;;; image-handler-case.lisp — THE IMAGE'S OWN HANDLER-CASES, SEEN FROM USER CODE.
;;;;
;;;;   ./modus --script test/image-handler-case.lisp
;;;;   qemu-riscv64-static modus-riscv64-cli --script test/image-handler-case.lisp
;;;;   sbcl --script test/image-handler-case.lisp        (the reference)
;;;;
;;;; 1. A HANDLER-CASE inside the image is a handler like any other: an error
;;;;    it catches is never offered to a HANDLER-BIND outside it (CLHS 9.1.4.1,
;;;;    the most recent handler first).  On main 121d6f3b image HANDLER-CASEs
;;;;    pushed no barrier, so the user's handler ran first.  MODUS-INT::SAFE,
;;;;    (handler-case (apply fn args) (error () nil)), stands for them; SBCL
;;;;    runs the same checks with its own HANDLER-CASE.
;;;; 2. Where the image catches the user's own errors only as a fallback
;;;;    (LOAD's last resort), the user's handler sees them first, and its
;;;;    RETURN-FROM / THROW / GO arrives.  On 121d6f3b the exit was taken for
;;;;    the condition by the frame in between: the form returned NIL, and
;;;;    *CATCH-ACTIVE* stayed set, so every later error escaped every handler.

(defvar *checks* 0)
(defvar *fail* 0)
(defvar *safe* (and (find-package "MODUS-INT") (find-symbol "SAFE" "MODUS-INT")))
(defun active ()
  (let ((s (and (find-package "MODUS-INT") (find-symbol "*CATCH-ACTIVE*" "MODUS-INT"))))
    (and s (boundp s) (symbol-value s))))

(defun chk (name got want)
  (incf *checks*)
  (let ((ok (and (equal got want) (not (active)))))
    (unless ok (incf *fail*))
    (format t "~:[FAIL~;ok  ~] ~A: ~S~@[ (throw left in flight)~]~%"
            ok name got (active))))

(defun signal-inside-image ()
  (if *safe*
      (funcall *safe* (lambda () (error "inner")))
      (handler-case (error "inner") (error () nil))))

;;; 1. An image catch is a barrier.
(chk "the inner catch comes first (RETURN-FROM handler)"
     (block b (handler-bind ((error (lambda (c) (return-from b (list :outer (type-of c))))))
                (list :returned (signal-inside-image))))
     '(:returned nil))
(chk "the inner catch comes first (THROW handler)"
     (catch 'k (handler-bind ((error (lambda (c) (throw 'k (list :outer (type-of c))))))
                 (list :returned (signal-inside-image))))
     '(:returned nil))
(chk "the outer handler never ran"
     (let ((n 0))
       (handler-bind ((error (lambda (c) (declare (ignore c)) (incf n))))
         (signal-inside-image))
       n)
     0)

;;; 2. A fallback catch of the user's own error is not: LOAD's last resort.
(defun load-erring ()
  (load (make-string-input-stream "(error \"a form of the loaded file\")")))

(chk "RETURN-FROM out of LOAD"
     (block b (handler-bind ((error (lambda (c) (declare (ignore c)) (return-from b :outer))))
                (list :returned (load-erring))))
     :outer)
(chk "THROW out of LOAD"
     (catch 'k (handler-bind ((error (lambda (c) (declare (ignore c)) (throw 'k :outer))))
                 (list :returned (load-erring))))
     :outer)
(chk "GO out of LOAD"
     (let ((r :none))
       (tagbody (handler-bind ((error (lambda (c) (declare (ignore c)) (setq r :outer) (go out))))
                  (setq r (list :returned (load-erring))))
        out)
       r)
     :outer)
(chk "RETURN-FROM out of LOAD keeps every value"
     (multiple-value-list
      (block b (handler-bind ((error (lambda (c) (declare (ignore c)) (return-from b (values 1 2 3)))))
                 (load-erring))))
     '(1 2 3))

;;; Nothing is left behind.
(chk "IGNORE-ERRORS after them" (ignore-errors (error "z")) nil)
(chk "HANDLER-CASE after them" (handler-case (error "q") (error () :caught)) :caught)

(format t "~&~D checks, ~D failed~%" *checks* *fail*)
(format t "~A~%" (if (= *fail* 0) "IMAGE-HANDLER-CASE: PASS" "IMAGE-HANDLER-CASE: FAIL"))
