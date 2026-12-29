;;;; unwind-protect-values.lisp -- EVERY VALUE OF THE PROTECTED FORM COMES THROUGH THE CLEANUP.
;;;;
;;;;   ./modus --script test/unwind-protect-values.lisp        (any image; no threads)
;;;;
;;;; UNWIND-PROTECT kept the first five values of its form across the cleanup and left the
;;;; others in their slots: a cleanup that returned as many values replaced them, and one that
;;;; collected garbage left them stale.  Each check runs compiled and interpreted.

(defvar *fail* 0)
(defvar *checks* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equal got want)
    (setq *fail* (+ *fail* 1))
    (format t "  FAIL ~a: got ~s want ~s~%" name got want)))
(defun lists (n) (loop for i below n collect (list i)))
(defun other-values () (values-list (loop for i from 100 below 121 collect i)))
(defvar *room*                          ; how many of these a collected heap takes
  #-modus 1
  #+modus (progn (sb-ext:gc)
                 (let ((e (modus-int::%gc-epoch)) (n 0))
                   (loop until (> (modus-int::%gc-epoch) e)
                         do (make-array 1048576 :element-type '(unsigned-byte 8)) (setq n (+ n 1)))
                   n)))
(defun collect-and-reuse ()
  (dotimes (i (+ *room* 2)) (make-array 1048576 :element-type '(unsigned-byte 8)))
  (let ((l nil)) (dotimes (i 200000 (length l)) (push (list :other i) l))))
(defun values-of (form) (funcall (compile nil `(lambda () (multiple-value-list ,form)))))

(defvar *zero* 0)
(defun all-checks (collect)
  ;; a form with one value does not come back with those of a call inside it
  (dolist (form '((progn (other-values) 0) (let ((x (other-values))) x) (car (list (other-values)))
                  (list (other-values)) (if (other-values) 5 6)))
    (let ((want (if (eq (car form) 'list) '((100)) (list (case (car form) (progn 0) (if 5) (t 100))))))
      (chk (list :one-value form) (values-of `(unwind-protect ,form (list 1))) want)
      (chk (list :one-value-more form) (values-of `(unwind-protect ,form (other-values))) want)))
  (dolist (n '(0 1 2 4 5 6 7 10 19 20 21))
    (let ((want (lists n)) (lits (loop for i below n collect `(list ,i))))
      (dolist (body (list `(values-list (lists ,n)) `(values ,@lits)))
        (chk (list (car body) n :other-values) (values-of `(unwind-protect ,body (other-values))) want)
        (chk (list (car body) n :no-values) (values-of `(unwind-protect ,body (values))) want)
        (chk (list (car body) n :nested)
             (values-of `(unwind-protect (unwind-protect ,body (other-values)) (other-values))) want)
        (chk (list (car body) n :in-a-call)
             (values-of `(list 1 (multiple-value-list (unwind-protect ,body (other-values))) 2))
             (list (list 1 want 2)))
        ;; with fewer and fewer temporary registers left (x64 keeps the sixth on in the stack)
        (dolist (d '(2 4 5 6 7))
          (let ((form `(multiple-value-list (unwind-protect ,body (other-values)))))
            (dotimes (i d) (setq form `(cons ,form (+ *zero* ,i))))
            (chk (list (car body) n :nested-calls d) (let ((v (car (values-of form)))) (dotimes (i d) (setq v (car v))) v) want)))
        ;; RETURN-FROM a local function by its own name, past a cleanup
        (chk (list (car body) n :own-name)
             (values-of `(flet ((f () (unwind-protect (return-from f ,body) (other-values))))
                           (declare (notinline f)) (f)))
             want)
        ;; the image's own code: HANDLER-BIND calls the body inside an UNWIND-PROTECT
        (chk (list (car body) n :handler-bind)
             (values-of `(handler-bind ((error (lambda (c) c))) ,body)) want)
        (when (and collect (member n '(5 6 21)))
          (chk (list (car body) n :collection) (values-of `(unwind-protect ,body (collect-and-reuse))) want))))))
(all-checks t)
(format t "compiled: ~d checks, ~d failed~%" *checks* *fail*)
#+modus (progn (setq modus-int::*use-jit* nil) (all-checks nil))
(format t "and interpreted: ~d checks, ~d failed~%" *checks* *fail*)
(format t "unwind-protect-values: ~a~%" (if (eql *fail* 0) "PASS" "FAIL"))
(sb-ext:exit :code (if (eql *fail* 0) 0 1))
