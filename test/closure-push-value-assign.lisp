;;;; closure-push-value-assign.lisp — an assignment inside PUSH's (or PUSHNEW's) value
;;;; form, in a closure, reaches the variable it assigns.
;;;;
;;;;   ./modus --script test/closure-push-value-assign.lisp
;;;;
;;;; COLLECT-SETQ-VARS-IN-BODY scanned (cddr form) of INCF / DECF / PUSH / POP / PUSHNEW:
;;;; INCF's delta, but PUSH's place.  PUSH's value form went unscanned, so in
;;;; (push (pop olds) batch) inside a LAMBDA, OLDS was captured by value: each call popped
;;;; its own copy and the outer OLDS never shrank (fs-ext4's inode renumbering ran on
;;;; until the filesystem had no free inodes).

(defvar *fail* 0)
(defun chk (name got want)
  (if (equal got want)
      (format t "  ok   ~A = ~S~%" name got)
      (progn (setq *fail* (+ *fail* 1)) (format t "  FAIL ~A: got ~S want ~S~%" name got want))))
(defun run-it (fn) (funcall fn))

(defun pop-into-batches (olds)          ; fs-ext4's shape
  (let ((done 0) (rounds 0))
    (loop while (and olds (< rounds 20))
          do (run-it (lambda ()
                       (let ((batch nil))
                         (loop while (and olds (< (length batch) 2)) do (push (pop olds) batch))
                         (incf done (length batch)))))
             (incf rounds))
    (list done rounds olds)))
(defun push-incf () (let ((l 1)) (run-it (lambda () (let ((b nil)) (push (incf l) b)))) l))
(defun push-setq () (let ((l 1)) (run-it (lambda () (let ((b nil)) (push (setq l 2) b)))) l))
(defun pushnew-pop () (let ((l (list 1 2))) (run-it (lambda () (let ((b nil)) (pushnew (pop l) b)))) l))
(defun pushnew-key () (let ((n 0))
                        (run-it (lambda () (let ((b (list 5)))
                                             (pushnew 5 b :test (progn (incf n) #'eql)))))
                        n))
(defun push-flet () (let ((l (list 1 2 3)) (out nil))
                      (flet ((take () (push (pop l) out))) (take) (take))
                      (list l out)))

(chk "PUSH (POP OLDS) in a LAMBDA, in batches" (pop-into-batches (list 1 2 3 4 5 6 7)) '(7 4 nil))
(chk "PUSH (INCF L)" (push-incf) 2)
(chk "PUSH (SETQ L 2)" (push-setq) 2)
(chk "PUSHNEW (POP L)" (pushnew-pop) '(2))
(chk "PUSHNEW's :TEST form" (pushnew-key) 1)
(chk "PUSH (POP L) in an FLET" (push-flet) '((3) (2 1)))
(format t "~:[FAIL ~d~;ok~*~]~%" (zerop *fail*) *fail*)
