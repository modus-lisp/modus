;;; RETURN-FROM a function's own block out of an argument, with the arguments before it already
;;; pushed: they are popped first (compiler.lisp *LABEL-PUSH-DEPTHS*).  Where the epilogue finds
;;; the frame from the stack pointer (PowerPC) the function returned to an argument.
(let ((bad 0))
  (flet ((check (form arg want)
           (let ((got (handler-case (multiple-value-list (funcall (compile nil form) arg))
                        (error (c) (list :error (type-of c))))))
             (unless (equal got (list want))
               (incf bad) (format t "~S ~S: ~S, not ~S~%" form arg got want)))))
    (check '(lambda (b) (flet ((f () (list b (return-from f 5)))) (f))) 3 5)
    (check '(lambda (b) (flet ((f () (rem b (identity (return-from f 5))))) (list (f) b))) 3 '(5 3))
    (check '(lambda (b) (flet ((f () (rem b (if (> b 2) (return-from f 5) 2)))) (list (f) b))) 3 '(5 3))
    (check '(lambda (b) (flet ((f () (rem b (if (> b 2) (return-from f 5) 2)))) (list (f) b))) 1 '(1 1))
    (check '(lambda (b) (labels ((f (n) (list n b (if (= n 0) (return-from f b) (f (- n 1)))))) (f 2))) 7
           '(2 7 (1 7 7)))
    (check '(lambda (b) (flet ((f () (list 1 2 (block g (list b (return-from g 6))) (return-from f b)))) (list b (f)))) 4
           '(4 4))
    (check '(lambda (b) (flet ((f () (list b (unwind-protect (return-from f 8) (setq b 9))))) (list (f) b))) 4 '(8 9))
    (check '(lambda (b) (eval (list 'defun 'rfa-top '(x) '(list x (list 2 x (return-from rfa-top (+ x 1)))))) (rfa-top b)) 4 5))
  (format t "return-from-argument: ~A ~D~%" (if (zerop bad) "passed" "FAILED") bad)
  (finish-output)
  (unless (zerop bad) (sb-ext:exit :code 1)))
