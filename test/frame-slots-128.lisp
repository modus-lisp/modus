;;;; frame-slots-128.lisp — a function whose frame has 121 to 128 slots keeps every local.
;;;;
;;;;   ./modus --script test/frame-slots-128.lisp      Prints PASS or FAIL last.
;;;;
;;;; 128 is also the number that stands for an unsized frame, and the AArch64 translator gave that
;;;; one 1024 bytes: slots 0..120.  The last slots of a function with 124..127 locals were the
;;;; frame record and the words below SP, so its pushes and calls wrote over them: a wrong sum,
;;;; or an error, with nothing said at compile time.

(defvar *fail* 0)

(defun one (x) x)
(defun six (a b c d e f) (+ a (* 2 b) (* 3 c) (* 4 d) (* 5 e) (* 6 f)))

(defun many (n)
  "A function of X with N locals, all live across calls that push arguments."
  (let ((vars (loop for i below n collect (intern (format nil "V~D" i)))))
    `(lambda (x)
       (let* (,@(loop for v in vars for i from 0 collect `(,v (one (+ x ,i)))) (s 0))
         ,@(loop for v in vars collect `(setq s (+ s (six 1 1 1 1 1 ,v))))
         s))))

(loop for n from 118 to 132
      do (let ((got (handler-case (funcall (compile nil (many n)) 1000) (error () :error)))
               (want (loop for i below n sum (+ 15 (* 6 (+ 1000 i))))))
           (unless (eql got want)
             (setq *fail* (+ *fail* 1))
             (format t "  FAIL ~D locals: got ~S want ~S~%" n got want))))
(format t "~A~%" (if (= *fail* 0) "PASS" "FAIL"))
