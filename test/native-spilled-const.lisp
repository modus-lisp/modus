;;;; native-spilled-const.lisp — a constant loaded into a spilled register leaves VR alone.
;;;;
;;;;   ./modus --script test/native-spilled-const.lisp      Prints PASS or FAIL last.
;;;;
;;;; The i386 native tier (jit-i386-native %N386-EMIT-LI-CONST) loaded a constant bound for a
;;;; stack-spilled register through EAX, which is VR: in a function with enough live registers
;;;; -- a self tail call made into a loop -- (setq *u* 7) stored *U*'s cell into itself.
;;;; RETURN-FROM / GO out of a local function sets the catch globals the same way, so the exit
;;;; matched no frame and unwound the program ("longjmp with no handler armed", exit 71).

(defvar *fail* 0)

(defun chk (name got want)
  (if (equal got want)
      (format t "  ok   ~A = ~S~%" name got)
      (progn (setq *fail* (+ *fail* 1))
             (format t "  FAIL ~A: got ~S want ~S~%" name got want))))

(defvar *u* 0)
(defvar *v* 0)
(defun set-in-loop (y)
  (cond ((symbolp y) (setq *u* 7) (setq *v* (list y)) (car (list 1)))
        ((consp y) (set-in-loop (car y)))
        (t 1)))
(chk "SETQ of globals in a self-recursive function" (list (set-in-loop '((b))) *u* *v*) '(1 7 (b)))
(defun set-then-exit (y)
  (cond ((symbolp y) (setq *u* 9) (throw 'out y))
        ((consp y) (set-then-exit (car y)))
        (t 1)))
(chk "SETQ, then THROW" (list (catch 'out (set-then-exit '(b))) *u*) '(b 9))

(defun walk-ret (x)
  (labels ((w (y)
             (cond ((symbolp y) (return-from walk-ret (list :found y)))
                   ((consp y) (w (car y)) (w (cdr y)))
                   ((vectorp y) (map nil #'w y)))))
    (w x)
    :none))
(chk "direct call, #' in another arm" (walk-ret 'b) '(:found b))
(chk "through the self call" (walk-ret '(1 (2 b))) '(:found b))
(chk "through the #' copy" (walk-ret (vector 1 (list 2 'b))) '(:found b))

(defun walk-block (x)
  (list :after
        (block q
          (labels ((w (y)
                     (cond ((symbolp y) (return-from q y))
                           ((consp y) (w (car y)))
                           ((vectorp y) (map nil #'w y)))))
            (w x)
            :none))))
(chk "a named BLOCK" (walk-block 'b) '(:after b))
(chk "a named BLOCK, through #'" (walk-block (vector 1 'b)) '(:after b))

(defun walk-cleanup (x)
  (let ((log nil))
    (list (block q
            (labels ((w (y)
                       (cond ((symbolp y) (return-from q y))
                             ((consp y) (w (car y)))
                             ((vectorp y) (map nil #'w y)))))
              (handler-case (w x) (error () :swallowed))
              :none))
          (progn (push :done log) log))))
(chk "past a HANDLER-CASE" (walk-cleanup (vector 1 'b)) '(b (:done)))

(defun walk-go (x)
  (let ((n 0))
    (tagbody
       (labels ((w (y)
                  (cond ((symbolp y) (go out))
                        ((consp y) (w (car y)))
                        ((vectorp y) (map nil #'w y)))))
         (w x))
       (setq n 100)
     out
       (setq n (+ n 1)))
    n))
(chk "GO" (walk-go 'b) 1)
(chk "GO through #'" (walk-go (vector 1 'b)) 1)

(format t "~A~%" (if (eql *fail* 0) "PASS" "FAIL"))
