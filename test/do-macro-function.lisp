;;;; DO and DO* as their macro functions expand them -- the path an interpreter that
;;;; expands macros itself takes -- against the forms compiled.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun expand-all (form)
  "FORM with every DO and DO* in it expanded by its macro function."
  (cond ((atom form) form)
        ((and (member (car form) '(do do*)) (macro-function (car form)))
         (expand-all (funcall (macro-function (car form)) form nil)))
        ((eq (car form) 'quote) form)
        (t (cons (expand-all (car form)) (expand-all (cdr form))))))

(defmacro same (name form)
  `(let ((want (eval ',form)) (got (eval (expand-all ',form))))
     (check ,name (equal want got))
     (unless (equal want got) (format t "~&        want ~s~%        got  ~s~%" want got))))

(same "DO steps in parallel: a swap"
      (do ((a 1 b) (b 2 a) (n 0 (1+ n))) ((= n 1) (list a b))))
(same "DO steps in parallel: a step form sees the old value"
      (do ((x 1 (1+ x)) (y 10 x)) ((> x 2) (list x y))))
(same "DO binds in parallel: an init form sees the outer binding"
      (let ((x 5)) (do ((x 1 (1+ x)) (y x y)) ((> x 2) (list x y)))))
(same "DO* binds and steps sequentially"
      (let ((x 5)) (do* ((x 1 (1+ x)) (y x x)) ((> x 2) (list x y)))))
(same "a (var init) with no step form keeps what the body set"
      (do ((i 0 (1+ i)) (acc nil)) ((= i 3) acc) (setq acc (cons i acc))))
(same "a literal-NIL step form assigns NIL each time"
      (do ((i 0 (1+ i)) (x 7 nil) (seen nil)) ((= i 2) (list x seen)) (push x seen)))
(same "the body is a TAGBODY: GO works in it"
      (do ((i 0 (1+ i)) (out nil)) ((= i 4) (nreverse out))
        (when (oddp i) (go skip))
        (push i out)
        skip))
(same "RETURN leaves the DO; no result forms gives NIL"
      (list (do ((i 0 (1+ i))) ((> i 100)) (when (= i 3) (return :early)))
            (do ((i 0 (1+ i))) ((= i 2)))))
(same "several result forms: the last one's value"
      (do ((i 0 (1+ i))) ((= i 2) :first :last)))
(same "leading declarations"
      (do ((i 0 (1+ i)) (s 0 (+ s i))) ((= i 4) s) (declare (fixnum i s))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
