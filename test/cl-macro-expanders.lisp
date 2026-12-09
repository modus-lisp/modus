;;;; test/cl-macro-expanders.lisp — every standard CL macro has a macro function that expands
;;;; Run: ./modus --load test/cl-macro-expanders.lisp   (and sbcl --script, for parity)
;;;; Prints one line per check and ALL PASS or N FAILED last.
;;;;
;;;; Seventeen CL macros are compiled by Modus's compiler straight from the form (LOOP,
;;;; HANDLER-CASE, WITH-OPEN-FILE, PROG ...).  Their MACRO-FUNCTION used to be a stand-in that
;;;; always signalled PROGRAM-ERROR, and MACROEXPAND-1 left their forms unexpanded.  A program
;;;; that runs macros through their macro functions -- TI Explorer's interpreter, under cortez
;;;; -- could not use them.  Each check here: the macro function, called as CLHS says (FORM
;;;; ENV), returns an expansion; evaluating that expansion gives what evaluating the form gives.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun expand-by-function (form target)
  "FORM with every call of macro TARGET in it replaced by what TARGET's macro function returns."
  (cond ((atom form) form)
        ((eq (car form) 'quote) form)
        ((eq (car form) target)
         (expand-by-function (funcall (macro-function target) form nil) target))
        (t (cons (expand-by-function (car form) target)       ; CDR too: a dotted list
                 (expand-by-function (cdr form) target)))))

(defun macros-named (name)
  "The CL macros whose names are words of NAME."
  (let ((out nil) (start 0))
    (loop for i from 0 to (length name)
          do (when (or (= i (length name)) (member (char name i) '(#\Space #\,)))
               (let ((sym (find-symbol (string-upcase (subseq name start i)) "COMMON-LISP")))
                 (when (and sym (macro-function sym)) (pushnew sym out)))
               (setq start (1+ i))))
    out))

(defun same-as-eval (name form &optional (test #'equal))
  "Every call in FORM of the macro NAME starts with is expanded by its macro function, and the
   result evaluates to FORM's values."
  (let ((want (multiple-value-list (eval form)))
        (got (handler-case
                 (let ((x (reduce #'expand-by-function (macros-named name) :initial-value form)))
                   (if (equal x form)
                       (list :unexpanded)
                       (multiple-value-list (eval x))))
               (error (e) (list :error (type-of e) (princ-to-string e))))))
    (unless (funcall test want got)
      (format t "~&        want ~s~%        got  ~s~%" want got))
    (check name (funcall test want got))))

(same-as-eval "LOOP collect" '(loop for x in '(1 2 3) collect (* x x)))
(same-as-eval "LOOP named, finally, hash keys"
              '(let ((h (make-hash-table)))
                 (setf (gethash 1 h) :a)
                 (loop named outer
                       for k being the hash-keys of h using (hash-value v)
                       collect (list k v) into acc
                       finally (return-from outer acc))))
(same-as-eval "LOOP that finishes early"
              '(loop for x in '(1 2 3) collect x when (= x 2) do (loop-finish)))
(same-as-eval "MULTIPLE-VALUE-BIND" '(multiple-value-bind (a b c) (values 1 2) (list a b c)))
(same-as-eval "MULTIPLE-VALUE-BIND, no variables" '(multiple-value-bind () (values 1 2) :ok))
(same-as-eval "MULTIPLE-VALUE-LIST" '(multiple-value-list (values 1 2 3)))
(same-as-eval "PROG" '(prog ((i 0) (acc nil))
                       top (when (= i 3) (return acc))
                           (push i acc) (incf i) (go top)))
(same-as-eval "PROG*" '(prog* ((a 1) (b (+ a 1))) (return (list a b))))
(check "STEP evaluates its form (compiled)" (equal (multiple-value-list (eval (quote (step (values 1 2))))) (list 1 2)))
(same-as-eval "STEP" '(step (values 1 2)))
(same-as-eval "FORMATTER"
              '(let ((f (formatter "~a-~a")))
                 (let ((tail nil))
                   (list (with-output-to-string (s) (setq tail (funcall f s 1 2 3))) tail))))
(same-as-eval "HANDLER-BIND"
              '(block b (handler-bind ((error (lambda (c) (return-from b (list :caught (type-of c))))))
                          (error "x"))))
(same-as-eval "HANDLER-CASE, a clause with a variable"
              '(handler-case (error "boom") (warning () :warning) (error (c) (princ-to-string c))))
(same-as-eval "HANDLER-CASE, no condition: the form's values" '(handler-case (values 1 2) (error () :no)))
(same-as-eval "HANDLER-CASE :NO-ERROR" '(handler-case (values 1 2) (error () :no) (:no-error (a b) (list a b))))
(same-as-eval "RESTART-CASE"
              '(restart-case (invoke-restart 'use-it 5 6)
                 (skip () :report "Skip it." :skip)
                 (use-it (a b) (list a b))))
(same-as-eval "RESTART-CASE report and test functions"
              '(restart-case
                   (let ((r (find-restart 'r1)))
                     (list (princ-to-string r) (null (find-restart 'r2))))
                 (r1 () :report (lambda (s) (write-string "Report one." s)) 1)
                 (r2 () :test (lambda (c) (declare (ignore c)) nil) 2)))
(same-as-eval "WITH-SIMPLE-RESTART"
              '(multiple-value-list
                (with-simple-restart (give-up "Give up on ~a." "it") (invoke-restart 'give-up))))
(same-as-eval "WITH-OUTPUT-TO-STRING" '(with-output-to-string (s) (write-string "ab" s) (princ 1 s)))
(same-as-eval "WITH-OUTPUT-TO-STRING onto a string"
              '(let ((str (make-array 2 :element-type 'character :adjustable t :fill-pointer 0)))
                 (list (with-output-to-string (s str) (write-string "xyz" s) :body) str)))
(same-as-eval "WITH-INPUT-FROM-STRING :start :index"
              '(let ((i nil))
                 (list (with-input-from-string (s "hello world" :start 6 :index i) (read s)) i)))
(let ((path (format nil "/tmp/cl-macro-expanders-~d.txt" (random 1000000))))
  (same-as-eval "WITH-OPEN-FILE and WITH-OPEN-STREAM"
                `(progn
                   (with-open-file (o ,path :direction :output :if-exists :supersede)
                     (write-line "line one" o))
                   (prog1 (list (with-open-stream (i (open ,path)) (read-line i))
                                (with-open-file (i ,path) (read-line i)))
                     (delete-file ,path)))))
(same-as-eval "DEFVAR" '(progn (defvar *cme-v* 1) (defvar *cme-v* 2) *cme-v*))
(same-as-eval "DEFVAR binds dynamically"
              '(progn (defvar *cme-d* 1)
                      (flet ((r () *cme-d*)) (let ((*cme-d* 2)) (r)))))
(same-as-eval "DEFSTRUCT"
              '(progn (defstruct cme-point x (y 7)) (cme-point-y (make-cme-point :x 1))))

(same-as-eval "DEFUN closing over a LET"
              '(progn (let ((n 10)) (defun cme-add (x) "Adds N." (declare (fixnum x)) (+ x n)))
                      (cme-add 1)))
(same-as-eval "DEFUN with RETURN-FROM; DEFUN of a (SETF F) name"
              '(progn (defun cme-first-even (l) (dolist (x l) (when (evenp x) (return-from cme-first-even x))))
                      (defun (setf cme-slot) (v c) (setf (car c) v))
                      (let ((c (list 1))) (setf (cme-slot c) 5) (list (cme-first-even '(1 3 4 5)) c))))
(same-as-eval "DEFMACRO with &WHOLE, &ENVIRONMENT, &BODY"
              '(progn (defmacro cme-twice (&whole w &environment e x &body body)
                        (declare (ignore e))
                        (if (null body) (return-from cme-twice `(list ,x ,x)) `(list ,x ',(car w) ,@body)))
                      (list (cme-twice 1) (cme-twice 2 3))))

(check "special operators have no macro function: FLET, LABELS, UNWIND-PROTECT"
       (notany #'macro-function '(flet labels unwind-protect)))

(check "no CL macro's function refuses a well-formed call by its shape alone"
       (let ((bad nil))
         (dolist (f '((defun cme-x () 1) (defmacro cme-y () 1) (loop (return 1))
                      (handler-case 1) (prog () (return 1)) (with-output-to-string (s))
                      (multiple-value-list 1) (step 1) (formatter "x")))
           (handler-case (funcall (macro-function (car f)) f nil)
             (program-error () (push (car f) bad))))
         (when bad (format t "~&        refused: ~s~%" bad))
         (null bad)))

(check "MACROEXPAND-1 expands them, second value T"
       (every (lambda (f) (multiple-value-bind (x p) (macroexpand-1 f) (and p (not (equal x f)))))
              '((loop for x in l collect x) (handler-case (f) (error () 1))
                (multiple-value-bind (a) (f) a) (prog () (return 1))
                (with-output-to-string (s) (f s)))))

(check "malformed LOOP still signals PROGRAM-ERROR"
       (handler-case (progn (macroexpand '(loop for)) nil) (program-error () t)))

(check "malformed HANDLER-CASE and MULTIPLE-VALUE-BIND signal an error"
       (every (lambda (f) (handler-case (progn (macroexpand-1 f) nil) (error () t)))
              '((handler-case) (multiple-value-bind))))

(check "MACRO-FUNCTION returns the same function each time"
       (eq (macro-function 'loop) (macro-function 'loop)))

(check "a copied macro function expands (cortez seats CL's LOOP on TI's LOOP so)"
       (progn
         (setf (macro-function 'cme-loop) (macro-function 'loop))
         (equal (eval '(cme-loop for x in '(1 2) collect (+ x 10))) '(11 12))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
