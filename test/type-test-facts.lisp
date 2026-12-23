;;;; test/type-test-facts.lisp -- type predicates and array lengths in compiled code: every
;;;; predicate over every kind of object, T, NIL and immediates among them; and a variable
;;;; that changes after a test proved its type (translate-x64's %X64-NOTE-FACT must forget).
;;;; Run: ./modus --load test/type-test-facts.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defstruct ttf-s a b)
(defparameter *things*
  (list (list t :sym) (list nil :sym :list) (list 'foo :sym) (list :foo :sym)
        (list 0 :int) (list -1 :int) (list 9 :int) (list most-positive-fixnum :int) (list (expt 2 80) :int)
        (list 1.5d0 :float) (list 1.5f0 :float) (list 2/3 :ratio) (list #c(1 2) :complex)
        (list #\a :char) (list (code-char 0) :char) (list (list 1 2) :cons :list)
        (list "abc" :str :vec) (list "" :str :vec) (list (make-string 3 :initial-element (code-char 955)) :str :vec)
        (list (coerce "abc" 'base-string) :str :vec)
        (list (make-array 3 :element-type 'character :fill-pointer 2 :initial-element #\z) :str :vec)
        (list (vector 1 2 3) :vec) (list (vector) :vec) (list (make-array 5 :fill-pointer 2) :vec)
        (list (make-array '(2 3)) :arr) (list (make-array 4 :element-type '(unsigned-byte 8)) :vec)
        (list (make-array 4 :element-type 'double-float) :vec) (list (make-array 9 :element-type 'bit) :vec)
        (list (make-ttf-s) :struct) (list (make-hash-table) :hash) (list #'car :fn) (list (lambda (x) x) :fn)
        (list (find-package "CL") :pkg)))

(defmacro deftest-pred (name pred &rest kinds)
  `(progn
     ;; as a value, as a branch, negated, and after another test of the same variable
     (defun ,name (x)
       (list (if (,pred x) t nil) (not (not (,pred x))) (not (if (not (,pred x)) t nil))
             (if (stringp x) (if (,pred x) t nil) (if (,pred x) t nil))
             (if (symbolp x) (if (,pred x) t nil) (if (,pred x) t nil))
             (let ((y x)) (cond ((consp y) (if (,pred y) t nil)) ((arrayp y) (if (,pred y) t nil)) (t (if (,pred y) t nil))))))
     (dotimes (i 50) (,name "x"))
     (check (format nil "~(~a~) of ~d things" ',pred (length *things*))
            (every (lambda (e) (let ((want (if (intersection ',kinds (cdr e)) t nil)))
                                 (every (lambda (r) (eq r want)) (,name (car e)))))
                   *things*))))
(deftest-pred p-sym symbolp :sym)
(deftest-pred p-str stringp :str)
(deftest-pred p-arr arrayp :str :vec :arr)
(deftest-pred p-vec vectorp :str :vec)
(deftest-pred p-int integerp :int)
(deftest-pred p-num numberp :int :float :ratio :complex)
(deftest-pred p-flo floatp :float)
(deftest-pred p-con consp :cons)
(deftest-pred p-lis listp :list)
(deftest-pred p-chr characterp :char)
(deftest-pred p-fun functionp :fn)
(deftest-pred p-hsh hash-table-p :hash)
(deftest-pred p-pkg packagep :pkg)
(deftest-pred p-sct ttf-s-p :struct)

;; the variable changes under the test
(defun changed (x y) (if (stringp x) (progn (setq x y) (list (stringp x) (arrayp x) (symbolp x))) :no))
(defun looped (l) (let ((n 0) (x "s")) (dolist (e l n) (when (stringp x) (incf n)) (setq x e) (when (stringp x) (incf n (length x))))))
(defun joined (c x y) (let ((z (if c (if (simple-vector-p x) x (vector 1)) y))) (if (simple-vector-p z) (length z) (if (stringp z) (- (length z)) :other))))
(defun swapped (x y) (if (stringp x) (if (stringp y) (progn (rotatef x y) (list (length x) (length y))) (progn (rotatef x y) (list (stringp x) (length y)))) nil))
(defun across-call (x) (if (stringp x) (let ((v (make-array 1000))) (setf (aref v 0) x) (list (length x) (length v) (stringp x) (stringp (aref v 0)))) nil))
(dotimes (i 50) (changed "a" 1) (looped '(1 "b")) (joined t 1 2) (swapped "a" "b") (across-call "a"))
(check "a variable set to T, NIL, a fixnum, a cons after STRINGP proved it"
       (equal (list (changed "a" t) (changed "a" nil) (changed "a" 9) (changed "a" '(1)) (changed "a" #(1)) (changed "a" "b"))
              '((nil nil t) (nil nil t) (nil nil nil) (nil nil nil) (nil t nil) (t t nil))))
(check "a loop variable whose type changes each time round" (eql 8 (looped '(1 "bb" t "ccc" nil))))
(check "two paths meeting" (equal '(1 3 -2 :other :other)
                                  (list (joined t 5 5) (joined t #(1 2 3) 5) (joined nil 5 "ab") (joined nil 5 t) (joined nil 5 nil))))
(check "ROTATEF" (equal '((2 1) (nil 1) (nil 1)) (list (swapped "a" "bb") (swapped "a" t) (swapped "a" 9))))
(check "across an allocation" (equal '(3 1000 t t) (across-call "abc")))

;; wrong types still signal
(defun len (x) (length x))
(defun ref (v i) (declare (optimize (safety 3))) (aref v i))
(defun sref (v i) (declare (optimize (safety 3))) (svref v i))
(defun ch (v i) (declare (optimize (safety 3))) (char v i))
(dotimes (i 50) (len "a") (ref #(1) 0) (sref #(1) 0) (ch "a" 0))
(defun signals (f &rest a) (handler-case (progn (apply f a) nil) (error () t)))
(check "LENGTH of T, 9, a character, a function signals" (every (lambda (x) (signals #'len x)) (list t 9 #\a #'car)))
(check "AREF, SVREF, CHAR of T, NIL and 9 signal"
       (every (lambda (x) (and (signals #'ref x 0) (signals #'sref x 0) (signals #'ch x 0))) (list t nil 9)))
(check "and out of bounds" (and (signals #'ref #(1 2) 2) (signals #'sref #(1 2) -1) (signals #'ch "ab" 2) (signals #'ref "" 0)))
(check "lengths" (equal '(0 3 0 3 2 2 9) (mapcar #'len (list nil "abc" "" #(1 2 3) '(1 2) (make-array 5 :fill-pointer 2) (make-array 9 :element-type 'bit)))))

;; with collections moving the objects
(defun churn (n)
  (let ((ok t) (s (copy-seq "hello")) (v (vector 1 2 3)))
    (dotimes (i n ok)
      (let ((junk (make-array 200)))
        (if (stringp s) (progn (setf (aref junk 0) (copy-seq s)) (unless (and (eql 5 (length s)) (stringp (aref junk 0)) (eql 5 (length (aref junk 0)))) (setq ok nil))) (setq ok nil))
        (if (simple-vector-p v) (progn (setq v (copy-seq v)) (unless (eql 3 (length v)) (setq ok nil))) (setq ok nil))))))
(check "200,000 rounds of allocating between tests" (churn 200000))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
