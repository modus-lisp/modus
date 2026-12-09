;;;; test/reader-token-kinds.lisp — what a token reads as: integers, floats and
;;;; ratios in every spelling that starts with a digit, sign or dot; symbols that
;;;; look nearly numeric; letters as digits above base ten; each readtable case;
;;;; escapes; and #: names.
;;;; Run: ./modus --load test/reader-token-kinds.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun rd (s &optional (base 10) (case :upcase))
  (let ((*read-base* base) (*readtable* (copy-readtable nil)) (*package* (find-package :cl-user)))
    (setf (readtable-case *readtable*) case)
    (read-from-string s)))

(check "integers: 42 -7 +7 10."
       (equal (mapcar #'rd '("42" "-7" "+7" "10.")) '(42 -7 7 10)))
(check "floats: 1.5 .5 -.5 +2.0 1e3 6.0d0"
       (equal (mapcar #'rd '("1.5" ".5" "-.5" "+2.0" "1e3" "6.0d0")) '(1.5 .5 -.5 2.0 1000.0 6.0d0)))
(check "ratios: 1/2 -3/4 +6/3"
       (equal (mapcar #'rd '("1/2" "-3/4" "+6/3")) (list 1/2 -3/4 2)))
(check "nearly numeric symbols: 1+ +x -- .x 1a"
       (every #'symbolp (mapcar #'rd '("1+" "+x" "--" ".x" "1a"))))
(check "...named as written, upcased"
       (equal (mapcar (lambda (s) (symbol-name (rd s))) '("1+" "+x" "--" ".x" "1a"))
              '("1+" "+X" "--" ".X" "1A")))
(check "ordinary symbols"
       (equal (mapcar (lambda (s) (symbol-name (rd s))) '("foo" "Bar" "x1" "*v*" "a/b"))
              '("FOO" "BAR" "X1" "*V*" "A/B")))
(check "base 16: letters are digits (ff, a, -b, 1f)"
       (equal (mapcar (lambda (s) (rd s 16)) '("ff" "a" "-b" "1f")) '(255 10 -11 31)))
(check "base 16: a word with no digit letters is a symbol"
       (equal (symbol-name (rd "zap" 16)) "ZAP"))
(check "base 8: 17 is fifteen, 8. is decimal eight, 19 is a symbol"
       (and (eql (rd "17" 8) 15) (eql (rd "8." 8) 8) (symbolp (rd "19" 8))))
(check ":DOWNCASE readtable"
       (equal (symbol-name (rd "FooBAR" 10 :downcase)) "foobar"))
(check ":PRESERVE readtable"
       (equal (symbol-name (rd "FooBAR" 10 :preserve)) "FooBAR"))
(check ":INVERT readtable: one case inverts, mixed is kept"
       (equal (list (symbol-name (rd "foo" 10 :invert)) (symbol-name (rd "FOO" 10 :invert)) (symbol-name (rd "Foo" 10 :invert)))
              '("FOO" "foo" "Foo")))
(check "escapes keep their case and make a symbol"
       (equal (list (symbol-name (rd "|abc|")) (symbol-name (rd "a\\bc")) (symbolp (rd "\\1")) (symbol-name (rd "\\1")))
              '("abc" "AbC" t "1")))
(check "#: names are uninterned and cased"
       (let ((s (rd "#:hello")))
         (and (null (symbol-package s)) (equal (symbol-name s) "HELLO"))))
(check "a list of mixed tokens"
       (equal (rd "(a 1 b 2.5 c 3/4 -d)") (list 'a 1 'b 2.5 'c 3/4 (intern "-D" :cl-user))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
