;;;; test/reader-token-loop.lisp — the reader's token loop (%TOKEN-READ-LOOP, %RD-CHAR):
;;;; what ends a token, escapes, readtable changes, and the two streams it reads fastest.
;;;; Run: ./modus --load test/reader-token-loop.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun rd (s) (read-from-string s))
(defun names (s) (mapcar #'symbol-name (rd s)))

(check "plain tokens, upcased" (equal (names "(foo bar-baz q1)") '("FOO" "BAR-BAZ" "Q1")))
(check "a single escape keeps case and makes a constituent"
       (equal (names "(a\\b c\\ d e\\(f)") '("Ab" "C D" "E(F")))
(check "|...| mid-token keeps case and whitespace"
       (equal (names "(ab|Cd e|fg |x|y)") '("ABCd eFG" "xY")))
(check "a backslash inside |...|" (string= (symbol-name (rd "|a\\|b|")) "a|b"))
(check "a terminating macro ends a token: ( ) ' ; \" `"
       (equal (rd "(a(b)c'd\"e\"f;g
h)") '(a (b) c (quote d) "e" f h)))
(check "# inside a token is a constituent" (string= (symbol-name (rd "a#b")) "A#B"))
(check "numbers: integers, ratio, float, and potential numbers as symbols"
       (equal (rd "(12 -7 3/4 2.5 1+ +.)") (list 12 -7 3/4 2.5 (intern "1+") (intern "+."))))
(check "READ-FROM-STRING's position: a terminating whitespace is consumed"
       (= (nth-value 1 (read-from-string "abc def")) 4))
(check "READ-PRESERVING-WHITESPACE leaves it"
       (with-input-from-string (s "abc def")
         (read-preserving-whitespace s)
         (char= (read-char s) #\Space)))
(check "a token at end of input" (eq (rd "zork") 'zork))
(check "end of file inside |...| is an END-OF-FILE"
       (handler-case (progn (rd "|abc") nil) (end-of-file () t)))
(check "non-ASCII constituents" (string= (symbol-name (rd "caf\\é")) "CAFé"))
(check "a non-ASCII character from a string stream"
       (string= (symbol-name (rd (format nil "x~ay" (code-char #x3bb)))) (format nil "X~aY" (char-upcase (code-char #x3bb)))))

(let ((*readtable* (copy-readtable nil)))
  (set-syntax-from-char #\! #\Space)
  (check "SET-SYNTAX-FROM-CHAR: ! as whitespace ends a token" (equal (names "(a!b)") '("A" "B"))))
(let ((*readtable* (copy-readtable nil)))
  (set-macro-character #\} (get-macro-character #\)))
  (set-macro-character #\{ (lambda (s c) (declare (ignore c)) (read-delimited-list #\} s t)))
  (check "a new terminating macro ends a token" (equal (rd "{a b}") '(a b))))
(let ((*readtable* (copy-readtable nil)))
  (set-macro-character #\$ (lambda (s c) (declare (ignore s c)) :dollar) t)
  (check "a NON-terminating macro mid-token is a constituent"
         (and (string= (symbol-name (rd "a$b")) "A$B") (eq (rd "$") :dollar))))
(let ((*readtable* (copy-readtable nil)))
  (setf (readtable-case *readtable*) :preserve)
  (check "readtable case :PRESERVE" (string= (symbol-name (rd "MiXed")) "MiXed")))

(let ((path (format nil "/tmp/modus-rtl-~d.lisp" (get-universal-time))))
  (with-open-file (o path :direction :output :if-exists :supersede :external-format :utf-8)
    (format o "(defun f (x) (list x 'b|c D|e \"s\" #\\a))~%(g ~a)~%" (code-char #x3bb)))
  (with-open-file (f path :external-format :utf-8)
    (let ((a (read f)) (b (read f)) (c (read f nil :eof)))
      (check "a file: forms, escapes, a non-ASCII token, end of file"
             (and (equal a (list 'defun 'f '(x) (list 'list 'x (list 'quote (intern "Bc DE")) "s" #\a)))
                  (string= (symbol-name (second b)) (string (char-upcase (code-char #x3bb))))
                  (eq c :eof)))))
  (delete-file path))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
