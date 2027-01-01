;;;; test/reader-runs.lisp -- the reader steps over whitespace, comments and plain string
;;;; literals inside a stream's buffer (%RD-SCAN, %RD-PLAIN-STRING).  Every text here is read
;;;; three ways, which must agree: from a string stream, from a file at each of many offsets, so
;;;; that every construct straddles the buffer's end somewhere, and through a concatenated
;;;; stream, which has no fast path.  Runs on SBCL too.  Exit code 0 when all pass.

(defvar *bad* 0)
(defvar *n* 0)
(defun check (what got want)
  (incf *n*)
  (unless (equalp got want)
    (incf *bad*)
    (format t "FAIL ~a: got ~s want ~s~%" what got want)))

(defun str (&rest parts)
  (apply #'concatenate 'string
         (mapcar (lambda (p) (if (integerp p) (string (code-char p)) p)) parts)))

(defun read-all (s)
  "Every form of S, then what stopped it."
  (let ((acc nil))
    (handler-case
        (loop (let ((f (read s nil s)))
                (when (eq f s) (return (nreverse (cons :end acc))))
                (push f acc)))
      (end-of-file () (nreverse (cons :eof-inside acc)))
      (error () (nreverse (cons :error acc))))))

(defparameter *file* (format nil "/tmp/reader-runs-~d.txt" (random 1000000000 (make-random-state t))))

(defun via-string (x) (with-input-from-string (s x) (read-all s)))
(defun via-slow (x) (read-all (make-concatenated-stream (make-string-input-stream x))))
(defun via-file (x)
  (with-open-file (o *file* :direction :output :if-exists :supersede :external-format :utf-8)
    (write-string x o))
  (with-open-file (s *file* :external-format :utf-8) (read-all s)))

(defparameter *texts*
  (list (str "(a \"plain\" b)")
        (str "\"\" \"x\" \"\"")
        (str "\"a\\\"b\\\\c\" z")
        (str "\"line" 10 "two" 13 9 "\" y")
        (str "\"" 233 "t" 233 "\" \"" 955 "\" q")
        (str "(a ; comment \" ( | # " 10 " b;c" 10 ") ;last")
        (str "; " 955 " wide comment" 10 "k")
        (str "a ;cr" 13 "b" 10 " c")
        (str "#| x # | #| in \" |# ; |# (1 #|" 955 "|# 2)")
        (str "(1 " 9 32 10 10 " . " 10 " ;z" 10 " 2 ;y" 10 " )")
        (str "( ) (()) '( x )")
        (str "\"never closed")
        (str "(\"open\" \"never")
        (str "(a b ")
        (str "#| open")
        (str "|a \" b| \"c|d\" e\\ f")))

(let ((i 0))
  (dolist (x *texts*)
    (incf i)
    (let ((want (via-slow x)))
      (check (list i :string) (via-string x) want)
      (check (list i :file) (via-file x) want)
      ;; the construct across a buffer's end, whatever power of two the buffer is
      (dolist (size '(512 4096 8192 16384 65536))
        (loop for back from 0 to (+ 2 (length x)) by 3
              do (check (list i size back)
                        (via-file (str (make-string (- size back) :initial-element #\Space) x))
                        want))))))

;; the position is where the reader stopped, and what follows is still there
(with-input-from-string (s "\"abc\"def  \"g\" h")
  (check :lit (read s) "abc")
  (check :next-char (read-char s) #\d)
  (check :rest (list (read s) (read s) (read s)) '(ef "g" h)))
(with-open-file (o *file* :direction :output :if-exists :supersede) (write-string "\"abc\"def \"g\"  h" o))
(with-open-file (s *file*)
  (check :f-lit (read s) "abc")
  (check :f-pos (file-position s) 5)
  (check :f-char (read-char s) #\d)
  (check :f-peek (progn (read s) (peek-char t s)) #\")
  (check :f-pos2 (file-position s) 9)
  (check :f-rest (list (read s) (read s)) '("g" h)))
(check :rfs (multiple-value-list (read-from-string "  \"ab\"(c)")) '("ab" 6))
(check :rfs-unread (with-input-from-string (s "x\"ab\"") (let ((c (read-char s))) (unread-char c s) (list (read s) (read s)))) '(x "ab"))
;; each literal is a string of its own
(with-input-from-string (s "\"abc\" \"abc\"")
  (let ((a (read s)) (b (read s))) (setf (char a 0) #\z) (check :fresh (list a b) '("zbc" "abc"))))

;; the readtable decides, not the characters
(let ((*readtable* (copy-readtable nil)))
  (set-syntax-from-char #\! #\\)
  (check :escape-char (via-string "\"a!\"b\" c") '("a\"b" c :end))
  (set-syntax-from-char #\% #\")
  (check :delimiter (via-string "%a\"b% c") '("a\"b" c :end))
  (set-syntax-from-char #\_ #\Space)
  (check :whitespace (via-string "a___b(c__d)") '(a b (c d) :end))
  (set-syntax-from-char #\~ #\;)
  (check :comment (via-string (str "a ~ x" 10 "(b ~ y" 10 " c)")) '(a (b c) :end)))
(let ((*readtable* (copy-readtable nil)))
  (set-macro-character #\Tab (lambda (s c) (declare (ignore s c)) :tab))
  (check :tab-macro (via-string (str "a" 9 "(b " 9 ")")) '(a :tab (b :tab) :end)))
(let ((*read-suppress* t))
  (check :suppress (with-input-from-string (s "\"abc\" (d \"e\") f") (read s) (read s) (let ((*read-suppress* nil)) (read s))) 'f))

;; tokens: runs of plain characters, their case, escapes in the middle, longer than the buffer
(let* ((long (make-string 700 :initial-element #\x)) (*package* (make-package :rr-t :use nil)))
  (flet ((names (x) (list (mapcar (lambda (f) (if (symbolp f) (symbol-name f) f)) (via-string x))
                          (mapcar (lambda (f) (if (symbolp f) (symbol-name f) f)) (via-file x))
                          (mapcar (lambda (f) (if (symbolp f) (symbol-name f) f)) (via-slow x))))
         (three (x) (list x x x)))
    (check :long (names long) (three (list (string-upcase long) "END")))
    (check :esc (names (str "ab|C d|eF\\gh i#j aZ@[^_{z " 233 "x"))
           (three (list "ABC dEFgH" "I#J" "AZ@[^_{Z" (string-upcase (str 233 "x")) "END")))
    (dolist (c '(:downcase :preserve :invert))
      (let ((*readtable* (copy-readtable nil)))
        (setf (readtable-case *readtable*) c)
        (check c (names "abc DEF gHi a|B|c 12 -x")
               (three (ecase c
                        (:downcase '("abc" "def" "ghi" "aBc" 12 "-x" "END"))
                        (:preserve '("abc" "DEF" "gHi" "aBc" 12 "-x" "END"))
                        (:invert '("ABC" "def" "gHi" "ABC" 12 "-X" "END"))))))))
  (delete-package *package*))

;; on modus: the path for ordinary tokens is taken, not refused into the general one
#+modus
(let ((take (find-symbol "%RD-QUICK-TOKEN" "MODUS-INT")) (new (find-symbol "%RD-TOK-NEW" "MODUS-INT")))
  (when (and take (fboundp take))
    (dolist (rt (list *readtable* (copy-readtable nil)))
      (with-input-from-string (s "oo-bar) x")
        (check :quick (funcall take s #\f rt (funcall new 64)) 7)
        (check :quick-rest (read-char s) #\))))))

;; one READ inside another, and READs after ones that ended in an error
(let ((*readtable* (copy-readtable nil)))
  (set-macro-character #\! (lambda (s c) (declare (ignore c))
                             (list (read-from-string "in-ner") (read s t nil t)
                                   (handler-case (read-from-string "nopkg::x") (error () :err)))))
  (dotimes (i 3)
    (check :nested (via-string "(a !b c-long-name !(d !e))")
           '((a (in-ner b :err) c-long-name (in-ner (d (in-ner e :err)) :err)) :end))
    (check :after-error (list (via-string "(a nopkg::x b)") (via-string "abc def")) '((:error) (abc def :end)))))

;; names of one length, and one name in several packages
(defpackage :rr-a (:use) (:export "SAME" "ONLY-A"))
(defpackage :rr-b (:use :rr-a))
(let ((*package* (find-package :rr-b)))
  (check :inherit (eq (read-from-string "same") (find-symbol "SAME" :rr-a)) t)
  (check :own (symbol-package (read-from-string "samf")) (find-package :rr-b))
  (check :many (let ((ok t))
                 (dotimes (i 3000 ok)
                   (let ((n (format nil "N~4,'0d" i)))
                     (unless (eq (read-from-string n) (find-symbol n :rr-b)) (setq ok nil)))))
         t))

(when (probe-file *file*) (delete-file *file*))
(format t "~d checks, ~d failed~%" *n* *bad*)
(finish-output)
#+sbcl (sb-ext:exit :code (if (zerop *bad*) 0 1))
#-sbcl (if (zerop *bad*) (format t "reader-runs: PASS~%") (error "reader-runs: FAIL"))
