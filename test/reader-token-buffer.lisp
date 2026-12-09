;;;; test/reader-token-buffer.lisp — the reader's token buffer: escapes anywhere
;;;; in a token, |...| at end of file, package prefixes, names longer than the
;;;; scratch strings and the buffer, names past Latin-1, the stream position a
;;;; token leaves (after a list or a string SBCL also takes the space that
;;;; follows and modus does not -- not checked here), a reader macro that READs inside a list, and two threads
;;;; reading at once.
;;;; Run: ./modus --load test/reader-token-buffer.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun rd (s) (let ((*package* (find-package :cl-user))) (read-from-string s)))

;; FIRST, before anything names SB-EXT: modus installs that package on demand,
;; by READing its source, from inside the FIND-PACKAGE that interprets this
;; token's prefix -- a nested READ that once overwrote the token's own codes
;; (SB-EXT:POSIX-GETENV read as a symbol named ES*LE-CLASS-).
(check "a package prefix whose package is made on demand by reading keeps its token"
       (equal (symbol-name 'sb-ext:posix-getenv) "POSIX-GETENV"))

(check "escapes mid-token keep case and colons"
       (equal (mapcar #'symbol-name (list (rd "ab\\cd") (rd "a|bC|d") (rd "x\\:y") (rd "|a:b|")))
              '("ABcD" "AbCD" "X:Y" "a:b")))
(check "|...| left open at end of file is END-OF-FILE"
       (handler-case (progn (rd "|abc") nil) (end-of-file () t)))
(check "a single escape at end of file is END-OF-FILE"
       (handler-case (progn (rd "abc\\") nil) (end-of-file () t)))
(check "keywords, CL:CAR, CL::CAR, and a package-qualified escape"
       (and (eq (rd ":foo") :foo) (eq (rd "cl:car") 'car) (eq (rd "cl::car") 'car)
            (eq (rd "cl:|CAR|") 'car)))
(check "CL:T and CL:NIL are the constants; in a package not using CL, \\T and |NIL| are its own"
       (and (eq (rd "cl:t") t) (null (rd "cl:nil"))
            (progn (unless (find-package :rtb-bare) (make-package :rtb-bare :use nil))
                   (let ((*package* (find-package :rtb-bare)))
                     (let ((a (read-from-string "\\T")) (b (read-from-string "|NIL|")))
                       (and (symbolp a) (not (eq a t)) (eq (symbol-package a) *package*)
                            b (eq (symbol-package b) *package*)))))))
(check "an unknown package is a READER-ERROR, and nothing under *READ-SUPPRESS*"
       (and (handler-case (progn (rd "no-such-pkg-zz::x") nil) (reader-error () t) (error () t))
            (null (let ((*read-suppress* t)) (rd "no-such-pkg-zz::x")))))
(let* ((long (make-string 200 :initial-element #\q))
       (sym (rd long)))
  (check "a 200-character name (past the scratch strings and the first buffer)"
         (and (symbolp sym) (= (length (symbol-name sym)) 200) (eq sym (rd long)))))
(let ((name (format nil "~c~c~c" (code-char #x3bb) (code-char #x3bc) (code-char #x3bd))))
  (check "a name past Latin-1 reads, upcased, and reads again as the same symbol"
         (let ((a (rd name)) (b (rd name)))
           (and (symbolp a) (eq a b) (equal (symbol-name a) (string-upcase name))))))
(check "a name of 64 characters and one of 65 are distinct symbols"
       (let ((a (rd (make-string 64 :initial-element #\z))) (b (rd (make-string 65 :initial-element #\z))))
         (and (not (eq a b)) (= 64 (length (symbol-name a))) (= 65 (length (symbol-name b))))))
(check "a new symbol keeps its own name (not a reused scratch string)"
       (let* ((a (rd "fresh-sym-aaaa")) (b (rd "fresh-sym-bbbb")))
         (and (equal (symbol-name a) "FRESH-SYM-AAAA") (equal (symbol-name b) "FRESH-SYM-BBBB"))))
(check "READ-FROM-STRING's position after a token: past its space, or at the end"
       (equal (list (nth-value 1 (read-from-string "abc def")) (nth-value 1 (read-from-string "abc")))
              '(4 3)))
(check "READ-PRESERVING-WHITESPACE leaves the space"
       (let ((s (make-string-input-stream "abc def")))
         (read-preserving-whitespace s) (eql (read-char s) #\Space)))
(check "a stream read token by token, then by READ-CHAR"
       (let ((s (make-string-input-stream "alpha beta(gamma)rest")))
         (list (read s) (read s) (read s) (read-char s))))
(check "...gives ALPHA BETA (GAMMA) #\\r"
       (equal (let ((s (make-string-input-stream "alpha beta(gamma)rest")))
                (list (read s) (read s) (read s) (read-char s)))
              (list 'alpha 'beta '(gamma) #\r)))
(check "a dotted list and the consing dot"
       (equal (rd "(a b . c)") '(a b . c)))
(check "comments and #+ inside a list add nothing"
       (equal (rd "(a ; c
 #+no-such-feature x b #| y |# c)") '(a b c)))
(let ((*readtable* (copy-readtable nil)))
  (set-macro-character #\! (lambda (s c) (declare (ignore c)) (list 'bang (read s t nil t))))
  (check "a reader macro that READs inside a list"
         (equal (let ((*package* (find-package :cl-user))) (read-from-string "(a !(b c) d !e f)"))
                '(a (bang (b c)) d (bang e) f))))
(let ((path (format nil "/tmp/reader-token-buffer-~d.lisp" (random 1000000))))
  (with-open-file (o path :direction :output :if-exists :supersede)
    (dotimes (i 300) (format o "(sym-~d :kw-~d ~d \"s~d\" pkg~d)~%" i i i i i)))
  (check "a file of 300 forms read back"
         (with-open-file (in path)
           (let ((*package* (find-package :cl-user)))
             (loop for i below 300
                   for f = (read in)
                   always (and (equal (symbol-name (first f)) (format nil "SYM-~d" i))
                               (eq (second f) (intern (format nil "KW-~d" i) :keyword))
                               (eql (third f) i) (equal (fourth f) (format nil "s~d" i)))))))
  (delete-file path))
(let* ((mk (find-symbol "MAKE-THREAD" "SB-THREAD")) (jn (find-symbol "JOIN-THREAD" "SB-THREAD")))
  (when (and mk jn)
    (let* ((text (with-output-to-string (o) (dotimes (i 400) (format o "(thr-a-~d thr-b-~d ~d) " i i i))))
           (job (lambda ()
                  (let ((s (make-string-input-stream text)) (*package* (find-package :cl-user)) (ok t))
                    (dotimes (i 400 ok)
                      (let ((f (read s)))
                        (unless (and (equal (symbol-name (first f)) (format nil "THR-A-~d" i))
                                     (equal (symbol-name (second f)) (format nil "THR-B-~d" i))
                                     (eql (third f) i))
                          (setq ok nil)))))))
           (th (list (funcall mk job) (funcall mk job))))
      (check "two threads reading the same text at once"
             (every (lambda (x) (eq x t)) (mapcar jn th))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
