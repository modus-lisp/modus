;;;; test/read-char-paths.lisp — READ-CHAR through each kind of stream and
;;;; designator: string-input (fresh and after UNREAD-CHAR), file (ASCII and
;;;; UTF-8), echo, concatenated, two-way, synonym, *STANDARD-INPUT* as NIL / T,
;;;; end of file both ways, and argument-count errors.
;;;; Run: ./modus --load test/read-char-paths.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun drain (s) (loop for c = (read-char s nil :eof) until (eq c :eof) collect c))

(check "string-input stream, every character"
       (equal (drain (make-string-input-stream "abc")) '(#\a #\b #\c)))
(check "string-input stream with :START and :END"
       (equal (drain (make-string-input-stream "abcdef" 2 4)) '(#\c #\d)))
(check "after UNREAD-CHAR the same character comes back"
       (let ((s (make-string-input-stream "xy")))
         (let ((a (read-char s))) (unread-char a s)
           (list a (read-char s) (read-char s) (read-char s nil :end)))))
(check "...and its values are (#\\x #\\x #\\y :END)"
       (equal (let ((s (make-string-input-stream "xy")))
                (let ((a (read-char s))) (unread-char a s)
                  (list a (read-char s) (read-char s) (read-char s nil :end))))
              '(#\x #\x #\y :end)))
(check "end of file signals END-OF-FILE by default"
       (handler-case (progn (read-char (make-string-input-stream "")) nil)
         (end-of-file () t)))
(check "end of file returns EOF-VALUE when EOF-ERROR-P is NIL"
       (eq (read-char (make-string-input-stream "") nil 'done) 'done))

(let ((path (format nil "/tmp/read-char-paths-~d.txt" (random 1000000))))
  (with-open-file (o path :direction :output :if-exists :supersede :external-format :utf-8)
    (write-string "ok" o) (write-char (code-char 233) o) (write-string "z" o))
  (check "file stream: ASCII and a UTF-8 character"
         (with-open-file (i path :external-format :utf-8)
           (equal (drain i) (list #\o #\k (code-char 233) #\z))))
  (check "file stream: UNREAD-CHAR then READ-CHAR"
         (with-open-file (i path :external-format :utf-8)
           (let ((a (read-char i))) (unread-char a i) (equal (list (read-char i) (read-char i)) '(#\o #\k)))))
  (delete-file path))

(check "concatenated stream"
       (equal (drain (make-concatenated-stream (make-string-input-stream "ab") (make-string-input-stream "c")))
              '(#\a #\b #\c)))
(check "echo stream echoes what is read"
       (let ((out (make-string-output-stream)))
         (let ((e (make-echo-stream (make-string-input-stream "hi") out)))
           (and (equal (drain e) '(#\h #\i)) (equal (get-output-stream-string out) "hi")))))
(check "two-way stream reads its input side"
       (equal (drain (make-two-way-stream (make-string-input-stream "q") (make-broadcast-stream))) '(#\q)))
(defvar *rcp-in* (make-string-input-stream "syn"))
(check "synonym stream"
       (equal (drain (make-synonym-stream '*rcp-in*)) '(#\s #\y #\n)))
(check "NIL designates *STANDARD-INPUT*"
       (let ((*standard-input* (make-string-input-stream "n"))) (eql (read-char nil) #\n)))
(check "T designates *TERMINAL-IO*"
       (let ((*terminal-io* (make-two-way-stream (make-string-input-stream "t") (make-broadcast-stream))))
         (eql (read-char t) #\t)))
(check "no argument reads *STANDARD-INPUT*"
       (let ((*standard-input* (make-string-input-stream "d"))) (eql (read-char) #\d)))
(check "five arguments is a PROGRAM-ERROR"
       (handler-case (progn (eval '(read-char (make-string-input-stream "a") t nil nil 5)) nil)
         (program-error () t) (error () t)))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
