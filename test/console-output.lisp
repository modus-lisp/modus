;;;; test/console-output.lisp -- what a program prints to standard output, by every way a string
;;;; gets there.  test/run-console-output.sh compares the bytes with SBCL's.
(defvar *long* (let ((s (make-string 10000))) (dotimes (i 10000 s) (setf (char s i) (code-char (+ 33 (mod (* i 7) 90)))))))
(defvar *uni* (concatenate 'string "caf" (string (code-char 233)) " " (string (code-char 955)) (string (code-char 8364)) (string (code-char 128512)) " end"))
(defvar *fill* (make-array 20 :element-type 'character :fill-pointer 5 :initial-element #\f))
(defvar *syn* (make-synonym-stream '*standard-output*))
(dolist (n '(0 1 2 4095 4096 4097 8192 8193 10000))
  (write-string *long* *standard-output* :end n) (terpri) (format t "~a|~%" (subseq *long* 0 n)) (princ (subseq *long* 0 n)) (terpri))
(write-string *uni*) (terpri) (format t "~a ~s~%" *uni* *uni*) (princ *uni*) (write-line *uni* *syn*)
(write-string *long* *syn* :start 9990) (format *syn* "~a~a~%" *long* *uni*)
(write-string (concatenate 'string (subseq *long* 0 4096) *uni* (subseq *long* 0 4100))) (terpri)
(write-string *fill*) (format t "~a~%" *fill*) (write-line "displaced")
(write-string (make-array 6 :element-type 'character :displaced-to *long* :displaced-index-offset 3)) (terpri)
;; whether a new line is due
(fresh-line) (write-string "a") (fresh-line) (format t "b~%") (fresh-line) (format t "~&c~&") (princ "d") (format t "~&e") (write-string (string #\Newline)) (fresh-line) (princ "") (fresh-line) (format t "two~%lines~%") (fresh-line)
(format t "~{~a~^, ~}~%" '("x" 1 #\c sym 2.5 "y")) (write-char #\z) (write-string "zz") (write-char #\Newline) (prin1 "q\"uo\\te") (terpri)
(let ((*standard-output* (make-broadcast-stream *standard-output*))) (write-string "broadcast") (terpri))
(let ((two (make-two-way-stream *standard-input* *standard-output*))) (write-string "two-way" two) (terpri two))
(finish-output)
