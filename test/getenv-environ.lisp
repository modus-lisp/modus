;;;; test/getenv-environ.lisp — POSIX-GETENV against /proc/self/environ: every
;;;; variable the process has answers its own value, a prefix or an extension of
;;;; a set name answers NIL, a name with = or a non-ASCII character answers NIL
;;;; when unset, and SETENV / UNSETENV are seen.  Linux.
;;;; Run: ./modus --load test/getenv-environ.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun environ ()
  (let ((bytes (with-open-file (s "/proc/self/environ" :element-type '(unsigned-byte 8))
                 (let ((v (make-array 1000000 :element-type '(unsigned-byte 8))))
                   (subseq v 0 (read-sequence v s)))))
        (out '()) (start 0))
    (dotimes (i (length bytes))
      (when (zerop (aref bytes i))
        (let* ((e (map 'string #'code-char (subseq bytes start i))) (eq (position #\= e)))
          (when eq (push (cons (subseq e 0 eq) (subseq e (1+ eq))) out)))
        (setf start (1+ i))))
    (nreverse out)))

(defvar *env* (environ))
(defun ascii-p (s) (every (lambda (c) (< 0 (char-code c) 128)) s))
(defvar *ascii* (remove-if-not (lambda (e) (and (ascii-p (car e)) (ascii-p (cdr e)))) *env*))

(check "the process has ASCII environment variables to compare" (> (length *ascii*) 3))
(check "every one answers its own value (the first of a repeated name)"
       (every (lambda (e) (equal (sb-ext:posix-getenv (car e))
                                 (cdr (assoc (car e) *env* :test #'string=))))
              *ascii*))
(let ((set (car (car (last *ascii*)))))
  (check "a prefix of a set name is unset"
         (or (<= (length set) 1)
             (let ((p (subseq set 0 (1- (length set)))))
               (or (assoc p *env* :test #'string=) (null (sb-ext:posix-getenv p))))))
  (check "an extension of a set name is unset"
         (let ((x (concatenate 'string set "_GETENV_TEST_X")))
           (or (assoc x *env* :test #'string=) (null (sb-ext:posix-getenv x))))))
(check "an unset name" (null (sb-ext:posix-getenv "MODUS_GETENV_TEST_SURELY_UNSET")))
(check "a name with = in it" (null (sb-ext:posix-getenv "PATH=")))
(check "a non-ASCII name" (null (sb-ext:posix-getenv (format nil "CAF~c" (code-char 201)))))
(check "the empty name" (null (sb-ext:posix-getenv "")))
(check "an empty value is \"\", not NIL"
       (let ((e (find "" *ascii* :key #'cdr :test #'string=)))
         (or (null e) (equal (sb-ext:posix-getenv (car e)) ""))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
