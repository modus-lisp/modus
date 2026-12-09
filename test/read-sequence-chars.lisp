;;;; test/read-sequence-chars.lisp — READ-SEQUENCE of characters from a file into a string:
;;;; the bulk path (%FS-READ-CHARS-BULK) must answer exactly what READ-CHAR would.
;;;; Run: ./modus --load test/read-sequence-chars.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *dir* (format nil "/tmp/modus-rsc-~d-" (get-universal-time)))
(defun path (name) (concatenate 'string *dir* name))

(defun write-octets (name octets)
  (with-open-file (o (path name) :direction :output :element-type '(unsigned-byte 8)
                                 :if-exists :supersede)
    (write-sequence (coerce octets '(vector (unsigned-byte 8))) o)))

(defun one-by-one (name fmt)
  "The file's characters by READ-CHAR: the reference answer."
  (with-open-file (f (path name) :external-format fmt)
    (with-output-to-string (o)
      (loop for c = (read-char f nil) while c do (write-char c o)))))

(defun bulk (name fmt &key (string-maker (lambda (n) (make-string n))))
  (with-open-file (f (path name) :external-format fmt)
    (let* ((buf (funcall string-maker (+ 10 (file-length f))))
           (n (read-sequence buf f)))
      (subseq buf 0 n))))

;; 10,000 bytes of every byte value but the UTF-8 leads, so latin-1 and UTF-8 agree on it,
;; across buffer boundaries (the stream's buffer is 4 KB)
(write-octets "ascii" (loop for i below 10000 collect (+ 32 (mod (* i 7) 95))))
;; Latin-1: bytes 0..255 over and over
(write-octets "latin" (loop for i below 9000 collect (mod i 256)))
;; UTF-8: ASCII with two-, three- and four-byte characters mixed in, one across 4096
(write-octets "utf8" (append (loop repeat 4095 collect 65)
                             '(#xC3 #xA9) '(66) '(#xE2 #x82 #xAC) '(#xF0 #x9F #x98 #x80)
                             (loop repeat 100 collect 67)))

(dolist (fmt '(:latin-1 :utf-8))
  (check (format nil "ASCII file, ~a: bulk = READ-CHAR one by one" fmt)
         (string= (bulk "ascii" fmt) (one-by-one "ascii" fmt))))
(check "Latin-1 file: all 256 byte values, 9000 characters"
       (let ((s (bulk "latin" :latin-1)))
         (and (= (length s) 9000) (string= s (one-by-one "latin" :latin-1))
              (= (char-code (char s 255)) 255) (= (char-code (char s 4096)) 0))))
(check "UTF-8 file: multi-byte characters, one across the buffer edge"
       (let ((s (bulk "utf8" :utf-8)))
         (and (string= s (one-by-one "utf8" :utf-8))
              (= (length s) (+ 4095 1 1 1 1 100))
              (= (char-code (char s 4095)) #xE9) (= (char-code (char s 4097)) #x20AC)
              (= (char-code (char s 4098)) #x1F600))))
(check "into a base string"
       (string= (bulk "ascii" :latin-1 :string-maker (lambda (n) (make-string n :element-type 'base-char)))
                (one-by-one "ascii" :latin-1)))

(with-open-file (f (path "ascii") :external-format :latin-1)
  (let ((ref (one-by-one "ascii" :latin-1)) (buf (make-string 20 :initial-element #\*)))
    (check ":START and :END fill only that part, and return END"
           (and (= (read-sequence buf f :start 5 :end 15) 15)
                (string= (subseq buf 0 5) "*****") (string= (subseq buf 15) "*****")
                (string= (subseq buf 5 15) (subseq ref 0 10))))
    (check "FILE-POSITION counts what was read" (= (file-position f) 10))
    (check "READ-CHAR after it takes the next character" (char= (read-char f) (char ref 10)))
    (let ((c (read-char f)))
      (unread-char c f)
      (let ((b2 (make-string 3)))
        (read-sequence b2 f)
        (check "an UNREAD-CHAR before it is read again first"
               (and (char= (char b2 0) c) (string= b2 (subseq ref 11 14))))))
    (file-position f 9990)
    (let ((b3 (make-string 50 :initial-element #\*)))
      (check "at end of file it returns the index reached" (= (read-sequence b3 f) 10))
      (check "and the rest is untouched" (string= (subseq b3 10) (make-string 40 :initial-element #\*)))
      (check "a second read at end of file returns START" (= (read-sequence b3 f :start 3) 3)))))

(with-open-file (f (path "ascii") :external-format :latin-1)
  (let ((v (make-array 5 :initial-element nil)))
    (read-sequence v f)
    (check "a general vector still gets CHARACTERs" (every #'characterp v))))

;; MAKE-STRING fills by doubling: every size near a power of two, each string kind
(check "MAKE-STRING fills every element, sizes 0-70 and 4095-4097"
       (every (lambda (n)
                (let ((s (make-string n :initial-element #\q)))
                  (and (= (length s) n) (every (lambda (c) (char= c #\q)) s))))
              (append (loop for n from 0 to 70 collect n) '(4095 4096 4097))))
(check "a base string fills too"
       (string= (make-string 9 :element-type 'base-char :initial-element #\z) "zzzzzzzzz"))
(check "MAKE-STRING with a character past Latin-1"
       (let ((s (make-string 33 :initial-element (code-char #x20AC))))
         (every (lambda (c) (= (char-code c) #x20AC)) s)))
(check "a MAKE-STRING string is mutable element by element"
       (let ((s (make-string 6 :initial-element #\a)))
         (setf (char s 0) #\b (char s 5) #\c)
         (string= s "baaaac")))

(dolist (n '("ascii" "latin" "utf8")) (ignore-errors (delete-file (path n))))
(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
