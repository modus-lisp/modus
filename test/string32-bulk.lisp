;;;; test/string32-bulk.lisp -- copies between every pair of string kinds (narrow, 32-bit, wide,
;;;; fill-pointer), at lengths either side of the short-copy cutoff: SUBSEQ, COPY-SEQ, REPLACE
;;;; (overlapping too), (SETF SUBSEQ), CONCATENATE, READ-SEQUENCE of a character file; and
;;;; comparison, hashing and stream output of every kind against every other.
;;;; Run: ./modus --load test/string32-bulk.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun code-at (i big) (if (and big (= (mod i 5) 3)) (+ #x4E00 i) (+ 32 (mod (* 7 i) 90))))
(defun mk (n big) (let ((s (make-string n))) (dotimes (i n s) (setf (char s i) (code-char (code-at i big))))))
(defun mk-base (n) (coerce (mk n nil) 'base-string))
(defun mk-fp (n big) (let ((s (make-array (+ n 3) :element-type 'character :fill-pointer n)))
                       (dotimes (i n s) (setf (char s i) (code-char (code-at i big))))))
(defun same (s start n big from)
  "S[START..START+N) is the pattern's characters FROM.."
  (loop for i below n always (eql (char s (+ start i)) (code-char (code-at (+ from i) big)))))
(defparameter *lens* '(0 1 2 7 15 16 17 31 33 63 64 65 100 1000))
(defparameter *kinds* (list (list "character" (lambda (n) (mk n nil)) nil)
                            (list "wide codes" (lambda (n) (mk n t)) t)
                            (list "base" #'mk-base nil)
                            (list "fill-pointer" (lambda (n) (mk-fp n t)) t)
                            (list "symbol name" (lambda (n) (symbol-name (make-symbol (mk n nil)))) nil)))

(dolist (k *kinds*)
  (destructuring-bind (name make big) k
    (check (format nil "SUBSEQ of a ~a string" name)
           (loop for n in *lens* always
                 (let ((s (funcall make (+ n 5))))
                   (loop for off in '(0 1 3) always
                         (let ((r (subseq s off (+ off n))))
                           (and (stringp r) (= (length r) n) (same r 0 n big off)))))))
    (check (format nil "COPY-SEQ of a ~a string is a fresh equal one" name)
           (loop for n in *lens* always
                 (let* ((s (funcall make n)) (r (copy-seq s)))
                   (and (stringp r) (not (eq r s)) (= (length r) n) (same r 0 n big 0)))))
    (check (format nil "REPLACE into a string from a ~a one, the rest untouched" name)
           (loop for n in *lens* always
                 (let ((d (make-string (+ n 6) :initial-element #\!)) (s (funcall make (+ n 2))))
                   (replace d s :start1 3 :start2 2)
                   (and (same d 3 n big 2) (string= (subseq d 0 3) "!!!")
                        (string= (subseq d (+ 3 n)) "!!!")))))
    (check (format nil "(SETF SUBSEQ) from a ~a string" name)
           (loop for n in *lens* always
                 (let ((d (make-string (+ n 4) :initial-element #\!)))
                   (setf (subseq d 2 (+ n 2)) (funcall make n))
                   (and (same d 2 n big 0) (string= (subseq d 0 2) "!!") (string= (subseq d (+ n 2)) "!!")))))
    (check (format nil "CONCATENATE with a ~a string" name)
           (loop for n in *lens* always
                 (let ((r (concatenate 'string "<" (funcall make n) "|" (funcall make n) ">")))
                   (and (= (length r) (+ 3 (* 2 n))) (same r 1 n big 0) (same r (+ 2 n) n big 0)
                        (char= (char r (+ 1 n)) #\|) (char= (char r (+ 2 (* 2 n))) #\>)))))))

(dolist (k *kinds*)
  (destructuring-bind (name make big) k
    (dolist (k2 *kinds*)
      (when (eq big (third k2))
        (check (format nil "STRING=, EQUAL and an EQUAL table: ~a against ~a" name (first k2))
               (loop for n in *lens* always
                     (let ((a (funcall make n)) (b (funcall (second k2) n)) (h (make-hash-table :test 'equal)))
                       (setf (gethash a h) n)
                       (and (string= a b) (equal a b) (eql (gethash b h) n)
                            (not (string= a (funcall (second k2) (+ n 1))))
                            ;; one character different, at each end and in the middle
                            (loop for p in (if (> n 0) (list 0 (floor n 2) (- n 1)) nil) always
                                  (let ((c (copy-seq (coerce (funcall make n) '(simple-array character (*))))))
                                    (setf (char c p) #\~)
                                    (and (not (string= c b)) (not (string= b c)) (not (equal b c))
                                         (null (gethash c h)))))))))))
    (check (format nil "WRITE-STRING, PRINC, WRITE-SEQUENCE and LENGTH of a ~a string" name)
           (loop for n in *lens* always
                 (let* ((s (funcall make n))
                        (r (with-output-to-string (o)
                             (write-string s o) (write-char #\| o) (princ s o) (write-char #\| o)
                             (write-sequence s o) (write-string s o :start (floor n 2)))))
                   (and (= (length s) n) (= (length r) (+ 2 (* 3 n) (- n (floor n 2))))
                        (same r 0 n big 0) (same r (+ n 1) n big 0) (same r (+ 2 (* 2 n)) n big 0)
                        (same r (+ 2 (* 3 n)) (- n (floor n 2)) big (floor n 2))))))
    (check (format nil "READ-LINE of a ~a string's stream" name)
           (loop for n in *lens* always
                 (with-input-from-string (i (concatenate 'string (funcall make n) (string #\Newline) "end"))
                   (let ((l (read-line i))) (and (= (length l) n) (same l 0 n big 0) (string= (read-line i) "end"))))))))

(check "REPLACE within one string, overlapping, up and down"
       (loop for n in '(5 20 200) always
             (loop for d in '(1 4 17) always
                   (let ((a (mk (+ n 20) t)) (b (mk (+ n 20) t)))
                     (replace a a :start1 d :start2 0 :end2 n)
                     (replace b b :start1 0 :start2 d :end2 (+ d n))
                     (and (same a d n t 0) (same b 0 n t d))))))
(check "REPLACE into a fill-pointer string"
       (let ((d (mk-fp 50 nil))) (replace d (mk 40 t) :start1 5) (and (same d 5 40 t 0) (= (length d) 50))))
(check "a wide character stored in a copy of a base string reads back"
       (let ((r (subseq (coerce "abc" 'base-string) 0))) (or (typep r 'base-string)
         (progn (setf (char r 1) (code-char #x4E2D)) (= (char-code (char r 1)) #x4E2D)))))
(check "SUBSEQ out of range still signals"
       (every (lambda (th) (handler-case (progn (funcall th) nil) (error () t)))
              (list (lambda () (subseq (mk 5 nil) 0 6)) (lambda () (subseq (mk 5 nil) 4 3))
                    (lambda () (subseq (mk 5 nil) 6)))))

(let ((p (format nil "/tmp/modus-string32-bulk-~36r.txt" (random (expt 2 60) (make-random-state t)))) (n 20000))
  (with-open-file (o p :direction :output :if-exists :supersede :external-format :latin-1)
    (write-string (mk n nil) o))
  (dolist (ef '(:latin-1 :utf-8))
    (check (format nil "READ-SEQUENCE of a ~a file, from an offset" ef)
           (with-open-file (s p :external-format ef)
             (let ((v (make-string (+ n 10) :initial-element #\!)))
               (and (= (read-sequence v s :start 4) (+ n 4)) (same v 4 n nil 0)
                    (string= (subseq v 0 4) "!!!!") (string= (subseq v (+ n 4)) "!!!!!!"))))))
  (with-open-file (o p :direction :output :if-exists :supersede :external-format :utf-8)
    (write-string (mk 3000 t) o))
  (check "READ-SEQUENCE of UTF-8 with wide characters"
         (with-open-file (s p :external-format :utf-8)
           (let ((v (make-string 3000))) (and (= (read-sequence v s) 3000) (same v 0 3000 t 0)))))
  (delete-file p))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
