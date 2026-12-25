;;;; narrow-strings.lisp -- strings of a byte a character (#x13) through the collector.
;;;;   MODUS --script test/narrow-strings.lisp      exits 0 on a pass
;;;;
;;;; Every length from 0 to 70 (each remainder of the 16-byte granule), kept in a list
;;;; among garbage while the heap is collected many times: a collector that sizes one
;;;; wrong copies its neighbours over it, or reads its characters as pointers.
(defvar *bad* 0)
(defun check (ok what) (unless ok (setq *bad* (+ *bad* 1)) (format t "~&FAIL ~a~%" what)))

(defun text (n k)
  (let ((s (make-string n)))
    (dotimes (i n s) (setf (char s i) (code-char (+ 33 (mod (+ (* 7 i) k) 90)))))))

(defun read-back (s)                    ; the reader makes the literal
  (read-from-string (concatenate 'string "\"" (substitute #\a #\\ (substitute #\b #\" s)) "\"")))

(when (and (fboundp 'modus-int::%narrow-strings-p) (funcall 'modus-int::%narrow-strings-p))
  (check (typep (read-from-string "\"abc\"") 'base-string) "the reader makes base strings"))

;; kept: (string . the same characters as a list)
(defvar *kept* nil)
(dotimes (round 12)
  (dotimes (n 71)
    (let ((s (read-back (text n (+ round n)))))
      (push (cons s (coerce s 'list)) *kept*)))
  (let ((junk nil))                     ; garbage between and after them
    (dotimes (i 3000) (push (make-string (mod i 40)) junk) (push (list i junk) junk)
      (when (= 0 (mod i 100)) (setq junk nil))))
  (sb-ext:gc :full t))
(dolist (k *kept*)
  (check (and (= (length (car k)) (length (cdr k))) (equal (coerce (car k) 'list) (cdr k)))
         (list :kept (length (cdr k)))))
(check (= (length *kept*) (* 12 71)) "all kept")

;; characters that spell the address of a live object, in both byte orders: a collector that
;; reads them as a pointer moves the object and rewrites the text
(when (fboundp 'modus-int::%val->word)
  (let ((live nil) (texts nil))
    (dotimes (i 64) (push (list i) live))
    (dolist (o live)
      (let* ((w (modus-int::%val->word o)) (b (list (logand w 255) (logand (ash w -8) 255) (logand (ash w -16) 255) (logand (ash w -24) 255))))
        (dolist (word (list b (reverse b)))
          (let ((s (modus-int::%narrow-copy (coerce (mapcar #'code-char (append word word word word)) 'string))))
            (push (cons s (append word word word word)) texts)))))
    (make-string 5000)                  ; so the objects move
    (dotimes (i 3) (setq live (reverse live)) (sb-ext:gc :full t))
    (dolist (x texts) (check (equal (map 'list #'char-code (car x)) (cdr x)) (list :address (cdr x))))
    (check (= (length live) 64) "live")))

;; a string that is itself the allocation that starts a collection is still a string: made
;; by address, one a collection stayed the byte vector it is allocated as (hosted i386)
(when (fboundp 'modus-int::%make-base-string)
  (let ((bad 0))
    (dotimes (i 30000) (unless (stringp (modus-int::%make-base-string 100000)) (setq bad (+ bad 1))))
    (check (= bad 0) (list bad "strings made were not strings"))))

;; mixed with wide text and other vectors, and used as keys across collections
(let ((h (make-hash-table :test 'equal)))
  (dolist (k *kept*) (setf (gethash (car k) h) (length (cdr k))))
  (sb-ext:gc :full t)
  (dolist (k *kept*) (check (eql (gethash (coerce (cdr k) 'string) h) (length (cdr k))) (list :key (length (cdr k))))))
(let* ((n (read-back "narrow")) (w (concatenate 'string n (string (code-char 955))))
       (u (make-array 5 :element-type '(unsigned-byte 8) :initial-element 9)))
  (sb-ext:gc :full t)
  (check (string= n "narrow") "narrow") (check (= (char-code (char w 6)) 955) "wide")
  (check (= (reduce #'+ u) 45) "bytes")
  (check (equal (sxhash n) (sxhash (copy-seq n))) "sxhash")
  (check (string< (subseq n 0 3) w) "string<")
  (let ((c (copy-seq n))) (setf (char c 0) (code-char 955)) (check (= 955 (char-code (char c 0))) "a copy takes any character")))
(format t "~&narrow-strings: ~a~%" (if (= *bad* 0) "PASS" "FAIL"))
(sb-ext:exit :code (if (= *bad* 0) 0 1))
