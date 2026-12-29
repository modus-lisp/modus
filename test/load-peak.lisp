;;;; load-peak.lisp -- what loading a file holds at once: a packed function's bytecode is decoded
;;;; straight into its vector (mvm/fasl.lisp, %LZ4-DECODE-AROUND), and the source text is one
;;;; string of its own size (lib/install-tarball.lisp, %IT-UTF8-BYTES-TO-STRING).  Both against
;;;; plain versions of the same.
(load (merge-pathnames "../lib/pea.lisp" *load-truename*))
(defvar *bad* 0)
(defun check-1 (name got want)
  (unless (equalp got want)
    (setq *bad* (+ *bad* 1))
    (format t "~&FAIL ~a: ~s~%" name (if (vectorp got) (length got) got))))
(defmacro check (name form expect)
  `(check-1 ,name (handler-case ,form (error (c) (list :error (type-of c) (princ-to-string c)))) ,expect))
(defun fn (name)
  (dolist (p (list-all-packages) (error "no ~a" name))
    (let ((s (find-symbol name p))) (when (and s (fboundp s)) (return (symbol-function s))))))
(defun octets (list) (coerce list '(vector (unsigned-byte 8))))
(defvar *around* (fn "%LZ4-DECODE-AROUND"))
(defvar *plain* (fn "%LZ4-BLOCK-DECODE"))
(defvar *compress* (fn "%PEA-LZ-COMPRESS"))

;;; the bytecode by itself, and the rest
(defvar *seed* 7)
(defun rnd (n) (setq *seed* (mod (+ (* *seed* 1103) 12345) 65521)) (mod *seed* n))
(defun sample (n kind)
  (let ((v (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n v)
      (setf (aref v i)
            (ecase kind
              (:zero 0)
              (:noise (rnd 256))
              (:three (mod i 3))
              (:mixed (if (and (> i 40) (< (rnd 100) 90)) (aref v (- i 1 (floor (rnd 40)))) (rnd 256))))))))
(dolist (kind '(:zero :noise :three :mixed))
  (dolist (n '(1 5 40 300 2500))
    (let* ((v (sample n kind)) (z (funcall *compress* v)))
      (check (list kind n) (funcall *plain* z 0 (length z) n) v)
      (dolist (cut (list '(0 0) (list 0 n) (list (floor n 3) (floor n 2)) (list (min n 9) (- n (min n 9)))
                         (list (floor n 2) (- n (floor n 2))) (list (- n 1) 1)))
        (let ((at (first cut)) (len (second cut)))
          (check (list kind n cut)
                 (multiple-value-list (funcall *around* z n at len))
                 (list (subseq v at (+ at len))
                       (concatenate '(vector (unsigned-byte 8)) (subseq v 0 at) (subseq v (+ at len))))))))))
;; damage is an error, never a wrong answer or a write past the end
(let* ((v (sample 600 :mixed)) (z (funcall *compress* v)))
  (flet ((same (z)
           (let ((a (handler-case (funcall *plain* z 0 (length z) 600) (error () :error)))
                 (b (handler-case (multiple-value-list (funcall *around* z 600 9 500)) (error () :error))))
             (if (eq a :error)
                 (eq b :error)
                 (and (consp b) (equalp (first b) (subseq a 9 509))
                      (equalp (second b) (concatenate 'vector (subseq a 0 9) (subseq a 509))))))))
    (dotimes (i 60)
      (let ((d (copy-seq z))) (setf (aref d (rnd (length d))) (rnd 256)) (check (list :damaged i) (same d) t)))
    (dolist (k '(0 1 20 100)) (check (list :cut k) (same (subseq z 0 k)) t))))

;;; the text
(defvar *text* (fn "%IT-UTF8-BYTES-TO-STRING"))
(defun codes (s) (map 'list #'char-code s))
(dolist (c '((() ())
             ((40 97 10) (40 97 10))
             ((97 #xC3 #xA9 98) (97 #xE9 98))             ; e acute
             ((#xE2 #x82 #xAC 65) (#x20AC 65))            ; euro
             ((65 #xF0 #x9F #x98 #x80 66) (65 #x1F600 66))
             ((65 #xE9 66) (65 #xE9 66))                  ; Latin-1
             ((65 #xE2 #x82) (65 #xE2 #x82))              ; cut short
             ((#xC3) (#xC3)) ((#x80 #xFF 65) (#x80 #xFF 65))
             ((#xED #xA0 #x80) (#xED #xA0 #x80))          ; a surrogate
             ((#xC4 #x80 #xC3 #xBF) (#x100 #xFF))))
  (check (list :text (first c)) (codes (funcall *text* (octets (first c)))) (second c)))
(let ((s (funcall *text* (octets (codes "(list 1 \"two\" #\\a) x")))))
  (check "a string" (list (stringp s) (length s)) '(t 20))
  (check "read" (read-from-string s) '(list 1 "two" #\a))
  (check "read on" (with-input-from-string (i s) (read i) (read i)) 'x)
  (check "its own size" (equal s "(list 1 \"two\" #\\a) x") t))
(format t "~&~a load-peak~%" (if (= *bad* 0) "PASS" "FAILED"))
(unless (= *bad* 0) (sb-ext:exit :code 1 :abort t))
