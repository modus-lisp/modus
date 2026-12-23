;;;; test/string-search.lisp -- SEARCH of a string in a string, by EQL, CHAR= and CHAR-EQUAL, in
;;;; every string kind, against a search written out here; bounds, :FROM-END, characters outside
;;;; ASCII, and the arguments the fast path must leave to the general one.
;;;; Run: ./modus --load test/string-search.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun slow-search (p s test from-end s1 e1 s2 e2)
  (let ((r nil))
    (loop for i from s2 to (- e2 (- e1 s1))
          do (when (loop for j from s1 below e1 always (funcall test (char p j) (char s (+ i (- j s1)))))
               (setq r i) (unless from-end (return))))
    r))
(defvar *seed* 12345)
(defun rnd (n) (setq *seed* (mod (+ (* *seed* 1103515245) 12345) 2147483648)) (mod (floor *seed* 65536) n))
(defparameter *alphabet* (list #\a #\A #\b #\B #\@ #\` #\[ #\{ (code-char 0) (code-char 127)))
(defparameter *wide* (list #\k #\K #\s #\S (code-char #x212A) (code-char #x17F) (code-char #xE9) (code-char #xC9) (code-char #x3B1) (code-char #x391)))
(defun rs (n al) (let ((s (make-string n))) (dotimes (i n s) (setf (char s i) (nth (rnd (length al)) al)))))
(defun kinds (s)
  (append (list s (make-array (length s) :element-type 'character :fill-pointer (length s) :initial-contents s))
          (if (every (lambda (c) (< (char-code c) 128)) s) (list (coerce s 'base-string)) nil)))

(dolist (al (list *alphabet* *wide*))
  (dolist (tn '(nil eql char= char-equal))
    (let ((test (if tn (symbol-function tn) nil)) (n 0) (ok t))
      (dotimes (r 400)
        (let* ((s (rs (rnd 40) al)) (p (rs (+ 1 (rnd 3)) al)) (fe (= 0 (rnd 2)))
               (s2 (rnd (+ 1 (length s)))) (e2 (+ s2 (rnd (+ 1 (- (length s) s2)))))
               (s1 (rnd (length p)))
               (want (slow-search p s (or test #'eql) fe s1 (length p) s2 e2)))
          (dolist (sk (kinds s))
            (dolist (pk (kinds p))
              (incf n)
              (unless (eql want (if test
                                    (search pk sk :test test :from-end fe :start1 s1 :start2 s2 :end2 e2)
                                    (search pk sk :from-end fe :start1 s1 :start2 s2 :end2 e2)))
                (setq ok nil))))))
      (check (format nil "~a: ~:[ASCII~;beyond ASCII~], ~d random searches" (or tn "no test") (eq al *wide*) n) ok))))

(check "an empty pattern: the start, or the end from the end"
       (and (eql 0 (search "" "abc")) (eql 3 (search "" "abc" :from-end t)) (eql 1 (search "" "abc" :start2 1)) (eql 0 (search "" ""))))
(check "a pattern longer than the text, or than what is left of it"
       (and (null (search "abcd" "abc")) (null (search "ab" "ab" :start2 1)) (null (search "a" ""))))
(check "at the very start and the very end"
       (and (eql 0 (search "AB" "abxab" :test #'char-equal)) (eql 3 (search "AB" "abxab" :test #'char-equal :from-end t))))
(check ":KEY, :TEST-NOT, a symbol as :TEST and a closure"
       (and (eql 1 (search "BC" "abcd" :key #'char-upcase)) (eql 1 (search "a" "ab" :test-not #'eql))
            (eql 1 (search "BC" "abcd" :test 'char-equal)) (eql 1 (search "bc" "abcd" :test (lambda (a b) (char= a b))))))
(check "lists and vectors"
       (and (eql 1 (search '(2 3) '(1 2 3))) (eql 1 (search #(2 3) '(1 2 3))) (eql 1 (search '(#\b) "abc")) (eql 1 (search "b" '(#\a #\b)))))

(let* ((text (make-string 2000000 :initial-element #\x)) (t0 (get-internal-run-time)))
  (search "defpackage" text :test #'char-equal) (search "(export" text)
  (let ((ns (/ (* 1e9 (/ (- (get-internal-run-time) t0) internal-time-units-per-second)) 4000000)))
    (format t "~&  note  ~,1f ns a character~%" ns)
    (check "a search takes under 30 ns a character" (< ns 30))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
