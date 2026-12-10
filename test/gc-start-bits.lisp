;;;; test/gc-start-bits.lisp — the collector's object-start and cons-kind bits
;;;; (set on every allocation, and again for every survivor it copies): lists,
;;;; vectors, strings and conses interleaved, kept across many collections and
;;;; checked whole afterwards.
;;;; Run: ./modus --load test/gc-start-bits.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun gcs-collect ()
  (let ((f (find-symbol "GC" "SB-EXT")))
    (when (and f (fboundp f)) (funcall f :full t))))

(defvar *kept* (make-array 4000))
(defun gcs-make (i)
  (case (mod i 4)
    (0 (list i (* 2 i) (cons i (- i))))
    (1 (let ((v (make-array 3))) (setf (aref v 0) i (aref v 1) (list i) (aref v 2) (format nil "s~d" i)) v))
    (2 (format nil "str-~d" i))
    (t (cons (cons i i) (vector i)))))
(defun gcs-ok (i x)
  (case (mod i 4)
    (0 (equal x (list i (* 2 i) (cons i (- i)))))
    (1 (and (vectorp x) (eql (aref x 0) i) (equal (aref x 1) (list i)) (equal (aref x 2) (format nil "s~d" i))))
    (2 (equal x (format nil "str-~d" i)))
    (t (and (consp x) (equal (car x) (cons i i)) (equalp (cdr x) (vector i))))))

;; fill, then keep replacing a slice with fresh objects while garbage piles up
(dotimes (i 4000) (setf (aref *kept* i) (gcs-make i)))
(dotimes (round 30)
  (dotimes (j 20000) (cons j j))                       ; garbage
  (loop for i from (* 100 round) below (+ (* 100 round) 100)
        do (setf (aref *kept* (mod i 4000)) (gcs-make (mod i 4000))))
  (when (zerop (mod round 5)) (gcs-collect)))
(gcs-collect)
(check "4000 kept objects of four kinds survive 30 rounds and full collections intact"
       (loop for i below 4000 always (gcs-ok i (aref *kept* i))))

(let ((big (loop for i below 200000 collect (cons i (list i)))))
  (gcs-collect)
  (check "a 200,000-element list of fresh conses survives a full collection"
         (loop for e in big for i from 0 always (and (eql (car e) i) (equal (cdr e) (list i))))))

(let ((h (make-hash-table :test 'equal)))
  (dotimes (i 20000) (setf (gethash (format nil "k~d" i) h) (list i)))
  (gcs-collect)
  (check "an EQUAL hash table of 20,000 string keys still finds them all"
         (loop for i below 20000 always (equal (gethash (format nil "k~d" i) h) (list i)))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
