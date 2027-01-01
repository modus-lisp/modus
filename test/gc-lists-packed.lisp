;;;; test/gc-lists-packed.lisp -- lists of every shape over collections: long, circular, dotted, with shared
;;;; tails, crossed cars and cdrs; and (x64) a collection leaves a list's cells side by side.
(defvar *tenured* nil) (defvar *bad* 0) (defvar *n* 0) (defvar *live* nil) (defvar *other* nil) (defvar *junk* nil)
(defun is (what want got) (incf *n*) (unless (equal got want) (incf *bad*) (format t "FAIL ~a => ~s, not ~s~%" what got want)))
(defun collect () #+(or sbcl modus) (sb-ext:gc :full t))
(defun upto (n) (let ((l nil)) (dotimes (i n l) (push (- n i 1) l))))
(defun counts-p (l n) (loop for i from 0 for c on l always (eql (car c) i) finally (return (and (= i n) t))))
(defparameter *size* (if (> most-positive-fixnum (expt 2 40)) 200000 2000))
;; grown together, so their cells alternate
(setq *other* (make-array 50 :initial-element nil))
(dotimes (i 2000) (push i *live*) (dotimes (k 50) (push (cons i k) (svref *other* k))))
(defun intact () (and (loop for x in *live* for i downfrom 1999 always (eql x i)) (loop for k below 50 always (loop for x in (svref *other* k) for i downfrom 1999 always (and (eql (car x) i) (eql (cdr x) k)))) (= 2000 (length *live*) (length (svref *other* 49)))))
(dotimes (g 4) (collect) (is (list "fifty-one lists grown together" g) t (intact)))
(let* ((long (upto *size*)) (tail (list 7 8 9)) (a (list* 1 2 tail)) (b (list* 3 tail)) (dot (list* 1 2 3)) (ring (list 1 2 3)) (self (list 0)) (nest (upto 50)) (mid (nthcdr 1000 long)) (vec (vector a b tail long)) (deep nil))
  (setf (cdddr ring) nil (cdr (last ring)) ring (cdr self) self (car nest) nest) (dotimes (i 3000) (setq deep (list deep i)))
  (dotimes (g 3) (collect) (setq *junk* (upto 1000))
    (is (list "long" g) t (counts-p long *size*)) (is (list "a pointer into its middle" g) t (eq mid (nthcdr 1000 long)))
    (is (list "a shared tail" g) '(t t (1 2 7 8 9) (3 7 8 9)) (list (eq (cddr a) tail) (eq (cdr b) tail) a b))
    (is (list "dotted, circular, its own cdr and car" g) '((1 2 . 3) t t t 49) (list dot (eq (cdddr ring) ring) (eq (cdr self) self) (eq (car nest) nest) (car (last nest))))
    (is (list "from a vector" g) t (and (eq a (svref vec 0)) (eq b (svref vec 1)) (eq tail (svref vec 2)) (eq long (svref vec 3))))
    (is (list "nested by its cars" g) 3000 (loop for x = deep then (car x) while x count (integerp (cadr x))))))
#+modus
(is "side by side" t
    (or (not (member :x86-64 *features*))
        (let ((l nil) (o (make-array 50 :initial-element nil)))
          (dotimes (i 2000) (push i l) (dotimes (k 50) (push i (svref o k)))) (setq *junk* (list l o)) (collect) (setq l (first *junk*))
          (let ((near 0)) (loop for c on l while (cdr c) do (when (<= (abs (- (modus-int::%val->word (cdr c)) (modus-int::%val->word c))) 16) (incf near))) (> near 1900)))))
#-modus (is "side by side" t t)
;; an old generation: what is promoted, and what is made after and hung on it
#+modus (when (and (fboundp 'modus-int::gc-tenure) (member :x86-64 *features*)) (setq *tenured* (ignore-errors (funcall 'modus-int::gc-tenure) t)))
(dotimes (g 3) (let ((c (nthcdr 500 *live*))) (setf (cdr c) (cons (cadr c) (cddr c)))) (setq *junk* (upto 5000)) (collect) (is (list "over a tenured heap" g) t (intact)))
(format t "~d checks, ~d failed~a~%" *n* *bad* (if *tenured* ", some over an old generation" ""))
(when (/= *n* 26) (error "expected 26 checks, not ~d" *n*))
(if (= 0 *bad*) (format t "GC-LISTS-PACKED PASS~%") (error "GC-LISTS-PACKED FAIL"))
