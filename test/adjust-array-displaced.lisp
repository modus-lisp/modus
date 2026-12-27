;;;; test/adjust-array-displaced.lisp -- ADJUST-ARRAY and :DISPLACED-TO, in more than one
;;;; dimension and more than once.  ./modus --script test/adjust-array-displaced.lisp ; SBCL
;;;; passes too.  An array of two dimensions adjusted onto other storage came back a vector of
;;;; its first: cortez, whose TV screens are such arrays, drew nothing.

(defvar *bad* 0)
(defun check (what got want)
  (unless (equalp got want)
    (incf *bad*)
    (format t "FAIL ~a: got ~s want ~s~%" what got want)))
(defmacro refused (&body body)
  `(handler-case (progn ,@body :no-error) (error () :refused)))
(defun view (a) (multiple-value-list (array-displacement a)))
(defun id (x) x)
(declaim (notinline id))

(dolist (type '(bit t (unsigned-byte 8) character double-float))
  (let* ((zero (case type (character #\0) (double-float 0d0) (t 0)))
         (one (case type (character #\1) (double-float 1d0) (t 1)))
         (v (make-array 4096 :element-type type :initial-element zero)))
    (flet ((lit () (prog1 (loop for i below 4096 when (eql (aref v i) one) collect i) (fill v zero))))
      (dolist (from (list (lambda () (make-array '(4 32) :element-type type :displaced-to v :adjustable t))
                          (lambda () (make-array '(4 32) :element-type type :adjustable t :initial-element zero))
                          (lambda () (make-array '(4 32) :element-type type :initial-element zero))))
        (let* ((a (funcall from))
               (b (adjust-array a '(4 32) :displaced-to v :displaced-index-offset 320)))
          (when (adjustable-array-p a) (check (list type :same-array) (eq a b) t))
          (check (list type :dims) (array-dimensions b) '(4 32))
          (check (list type :rank) (array-rank b) 2)
          (check (list type :total) (array-total-size b) 128)
          (check (list type :displaced) (list (eq (first (view b)) v) (second (view b))) '(t 320))
          (check (list type :element-type) (array-element-type b) (array-element-type v))
          (setf (aref b 1 1) one (aref b (id 3) (id 31)) one)
          (check (list type :read) (list (aref b 1 1) (aref b (id 3) (id 31)) (aref b 0 0)) (list one one zero))
          (setf (row-major-aref b 2) one)
          (check (list type :where) (lit) '(322 353 447))
          ;; again, another shape, another place
          (let ((c (adjust-array b '(2 64) :element-type type :displaced-to v :displaced-index-offset 640)))
            (setf (aref c 1 1) one)
            (check (list type :again) (list (array-dimensions c) (lit)) '((2 64) (705))))
          ;; and off it: the elements in both shapes are kept
          (setf (aref v 641) one)
          (let ((c (adjust-array b '(3 3) :initial-element one)))
            (check (list type :off) (list (array-dimensions c) (first (view c)) (aref c 0 0) (aref c 0 1) (aref c 2 2))
                   (list '(3 3) nil zero one one))
            (setf (aref c 0 0) one)
            (check (list type :off-is-apart) (lit) '(641))))))))

;; an array of three dimensions, and a target of two
(let* ((v (make-array '(10 10) :initial-element 0))
       (a (adjust-array (make-array '(2 2 2) :adjustable t) '(2 3 4) :displaced-to v :displaced-index-offset 7)))
  (setf (aref a 1 2 3) :x)
  (check :three (list (array-dimensions a) (aref v 3 0)) '((2 3 4) :x)))

;; a vector adjusted from one storage onto another, then off it
(let* ((v (vector 0 1 2 3 4 5 6 7)) (w (vector 10 11 12 13 14 15 16 17))
       (a (make-array 4 :displaced-to v :adjustable t)))
  (setq a (adjust-array a 4 :displaced-to w :displaced-index-offset 2))
  (check :moved (coerce a 'list) '(12 13 14 15))
  (setq a (adjust-array a 5 :initial-element 9))
  (check :kept-from-the-last (coerce a 'list) '(12 13 14 15 9)))
(let* ((v (vector 1 2)) (a (adjust-array (make-array '() :adjustable t :initial-element 0) '() :displaced-to v :displaced-index-offset 1)))
  (check :rank-0 (aref a) 2)
  (check :rank-0-off (aref (adjust-array a '())) 2))

;; no displacement, said so
(check :nil (adjust-array (make-array '(2 2) :adjustable t :initial-element 3) '(2 3) :displaced-to nil :initial-element 9)
       #2A((3 3 9) (3 3 9)))

;; refused
(let ((v (vector 0 1 2 3 4 5 6 7)))
  (check :make-fits (length (make-array 3 :displaced-to v :displaced-index-offset 5)) 3)
  (check :make-too-small (refused (id (make-array 9 :displaced-to v))) :refused)
  (check :make-too-small-2 (refused (id (make-array '(3 3) :displaced-to v))) :refused)
  (check :make-too-far (refused (id (make-array 4 :displaced-to v :displaced-index-offset 5))) :refused)
  (check :make-bits (refused (id (make-array 9 :element-type 'bit :displaced-to (make-array 8 :element-type 'bit)))) :refused)
  (check :adjust-too-small (refused (adjust-array (make-array 4 :adjustable t) 9 :displaced-to v)) :refused)
  (check :adjust-too-small-2 (refused (adjust-array (make-array '(2 2) :adjustable t) '(3 3) :displaced-to v)) :refused)
  (check :rank-1-2 (refused (adjust-array (id (make-array 4 :adjustable t)) (id '(2 2)))) :refused)
  (check :rank-2-1 (refused (adjust-array (id (make-array '(2 2) :adjustable t)) (id 4))) :refused)
  (check :simple-rank (refused (adjust-array (id (make-array 4)) (id '(2 2)))) :refused)
  (check :fill-pointer (refused (adjust-array (id (make-array '(2 2) :adjustable t)) '(2 2) :fill-pointer 1)) :refused))

(format t "adjust-array-displaced: ~:[~d failed~;PASS~]~%" (zerop *bad*) *bad*)
(finish-output)
#+sbcl (sb-ext:exit :code (if (zerop *bad*) 0 1))
#-sbcl (unless (zerop *bad*) (error "adjust-array-displaced: FAIL"))
