;;;; test/big-module.lisp -- a DEFUN whose module is far over +JIT-WHOLE-BYTES+ (mvm/mvm-eval.lisp),
;;;; so that a native tier translates it a few functions at a time: closures that call one placed
;;;; before them, local functions that call each other, and names called late must all be right.
;;;;   IMAGE --non-interactive --load test/big-module.lisp

(defvar *bm-fails* 0)
(defun bm-check (name got want)
  (let ((ok (equal got want)))
    (format t "~&  ~:[FAIL~;ok  ~] ~a~@[ ~s~]~%" ok name (and (not ok) got))
    (unless ok (incf *bm-fails*))))

(defun bm-late (x) (* 2 x))

;; much code, whose value is X + 3 N
(defmacro bm-pad (x n)
  `(let ((a ,x) (v (list 1 2 3)))
     ,@(loop repeat n collect '(setq a (+ a (car v) (length (cdr v)))))
     a))

(defmacro bm-define (name closures pad)
  `(defun ,name (n)
     (labels ((down (k) (if (<= k 0) (list :done (bm-pad 0 ,pad)) (up (- k 1))))
              (up (k) (if (<= k 0) (list :up (bm-pad 0 ,pad)) (down (- k 1))))
              (self (k) (if (= k 0) 0 (+ 1 (self (- k 1)))))
              (shared (k) (bm-pad (bm-late k) ,pad)))
       (list (down n) (up n) (self n)
             (mapcar (lambda (f) (funcall f n))
                     (list ,@(loop for i below closures
                                   collect `(lambda (k)
                                              (handler-case
                                                  (if (= k 99)
                                                      (error "~d" ,i)
                                                      (let ((inner (lambda (j) (+ ,i (shared (+ j k))))))
                                                        (bm-pad (funcall inner ,i) ,pad)))
                                                (error (c) (list ,i (princ-to-string c))))))))))))

(bm-define bm-small 2 2)
(bm-define bm-big 8 120)

(defun bm-want (n closures pad)
  (let ((p (* 3 pad)))
    (list (list (if (evenp n) :done :up) p) (list (if (evenp n) :up :done) p) n
          (loop for i below closures
                collect (if (= n 99) (list i (princ-to-string i)) (+ i (* 2 (+ i n)) p p))))))

(dolist (n '(0 1 6 7 99))
  (bm-check (format nil "small ~d" n) (bm-small n) (bm-want n 2 2))
  (bm-check (format nil "big ~d" n) (bm-big n) (bm-want n 8 120)))
;; collected, and a name it calls redefined
(let ((junk nil)) (dotimes (i 200000) (push i junk)) (setq junk nil))
(defun bm-late (x) (* 3 x))
(bm-check "after a redefinition" (fourth (bm-big 2)) (loop for i below 8 collect (+ i (* 3 (+ i 2)) 720)))
(defun bm-internal (name) (and (find-package "MODUS-INT") (find-symbol name "MODUS-INT")))
(let ((m (bm-internal "*JIT-MODULE-REGISTRY*")))
  (when (and m (boundp m) (hash-table-p (symbol-value m)))
    (maphash (lambda (k v) (when (and (search "BM-BIG" (princ-to-string k)) (consp v))
                             (format t "~&  big module: ~d bytes in ~d functions~%"
                                     (reduce #'+ (mapcar #'third (third v))) (length (third v)))))
             (symbol-value m))))
;; a hosted 32-bit or riscv tier that is on made native code of it: nothing wrong shows in the values
(dolist (tier '("N386" "NPPC" "NARM" "NRV" "N68"))
  (let ((r (bm-internal (format nil "*~a-REFUSED*" tier))) (off (bm-internal (format nil "*~a-OFF*" tier))))
    (when (and r (boundp r) (not (and off (boundp off) (symbol-value off))))
      (bm-check (format nil "~a refused none of it" tier)
                (remove-if-not (lambda (x) (search "BM-" (princ-to-string (car x)))) (symbol-value r)) nil))))
(format t "~&big-module: ~:[~d FAILED~;PASS~]~%" (= *bm-fails* 0) *bm-fails*)
(sb-ext:exit :code (if (= *bm-fails* 0) 0 1))
