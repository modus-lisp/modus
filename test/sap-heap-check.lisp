;;;; sap-heap-check.lisp -- MAKING A SAP CHECKS THE HEAP LIMIT, LIKE ANY ALLOCATION.
;;;;
;;;;   ./modus --script test/sap-heap-check.lisp
;;;;
;;;; MAKE-SAP and MAKE-SAP-RAW allocated with no check in front (compiler.lisp,
;;;; COMPILE-MAKE-SAP): a loop that made nothing else ran past the limit and out of the
;;;; semispace, over whatever was there.  Each kind here is made until the heap has been
;;;; filled more than once, with a list live across it.
;;;;
;;;; The collection now happens AT the check, where MAKE-SAP-RAW's address is a raw word in a
;;;; register, and the collector rewrites a word that spells a pointer to a live object.  So the
;;;; address wrapped is such a word -- a live cons itself -- and the SAP must hold what it was.

(defvar *live* (loop for i below 20000 collect (list i (* i 3))))
(defun live-ok ()
  (let ((i 0))
    (dolist (e *live* (= i 20000))
      (unless (and (consp e) (eql (car e) i) (eql (cadr e) (* i 3))) (return nil))
      (incf i))))
(defun make-saps (n)
  (declare (fixnum n))
  (let ((s nil) (bad 0))
    (dotimes (i n) (setq s (make-sap (+ 4096 i))) (unless (eql (sap-address s) (+ 4096 i)) (incf bad)))
    bad))
(defun make-raw-saps (n c)
  (declare (fixnum n))
  (let ((s nil) (bad 0))
    (dotimes (i n)
      (let ((w (modus-int::%val->word c)))
        (setq s (make-sap-raw c))
        (unless (eql (sap-address s) w) (incf bad))))
    bad))
(mapc #'compile '(live-ok make-saps make-raw-saps))

(defvar *ok* t)
;; About 1.4 semispaces of them: 32 bytes each on x64 and aarch64 (0.7 of the 16-byte ones they
;; once were), 16 elsewhere; and on a 32-bit target the size reads as half of what it is.
(defvar *n* (floor (modus-int::%core-space-size)
                   (cond ((or (find :x86-64 *features*) (find :arm64 *features*)) 23)
                         ((> most-positive-fixnum #xFFFFFFFF) 11)
                         (t 5))))
(defun run (name fn)
  (let* ((e (modus-int::%gc-epoch)) (bad (funcall fn)) (k (- (modus-int::%gc-epoch) e)) (live (live-ok)))
    (sb-ext:gc)
    (let ((ok (and (eql bad 0) (> k 0) live (live-ok))))
      (unless ok (setq *ok* nil))
      (format t "  ~:[FAIL~;ok  ~] ~a: ~d made, ~d collections, ~d wrong addresses, live list ~:[broken~;intact~]~%"
              ok name *n* k bad live)
      (finish-output))))
(run "MAKE-SAP" (lambda () (make-saps *n*)))
(let ((c (list 1 2 3))) (run "MAKE-SAP-RAW" (lambda () (make-raw-saps *n* c))))
(format t "sap-heap-check: ~a~%" (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
