;;;; test/v5v6-float-sap.lisp -- a value the compiler keeps in V5/V6 survives the
;;;; float conversions and the SAP accesses.
;;;;
;;;;   ./modus --script test/v5v6-float-sap.lisp
;;;;
;;;; On x64 V5 and V6 live in RCX and RDX, and the :ITOF, :FTOI, :FCMP and
;;;; :SAP-REF*/:SAP-SET* arms used those two registers as scratch without saving
;;;; them.  V5/V6 are ordinary compiler temps, live across sub-forms: in
;;;; (svref w (+ i (setf (car (cdr v)) (%float-to-int x)))) the cons (cdr v) is
;;;; held in V5 while the float converts, and :SETCAR then wrote through the
;;;; float's bits -- a memory fault.  i386 always gave the right answers.  Each
;;;; function below is compiled, and holds a temp across one of those ops.
;;;; The SAP opcodes exist on x64 alone; the float checks run on every CLI.

(defvar *checks* 0)
(defvar *fails* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equal got want)
    (setq *fails* (+ *fails* 1))
    (format t "~&FAIL ~a~%   got  ~s~%   want ~s~%" name got want)))

(defmacro try (form)
  `(handler-case ,form (error (e) (list :error (princ-to-string e)))))

;;; :FTOI with (cdr v) held across it
(defun ftoi-held (v w i x) (svref w (+ i (setf (car (cdr v)) (%float-to-int x)))))
;;; :FTOI with sums held across it
(defun ftoi-sums (i j k x) (+ i (* j (if (< (+ i j) (+ k (%float-to-int x))) 1 2))))
;;; :ITOF with (cdr v) held across it
(defun itof-held (v w i x) (svref w (+ i (progn (setf (car (cdr v)) (%float-from-int x)) 1))))
;;; both, with three temps held
(defun both-held (v i j k x) (svref v (+ i (+ j (+ k (%float-to-int (%float-from-int x)))))))

;;; SAP access with (cdr v) held across it.  The SAP points into *BUF*'s
;;; bytes; nothing allocates between taking the address and the access.
#+(and x86-64 64-bit)
(progn
  (defvar *buf* (make-array 16 :element-type '(unsigned-byte 8) :initial-element 7))
  (defun sap-ref-held (v w i sap) (svref w (+ i (setf (car (cdr v)) (sap-ref-8 sap 0)))))
  (defun sap-set-held (v w i sap) (svref w (+ i (progn (setf (car (cdr v)) (sap-set-8 sap 1 3)) 1))))
  (compile 'sap-ref-held) (compile 'sap-set-held))

(dolist (f '(ftoi-held ftoi-sums itof-held both-held)) (compile f))

(defun run-sap ()
  #+(and x86-64 64-bit)
  (progn
    (chk "sap-ref-8, cons held"
         (try (let ((l (list 1 2)))
                (list (sap-ref-held l (vector 0 10 20 30 40 50 60 70 80 90) 1
                                    (make-sap (+ (%val->word *buf*) 7)))
                      l)))
         '(80 (1 7)))
    (chk "sap-set-8, cons held"
         (try (let ((l (list 1 2)))
                (list (sap-set-held l (vector 0 10 20 30 40) 1 (make-sap (+ (%val->word *buf*) 7)))
                      (aref *buf* 1))))
         '(20 3))))

(defun run-all ()
  (chk "ftoi, cons held"
       (try (let ((l (list 1 2))) (list (ftoi-held l (vector 0 10 20 30 40) 1 2d0) l)))
       '(30 (1 2)))
  (chk "ftoi, sums held" (try (ftoi-sums 1 2 3 4d0)) 3)
  (chk "itof, cons held"
       (try (let ((l (list 1 2))) (list (itof-held l (vector 0 10 20 30 40) 1 2) l)))
       '(20 (1 2d0)))
  (chk "itof+ftoi, three held" (try (both-held (vector 0 1 2 3 4 5 6 7 8 9) 1 2 3 2)) 8)
  (run-sap))

(defun main ()
  (run-all)
  (format t "~&v5v6-float-sap: ~d checks, ~d failed~%" *checks* *fails*)
  (sb-ext:exit :code (if (zerop *fails*) 0 1)))

(main)
