;;;; test/flet-backquote-host.lisp -- run on the BUILD HOST (SBCL), whose reader gives the compiler
;;;; backquotes with their commas as structures.  A call, in one, to a local function that captures a
;;;; variable must be rewritten to that function's cell (compiler.lisp %FLET-REWRITE-CALLS); left
;;;; alone it named a global function that does not exist, and the image had NIL for its value.
;;;; Modus's own reader expands a backquote, so no test run in an image can see this.
;;;;   sbcl --dynamic-space-size 4096 --script test/flet-backquote-host.lisp   => FLET-BACKQUOTE-HOST PASS
(load (merge-pathnames "../lib/load-mvm.lisp" *load-truename*))
(setq *package* (or (find-package "MODUS-INT") (find-package "MODUS.MVM")))
(defparameter *bad* 0)
(defun live-calls (x)
  "The calls and references to MK that X would run: not those in quoted data."
  (cond ((sb-int:comma-p x) (live-calls (sb-int:comma-expr x)))
        ((atom x) 0)
        ((eq (car x) 'quote) 0)
        ((and (eq (car x) 'function) (eq (cadr x) 'mk)) 1)
        (t (+ (if (eq (car x) 'mk) 1 0) (loop for r on x while (consp r) sum (live-calls (car r)))))))
(defun check (text &key keeps)
  (let* ((out (%flet-rewrite-calls (read-from-string text) '(mk) '(cell-mk)))
         (n (live-calls out))
         (data (search "MK" (prin1-to-string (subst 'c 'cell-mk out)))))
    (unless (and (eql n 0) (if keeps data t))
      (incf *bad*) (format t "FAIL ~a~%  gave ~s~%" text out))))
(check "`(l ,(mk 1))")
(check "`(l ,@(mapcar (lambda (b) (mk b)) bs))")
(check "`(l ,@(mapcar #'mk bs))")
(check "(foo `(l . ,(mk 1)))")
(check "`(let* (,@(mapcar (lambda (b) (let ((i (mk b))) (if i 1 b))) bs) ,@(mapcar (lambda (s) `(,s (save))) ss)) 1)")
(check "`(l `(m ,(n ,(mk 1))))")
(check "`#(l ,(mk 1))")
(check "`((mk 1) ,(mk 2))" :keeps t)       ; the template's own MK is data
(if (eql *bad* 0) (format t "FLET-BACKQUOTE-HOST PASS~%") (progn (format t "~d FAILED~%" *bad*) (sb-ext:exit :code 1)))
