;;;; translate-in-translate.lisp -- a function the JIT's translator calls, replaced by a program's
;;;; own and made hot by that call (*JIT-TRANSLATING*, mvm/mvm-eval.lisp).  The Gray stream classes
;;;; make FORMAT a run-time DEFUN (here a plain one does), and x86-64's translator calls FORMAT
;;;; for every page: its build began inside the page's, which then got the other page's
;;;; addresses.  Nothing here may call FORMAT itself: it would be built then, outside any page.
;;;; Values hold on any image.
(defvar *bad* 0)
(defmacro twice (x) (let ((v (gensym))) `(let ((,v ,x)) (list ,v ,v :twice))))
(defun one (k)
  ;; each EVAL is a page of its own, called at once: by a macro's expander, by a closure
  (let* ((name (intern (concatenate 'string "M" (princ-to-string k))))
         (got (handler-case
                  (progn
                    (eval `(defmacro ,name (x &key (y ,k)) (list 'list x y (string-downcase "OK") ''q)))
                    (append (eval `(,name 1))
                            (funcall (eval `(let ((n ,k)) (lambda (x) (list (+ x n) (princ-to-string n))))) 1)
                            (eval `(twice ,k))))
                (error (c) (list :error (type-of c)))))
         (want (list 1 k "ok" 'q (+ 1 k) (princ-to-string k) k k :twice)))
    (unless (equal got want)
      (setq *bad* (+ *bad* 1))
      (when (< *bad* 5) (terpri) (princ "FAIL ") (prin1 (list k got :not want))))))
;; in one form: between two of a script's, what it has defined is built
(defvar *old-format* (symbol-function 'format))
(progn
  (one -1)
  (dotimes (k 40)
    ;; a new one each time, hot at its second or third call
    (setf (symbol-value (intern "*JIT-HOT-CALLS*" "MODUS-INT")) (+ 2 (mod k 5)))
    (eval '(defun format (to control &rest args) (apply *old-format* to control args)))
    (one k) (one (+ 100 k)))
  (setf (symbol-value (intern "*JIT-HOT-CALLS*" "MODUS-INT")) nil)
  (setf (symbol-function 'format) *old-format*))
(format t "~&TRANSLATE-IN-TRANSLATE ~a~%" (if (zerop *bad*) "ALL PASS" (format nil "~d FAILED" *bad*)))
(when (> *bad* 0) (sb-ext:exit :code 1 :abort t))
