;;;; test/redefine-kernel-callers.lisp -- a runtime redefinition of a function
;;;; compiled into the IMAGE reaches the image's own callers, which call it by a
;;;; direct BL / CALL (mvm-eval.lisp, REDEFINING A KERNEL FUNCTION).
;;;;   modus --script test/redefine-kernel-callers.lisp   => REDEFINE-KERNEL PASS
;;;; STRING-CAPITALIZE (kernel) calls ALPHANUMERICP (kernel) per character.  The
;;;; redefinitions only misreport #\q / #\a, so the reader and printer keep working
;;;; meanwhile.  (It was STRING-UPCASE and LOWER-CASE-P, until STRING-UPCASE stopped
;;;; calling LOWER-CASE-P for speed and the test no longer reached a kernel caller.)
;;;; Part 4 is the &REST case: LOAD (kernel) calls CLOSE (kernel, &rest) with
;;;; its rest list PRE-PACKED by the caller, a convention only the callee knows.
(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok   ~A~%" name)
      (progn (setq *fails* (+ *fails* 1)) (format t "FAIL ~A: ~S, want ~S~%" name got want))))
(check "before" (string-capitalize "aqb") "Aqb")
(defvar *orig* (fdefinition 'alphanumericp))
(defvar *calls* 0)
;; 1. advice: the kernel caller sees it, and the OLD object still runs the old code
(setf (fdefinition 'alphanumericp)
      (lambda (c) (setq *calls* (+ *calls* 1)) (if (char= c #\q) nil (funcall *orig* c))))
(check "setf fdefinition reaches the kernel caller" (string-capitalize "aqb") "AqB")
(check "the old object runs the original" (funcall *orig* #\q) t)
(check "the advice ran" (> *calls* 0) t)
;; 2. DEFUN: interpreted first, native once hot
(defun alphanumericp (c) (if (char= c #\a) nil (funcall *orig* c)))
(check "defun reaches the kernel caller" (string-capitalize "aqb") "aQb")
(dotimes (i 300) (string-capitalize "aqb"))
(check "and still after the hot JIT" (string-capitalize "aqb") "aQb")
;; 3. the original object back
(setf (fdefinition 'alphanumericp) *orig*)
(check "restored" (string-capitalize "aqb") "Aqb")
(check "restored, called directly" (alphanumericp #\q) t)
;; 4. a kernel function with &rest, which kernel callers call PRE-PACKED
(defvar *close-orig* (fdefinition 'close))
(defvar *closes* 0)
(defvar *rk-file* (concatenate 'string (or (sb-ext:posix-getenv "TMPDIR") "/tmp")
                               "/modus-redefine-kernel-callers.lisp"))
(with-open-file (o *rk-file* :direction :output :if-exists :supersede)
  (format o "(defvar *rk-loaded* 42)~%"))
(setf (fdefinition 'close)
      (lambda (stream &rest args) (setq *closes* (+ *closes* 1)) (apply *close-orig* stream args)))
(check "LOAD through an advised CLOSE" (progn (load *rk-file*) *rk-loaded*) 42)
(check "the kernel's pre-packed call reached the advice" (> *closes* 0) t)
(setf (fdefinition 'close) *close-orig*)
(setq *closes* 0)
(load *rk-file*)
(check "restored CLOSE" *closes* 0)
;; 5. runtime code compiled BEFORE the redefinition: its call of the image function, and #'
(defun rk-call (c) (alphanumericp c))
(defun rk-fn () (function alphanumericp))
(compile 'rk-call) (compile 'rk-fn)
(check "compiled caller, before" (rk-call #\q) t)
(check "compiled #', before" (funcall (rk-fn) #\q) t)
(setf (fdefinition 'alphanumericp) (lambda (c) (if (char= c #\q) nil (funcall *orig* c))))
(check "a compiled caller sees the redefinition" (rk-call #\q) nil)
(check "and so does its #'" (funcall (rk-fn) #\q) nil)
(setf (fdefinition 'alphanumericp) *orig*)
(check "restored for the compiled caller" (rk-call #\q) t)
(check "and its #'" (funcall (rk-fn) #\q) t)
;; 6. a new definition that counts its arguments, called by code that may leave the count out
(setf (fdefinition 'alphanumericp)
      (lambda (&rest args) (if (= (length args) 1) (apply *orig* args) nil)))
(check "&rest in place of a fixed argument list" (string-capitalize "aqb") "Aqb")
(setf (fdefinition 'alphanumericp) *orig*)
;; 7. an image function first redefined AFTER runtime code that calls it was compiled
(defun rk-late (x) (nstring-upcase x))
(compile 'rk-late)
(check "a compiled caller, before the first redefinition" (rk-late (copy-seq "abc")) "ABC")
(defvar *upcase-orig* (fdefinition 'nstring-upcase))
(setf (fdefinition 'nstring-upcase) (lambda (x &key start end) start end (list :new x)))
(check "and after it" (rk-late "abc") '(:new "abc"))
(setf (fdefinition 'nstring-upcase) *upcase-orig*)
(check "restored for it" (rk-late (copy-seq "abc")) "ABC")
(format t "REDEFINE-KERNEL ~A~%" (if (zerop *fails*) "PASS" "FAIL"))
(finish-output)
(unless (zerop *fails*) (sb-ext:exit :code 1 :abort t))
