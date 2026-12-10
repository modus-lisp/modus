;;;; keyword-args.lisp — functions that parse &REST keywords themselves refuse bad lists.
;;;;
;;;;   ./modus --script test/keyword-args.lisp
;;;;   sbcl --script test/keyword-args.lisp          (the reference)
;;;;
;;;; CLHS 3.5.1.6: an odd number of keyword arguments, or an unknown key without
;;;; :ALLOW-OTHER-KEYS true, is a PROGRAM-ERROR in a safe call.  MAKE-HASH-TABLE
;;;; ignored both without a word, and OPEN signalled a plain SIMPLE-ERROR (or read
;;;; past an odd list) -- neither is in ansi-test.  Exits 0 only if every check holds.

(defvar *fail* 0)
(defvar *checks* 0)
(defun outcome (f)
  (handler-case (progn (funcall f) :no-error)
    (program-error () 'program-error)
    (error (e) (type-of e))))
(defmacro chk (want form)
  `(let ((got (outcome (lambda () ,form))))
     (incf *checks*)
     (unless (eq got ,want) (incf *fail*))
     (format t "~&~:[FAIL~;ok  ~] ~s => ~s~%" (eq got ,want) ',form got)))

(defvar *null* (if (probe-file "/dev/null") "/dev/null" "NUL"))

(chk 'program-error (make-hash-table :test))
(chk 'program-error (make-hash-table :test 'eq :size))
(chk 'program-error (make-hash-table :colour 'blue))
(chk :no-error (make-hash-table :colour 'blue :allow-other-keys t))
(chk :no-error (make-hash-table :test 'equal :size 10 :rehash-size 2 :rehash-threshold 1))
(chk :no-error (make-hash-table))
(chk 'program-error (open *null* :direction))
(chk 'program-error (open *null* :colour 'blue))
(chk :no-error (close (open *null* :colour 'blue :allow-other-keys t)))
(chk :no-error (close (open *null* :direction :input)))

;;; Found by calling every CL function SBCL gives an &KEY lambda list with an
;;; unknown key, an odd list and :ALLOW-OTHER-KEYS T, on both (2026-12-10).
;;; APPLY, so neither compiler sees the bad call.
(defvar *bogus* '(:colour blue))
(defvar *odd* '(:colour))
(defvar *aok* '(:allow-other-keys t :colour blue))
(chk 'program-error (apply #'close (make-string-output-stream) *bogus*))
(chk 'program-error (apply #'close (make-string-output-stream) *odd*))
(chk :no-error (apply #'close (make-string-output-stream) *aok*))
(chk 'program-error (apply #'make-pathname *bogus*))
(chk 'program-error (apply #'make-pathname :name "a" *odd*))
(chk :no-error (apply #'make-pathname :name "a" *aok*))
(chk 'program-error (apply #'directory "/kw-no-such-dir/*.*" *bogus*))
(chk 'program-error (apply #'directory "/kw-no-such-dir/*.*" *odd*))
(chk :no-error (apply #'directory "/kw-no-such-dir/*.*" *aok*))
(chk 'program-error (apply #'ensure-directories-exist "./" *bogus*))
(chk 'program-error (apply #'ensure-directories-exist "./" *odd*))
(chk :no-error (apply #'ensure-directories-exist "./" :verbose nil *aok*))
(chk 'program-error (apply #'translate-pathname "a.b" "*.b" "*.c" *bogus*))
(chk 'program-error (apply #'translate-pathname "a.b" "*.b" "*.c" *odd*))
(chk :no-error (apply #'translate-pathname "a.b" "*.b" "*.c" *aok*))
(chk 'program-error (apply #'parse-namestring "a.b" nil "a.b" *bogus*))
(chk :no-error (apply #'parse-namestring "a.b" nil "a.b" *aok*))
(chk 'program-error (apply #'compile-file-pathname "a.lisp" *odd*))
(chk :no-error (apply #'compile-file-pathname "a.lisp" *bogus*))
;;; An invalid initarg is "an error" (CLHS 7.1.2); SBCL's is a PROGRAM-ERROR.
(defclass kw-test-class () ((a :initarg :a)))
(chk 'program-error (apply #'make-instance 'kw-test-class *bogus*))
(chk :no-error (apply #'make-instance 'kw-test-class *aok*))
(chk 'program-error (apply #'reinitialize-instance (make-instance 'kw-test-class) *bogus*))

(format t "~&~d checks, ~d failed~%" *checks* *fail*)
(format t "~A~%" (if (zerop *fail*) "KEYWORD-ARGS: PASS" "KEYWORD-ARGS: FAIL"))
