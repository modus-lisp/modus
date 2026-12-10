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

(format t "~&~d checks, ~d failed~%" *checks* *fail*)
(format t "~A~%" (if (zerop *fail*) "KEYWORD-ARGS: PASS" "KEYWORD-ARGS: FAIL"))
