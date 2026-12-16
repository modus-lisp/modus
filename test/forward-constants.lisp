;;;; test/forward-constants.lisp -- no translator uses a constant above its DEFCONSTANT.
;;;;
;;;; The translators are baked into images (the native tiers, the self-host), where the
;;;; compiler reads each file once, in order: a constant used before its definition is a
;;;; read of a global nothing sets, NIL.  SBCL loads the same file without complaint, and
;;;; the image only refuses to translate, so the code runs interpreted, slowly and right.
;;;;
;;;; Run: sbcl --script test/forward-constants.lisp   (exit 1 on a finding)

(defvar *here* (make-pathname :name nil :type nil :defaults *load-truename*))
(load (merge-pathnames "../lib/load-mvm.lisp" *here*))

(defun constant-name-p (s)
  (let ((n (symbol-name s)))
    (and (> (length n) 2) (char= (char n 0) #\+) (char= (char n (1- (length n))) #\+))))

(defun walk (x fn)
  (loop while (consp x) do (walk (pop x) fn))
  (when (and x (symbolp x)) (funcall fn x)))

(defun check-file (path)
  "A list of (CONSTANT . FORM-NAME) used above the constant's definition in PATH."
  (let ((uses nil) (bad nil) (*package* *package*))
    (with-open-file (in path)
      (loop for form = (read in nil in)
            until (eq form in)
            do (cond ((and (consp form) (eq (car form) 'in-package)) (eval form))
                     ((consp form)
                      (when (eq (car form) 'defconstant)
                        (dolist (u uses)
                          (when (eq (car u) (second form)) (pushnew u bad :test #'equal))))
                      (walk form (lambda (s)
                                   (when (constant-name-p s)
                                     (pushnew (cons s (and (consp (cdr form)) (second form)))
                                              uses :test #'equal))))))))
    bad))

(let ((n 0))
  (dolist (f (append (directory (merge-pathnames "../mvm/translate-*.lisp" *here*))
                     (directory (merge-pathnames "../mvm/jit-*-native.lisp" *here*))))
    (let ((bad (check-file f)))
      (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" (null bad) (file-namestring f))
      (dolist (b bad)
        (incf n)
        (format t "~&          ~a used in ~s before its DEFCONSTANT~%" (car b) (cdr b)))))
  (format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop n) n)
  (sb-ext:exit :code (if (zerop n) 0 1)))
