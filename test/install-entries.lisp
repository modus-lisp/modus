;;;; test/install-entries.lisp -- INSTALL-FROM-ENTRIES (lib/install-tarball.lisp),
;;;; the installer a machine without files uses for a pea: an archive as entries
;;;; read on demand, its own systems installed dependencies first, each once.
;;;;   IMAGE --non-interactive --load test/install-entries.lisp

(defvar *ie-order* nil)
(defvar *ie-reads* nil)
(defvar *ie-fails* 0)
(defun ie-check (name ok)
  (format t "~&  ~:[FAIL~;ok~] ~a~%" ok name)
  (unless ok (incf *ie-fails*)))

(defun ie-entry (path text)
  (cons path (lambda ()
               (push path *ie-reads*)
               (map '(vector (unsigned-byte 8)) #'char-code text))))

(defun ie-file (name)
  (ie-entry (format nil "pkg/src/~a.lisp" name)
            (format nil "(in-package :cl-user)~%(push ~s *ie-order*)~%" name)))

(defparameter *ie-entries*
  (list (ie-entry "pkg/aaa.asd" "(defsystem \"aaa\" :components ((:file \"src/wrong\")))")
        (ie-entry "pkg/pkg.asd"
                  "(defsystem \"pkg\" :depends-on (\"pkg/mid\" \"pkg/low\" \"elsewhere\" (:feature :no-such-feature \"pkg/never\"))
  :components ((:module \"src\" :components ((:file \"top\")))))
(defsystem \"pkg/low\" :components ((:module \"src\" :components ((:file \"low\")))))
(defsystem \"pkg/mid\" :depends-on ((:version \"pkg/low\" \"1\") (:feature (:not :no-such-feature) \"pkg/cond\"))
  :components ((:module \"src\" :components ((:file \"mid\")))))
(defsystem \"pkg/cond\" :depends-on (\"pkg/low\") :components ((:module \"src\" :components ((:file \"cond\")))))
(defsystem \"pkg/never\" :components ((:module \"src\" :components ((:file \"never\")))))
(defsystem \"pkg/other\" :depends-on (\"pkg\") :components ((:module \"src\" :components ((:file \"other\")))))")
        ;; str's .asd reads its README beside it, when it is read
        (ie-entry "pkg/reads.asd"
                  "(defsystem \"reads\" :components ((:module \"src\" :components ((:file \"reads\"))))
  :long-description #.(uiop:read-file-string (uiop:subpathname *load-pathname* \"README.md\")))")
        (ie-entry "pkg/README.md" "read me")
        (ie-file "reads") (ie-file "top") (ie-file "low") (ie-file "mid") (ie-file "cond")
        (ie-file "never") (ie-file "other") (ie-file "wrong")))

(defun ie-install (&rest systems)
  (setq *ie-order* nil *ie-reads* nil)
  (modus-int::install-from-entries *ie-entries* systems))

(let ((names (ie-install "pkg")))
  (ie-check "its own systems first, each once" (equal (reverse *ie-order*) '("low" "cond" "mid" "top")))
  (ie-check "the names, in order" (equal names '("pkg/low" "pkg/cond" "pkg/mid" "pkg")))
  (ie-check "the .asd read once" (= 1 (count "pkg/pkg.asd" *ie-reads* :test #'string=)))
  (ie-check "a file not loaded is not read"
            (not (or (member "pkg/src/never.lisp" *ie-reads* :test #'string=)
                     (member "pkg/src/other.lisp" *ie-reads* :test #'string=)))))
(ie-install "pkg/low" "pkg/mid" "pkg" "pkg/other")
(ie-check "an order the caller gives: nothing twice"
          (equal (reverse *ie-order*) '("low" "cond" "mid" "top" "other")))
(ie-install "pkg/low")
(ie-check "one system alone" (equal *ie-order* '("low")))
(ie-check "an .asd that reads a file of the archive"
          (and (handler-case (ie-install "reads") (error (c) (format t "~&  ~a~%" c) nil))
               (equal *ie-order* '("reads"))))
(format t "~&install-entries: ~:[~d FAILED~;PASS~]~%" (zerop *ie-fails*) *ie-fails*)
(sb-ext:exit :code (if (= *ie-fails* 0) 0 1))
