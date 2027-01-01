;;;; test/pea-surfaces.lisp -- modus's compatibility surfaces (SB-*, ASDF, SCL, stream
;;;; classes) from the pea PEA-SURFACES-PACK writes.  Run through test/pea-surfaces.sh:
;;;;   *PEA-MODE* :WRITE            writes *PEA-DIR*surfaces.pea, and it again to run in place;
;;;;   *PEA-MODE* NIL / :MEM / :PLACE / :CACHED  installs every surface from its source, from the
;;;;                                pea, from the pea left in its file, or (the stream classes from
;;;;                                source) from the compile cache, and writes to *PEA-DIR*NAME.txt
;;;;                                what every symbol of their packages has come to be.

(load (merge-pathnames "../lib/pea.lisp" *load-truename*))
(setq *pea-trust* :any)
(defun rel (n) (concatenate 'string *pea-dir* n))

;; by name, at run time: a package this file named would be installed as it is read
(defun in (package name &rest args) (apply (find-symbol name package) args))

(defun what (s)
  (list (package-name (symbol-package s)) (symbol-name s)
        (and (fboundp s) (cond ((macro-function s) :macro)
                               ((typep (fdefinition s) 'generic-function)
                                (list :generic (ignore-errors (length (in "SB-MOP" "GENERIC-FUNCTION-METHODS" (fdefinition s))))))
                               (t :function)))
        (and (fboundp (list 'setf s)) :setf)
        (and (boundp s) (if (constantp s) :constant :variable))
        (let ((c (find-class s nil)))
          (and c (list :class (mapcar (lambda (x) (princ-to-string (class-name x)))
                                      (in "SB-MOP" "CLASS-DIRECT-SUPERCLASSES" c)))))))

;; An image's own functions are there whether or not anything has interned their names yet, and
;; compiling a surface interns some.  So in the packages it starts with, the names are those the
;; source left (names.lisp), and each must be the same thing here.
(defvar *base* (mapcar #'package-name (copy-list (symbol-value (find-symbol "*ALL-PACKAGES*" "MODUS-INT")))))

(defun base-names ()
  (if *pea-mode*
      (with-open-file (s (rel "names.lisp")) (read s))
      (let ((out nil))
        (dolist (p *base* out)
          (do-symbols (s p)
            (when (and (eq (symbol-package s) (find-package p)) (not (keywordp s)) (or (fboundp s) (boundp s) (find-class s nil)))
              (push (list p (symbol-name s)) out)))))))

(defun state ()
  (let ((out nil) (names (base-names)))
    (unless *pea-mode*
      (with-open-file (s (rel "names.lisp") :direction :output :if-exists :supersede) (prin1 names s)))
    (dolist (n names) (push (format nil "~s" (what (intern (second n) (first n)))) out))
    (dolist (p (remove-if (lambda (p) (member (package-name p) *base* :test #'string=)) (list-all-packages)))
      (let ((ext nil) (own nil))
        (do-external-symbols (s p) (push (symbol-name s) ext))
        (do-symbols (s p)
          (when (and (eq (symbol-package s) p) (not (keywordp s))
                     (or (fboundp s) (boundp s) (find-class s nil)))
            (push (format nil "~s" (what s)) own)))
        (push (format nil "~s" (list :package (package-name p) (sort (copy-list (package-nicknames p)) #'string<)
                                     (sort (mapcar #'package-name (package-use-list p)) #'string<)
                                     (sort (remove-duplicates ext :test #'string=) #'string<)))
              out)
        (setq out (append (remove-duplicates (sort own #'string<) :test #'string=) out))))
    (sort out #'string<)))

(case *pea-mode*
  (:write
   (format t "~&  ok    ~d surfaces written~%" (pea-surfaces-pack (rel "surfaces.pea")))
   (pea-for-place (rel "surfaces.pea") (rel "in-place.pea")))
  (t
   (when (member *pea-mode* '(:mem :place))
     (let ((n (getf (pea-preload (if (eq *pea-mode* :mem) (rel "surfaces.pea") (pea-open (rel "in-place.pea")))) :files)))
       (format t "~&  ~a  ~d of the pea's files usable~%" (if (> n 0) "ok  " "FAIL") n)))
   (let ((a (get-internal-real-time)) (hits (getf (modus-int::fasl-stats) :hits)))
     (find-package "SCL") (find-package "SB-THREAD") (find-package "ASDF")
     (funcall (find-symbol (concatenate 'string "%ENSURE-GRAY" "-STREAMS") "COMMON-LISP-USER"))
     (let ((n (- (getf (modus-int::fasl-stats) :hits) hits)))
       (format t "~&  ~a  ~d replayed, in ~d ms~%" (if (or (null *pea-mode*) (= n (if (eq *pea-mode* :cached) 3 4))) "ok  " "FAIL") n
               (round (* 1000 (- (get-internal-real-time) a)) internal-time-units-per-second))))
   (let ((m (in "SB-THREAD" "MAKE-MUTEX" :name "x")))
     (format t "~&  ~a  used~%"
             (if (and (eq (eval (list (find-symbol "WITH-MUTEX" "SB-THREAD") (list m) :in)) :in)
                      (in "UIOP" "VERSION<=" "3.1" "3.3")
                      (string= (in "UIOP" "SYMBOL-CALL" :cl :string-upcase "a") "A"))
                 "ok  " "FAIL")))
   (with-open-file (s (rel (format nil "~(~a~).txt" *pea-mode*)) :direction :output :if-exists :supersede)
     (dolist (l (state)) (write-line l s)))))
