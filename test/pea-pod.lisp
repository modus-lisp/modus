;;;; test/pea-pod.lisp -- dependencies between peas, and a pod of them.
;;;; Run through test/pea-pod.sh, which runs this file in fresh images:
;;;;   *PEA-MODE* :WRITE  makes library A (a struct with a computed default, a
;;;;                      macro, an inline function) and B, which uses all
;;;;                      three of A's; writes each one's bytecode layer --
;;;;                      B's built against A -- and packs pods: both as
;;;;                      written; A edited (B's layer now stale); and both
;;;;                      with layers built against another "modus".
;;;;   *PEA-MODE* :READ   installs the pod named by *POD* in memory and
;;;;                      checks which layers were used and that B works;
;;;;                      with *VOUCH*, as only a pod of the SHA-256 given
;;;;                      is trusted (its members are not hashed again).
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *here* (make-pathname :name nil :type nil :defaults *load-truename*))
(load (merge-pathnames "../lib/pea.lisp" *here*))
(defvar *vouch* nil)
;; its peas are its own (test/pea-sign.lisp: trust); a vouched pod is trusted by its SHA-256
(setq *pea-trust* (if *vouch* :signed :any))

(defun tmp (rel) (concatenate 'string *pea-dir* rel))

(defun write-lib (dir files)
  (dolist (f files)
    (let ((p (tmp (concatenate 'string dir (car f)))))
      (ensure-directories-exist p)
      (with-open-file (s p :direction :output :if-exists :supersede) (write-string (cdr f) s)))))

(defvar *a*
  '(("poda.asd" . "(defsystem \"poda\" :pathname \"src/\" :components ((:file \"a\")))
")
    ("src/a.lisp" . "(defpackage :poda (:use :cl) (:export #:box #:make-box #:box-items #:twice #:half))
(in-package :poda)
(defvar *seed* 5)
(defstruct (box (:constructor make-box ())) (items (list *seed*)) (n 0))
(defmacro twice (x) `(* 2 ,x))
(declaim (inline half))
(defun half (x) (floor x 2))
")))

(defvar *b*
  '(("podb.asd" . "(defsystem \"podb\" :pathname \"src/\" :depends-on (\"poda\") :components ((:file \"b\")))
")
    ("src/b.lisp" . "(defpackage :podb (:use :cl :poda) (:export #:run))
(in-package :podb)
(defun run () (let ((b (make-box))) (list (box-items b) (twice 21) (half 9))))
")))

(defun pea-octets (dir name deps &optional (layer t))
  (let ((out (tmp (concatenate 'string name ".pea"))))
    (pea-pack out (tmp dir) :name name :systems (list name) :depends-on deps
              :layers (and layer (list (pea-mvm-layer (tmp dir) (list name) :depends-on deps))))
    (pea-register (pea-read out))
    (%pea-read-file out)))

(defun forge-modus (octets how)
  "OCTETS with every compiled layer changed: HOW :COMPILER, it names another compiler; :LACKS, it
   also needs a runtime function no image has; :OLD, it names another compiler and lists no :NEEDS."
  (let* ((p (pea-from-octets octets))
         (m (copy-list (pea-manifest p)))
         (entries (remove "manifest" (pea-entries p) :key #'car :test #'string=)))
    (setf (getf m :layers)
          (mapcar (lambda (l)
                    (if (getf l :built-against)
                        (let ((l (copy-list l)))
                          (setf (getf l :built-against)
                                (mapcar (lambda (e) (if (string= (car e) "modus") (list "modus" "0000") e))
                                        (getf l :built-against)))
                          (ecase how
                            (:compiler)
                            (:lacks (setf (getf l :needs)
                                          (list* :functions (cons "%NO-SUCH-RUNTIME-FN" (getf (getf l :needs) :functions))
                                                 (getf l :needs))))
                            (:old (remf l :needs)))
                          l)
                        l))
                  (getf m :layers)))
    ;; a well-formed pea -- its :ID recomputed, as anyone can -- that says another compiler
    (setf (getf m :id) (%pea-id m (%pea-sort-entries entries)))
    (pea-encode (cons (cons "manifest" (%pea-octets-of-string (%pea-manifest-text m))) entries))))

(ecase *pea-mode*
  (:write
   (require "asdf")
   (write-lib "a/" *a*) (write-lib "b/" *b*)
   (let* ((a (pea-octets "a/" "poda" nil))
          (b (pea-octets "b/" "podb" '("poda"))))
     (check "B's layer is built against A and modus"
            (equal (mapcar #'car (getf (second (pea-layers (pea-from-octets b))) :built-against))
                   '("modus" "poda")))
     (%pea-write-file (tmp "same.pod") (pod-build :name "same" :members (list a b)))
     (loop for (file how) in '(("compiler.pod" :compiler) ("lacks.pod" :lacks) ("old.pod" :old))
           do (%pea-write-file (tmp file) (pod-build :name "forged" :members (list (forge-modus a how) (forge-modus b how)))))
     ;; same.pod with B's bytes swapped for another well-formed pea's: its listing unchanged
     (%pea-write-file (tmp "swapped.pod")
                      (pea-encode (mapcar (lambda (e)
                                            (if (string= (car e) "peas/podb.pea") (cons (car e) (forge-modus b :compiler)) e))
                                          (pea-decode (%pea-read-file (tmp "same.pod"))))
                                  :compress nil))
     ;; A edited: a source-only pea of the new A, B's old layer (built against the old A)
     (write-lib "a2/" (list (first *a*) (cons "src/a.lisp" (concatenate 'string (cdr (second *a*)) ";; edited
"))))
     (let ((a2 (tmp "poda2.pea")))
       (pea-pack a2 (tmp "a2/") :name "poda" :systems '("poda"))
       (%pea-write-file (tmp "edited.pod") (pod-build :name "edited" :members (list (%pea-read-file a2) b))))
     (check "the pod lists both, B after A"
            (equal (mapcar (lambda (m) (getf m :name)) (pod-members (pod-read (tmp "same.pod"))))
                   '("poda" "podb")))))
  (:read
   (when (string= *pod* "swapped.pod")
     (let ((o (%pea-read-file (tmp *pod*))))
       (check (format nil "~a~:[~; (vouched)~]: refused" *pod* *vouch*)
              (handler-case (progn (pod-install-in-memory o :sha256 (and *vouch* (%pea-hex (pea-sha256 o)))) nil)
                (error (e) (search "not the pea the pod lists" (princ-to-string e)))))))
   (unless (string= *pod* "swapped.pod")
   (let* ((o (%pea-read-file (tmp *pod*)))
          (r (pod-install-in-memory o :sha256 (and *vouch* (%pea-hex (pea-sha256 o)))))
          (used (mapcar (lambda (x) (getf x :layer-files)) r))
          (run (find-symbol "RUN" "PODB")))
     (check (format nil "~a: layers used ~s, want ~s" *pod* used *expect*) (equal used *expect*))
     (check "B runs" (equal (funcall run) '((5) 42 4)))
     (check "both are registered at their pods' sources"
            (and (pea-installed "poda") (pea-installed "podb")))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
