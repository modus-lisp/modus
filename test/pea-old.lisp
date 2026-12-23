;;;; test/pea-old.lisp -- run by test/pea-old.sh, which says what it is for.  *MODE*:
;;;;   :CHECK   load *PEA* and compare what its code answers with test/pea-old/expected
;;;;   :WRITE   write *PEA* with this image: its source and a layer
(defvar *here* (make-pathname :name nil :type nil :defaults *load-truename*))
(load (merge-pathnames "../lib/pea.lisp" *here*))
(require "asdf")
(setq *pea-trust* :any)
(defvar *fails* 0)
(defun check (name ok) (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name) (unless ok (incf *fails*)))
(defvar *lib* (namestring (merge-pathnames "pea-old/lib/" *here*)))

(ecase *mode*
  (:write
   (let ((layer (pea-mvm-layer *lib* '("peaold"))))
     (pea-pack *pea* *lib* :systems '("peaold") :layers (list layer))
     (format t "~&  wrote ~a: ~s~%" *pea* (getf (car layer) :built-against))))
  (:check
   (let* ((pea (pea-read *pea*)) (here (pea-image-class t))
          (layer (find-if (lambda (l) (equal (getf l :class) here)) (pea-layers pea))))
     (cond
       ((null layer) (format t "~&  skip  another class~%"))
       (t
        (check (format nil "needs nothing this image lacks (~s)" (pea-missing-needs (getf layer :needs)))
               (null (pea-missing-needs (getf layer :needs))))
        (check "a layer that needs what no image has is declined"
               (not (%pea-mvm-accept (list* :needs '(:functions ("%NO-SUCH-RUNTIME-FN")) layer))))
        (check "and one that needs an unknown opcode"
               (not (%pea-mvm-accept (list* :needs '(:opcodes (999)) layer))))
        (setq *pea-stats* nil)
        (pea-load pea :cache *cache*)
        (check (format nil "every file from the layer (~s)" *pea-stats*) (equal *pea-stats* '(:layer 4)))
        (with-open-file (in (merge-pathnames "pea-old/expected" *here*))
          (dolist (got (funcall (find-symbol "RUN" "PEAOLD")))
            (let* ((*package* (find-package "PEAOLD")) (*print-pretty* nil)
                   (want (let ((s (make-string-output-stream)) (n (read in)))   ; its length, then the text
                           (dotimes (i n) (write-char (read-char in) s)) (get-output-stream-string s)))
                   (text (prin1-to-string got)))
              (check (format nil "~(~a~)~@[~%        got  ~a~]~@[~%        want ~a~]" (car got)
                             (unless (string= text want) text) (unless (string= text want) want))
                     (string= text want)))))))
     (format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*))))
