;;;; test/cab-no-os.lisp -- a bare image with no filesystem installed (%CAB-NO-OS-P true,
;;;; *CAB-CALL* NIL) answers file primitives from an empty filesystem instead of a syscall.
;;;; Simulated on a hosted image by redefining %CAB-NO-OS-P:
;;;;   ./modus --script test/cab-no-os.lisp      => CABNOOS PASS
(in-package "MODUS-INT")
(defvar *fails* 0)
(defun check (name ok)
  (format t "  ~a ~a~%" (if ok "ok  " "FAIL") name)
  (unless ok (setq *fails* (+ *fails* 1))))
(defun %cab-no-os-p () t)
(check "open of an absent file with :if-does-not-exist nil is NIL"
       (null (open "/etc/hostname" :if-does-not-exist nil)))
(check "open of an absent file signals FILE-ERROR"
       (eq (handler-case (progn (open "/etc/hostname") :opened) (file-error () :file-error)) :file-error))
(check "probe-file finds nothing" (null (probe-file "/etc/hostname")))
(check "the root lists empty" (null (directory "/*.*")))
(check "writing is an error, caught by IGNORE-ERRORS"
       (null (ignore-errors (with-open-file (s "/tmp/cab-no-os-x" :direction :output :if-exists :supersede)
                              (write-line "a" s) t))))
(format t "~a~%" (if (zerop *fails*) "CABNOOS PASS" "CABNOOS FAIL"))
