;;; WITH-SIMPLE-RESTART reports with format arguments; escaped conditions show their message.
;;; Run: modus --non-interactive --no-userinit --load test/restart-report.lisp  (or sbcl --script)
(defvar *fails* 0)
(defun check (name ok) (format t "~&~a ~a~%" (if ok "ok  " "FAIL") name) (unless ok (incf *fails*)))
(defun report-of (name) (princ-to-string (find-restart name)))

(with-simple-restart (retry "~a" "Retry it.") (check "ARGS" (equal (report-of 'retry) "Retry it.")))
(with-simple-restart (retry "Plain.") (check "LITERAL" (equal (report-of 'retry) "Plain.")))
(let ((m "Var ~a")) (with-simple-restart (retry m 1) (check "COMPUTED" (equal (report-of 'retry) "Var 1"))))
;; it still returns NIL T when its restart is taken
(check "VALUES" (equal (multiple-value-list (with-simple-restart (retry "~a" 1) (invoke-restart 'retry)))
                       '(nil t)))
(let ((s (prin1-to-string (make-condition 'simple-error :format-control "boom"))))
  (check "PRIN1-SIMPLE" (and (search "SIMPLE-ERROR" s) (search "\"boom\"" s))))
(check "PRINC-SIMPLE" (equal (princ-to-string (make-condition 'simple-error :format-control "b~a" :format-arguments '(1))) "b1"))
(format t "~&restart-report: ~d failures~%" *fails*)
