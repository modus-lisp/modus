;;;; outside-load.lisp — the suite's two tests that must run outside LOAD.
;;;;
;;;; LOAD-PATHNAME.1 and LOAD-TRUENAME.1 check that *LOAD-PATHNAME* and
;;;; *LOAD-TRUENAME* are NIL, so they fail by design when run from a file being
;;;; loaded -- shard.lisp's case, and upstream's doit.lsp removes them then.
;;;; scripts/ansi-sweep.sh feeds this file to the CLI's REPL on STANDARD-INPUT
;;;; instead, from the ROOT of a private copy of the suite: each form is read
;;;; and evaluated at toplevel, outside any LOAD, so the suite's whole count is
;;;; measured.  ONLY (environment) names the ones to run, space-separated.
;;;; Prints the same PASS / FAILX / ==SHARD-END lines as shard.lisp.

(load "init.lsp")
(let ((*default-pathname-defaults* (truename #p"sandbox/"))
      (*package* (find-package "CL-TEST"))
      (only (sb-ext:posix-getenv "ONLY")))
  (dolist (s '("LOAD-PATHNAME.1" "LOAD-TRUENAME.1"))
    (when (search s only)
      (let ((n (intern s "CL-TEST")))
        (terpri) (format t ">>~a~%" n) (finish-output)
        (format t "~&~a ~a~%" (if (regression-test::do-test n) "PASS" "FAILX") n)
        (finish-output)))))
(progn (terpri) (format t "==SHARD-END~%") (finish-output))
