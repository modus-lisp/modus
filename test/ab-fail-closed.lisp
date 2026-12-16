;;;; ab-fail-closed.lisp -- a "build" that goes wrong as MODUS_AB_FAIL says, for
;;;; test/run-ab-fail-closed.sh: the attested builder must sign `result ok' only for a build that
;;;; ran to its end and wrote its output.
;;;;   none       writes the output: the control, which must say ok
;;;;   no-output  ends quietly without writing it
;;;;   error      writes it, then signals in a toplevel form (LOAD used to report that and go on)
;;;;   exhaust    writes it, then asks for more heap than there is
(defvar *how* (sb-ext:posix-getenv "MODUS_AB_FAIL"))
(unless (string= *how* "no-output")
  (with-open-file (o (sb-ext:posix-getenv "MODUS_AB_FAIL_OUT") :direction :output
                     :element-type '(unsigned-byte 8) :if-exists :supersede)
    (dotimes (i 1000) (write-byte (logand i 255) o))))
(when (string= *how* "error") (error "the build went wrong"))
(when (string= *how* "exhaust")
  (let ((keep nil)) (loop (push (make-array 1000000) keep))))
