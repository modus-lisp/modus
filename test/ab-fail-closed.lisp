;;;; ab-fail-closed.lisp -- a "build" that goes wrong as MODUS_AB_FAIL says, for
;;;; test/snp/builder-machine-test.py: the attested builder must sign `result ok' only for a build
;;;; that ran to its end and wrote its output (MODUS_AB_BYTES bytes, byte i is i mod 251).
;;;;   none, big, too-big   writes the output
;;;;   no-output  ends quietly without writing it
;;;;   error      writes it, then signals in a toplevel form (LOAD used to report that and go on)
;;;;   exhaust    writes it, then asks for more heap than there is
;;;;   wild       writes it, then reads unmapped memory inside a HANDLER-CASE: the fault must end the
;;;;              guest, not run the handler
;;;;   planted    writes it, and leaves the first half of VMPCK1 in RAM nothing uses (a build runs with the guest's
;;;;              full privileges): the key scan must see it, and nothing may leave
(defvar *how* (sb-ext:posix-getenv "MODUS_AB_FAIL"))
(unless (string= *how* "no-output")
  (let ((v (make-array (parse-integer (sb-ext:posix-getenv "MODUS_AB_BYTES")) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v)) (setf (aref v i) (mod i 251)))
    (with-open-file (o (sb-ext:posix-getenv "MODUS_AB_FAIL_OUT") :direction :output
                       :element-type '(unsigned-byte 8) :if-exists :supersede)
      (write-sequence v o))))
(when (string= *how* "error") (error "the build went wrong"))
(when (string= *how* "wild")
  (handler-case (print (mem-ref #x7000000000 :u32)) (t () (print :recovered))))
(when (string= *how* "exhaust")
  (let ((keep nil)) (loop (push (make-array 1000000) keep))))
(when (string= *how* "planted")
  (dotimes (i 4) (setf (mem-ref (+ #x3400000 (* 4 i)) :u32) (mem-ref (+ #x1C040 (* 4 i)) :u32))))
