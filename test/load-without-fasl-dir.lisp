;;;; test/load-without-fasl-dir.lisp -- LOAD evaluates a file when the FASL cache has no directory.
;;;;
;;;;   env -u HOME -u MODUS_FASL_DIR ./modus --script test/load-without-fasl-dir.lisp   -> LOADNODIR PASS / FAIL
;;;;
;;;; Bare metal has no fasl directory: the loader read the file's text for the cache, the cache
;;;; declined it, and the forms were then read from the drained stream -- EOF at once, LOAD
;;;; returned T, nothing was defined (the T420 desk, loading from its data volume and a share).
;;;; Run with HOME and MODUS_FASL_DIR unset, which is how the cache finds no directory hosted.

(let ((p (format nil "/tmp/load-nodir-~d.lisp" (random 1000000))))
  (with-open-file (s p :direction :output :if-exists :supersede)
    (write-string "(defvar cl-user::*lnd-var* 42) (defun cl-user::lnd-fn () 43)" s))
  (let* ((dir (ignore-errors (modus-int::%fasl-dir)))
         (r (load p))
         (ok (and (eq r t) (boundp 'cl-user::*lnd-var*) (eql (symbol-value 'cl-user::*lnd-var*) 42)
                  (fboundp 'cl-user::lnd-fn) (eql (funcall 'cl-user::lnd-fn) 43))))
    (delete-file p)
    (format t "~&  fasl dir: ~s~%" dir)
    (format t "~&LOADNODIR ~a~%" (cond (dir "SKIP (a fasl directory was found: unset HOME and MODUS_FASL_DIR)")
                                      (ok "PASS")
                                      (t "FAIL")))))
