;;;; build-abcl-driver.lisp — drive a Modus build under ABCL at compiled speed.
;;;;
;;;; ABCL's `load` leaves defuns INTERPRETED, and the Modus compiler is far too
;;;; slow interpreted (the 5 MB blob-check + image compile take many minutes to
;;;; hours).  So this driver: (1) loads the MVM system, (2) JVM-compiles every
;;;; MODUS* function once (~8 s), (3) installs a `load` wrapper that skips the
;;;; build script's re-load of load-mvm (which would re-interpret everything),
;;;; then (4) drives the build script form-by-form, recompiling once more just
;;;; before the top-level (build-image …) form.
;;;;
;;;; The build script is $MODUS_ABCL_BUILD_SCRIPT (default build-generic-cli).
;;;; Run with MODUS_GLOBAL_CHECK=warn (build-abcl.sh sets it) — see the note in
;;;; lib/abcl-host-compat.lisp about the host-side check-source-parses sweep.

(load "lib/abcl-host-compat.lisp")

(defun %compile-modus (&optional (tag ""))
  (let ((ok 0) (fail 0) (t0 (get-internal-real-time)))
    (handler-bind ((warning #'muffle-warning))
      (dolist (p (list-all-packages))
        (let ((pn (package-name p)))
          (when (and (>= (length pn) 5) (string= (subseq pn 0 5) "MODUS"))
            (do-symbols (s p)
              (when (and (eq (symbol-package s) p) (fboundp s)
                         (not (macro-function s))
                         (not (compiled-function-p (symbol-function s))))
                (handler-case (progn (compile s) (incf ok))
                  (error () (incf fail)))))))))
    (format t "~&[abcl-fast]~A JVM-compiled ok=~D fail=~D in ~,1F s~%" tag ok fail
            (/ (- (get-internal-real-time) t0) internal-time-units-per-second))
    (finish-output)))

;; 1. Load + compile the whole MVM system.
(handler-case
    (handler-bind ((warning #'muffle-warning)) (load "lib/load-mvm.lisp"))
  (error (e) (format t "~&LOAD-MVM ERROR: ~A~%" e) (ext:quit :status 2)))
(%compile-modus)

;; (read-all-forms-with-locations used to be O(n^2) and was overridden here;
;; it is now O(n) in mvm/cross.lisp itself, so no host-side override is needed.)

;; 2. Drive a build script form by form; JVM-compile what it has defined just before the
;; form that builds the image.
(defun %build-image-form-p (form)
  (cond ((symbolp form)
         (member (symbol-name form) '("BUILD-IMAGE" "HOST-BUILD-IMAGE") :test #'string=))
        ((consp form)
         (and (not (member (car form) '(defun defmacro defmethod quote function)))
              (loop for x = form then (cdr x) while (consp x)
                    thereis (%build-image-form-p (car x)))))))

(defun %drive (path)
  (let ((*load-truename* (truename path)) (*load-pathname* (pathname path))
        (*package* *package*) (*readtable* *readtable*))
    (with-open-file (s path)
      (loop for form = (read s nil :eof)
            until (eq form :eof)
            do (when (%build-image-form-p form) (%compile-modus "(pre-build)"))
               (eval form)))
    t))

;; 3. LOAD, for the build scripts: load-mvm is already loaded and compiled, so it is skipped;
;; a nested build script (build-uefi-builder -> build-uefi-cl-repl -> build-cl-repl-common) is
;; driven like the outer one.  A knob read BEFORE the script loads load-mvm is not in the
;; image's configuration record on the other hosts (load-mvm installs the recorder), so the
;; first skipped load puts the record back to what load-mvm itself read.
(let ((real #'cl:load)
      (reads modus.image-config:*knob-reads*)
      (at-load-mvm (loop for k being the hash-keys of modus.image-config:*knob-reads*
                           using (hash-value v) collect (cons k v)))
      (first t))
  (setf (symbol-function 'cl:load)
        (lambda (f &rest args)
          (let ((name (pathname-name (pathname f))))
            (cond ((equal name "load-mvm")
                   (when first
                     (setq first nil)
                     (clrhash reads)
                     (loop for (k . v) in at-load-mvm do (setf (gethash k reads) v)))
                   t)
                  ((and name (> (length name) 6) (string= "build-" name :end2 6)
                        (not (equal name "build-checks")))
                   (%drive f))
                  (t (apply real f args)))))))

;; the script the image's configuration record names (lib/image-config.lisp)
(defparameter *image-build-script*
  (or (ext:getenv "MODUS_ABCL_BUILD_SCRIPT") "mvm/build-generic-cli.lisp"))

(let ((*package* (find-package :cl-user)))
  (handler-bind ((warning #'muffle-warning))
    (%drive (merge-pathnames *image-build-script* *default-pathname-defaults*))))
(ext:quit :status 0)
