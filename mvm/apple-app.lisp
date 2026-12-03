;;;; mvm/apple-app.lisp -- what mvm/build-ios-app.lisp and mvm/build-mac-app.lisp share: the environment's knobs,
;;;; natrium's SHA-256 for the signature, files, and the host's source -- host/macos/shim.lisp with the app's layers
;;;; over it (host/apple/shim-app.lisp, then the platform's), a definition in a later layer replacing an earlier one
;;;; of the same name.  Loaded by them; it builds nothing itself.

(defun app-env (name &optional default)
  (let ((v #+sbcl (sb-ext:posix-getenv name) #-sbcl (uiop:getenv name)))
    (if (and v (plusp (length v))) v default)))

(defparameter *app-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(let ((nat (or (app-env "MODUS_NATRIUM")
               (namestring (merge-pathnames "../natrium/" *app-tree*)))))
  (unless (find-package "NATRIUM")
    (dolist (f '("src/gossamer.lisp" "src/packages.lisp" "src/util.lisp" "src/sha256.lisp"))
      (load (concatenate 'string (string-right-trim "/" nat) "/" f)))))

(load (merge-pathnames "mvm/macho-cc.lisp" *app-tree*))
(load (merge-pathnames "mvm/macho-writer.lisp" *app-tree*))

(defun app-sha256 (octets start end)
  (let ((st (funcall (find-symbol "MAKE-SHA256-STATE" "NATRIUM"))))
    (funcall (find-symbol "SHA256-UPDATE" "NATRIUM") st octets :start start :end end)
    (funcall (find-symbol "SHA256-FINAL-INTO" "NATRIUM") st (make-array 32 :element-type '(unsigned-byte 8)))))

(defun app-read (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8)))) (read-sequence b s) b)))

(defun app-write (path bytes)
  (with-open-file (o path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence bytes o)))

(defun app-copy (from to)
  "FROM (a file, or a directory and all in it) copied to TO."
  (let ((dir (probe-file (concatenate 'string (string-right-trim "/" from) "/"))))
    (if (and dir (null (pathname-name dir)))
        (dolist (f (directory (merge-pathnames "**/*.*" dir)))
          (unless (null (pathname-name f))
            (let ((rel (enough-namestring f dir)))
              (ensure-directories-exist (concatenate 'string to "/" rel))
              (app-copy (namestring f) (concatenate 'string to "/" rel)))))
        (app-write to (app-read from)))))

(defun app-executable (path)
  "PATH marked executable (rwxr-xr-x)."
  #+sbcl (progn (require :sb-posix) (funcall (find-symbol "CHMOD" "SB-POSIX") path #o755))
  #-sbcl (uiop:run-program (list "/bin/chmod" "755" path)))

(in-package :modus.macho)

(defun cl-user::app-host-forms (&rest layers)
  "host/macos/shim.lisp with LAYERS (paths in the tree, in order) over it: each layer's definitions (a function, a
   string, a variable; not a macro) replace the same names' before it."
  (let ((forms (read-shim-file (merge-pathnames "host/macos/shim.lisp" cl-user::*app-tree*))))
    (dolist (l layers forms)
      (let* ((new (read-shim-file (merge-pathnames l cl-user::*app-tree*)))
             (replaced (loop for f in new unless (eq (car f) 'defmacro) collect (second f))))
        (setf forms (append (remove-if (lambda (f) (and (not (eq (car f) 'defmacro)) (member (second f) replaced)))
                                       forms)
                            new))))))

(in-package :cl-user)
