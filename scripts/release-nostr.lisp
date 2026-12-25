;;;; release-nostr.lisp -- sign the trusted list, and sign and publish a release (docs/attested-release.md,
;;;; "Who says so").  The signature is a Nostr event (BIP340 over its NIP-01 id); the checkers are
;;;; scripts/release-verify.py and release-fetch.py, which need no Lisp.  LISP_WORKSPACE names the
;;;; workspace that has cl-nostr.
;;;;
;;;;   sbcl --script release-nostr.lisp pins --key-file KEY
;;;;     signs scripts/release-pins.txt as it is now: scripts/release-pins.sig.
;;;;   sbcl --script release-nostr.lisp release DIR NAME --key-file KEY [--server URL ...] [--relay URL ...] [--publish]
;;;;     signs what DIR holds as release NAME: DIR/release.index (sha256, size and path of every file) and
;;;;     DIR/release.sig.  NAME must be in release-pins.txt with DIR's release.tar.  With --publish every
;;;;     file goes to every server under its SHA-256, then the index and the signature; then
;;;;     release-fetch.py reads it all back from each and checks it; then the event goes to the relays.  No server or relay is assumed, and without --publish
;;;;     nothing is sent.
;;;;
;;;; KEY is a file with the secret key, 64 hex digits, mode 600.  It is read here and nowhere printed.

(require :asdf) (require :sb-posix)
(asdf:initialize-source-registry
 `(:source-registry (:exclude "vendor" "deps" ".claude" ".git" "test-data" "worktrees")
                    (:tree ,(uiop:ensure-directory-pathname (or (sb-ext:posix-getenv "LISP_WORKSPACE") (error "set LISP_WORKSPACE"))))
                    :inherit-configuration))
(let ((ql (merge-pathnames "quicklisp/setup.lisp" (user-homedir-pathname)))) (when (probe-file ql) (load ql)))
(handler-bind ((warning #'muffle-warning)) (let ((*standard-output* (make-broadcast-stream))) (asdf:load-system "cl-nostr")))

(defvar *here* (directory-namestring *load-truename*))
(defvar *args* (rest sb-ext:*posix-argv*))
(defun args (name) (loop for (a b) on *args* when (string= a name) collect b))
(defun fail (fmt &rest a) (format *error-output* "release-nostr: ~?~%" fmt a) (uiop:quit 1))
(defun n (pkg name &rest args) (apply (find-symbol name pkg) args))
(defun octets (path)
  (with-open-file (s (sb-ext:parse-native-namestring path) :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length s) :element-type '(unsigned-byte 8)))) (read-sequence v s) v)))
(defun utf8 (s) (sb-ext:string-to-octets s :external-format :utf-8))
(defun sha (v) (n "CL-NOSTR.UTIL" "BYTES->HEX" (n "NATRIUM" "SHA256" v)))
(defun key ()
  (let ((f (or (first (args "--key-file")) (fail "--key-file is missing"))))
    (unless (zerop (logand #o077 (sb-posix:stat-mode (sb-posix:stat f)))) (fail "~A can be read by others (chmod 600)" f))
    (n "CL-NOSTR.KEYS" "KEYPAIR-FROM-SECRET" (string-trim '(#\Space #\Newline #\Return #\Tab) (uiop:read-file-string f)))))
(defun save (path text)
  (with-open-file (o (sb-ext:parse-native-namestring path) :direction :output :if-exists :supersede :external-format :utf-8)
    (write-string text o))
  text)
(defun signed-event (kp d content tags)
  "An event of kind 30078 (application data, replaced by a later one with the same D), as a JSON line."
  (let ((e (n "CL-NOSTR.EVENT" "BUILD-EVENT" kp 30078 content :tags `(("d" ,d) ,@tags))))
    (unless (n "CL-NOSTR.EVENT" "VERIFY-EVENT" e) (fail "the signature does not verify"))
    (values (format nil "~A~%" (n "CL-NOSTR.EVENT" "EVENT->JSON" e)) e)))

(defun pin-line (name)
  (with-open-file (s (concatenate 'string *here* "release-pins.txt"))
    (loop for l = (read-line s nil) while l
          for f = (uiop:split-string l :separator " ")
          when (and (string= (first f) "release") (string= (or (second f) "") name)) return (cddr f))))

(defun files (dir)
  "Every regular file under DIR, relative, sorted; an odd name or a symlink is an error."
  (let ((out '()))
    (labels ((walk (rel)
               (let ((h (sb-posix:opendir (concatenate 'string dir rel))))
                 (unwind-protect
                      (loop for e = (sb-posix:readdir h) until (sb-alien:null-alien e)
                            do (let* ((name (sb-posix:dirent-name e)) (p (concatenate 'string rel name)))
                                 (unless (member name '("." "..") :test #'string=)
                                   (unless (every (lambda (c) (or (alphanumericp c) (find c "._-"))) name) (fail "a name I will not sign: ~S" p))
                                   (let ((m (logand #o170000 (sb-posix:stat-mode (sb-posix:lstat (concatenate 'string dir p))))))
                                     (cond ((= m #o040000) (walk (concatenate 'string p "/")))
                                           ((/= m #o100000) (fail "~A is not a regular file" p))
                                           ((member p '("release.index" "release.sig") :test #'string=))
                                           (t (push p out)))))))
                   (sb-posix:closedir h)))))
      (walk ""))
    (sort out #'string<)))

(defun send (servers kp data what)
  (let ((sum (sha data)))
    (dolist (s servers sum)
      (n "CL-NOSTR.BLOSSOM" "BLOSSOM-UPLOAD" s data kp :content-type "application/octet-stream" :timeout 600)
      (format t "UP ~A ~A~%" sum what) (finish-output))))

(defun release (dir name)
  (let* ((dir (concatenate 'string (string-right-trim "/" dir) "/")) (kp (key))
         (pin (or (pin-line name) (fail "~A has no release line in release-pins.txt" name)))
         (files (files dir)) (publish (member "--publish" *args* :test #'string=))
         (index (with-output-to-string (o)
                  (dolist (f files) (let ((d (octets (concatenate 'string dir f)))) (format o "~A ~D ~A~%" (sha d) (length d) f))))))
    (unless (search (format nil "~A " (first pin)) index) (fail "DIR has no release.tar with H ~A" (first pin)))
    (save (concatenate 'string dir "release.index") index)
    (multiple-value-bind (json event)
        (signed-event kp (concatenate 'string "modus/release/" name) (format nil "modus release ~A" name)
                `(("x" ,(sha (utf8 index))) ("release" ,name) ("archive" ,(first pin)) ("measurement" ,(second pin))
                  ,@(mapcar (lambda (s) (list "server" s)) (args "--name-server"))))
      (save (concatenate 'string dir "release.sig") json)
      (format t "release ~A: ~D files, index ~A~%signed by ~A~%" name (length files) (sha (utf8 index)) (n "CL-NOSTR.KEYS" "PUBLIC-HEX" kp))
      (cond ((not publish) (format t "Nothing was sent (--publish does it).~%"))
            (t (unless (args "--server") (fail "--publish needs a --server"))
               (dolist (f files) (send (args "--server") kp (octets (concatenate 'string dir f)) f))
               (send (args "--server") kp (utf8 index) "release.index")
               (let ((sig (send (args "--server") kp (utf8 json) "release.sig")))
                 (dolist (s (args "--server"))
                   (multiple-value-bind (out err code)
                       (uiop:run-program (list "env" (concatenate 'string "SIGNER=" (n "CL-NOSTR.KEYS" "PUBLIC-HEX" kp))
                                               "python3" (concatenate 'string *here* "release-fetch.py") s name sig "-")
                                         :output :string :error-output :string :ignore-error-status t)
                     (unless (zerop code) (fail "~A does not give the release back: ~A~A" s out err))
                     (format t "READ BACK from ~A: ~A" s out))))
               (dolist (u (args "--relay"))
                 (let ((r (n "CL-NOSTR.RELAY" "CONNECT-RELAY" u)) (answer nil))
                   (n "CL-NOSTR.RELAY" "PUBLISH" r event :on-ok (lambda (ok why) (setq answer (list ok why))))
                   (loop repeat 100 until answer do (n "CL-NOSTR.RELAY" "PUMP" 0.1))
                   (unless (first answer) (fail "~A did not take the event: ~A" u (second answer)))
                   (format t "OK ~A~%" u))))))))

(handler-bind ((error (lambda (e) (fail "~A" e))))
  (cond ((string= (or (first *args*) "") "pins")
         (let ((text (octets (concatenate 'string *here* "release-pins.txt"))) (kp (key)))
           (save (concatenate 'string *here* "release-pins.sig")
                 (signed-event kp "modus/release-pins" "modus: what a release checker trusts" `(("x" ,(sha text)) ("size" ,(princ-to-string (length text))))))
           (format t "release-pins.txt ~A signed by ~A~%" (sha text) (n "CL-NOSTR.KEYS" "PUBLIC-HEX" kp))))
        ((and (string= (or (first *args*) "") "release") (third *args*)) (release (second *args*) (third *args*)))
        (t (fail "pins --key-file KEY | release DIR NAME --key-file KEY [--server URL ...] [--relay URL ...] [--publish]"))))
(uiop:quit 0)
