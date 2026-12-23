;;;; pea-net.lisp -- peas from a server: PEA-GET installs a library and what it needs, by name.
;;;; Loaded after lib/pea.lisp, in a hosted modus (SB-BSD-SOCKETS) or a bare one with its NIC up
;;;; (built MODUS_NET_BUILD=1: SB-BSD-SOCKETS where it is installed, else NET-FETCH-BYTES).
;;;;
;;;;   (pea-get "quri" :server "http://HOST:PORT" :set "<sha256>")
;;;;
;;;; A SERVER is anything that answers GET /<sha256> with the bytes of that hash: a Blossom server
;;;; (BUD-01), or a directory of files named so.  It is not trusted, nor is the network.
;;;;
;;;; A SET is what is: one build's peas, listed in a blob of its own.
;;;;
;;;;   (:pea-set 1
;;;;    :aliases (("glass-term" "glass/term"))
;;;;    :peas ((:name "quri" :sha256 "..." :size 157000 :id "..." :source-id "..."
;;;;            :depends-on ("babel" ...) :systems ("quri")) ...))         ; dependencies first
;;;;
;;;; Its SHA-256, which whoever runs this image gives it, vouches for every pea in it (PEA-VOUCH):
;;;; the set's bytes must hash to that, and each pea's to what the set says.  So compiled layers are
;;;; used with no signature and no library to check one.  A set also says which peas go together --
;;;; a repository is divided into peas (cl-transport, cl-transport+2) by what else was built with it,
;;;; so a name alone does not say what is inside -- and what each needs, without fetching it.
;;;;
;;;; No server and no set is built in: *PEA-SERVER* and *PEA-SET*, or $MODUS_PEA_SERVER and
;;;; $MODUS_PEA_SET, or the arguments.

(defvar *pea-server* nil "The server's base URL, http://HOST[:PORT][/PATH]; NIL: $MODUS_PEA_SERVER.")
(defvar *pea-set* nil "The set's SHA-256, 64 hex digits; NIL: $MODUS_PEA_SET.")
(defvar *pea-sets* nil "Sets read already: ((SHA256 . SET) ...).")

(defun %pea-setting (given var env what)
  (or given var
      (let ((e (%pea-getenv env))) (and e (> (length e) 0) e))
      (error "pea: no ~a: give one, or set ~a" what env)))

;;; ------------------------------------------------------------------
;;; HTTP: one GET, HTTP/1.0, plain (what is fetched is checked by hash)
;;; ------------------------------------------------------------------

(defun %pea-sock (name)
  (let ((s (and (find-package "SB-BSD-SOCKETS") (find-symbol name "SB-BSD-SOCKETS"))))
    (or s (error "pea: this image has no sockets (SB-BSD-SOCKETS)"))))

(defun %pea-bare-fetch (url)
  "GET URL by a bare image's own client, or NIL where there is none or the
   sockets of net/bare-sockets.lisp are in (a bare image names SB-BSD-SOCKETS
   without them, over nothing).  It tells neither the status nor a body cut
   short: the caller's hash does."
  (let ((bare-sockets (%pea-int "*BSOCKS*")))
    (unless (and bare-sockets (boundp bare-sockets) (symbol-value bare-sockets))
      (dolist (p (list-all-packages))
        (let ((s (find-symbol "NET-FETCH-BYTES" p)))
          (when (and s (fboundp s))
            (let ((r (or (funcall s url) (error "pea: no answer from ~a" url))))
              (return (subseq (car r) 0 (cdr r))))))))))

(defun %pea-url (url)
  "(values HOST PORT PATH) of an http:// URL; PATH has no trailing slash."
  (unless (%pea-prefix-p "http://" url) (error "pea: ~a is not an http:// URL" url))
  (let* ((rest (string-right-trim "/" (subseq url 7)))
         (slash (or (position #\/ rest) (length rest)))
         (colon (position #\: rest :end slash))
         (host (subseq rest 0 (or colon slash))))
    (when (or (string= host "") (some (lambda (c) (or (char<= c #\Space) (char= c #\@))) rest))
      (error "pea: ~a names no host" url))
    (values host
            (if colon (parse-integer rest :start (+ colon 1) :end slash) 80)
            (subseq rest slash))))

(defun %pea-host-address (host)
  "HOST's IPv4 address: itself when it is one, else what the resolver says."
  (if (every (lambda (c) (or (digit-char-p c) (char= c #\.))) host)
      (funcall (%pea-sock "MAKE-INET-ADDRESS") host)
      (funcall (%pea-sock "HOST-ENT-ADDRESS") (funcall (%pea-sock "GET-HOST-BY-NAME") host))))

(defun %pea-header-end (v n)
  "The index just past the blank line that ends the header in V[0,N), or NIL."
  (loop for i from 3 below n
        when (and (= (aref v i) 10) (= (aref v (- i 1)) 13) (= (aref v (- i 2)) 10) (= (aref v (- i 3)) 13))
          return (+ i 1)))

(defun %pea-header-field (text name)
  "The value of header NAME (lower case, with its colon) in TEXT, or NIL."
  (let* ((low (string-downcase text)) (key (format nil "~%~a" name)) (at (search key low)))
    (when at
      (let ((from (+ at (length key))))
        (string-trim '(#\Space #\Tab #\Return) (subseq text from (position #\Newline text :start from)))))))

(defun pea-http-get (url &key (limit 67108864))
  "The body of GET URL, octets."
  (or (%pea-bare-fetch url)
      (%pea-socket-get url limit)))

(defun %pea-socket-get (url limit)
  "The body of GET URL, octets.  Signals on any status but 200, a body shorter
   than its Content-Length, or one longer than LIMIT."
  (multiple-value-bind (host port path) (%pea-url url)
    (let ((sock (make-instance (%pea-sock "INET-SOCKET") :type :stream :protocol :tcp))
          (receive (%pea-sock "SOCKET-RECEIVE"))
          (chunk (make-array 16384 :element-type '(unsigned-byte 8)))
          (head (make-array 0 :element-type '(unsigned-byte 8)))
          (body nil) (fill 0) (want nil))
      (labels ((next () (nth-value 1 (funcall receive sock chunk nil)))
               (put (from n)           ; CHUNK[FROM,N) onto BODY, grown when the server gave no length
                 (let ((end (+ fill (- n from))))
                   (when (> end limit) (error "pea: ~a is more than ~d bytes" url limit))
                   (when (> end (length body))
                     (let ((b (make-array (min limit (max end (* 2 (length body)))) :element-type '(unsigned-byte 8))))
                       (replace b body :end2 fill) (setq body b)))
                   (replace body chunk :start1 fill :start2 from :end2 n)
                   (setq fill end))))
        (unwind-protect
             (progn
               (funcall (%pea-sock "SOCKET-CONNECT") sock (%pea-host-address host) port)
               (let ((req (%pea-octets-of-string
                           (format nil "GET ~a HTTP/1.0~c~cHost: ~a:~d~c~cConnection: close~c~c~c~c"
                                   (if (string= path "") "/" path) #\Return #\Newline host port #\Return #\Newline
                                   #\Return #\Newline #\Return #\Newline))))
                 (funcall (%pea-sock "SOCKET-SEND") sock req (length req)))
               (loop
                 (let ((n (next)))
                   (when (or (null n) (zerop n)) (error "pea: ~a: the server closed before it answered" url))
                   (let* ((was (length head)) (h (make-array (+ was n) :element-type '(unsigned-byte 8))))
                     (replace h head) (replace h chunk :start1 was :end2 n)
                     (setq head h)
                     (let ((end (%pea-header-end head (length head))))
                       (when end
                         (let* ((text (map 'string #'code-char (subseq head 0 end)))
                                (sp (position #\Space text))
                                (status (and sp (parse-integer text :start (+ sp 1) :junk-allowed t)))
                                (cl (%pea-header-field text "content-length:")))
                           (unless (eql status 200) (error "pea: ~a: HTTP ~a" url status))
                           (setq want (and cl (parse-integer cl :junk-allowed t)))
                           (when (and want (> want limit)) (error "pea: ~a is ~d bytes, more than ~d" url want limit))
                           (setq body (make-array (or want 65536) :element-type '(unsigned-byte 8)))
                           (put (- end was) n))
                         (return))
                       (when (> (length head) 65536) (error "pea: ~a: no end to the header" url))))))
               (loop
                 (when (and want (>= fill want)) (return))
                 (let ((n (next)))
                   (when (or (null n) (zerop n)) (return))
                   (put 0 n))))
          (funcall (%pea-sock "SOCKET-CLOSE") sock)))
      (when (and want (/= fill want)) (error "pea: ~a: ~d of ~d bytes came" url fill want))
      (if (= fill (length body)) body (subseq body 0 fill)))))

(defun %pea-sha256-p (x)
  (and (stringp x) (= (length x) 64) (every (lambda (c) (find c "0123456789abcdef")) x)))

(defun %pea-blob-path (sha256)
  "Where the blob SHA256 is kept between runs, or NIL where there are no files."
  (let ((dir (ignore-errors (concatenate 'string (pea-cache-directory) "blobs/"))))
    (and dir
         (ignore-errors
          (ensure-directories-exist dir)
          (let ((mark (concatenate 'string dir ".here")))
            (unless (probe-file mark) (%pea-write-file mark (%pea-octets-of-string "blobs, each named by its SHA-256")))
            (and (probe-file mark) (concatenate 'string dir sha256)))))))

(defun pea-blob (sha256 &key server (limit 67108864))
  "The octets whose SHA-256 is SHA256: from the cache directory, else from
   SERVER (and kept).  Signals when what came does not hash to it."
  (unless (%pea-sha256-p sha256) (error "pea: ~s is not a SHA-256 (64 hex digits, lower case)" sha256))
  (let* ((path (%pea-blob-path sha256))
         (kept (and path (probe-file path) (ignore-errors (%pea-read-file path)))))
    (if (and kept (string= (%pea-hex (pea-sha256 kept)) sha256))
        kept
        (let* ((url (concatenate 'string (string-right-trim "/" (%pea-setting server *pea-server* "MODUS_PEA_SERVER" "server"))
                                 "/" sha256))
               (v (pea-http-get url :limit limit)))
          (unless (string= (%pea-hex (pea-sha256 v)) sha256)
            (error "pea: what ~a sent does not hash to its name" url))
          (when path (ignore-errors (%pea-write-file path v)))
          v))))

;;; ------------------------------------------------------------------
;;; Sets
;;; ------------------------------------------------------------------

(defun pea-set-build (peas &key aliases)
  "The octets of a set of PEAS, each octets just made (or checked: they are not
   verified here), dependencies first.  ALIASES:
   ((ASKED-FOR SYSTEM) ...), names a system is also asked for by."
  (let ((names nil))
    (%pea-octets-of-string
     (%pea-manifest-text
      (list :pea-set 1
            :aliases aliases
            :peas (mapcar (lambda (v)
                            (let* ((p (pea-from-octets v :verify nil)) (name (pea-name p)))
                              (dolist (d (pea-depends-on p))
                                (unless (member d names :test #'string=)
                                  (error "pea: ~a needs ~a, which is not before it in the set" name d)))
                              (when (member name names :test #'string=) (error "pea: two peas are ~a" name))
                              (push name names)
                              (list :name name :sha256 (%pea-hex (pea-sha256 v)) :size (length v)
                                    :id (pea-id p) :source-id (pea-source-id p) :depends-on (pea-depends-on p)
                                    :systems (mapcar (lambda (s) (getf s :name)) (getf (pea-manifest p) :systems)))))
                          peas))))))

(defun pea-set (&key server set)
  "The set SET (a SHA-256), a plist: :ALIASES and :PEAS."
  (let* ((sha (string-downcase (%pea-setting set *pea-set* "MODUS_PEA_SET" "set")))
         (hit (assoc sha *pea-sets* :test #'string=)))
    (if hit
        (cdr hit)
        (let ((m (let ((*package* (find-package "KEYWORD")) (*read-eval* nil) (*read-base* 10))
                   (read-from-string (%pea-string-of-octets (pea-blob sha :server server :limit 4194304))))))
          (unless (and (consp m) (eql (getf m :pea-set) 1)) (error "pea: ~a is not a set this image reads" sha))
          (%pea-check-manifest-datum m)
          (push (cons sha m) *pea-sets*)
          m))))

(defun %pea-set-entry (set name)
  "SET's entry for NAME: a pea's, or a system's (or its alias) in one."
  (let* ((peas (getf set :peas))
         (alias (second (assoc name (getf set :aliases) :test #'string-equal))))
    (or (find name peas :key (lambda (e) (getf e :name)) :test #'string-equal)
        (find-if (lambda (e) (or (member name (getf e :systems) :test #'string-equal)
                                 (and alias (member alias (getf e :systems) :test #'string-equal))))
                 peas)
        (error "pea: nothing in the set is or holds ~a" name))))

(defun pea-get (name &key server set (in-memory :unless-files))
  "Install NAME -- a pea of the set, or a system in one -- and the peas it needs
   that are not installed here.  One installed here already stays as it is, NAME
   itself only if it is the set's.  Returns ((PEA-NAME . LAYER-FILES) ...) in the
   order they went in: how many of each one's files came from a compiled layer.
   IN-MEMORY: unpack no files; by default where there is nowhere to unpack them."
  (let* ((set (pea-set :server server :set set))
         (root (%pea-set-entry set (string name)))
         (order nil) (seen nil) (done nil))
    (labels ((visit (e)
               (let ((n (getf e :name)))
                 (unless (member n seen :test #'string=)
                   (push n seen)
                   (let ((here (pea-installed n)))
                     (unless (if (eq e root) (equal (getf here :source-id) (getf e :source-id)) here)
                       (dolist (d (getf e :depends-on)) (visit (%pea-set-entry set d)))
                       (push e order)))))))
      (visit root))
    ;; the system names libraries ask for that are another's
    (let ((aliases (and (find-package "ASDF") (find-symbol "*SYSTEM-ALIASES*" "ASDF"))))
      (when (and aliases (boundp aliases))
        (dolist (a (getf set :aliases))
          (unless (assoc (first a) (symbol-value aliases) :test #'string-equal)
            (setf (symbol-value aliases) (cons (cons (first a) (second a)) (symbol-value aliases)))))))
    (when (eq in-memory :unless-files) (setq in-memory (not (%pea-blob-path ""))))
    (dolist (e (nreverse order) (nreverse done))
      ;; hashed whole against the set, which its own hash vouches for: not member by member again
      (let ((pea (pea-from-octets (pea-blob (getf e :sha256) :server server :limit (getf e :size)) :verify nil)))
        (unless (and (equal (pea-name pea) (getf e :name)) (equal (pea-id pea) (getf e :id)))
          (error "pea: the set's ~a is another pea" (getf e :name)))
        (pea-vouch (pea-id pea))
        (push (cons (getf e :name)
                    (if in-memory
                        (or (getf (pea-install-in-memory pea) :layer-files) 0)
                        (progn (setq *pea-stats* nil)
                               (pea-load pea)
                               (or (getf *pea-stats* :layer) 0))))
              done)))))
