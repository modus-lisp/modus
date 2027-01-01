;;;; x64-linux-android-init.lisp -- the first process of Android, without the process.
;;;;
;;;; Android's init reads files, *.rc, that say which services there are, what is to be done at which moment of the
;;;; start, and what when a property changes.  Modus does what they say: ANDROID-START, for an environment that
;;;; ANDROID-BEGIN has made one.  What is about the machine's kernel (mounts, modules, /proc and /sys, SELinux)
;;;; is passed over, and so are the services in *IN-SKIPPED*, whose work Modus does itself.

(defstruct (service (:conc-name sv-)) name path args (classes '("default")) (user "root") (sockets nil) (interfaces nil) (env nil) (oneshot nil) (disabled nil) (again nil) (lx nil) (began 0) (failed 0))       ; FAILED: how often it ended soon after it began
(defstruct (init (:conc-name in-)) top (services (make-hash-table :test 'equal)) (actions nil) (seen nil)
  (events nil) (run nil) (wait nil) (env nil) (live nil) (busy nil) (persist nil) (limit 1500) (out nil))     ; EVENTS: names, or (:SET name); RUN: commands to do now; WAIT: (:END service) or (:SET name value)
(defvar *in-all* nil "The INIT of each environment that has one.")
(defvar *in-skipped*
  '(("ueventd" ("ro.cold_boot_done" . "true")) ("apexd" ("apexd.status" . "activated")) ("apexd-bootstrap") ("apexd-snapshotde") ("mdnsd_netbpfload")
    ("odsign" ("odsign.key.done" . "1") ("odsign.verification.done" . "1")) ("logd") ("logd-reinit") ("logd-auditctl") ("console") ("hwservicemanager" ("hwservicemanager.disabled" . "true")) ("vndservicemanager") ("art_boot") ("update_verifier") ("vold") ("boringssl_self_test32") ("boringssl_self_test64") ("boringssl_self_test64_vendor")
    ("lmkd") ("netd") ("gpu") ("traced") ("traced_probes") ("traced_perf") ("incidentd") ("cameraserver") ("hostapd") ("wpa_supplicant"))
  "Services that are not started: (name (property . value) ...), what they would have said when they were ready.")
(defvar *in-instead* '(("sys.use_memfd" . "true")) "(property . value) each that is set in place of what the files say: shared memory is Linux's own, not Android's older device.")
(defvar *in-users*
  '(("root" . 0) ("system" . 1000) ("radio" . 1001) ("bluetooth" . 1002) ("graphics" . 1003) ("input" . 1004) ("audio" . 1005) ("camera" . 1006) ("log" . 1007) ("mount" . 1009) ("wifi" . 1010) ("media" . 1013)
    ("dhcp" . 1014) ("vpn" . 1016) ("keystore" . 1017) ("usb" . 1018) ("drm" . 1019) ("mdnsr" . 1020) ("gps" . 1021) ("media_rw" . 1023) ("drmrpc" . 1026) ("nfc" . 1027) ("mediadrm" . 1031) ("package_info" . 1032)
    ("logd" . 1036) ("shared_relro" . 1037) ("mediaex" . 1040) ("audioserver" . 1041) ("mediacodec" . 1046) ("cameraserver" . 1047) ("tombstoned" . 1058) ("statsd" . 1066) ("incidentd" . 1067) ("lmkd" . 1069) ("llkd" . 1070)
    ("gpu_service" . 1072) ("credstore" . 1076) ("external_storage" . 1077) ("context_hub" . 1080) ("artd" . 1082) ("uwb" . 1083) ("prng_seeder" . 1092) ("shell" . 2000) ("cache" . 2001) ("nobody" . 9999))
  "Android's own numbers for its users.")
(defun in-user (name) (or (cdr (assoc name *in-users* :test #'string=)) (parse-integer name :junk-allowed t) 1000))
(defun in-say (in level text) (an-log (in-top in) 1 level "init" text))
(defun in-starts (s with) (and (>= (length s) (length with)) (string= with (subseq s 0 (length with)))))

;;; ---- the files ----
(defun in-lines (text)
  "The lines of TEXT as lists of words: # to the end is a remark, quotes hold a word together, and \\ at the end goes on in the next line."
  (let ((lines nil) (words nil) (word nil) (quoted nil) (n (length text)) (i 0))
    (flet ((word () (when word (push (coerce (reverse word) 'string) words)) (setq word nil quoted nil)) (add (c) (push c word)))
      (loop while (< i n)
            do (let ((c (char text i)))
                 (cond ((char= c #\") (let ((e (or (position #\" text :start (+ i 1)) n))) (loop for k from (+ i 1) below e do (add (char text k))) (setq i e) (when (null word) (push "" words))))
                       ((and (char= c #\\) (< (+ i 1) n) (member (char-code (char text (+ i 1))) '(10 13))) (setq i (+ i 1)))
                       ((and (char= c #\#) (null word)) (setq i (- (or (position (code-char 10) text :start i) n) 1)))
                       ((= 10 (char-code c)) (word) (when words (push (nreverse words) lines) (setq words nil)))
                       ((member (char-code c) '(32 9 13)) (word))
                       (t (add c))))
               (setq i (+ i 1)))
      (word) (when words (push (nreverse words) lines)))
    (nreverse lines)))
(defun in-value (in s)
  "S with ${name} and ${name:-otherwise} as the properties are; NIL if one has no value."
  (loop
    (let ((a (search "${" s)))
      (unless a (return s))
      (let* ((e (or (position #\} s :start a) (return nil))) (body (subseq s (+ a 2) e)) (d (search ":-" body)) (v (or (android-get (in-top in) (subseq body 0 (or d (length body)))) (and d (subseq body (+ d 2))))))
        (unless v (return nil))
        (setq s (concatenate 'string (subseq s 0 a) v (subseq s (+ e 1))))))))
(defun in-text (in path)
  (let ((n (lx-lookup (in-top in) path))) (and n (not (lxn-kids n)) (map 'string #'code-char (lx-node-bytes n 0 (lxn-size n))))))
(defconstant +in-release+ 35)                      ; Android 15
(defun in-newest (names)
  "Of NAMES those of files for init: x.rc, or of x.33rc, x.34rc ... the last that is for this Android."
  (let ((l nil))                                                        ; (x number name) each
    (dolist (k names (mapcar #'third l))
      (let* ((dot (position #\. k :from-end t)) (n (length k)) (number (and dot (> (- n dot) 2) (string= "rc" (subseq k (- n 2))) (if (= (- n dot) 3) 0 (parse-integer k :start (+ dot 1) :end (- n 2) :junk-allowed t)))))
        (when (and number (<= number +in-release+))
          (let ((old (assoc (subseq k 0 dot) l :test #'string=))) (cond ((null old) (push (list (subseq k 0 dot) number k) l)) ((> number (second old)) (setf (cdr old) (list number k))))))))))
(defun in-read (in path)
  "The services and actions in the file, or the directory's files, PATH."
  (let ((node (lx-lookup (in-top in) path)))
    (cond ((or (null node) (member path (in-seen in) :test #'string=)) nil)
          ((lxn-kids node) (dolist (k (sort (in-newest (loop for k being the hash-keys of (lxn-kids node) collect k)) #'string<)) (in-read-file in (concatenate 'string path "/" k))))
          (t (in-read-file in path)))))
(defun in-read-file (in path)
  (unless (member path (in-seen in) :test #'string=)
    (push path (in-seen in))
    (let ((service nil) (action nil) (imports nil))
      (dolist (l (in-lines (or (in-text in path) "")))
        (let ((w (car l)) (a (cdr l)))
          (cond ((string= w "import") (setq service nil action nil) (push (car a) imports))
                ((string= w "service") (setq action nil service (make-service :name (first a) :path (second a) :args (cddr a)))
                 (if (gethash (first a) (in-services in)) nil (setf (gethash (first a) (in-services in)) service)))
                ((string= w "on") (setq service nil action (list (remove "&&" a :test #'string=))) (setf (in-actions in) (append (in-actions in) (list action))))
                ((and service (string= w "override")) (setf (gethash (sv-name service) (in-services in)) service))       ; a module's, in place of the system's
                (service (in-option service w a))
                (action (setf (cdr action) (append (cdr action) (list l)))))))
      (dolist (i (nreverse imports)) (let ((p (in-value in i))) (when p (in-read in p)))))))
(defun in-option (s w a)
  (cond ((string= w "class") (setf (sv-classes s) a)) ((string= w "user") (setf (sv-user s) (car a))) ((string= w "oneshot") (setf (sv-oneshot s) t)) ((string= w "disabled") (setf (sv-disabled s) t))
        ((string= w "socket") (setf (sv-sockets s) (append (sv-sockets s) (list a)))) ((string= w "interface") (push (format nil "~A/~A" (first a) (second a)) (sv-interfaces s)))
        ((string= w "setenv") (push (format nil "~A=~A" (first a) (second a)) (sv-env s)))
        ((string= w "onrestart") (setf (sv-again s) (append (sv-again s) (list a))))))

;;; ---- services ----
(defun in-null (lx fd) (cons fd (make-lxfile :path "/dev/null" :kind :null :flags 2 :node (lx-lookup lx "/dev/null"))))
(defun in-socket (in a)
  "The socket that a service's file asks for, with its name in /dev/socket."
  (let* ((top (in-top in)) (path (concatenate 'string "/dev/socket/" (first a))) (type (cond ((in-starts (second a) "dgram") 2) ((in-starts (second a) "seqpacket") 5) (t 1))) (x (make-lxfile :path "socket:[1]" :kind :sock :family 1 :type type :dgram (= 2 type) :flags 2)))
    (setf (gethash (first a) (lxn-kids (linux-directory (lx-root top) "/dev/socket" #o755))) (lx-new-node :kind :socket :mode #o140666))
    (setf (lx-names top) (remove path (lx-names top) :test (lambda (p n) (equalp n (in-name p))) :key (lambda (n) (lxf-local (cdr n)))))
    (lx-take-name top x (gethash (first a) (lxn-kids (linux-directory (lx-root top) "/dev/socket" #o755))) (in-name path))
    (unless (= type 2) (setf (lxf-room x) 50))
    (setf (lxf-cred x) '(1 0 0)) x))
(defun in-name (path) (concatenate 'vector #(1 0) (lx-ascii path) #(0)))
(defun in-started (in s) (and (sv-lx s) (not (lx-dead (sv-lx s)))))
(defun in-state (in s v) (android-set (in-top in) (concatenate 'string "init.svc." (sv-name s)) v))
(defun in-start (in s &optional after)
  "Starts the service S, unless it runs; AFTER so many ns.  Whether it does now."
  (let ((skip (assoc (sv-name s) *in-skipped* :test #'string=)) (top (in-top in)))
    (cond (skip (dolist (p (cdr skip)) (android-set top (car p) (cdr p))) nil)
          ((in-started in s) t)
          (t (let ((lx (handler-case (linux-add top (sv-path s) (mapcar (lambda (a) (or (in-value in a) "")) (sv-args s)) :limit (in-limit in) :out (in-out in)
                                                 :env (append (loop for a in (sv-sockets s) for fd from 3 collect (format nil "ANDROID_SOCKET_~A=~D" (first a) fd)) (sv-env s) (in-env in)))
                         (error (e) (in-say in 6 (format nil "~A: ~A" (sv-name s) e)) nil))))
               (cond ((null lx) (in-state in s "stopped") nil)
                     (t (lx-set-fds lx (append (list (in-null lx 0) (in-null lx 1) (in-null lx 2)) (loop for a in (sv-sockets s) for fd from 3 collect (cons fd (in-socket in a)))))
                        (setf (lx-most-files lx) '(32768 . 32768))
                        (unless (sv-user s) (setf (sv-user s) "root"))
                        (setf (lx-uid lx) (in-user (sv-user s)) (lx-gid lx) (in-user (sv-user s)) (sv-lx s) lx (sv-began s) (lx-ns top) (lx-over lx) (list 'in-over in s))
                        (when after (let ((th (car (lx-threads lx)))) (lx-park th '(:sleep) (+ after (lx-ns top)) 0)))
                        (in-state in s "running") t)))))))
(defun in-over (p in s) (in-ended in s p))
(defun in-ended (in s lx)
  "The process LX of S ended.  One that is to go on is started again, 5 s after it began at the earliest, and later each time it ends soon."
  (when (eq lx (sv-lx s))
    (setf (sv-lx s) nil) (in-state in s "stopped") (in-rest in lx)
    (in-say in 4 (format nil "~A (~D) ended: ~S" (sv-name s) (lx-pid lx) (lx-dead lx)))
    (unless (or (sv-oneshot s) (sv-disabled s))
      (dolist (c (sv-again s)) (setf (in-run in) (append (in-run in) (list c))))
      (let ((ran (- (lx-ns (in-top in)) (sv-began s))))
        (setf (sv-failed s) (if (> ran 60000000000) 0 (min 6 (+ 1 (sv-failed s)))))
        (in-state in s "restarting") (in-start in s (max 0 (- (* 5000000000 (expt 2 (max 0 (- (sv-failed s) 1)))) ran)))))
    (when (and (eq :end (car (in-wait in))) (eq s (second (in-wait in)))) (setf (in-wait in) nil))
    (in-go in))
  t)
(defun in-rest (in lx)
  "The processes that LX, a service's, started, and theirs, end: they have its LX-OVER."
  (dolist (p (copy-list (lx-all (in-top in)))) (when (and (not (eq p lx)) (eq (lx-over p) (lx-over lx)) (not (lx-dead p))) (lx-end p '(:signal 9)))))
(defun in-stopped (p) (declare (ignore p)) t)
(defun in-stop (in s)
  (when (and s (in-started in s)) (let ((lx (sv-lx s))) (setf (sv-lx s) nil) (in-rest in lx) (setf (lx-over lx) (list 'in-stopped)) (lx-end lx '(:signal 9)) (in-state in s "stopped"))))
(defun in-of (in name) (gethash name (in-services in)))
(defun in-class (in name fn) (loop for s in (sort (loop for s being the hash-values of (in-services in) when (member name (sv-classes s) :test #'string=) collect s) #'string< :key #'sv-name) do (funcall fn s)))

;;; ---- what is to be done ----
(defun in-holds-p (in c)
  "Whether the condition C, property:name=value, holds."
  (let* ((c (subseq c 9)) (e (or (position #\= c) (length c))) (v (android-get (in-top in) (subseq c 0 e))) (want (in-value in (subseq c (min (length c) (+ e 1))))))
    (cond ((equal want "*") (and v (string/= v ""))) (t (string= (or want "") (or v ""))))))
(defun in-about-p (c name) (and (in-starts c "property:") (string= name (subseq c 9 (or (position #\= c) (length c))))))
(defun in-event (in e)
  "The commands of the actions that E is the moment for."
  (loop for (when . commands) in (in-actions in)
        when (let ((names (remove-if (lambda (c) (in-starts c "property:")) when)) (conds (remove-if-not (lambda (c) (in-starts c "property:")) when)))
               (and (cond ((stringp e) (equal names (list e))) (names nil) ((eq e :all) t) ((eq e :last) nil) (t (some (lambda (c) (in-about-p c (second e))) conds)))
                    (every (lambda (c) (in-holds-p in c)) conds)))
          append commands))
(defun in-go (in)
  "Does what there is to do, up to the next thing to wait for."
  (unless (in-busy in)
    (setf (in-busy in) t)
    (unwind-protect
         (loop
           (cond ((in-wait in) (return))
                 ((in-run in) (let ((c (pop (in-run in)))) (handler-case (in-do in (car c) (cdr c)) (error (e) (in-say in 6 (format nil "~A: ~A" c e))))))
                 ((in-events in) (let ((e (pop (in-events in)))) (when (eq e :all) (setf (in-live in) t)) (when (eq e :last) (setf (in-events in) (append (in-events in) (list "nonencrypted" :all)))) (when (stringp e) (in-say in 4 e)) (setf (in-run in) (in-event in e))))
                 (t (return))))
      (setf (in-busy in) nil))))
(defun in-changed (top name value)
  "The property NAME of TOP is VALUE now."
  (let ((in (find top *in-all* :key #'in-top)))
    (when in
      (when (and (in-persist in) (in-starts name "persist.")) (in-keep-properties in))
      (when (and (eq :set (car (in-wait in))) (string= name (second (in-wait in))) (or (equal "*" (third (in-wait in))) (equal value (third (in-wait in))))) (setf (in-wait in) nil))
      (when (and (in-live in) (some (lambda (a) (some (lambda (c) (in-about-p c name)) (car a))) (in-actions in))) (setf (in-events in) (append (in-events in) (list (list :set name)))))
      (in-go in))))
(defun in-order (top name value)
  "What a program asks of init with a property ctl.NAME."
  (let ((in (find top *in-all* :key #'in-top)))
    (if (null in) #x20
        (let* ((what (subseq name 4)) (by (search "interface_" what)) (s (if by (loop for s being the hash-values of (in-services in) when (member value (sv-interfaces s) :test #'string=) return s) (in-of in value))) (what (if by (subseq what 10) what)))
          (cond ((null s) #x20)
                ((string= what "start") (in-start in s) 0) ((string= what "stop") (in-stop in s) 0)
                ((string= what "restart") (in-stop in s) (in-start in s) 0) (t 0))))))
(defun in-name-it (dir name n)
  "N is NAME in the directory DIR from now on; on the disk too, if DIR is kept."
  (let ((old (gethash name (lxn-kids dir)))) (when old (lx-kept :unname dir name)))
  (setf (gethash name (lxn-kids dir)) n) (lx-kept :name dir name n) n)
(defun in-put (in path bytes mode)
  "The file PATH, of BYTES."
  (let* ((top (in-top in)) (l (lx-parts path)) (n (lx-new-node :mode (logior #o100000 mode) :data (vector))))
    (unless (lx-node-share top n) (error "no memory"))
    (lx-resize top n (length bytes)) (an-poke top n 0 bytes)
    (in-name-it (or (lx-lookup top (concatenate 'string "/" (format nil "~{~A/~}" (butlast l)))) (error "no directory for ~A" path)) (car (last l)) n)))
(defun in-directory (in path mode &optional user group)
  (let ((n (lx-lookup (in-top in) path)))
    (when (null n) (linux-kept-directory (lx-root (in-top in)) (lx-real (in-top in) path)) (setq n (lx-lookup (in-top in) path)))
    (when (and n (lxn-kids n) (/= (lxn-mode n) (logior #o40000 mode))) (setf (lxn-mode n) (logior #o40000 mode)) (lx-kept :meta n))
    (when (and n user (lxn-kids n))
      (let ((who (cons (in-user user) (in-user (or group user))))) (unless (equal who (lxn-who n)) (setf (lxn-who n) who) (lx-kept :owner n))))))
(defun in-exec (in a wait)
  "exec [label [user [group ...]]] -- program and its arguments."
  (let* ((at (or (position "--" a :test #'string=) -1)) (s (make-service :name (format nil "exec ~A" (nth (+ at 1) a)) :path (nth (+ at 1) a) :args (nthcdr (+ at 2) a) :user (or (and (> at 1) (second a)) "root") :oneshot t :disabled t)))
    (unless (and (search "/vdc" (sv-path s)) (assoc "vold" *in-skipped* :test #'string=))
      (when (and (in-start in s) wait) (setf (in-wait in) (list :end s))))))
(defvar *in-owners*
  '(("/apex/com.android.tethering/bin/for-system" #o40750 0 1000) ("/apex/com.android.tethering/bin/for-system/clatd" #o106755 1029 1029) ("/sys/fs/bpf" #o41777 0 0))
  "(path mode user group) each: what a service looks at before it believes in a file, and an archive does not say.")
(defun in-owners (in)
  (dolist (o *in-owners*) (let ((n (lx-lookup (in-top in) (first o)))) (when n (setf (lxn-mode n) (second o) (lxn-who n) (cons (third o) (fourth o)))))))
(defvar *in-persist* "/data/property/modus" "The properties that outlive a start, a line each.")
(defun in-keep-properties (in)
  (let ((all nil) (r (find (in-top in) *an-props* :key #'pr-top)))
    (maphash (lambda (k v) (when (in-starts k "persist.") (push (format nil "~A ~S~%" k (car v)) all))) (pr-all r))
    (in-directory in "/data/property" #o700)
    (in-put in *in-persist* (lx-ascii (apply #'concatenate 'string (sort all #'string<))) #o600)))
(defun in-do (in w a)
  "The command W with the arguments A."
  (let ((a (mapcar (lambda (x) (in-value in x)) a)))
    (flet ((is (&rest l) (member w l :test #'string=)) (far-p (p) (or (in-starts p "/proc/") (in-starts p "/sys/") (in-starts p "/dev/"))))
      (cond ((member nil a) nil)
            ((is "setprop") (unless (in-starts (first a) "ctl.") (android-set (in-top in) (first a) (or (cdr (assoc (first a) *in-instead* :test #'string=)) (second a)))))
            ((is "mkdir") (in-directory in (first a) (or (and (second a) (parse-integer (second a) :radix 8 :junk-allowed t)) #o755) (third a) (fourth a)))
            ((is "start") (let ((s (in-of in (first a)))) (when s (in-start in s))))
            ((is "stop") (in-stop in (in-of in (first a))))
            ((is "restart") (let* ((only (equal "--only-if-running" (first a))) (s (in-of in (if only (second a) (first a))))) (when (and s (or (not only) (sv-lx s))) (in-stop in s) (in-start in s))))
            ((is "enable") (let ((s (in-of in (first a)))) (when s (setf (sv-disabled s) nil) (in-start in s))))
            ((is "exec_start") (let ((s (in-of in (first a)))) (when (and s (in-start in s)) (setf (in-wait in) (list :end s)))))
            ((is "exec") (in-exec in a t)) ((is "exec_background") (in-exec in a nil))
            ((is "class_start") (in-class in (first a) (lambda (s) (unless (sv-disabled s) (in-start in s)))))
            ((is "class_stop" "class_reset") (in-class in (first a) (lambda (s) (in-stop in s))))
            ((is "trigger") (setf (in-events in) (append (in-events in) (list (first a)))))
            ((is "wait_for_prop") (unless (let ((v (android-get (in-top in) (first a)))) (and v (or (equal "*" (second a)) (string= v (second a))))) (setf (in-wait in) (list :set (first a) (second a)))))
            ((is "export") (push (format nil "~A=~A" (first a) (second a)) (in-env in)))
            ((is "load_exports") (dolist (l (in-lines (or (in-text in (first a)) ""))) (when (equal "export" (car l)) (push (format nil "~A=~A" (second l) (third l)) (in-env in)))))
            ((is "write") (unless (far-p (first a)) (in-put in (first a) (lx-ascii (second a)) #o600)))
            ((is "copy") (let ((n (lx-lookup (in-top in) (first a)))) (when (and n (not (far-p (second a)))) (in-put in (second a) (lx-node-bytes n 0 (lxn-size n)) #o600))))
            ((is "symlink") (let ((l (lx-parts (second a)))) (unless (lx-lookup (in-top in) (second a) nil) (in-name-it (linux-kept-directory (lx-root (in-top in)) (format nil "/~{~A/~}" (butlast l))) (car (last l)) (lx-new-node :kind :link :mode #o120777 :target (first a))))))
            ((is "rm") (lx-unlink (in-top in) (first a) nil)) ((is "rmdir") (lx-unlink (in-top in) (first a) t))
            ((is "perform_apex_config")
             (unless a
               (in-owners in)
               (loop for k being the hash-keys of (lxn-kids (linux-directory (lx-root (in-top in)) "/apex" #o755)) do (in-read in (format nil "/apex/~A/etc" k)))
               (in-exec in '("--" "/apex/com.android.runtime/bin/linkerconfig" "--target" "/linkerconfig") t)))
            ((is "init_user0")                                          ; what the volume daemon prepares for the first user
             (dolist (p '("/data/system/users/0" "/data/system_de/0" "/data/system_ce/0" "/data/misc_de/0" "/data/misc_ce/0" "/data/vendor_de/0" "/data/vendor_ce/0" "/data/user_de/0" "/data/media/0" "/data/misc/profiles/cur/0"
                          "/data/misc/profiles/ref" "/data/misc/user/0" "/data/data" "/data/user" "/data/misc_ce/0/checkin" "/mnt/user/0" "/mnt/expand" "/storage/emulated/0"))
               (in-directory in p #o771 "system"))
             (in-do in "symlink" '("/data/data" "/data/user/0"))
             (let ((n (lx-lookup (in-top in) "/storage/emulated"))) (when (and n (gethash "0" (lxn-kids n))) (remhash "0" (lxn-kids n)))) (in-do in "symlink" '("/data/media/0" "/storage/emulated/0")))
            ((is "load_persist_props")
             (dolist (l (in-lines (or (in-text in *in-persist*) ""))) (android-set (in-top in) (first l) (or (second l) "")))
             (setf (in-persist in) t) (android-set (in-top in) "ro.persistent_properties.ready" "true"))))))

;;; ---- what this machine has not ----
;;; Android waits for some services whatever the machine is like.
(defun an-quiet (top name interface &optional serve)
  "A service that does what it is told and never has news: SERVE's answers, else those of nothing."
  (an-offer top name interface (or serve (an-versioned 15 "" (list 'an-quiet-serve)))))
(defun an-quiet-serve (code in out call) (declare (ignore in call)) (pl+32 out 0 (if (<= code 3) 1 0) 0 0) t)      ; the first few ask whether it lives
;;; Its disks: one place for the files that applications share, /data/media, which they see as /storage/emulated.
;;; There is no key to unlock, nothing to go back to, and no other disk.
(defun an-disks (top) (an-offer top "vold" "android.os.IVold" (list 'an-disks-serve top (vector nil nil nil))))
(defun an-disks-serve (code in out call top now)
  "NOW: who listens; whether the place is mounted; whether it is there."
  (declare (ignore call))
  (symbol-macrolet ((listener (svref now 0)) (mounted (svref now 1)) (there (svref now 2)))
    (labels ((tell (code &rest l)
               (let ((to listener))
                 (an-soon (lambda ()
                   (when (and to (not (bp-gone (bn-proc to))))
                     (let ((w (make-parcel :proc (an-house top)))) (pl+token w "android.os.IVoldListener") (dolist (x l) (if (stringp x) (pl+string w x) (pl+32 w x))) (an-call to code w :one-way t)))))))
             (state (n) (tell 6 "emulated;0" n 0)))
      (pl-token in)
      (progn (progn
          (flet ((none () (pl+32 out 0) t) (number (n) (pl+32 out 0 n) t))
            (case code
              (1 (let ((o (pl-object in))) (when listener (an-let-go listener)) (setf listener (and o (an-hold o)))) (none))
              (4 (when there (when mounted (state 5) (state 0)) (tell 10 "emulated;0") (setf there nil mounted nil)) (none))
              (8 (when (and (zerop (pl-32 in)) (not there)) (setf there t) (tell 5 "emulated;0" 2 "" "" 0)) (none))
              (15 (when (and (equal (pl-string in) "emulated;0") there (not mounted)) (setf mounted t) (state 1) (tell 8 "emulated;0" "/storage/emulated") (tell 9 "emulated;0" "/data/media") (state 2)) (none))
              (16 (when (and (equal (pl-string in) "emulated;0") mounted) (setf mounted nil) (state 5) (state 0)) (none))
              (44 (pl+32 out 0 1 0) t)                                   ; whose files are open: the first user's
              (74 (pl+32 out 0) (pl+64 out (* 64 1000000000)) t)
              ((30 33 52 53 54 61 62 63 68) (number 0)) (75 (number 100))
              ((34 67 69) (an-refuse out 1))
              (t (none)))))))))
(defun an-spares (top)
  (an-disks top)
  (an-quiet top "netd" "android.net.INetd" (an-versioned 15 "" (list 'an-netd-serve))) (an-quiet top "dnsresolver" "android.net.IDnsResolver")      ; who may reach what is settled outside
  (an-quiet top "android.hardware.sensors.ISensors/default" "android.hardware.sensors.ISensors"
            (an-versioned 2 "modus" (list 'an-sensors-serve))))
(defun an-sensors-serve (code in out call) (declare (ignore in call)) (pl+32 out 0) (when (= code 5) (pl+32 out 0)) t)     ; none are listed

(defun android-start (top &key out (limit 1500))
  "The environment TOP starts as Android does.  OUT gets what its services write; each may have LIMIT MB."
  (let ((in (make-init :top top :out out :limit limit
                       :env (list "PATH=/product/bin:/apex/com.android.runtime/bin:/apex/com.android.art/bin:/system_ext/bin:/system/bin:/system/xbin:/odm/bin:/vendor/bin:/vendor/xbin"))))
    (setq *in-all* (cons in (remove-if-not (lambda (i) (and (not (eq top (in-top i))) (member (in-top i) *lx-tops*))) *in-all*)) *an-order* 'in-order *an-changed* 'in-changed)
    (android-set top "ro.crypto.state" "unencrypted")
    (android-set top "persist.zygote.app_data_isolation" "false")                            ; it hides the files of other applications with mounts, which are only said to be made
    (android-set top "config.disable_cameraservice" "true")
    (android-set top "persist.sys.com.android.server.display.feature.flags.enable_connected_display_management-override" "false")     ; else a screen that is plugged in stays dark till somebody allows it
    (android-set top "ro.boot.hardware" (or (android-get top "ro.hardware") "modus"))
    (let ((dir "/data")) (dolist (d '("misc" "apexdata" "com.android.tethering" "misc" "ethernet")) (setq dir (concatenate 'string dir "/" d)) (in-directory in dir (if (string= d "ethernet") #o775 #o771) "system" "system"))
      (in-put in (concatenate 'string dir "/ipconfig.txt") (an-ethernet-address) #o664))
    (dolist (p '("/init.environ.rc" "/system/etc/init/hw/init.rc" "/system/etc/init" "/system_ext/etc/init" "/vendor/etc/init" "/odm/etc/init" "/product/etc/init")) (in-read in p))
    ;; The first time: when to darken and lock a window is not Android's to say, unless somebody wants it so later; and there is no first-time setup to wait for, without which Settings closes itself.
    (setf (gethash "modus-awake" (in-services in)) (make-service :name "modus-awake" :path "/system/bin/sh"
                                                                       :args '("-c" "[ \"$(settings get global device_provisioned)\" = 1 ] || { settings put system screen_off_timeout 2147483647; cmd lock_settings set-disabled true; settings put secure user_setup_complete 1; settings put global captive_portal_mode 0; settings put global device_provisioned 1; }") :user "root" :oneshot t :disabled t)
          (in-actions in) (append (in-actions in) (list (list (list "property:sys.boot_completed=1") '("start" "modus-awake")))))
    (setf (in-events in) (list "early-init" "init" "late-init" :last))                    ; not before the files are read: a property sets it going
    (in-go in) in))
