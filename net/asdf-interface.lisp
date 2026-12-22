;;;; asdf-interface.lisp — ASDF's *interface*, backed by Modus's own loader.
;;;;
;;;; WHAT THIS IS, AND WHAT IT DELIBERATELY IS NOT
;;;;
;;;; Modus has a system loader.  lib/install-tarball.lisp parses .asd files,
;;;; walks :components (recursing into :module), honours :if-feature and
;;;; :pathname, topologically orders files by :depends-on, and loads them —
;;;; and it reproduces host ASDF's answer line-for-line on 20 of the 22
;;;; systems on the library ladder.
;;;;
;;;; What Modus did NOT have was the NAME ASDF.  Libraries do not ask a Lisp
;;;; "please load my components"; they say `asdf:load-system', they subclass
;;;; `asdf:cl-source-file' in their .asd, and — the case that actually broke
;;;; two ladder systems outright — they open their .asd with a READ-TIME
;;;; assertion about ASDF's own version:
;;;;
;;;;     #.(unless (or #+asdf3.1 (version<= "3.1" (asdf-version)))
;;;;          (error "You need ASDF >= 3.1 to load this system correctly."))
;;;;
;;;; With :asdf3.1 absent the #+ deletes the (version<= …) form, `(or)' is
;;;; NIL, and the error fires before a single component has been looked at.
;;;; split-sequence and bordeaux-threads both died there.
;;;;
;;;; So this file supplies the INTERFACE — the packages, the symbols, the
;;;; classes and the entry points — and wires every entry point that does
;;;; real work to the loader Modus already has.  It is NOT vendored ASDF.
;;;; vendor/asdf/asdf.lisp is 12,836 lines; loading it would put a SECOND
;;;; system loader in the image and relegate Modus's own, which is the exact
;;;; opposite of the point.  A legible system carries the interface its
;;;; ecosystem speaks, not the implementation behind it.
;;;;
;;;; THE HONESTY RULE THIS FILE IS WRITTEN UNDER: an entry point either does
;;;; the real thing or SIGNALS.  Nothing here returns NIL to mean "fine".
;;;; ASDF:LOAD-SYSTEM of a system that cannot be found signals; ASDF:PERFORM,
;;;; which Modus has no plan/compile phase to implement, signals.  A stub that
;;;; silently succeeds is worse than the clean failure it replaces, because it
;;;; moves the error to somewhere unrelated and much later.
;;;;
;;;; Loaded the same way net/genera-compat.lisp is: as a SOURCE STRING baked
;;;; into the image and evaluated at boot (mvm/build-generic-cli.lisp).  It
;;;; has to be.  Everything below defines symbols in a package that does not
;;;; exist outside a running Modus — `asdf::load-system', `uiop::version<=' —
;;;; and every first-party build source is read host-side by CHECK-PARSES
;;;; with SBCL's reader, which rejects those with "Package ASDF does not
;;;; exist".  The heavy lifting (version arithmetic, .asd reading, component
;;;; ordering, file slurping) therefore lives COMPILED in
;;;; lib/install-tarball.lisp under `%it-' names that SBCL can read, and what
;;;; is left here is the naming layer.
;;;;
;;;; See KNOWN DEGENERACIES at the bottom before trusting an ASDF entry point.

;;; =====================================================================
;;; 1.  Packages
;;;
;;; Three, exactly as a real ASDF creates them:
;;;
;;;   UIOP       ASDF's portability layer.  The version predicates live
;;;              here because that is their home in ASDF, and ASDF
;;;              re-exports them.
;;;   ASDF       the interface proper.
;;;   ASDF-USER  the package a .asd is READ in.  It :USEs CL, ASDF and
;;;              UIOP, which is why the unqualified `version<=' and
;;;              `asdf-version' in the read-time guard above resolve at
;;;              all.  lib/install-tarball.lisp's %IT-READ-ASD-FORMS binds
;;;              *PACKAGE* to this package when it exists.
;;;
;;; ASDF :USEs UIOP and re-exports the version predicates, so
;;; `asdf:version<=' and `uiop:version<=' are the SAME symbol — as in real
;;; ASDF, and as ASDF-USER (which uses both) requires in order not to have
;;; a name conflict.
;;; =====================================================================

(defpackage "UIOP"
  (:use "COMMON-LISP")
  (:export "PARSE-VERSION" "VERSION<" "VERSION<=" "VERSION="
           "SYMBOL-CALL" "FIND-SYMBOL*"
           ;; section 2b: the portability surface real programs call
           "GETENV" "GETENVP" "GETCWD" "CHDIR" "TEMPORARY-DIRECTORY"
           "TMPIZE-PATHNAME" "READ-FILE-STRING" "READ-FILE-LINES"
           "SPLIT-STRING" "STRING-PREFIX-P" "STRING-SUFFIX-P" "EMPTYP"
           "FIRST-CHAR" "LAST-CHAR" "NATIVE-NAMESTRING" "PARSE-NATIVE-NAMESTRING"
           "MERGE-PATHNAMES*" "ENSURE-DIRECTORY-PATHNAME"
           "PATHNAME-DIRECTORY-PATHNAME" "PATHNAME-PARENT-DIRECTORY-PATHNAME"
           "RUN-PROGRAM" "LAUNCH-PROGRAM" "WAIT-PROCESS" "TERMINATE-PROCESS"
           "PROCESS-ALIVE-P" "DELETE-DIRECTORY-TREE" "QUIT"
           "SUBPROCESS-ERROR" "SUBPROCESS-ERROR-CODE" "SUBPROCESS-ERROR-COMMAND"
           "SUBPROCESS-ERROR-PROCESS" "PROCESS-INFO" "PROCESS-INFO-PID"
           "FILE-EXISTS-P" "DIRECTORY-EXISTS-P" "TRUENAMIZE" "ENSURE-PATHNAME"
           "DELETE-FILE-IF-EXISTS"
           ;; section 2c: the rest of what org code calls (census 2026-11-27)
           "PROCESS-INFO-INPUT" "PROCESS-INFO-OUTPUT" "PROCESS-INFO-ERROR-OUTPUT"
           "CLOSE-STREAMS" "COPY-FILE" "RENAME-FILE-OVERWRITING-TARGET"
           "SLURP-STREAM-STRING" "WITH-OUTPUT-FILE" "CALL-WITH-OUTPUT-FILE"
           "WITH-TEMPORARY-FILE" "CALL-WITH-TEMPORARY-FILE"
           "WITH-CURRENT-DIRECTORY" "CALL-WITH-CURRENT-DIRECTORY"
           "DIRECTORY-PATHNAME-P" "SUBPATHP" "PARSE-UNIX-NAMESTRING"
           "DEFAULT-TEMPORARY-DIRECTORY" "OS-MACOSX-P" "OS-UNIX-P" "OS-WINDOWS-P"
           "XDG-CACHE-HOME" "XDG-CONFIG-HOME" "XDG-CONFIG-DIRS" "XDG-CONFIG-PATHNAMES"
           "*COMPILE-FILE-WARNINGS-BEHAVIOUR*" "*COMPILE-FILE-FAILURE-BEHAVIOUR*"
           "*IMAGE-RESTORE-HOOK*" "CALL-IMAGE-RESTORE-HOOK" "COMMAND-LINE-ARGUMENTS"
           "DEFINE-PACKAGE"
           ;; section 2d: what Lem calls (2026-12-17)
           "ENSURE-LIST" "STRCAT" "PRINTLN" "DIRECTORY-SEPARATOR-FOR-HOST"
           "PRINT-BACKTRACE" "ABSOLUTE-PATHNAME-P" "RELATIVE-PATHNAME-P" "FILE-PATHNAME-P"
           "TRUENAME*" "RESOLVE-SYMLINKS" "PATHNAME-EQUAL" "PATHNAME-ROOT"
           "ENSURE-ABSOLUTE-PATHNAME" "ENOUGH-PATHNAME" "SUBPATHNAME" "DIRECTORY*"
           "COLLECT-SUB*DIRECTORIES" "DELETE-EMPTY-DIRECTORY" "READ-FILE-FORMS"
           "READ-FILE-FORM" "HOSTNAME" "XDG-DATA-HOME" "IF-LET" "APPENDF"
           "WHILE-COLLECTING" "SUBDIRECTORIES" "DIRECTORY-FILES"))

(defpackage "ASDF"
  (:use "COMMON-LISP" "UIOP")
  (:export
   ;; re-exported from UIOP (same symbols)
   "PARSE-VERSION" "VERSION<" "VERSION<=" "VERSION="
   ;; version / identity
   "ASDF-VERSION" "VERSION-SATISFIES" "*CENTRAL-REGISTRY*"
   "*SYSTEM-DEFINITION-SEARCH-FUNCTIONS*"
   ;; the component/operation class namespace
   "COMPONENT" "SOURCE-FILE" "CL-SOURCE-FILE" "STATIC-FILE" "MODULE" "SYSTEM"
   "OPERATION" "COMPILE-OP" "LOAD-OP" "TEST-OP" "PREPARE-OP"
   ;; conditions
   "MISSING-COMPONENT" "MISSING-DEPENDENCY"
   "MISSING-REQUIRES" "MISSING-PARENT" "MISSING-REQUIRED-BY"
   ;; system definition + lookup
   "DEFSYSTEM" "FIND-SYSTEM" "REGISTERED-SYSTEM" "REGISTERED-SYSTEMS" "LOAD-ASD"
   "CLEAR-SYSTEM" "COERCE-NAME" "PRIMARY-SYSTEM-NAME" "INITIALIZE-SOURCE-REGISTRY"
   "ENSURE-SOURCE-REGISTRY"
   ;; component accessors
   "COMPONENT-NAME" "COMPONENT-LOADED-P" "COMPONENT-VERSION"
   "SYSTEM-SOURCE-FILE" "SYSTEM-SOURCE-DIRECTORY" "SYSTEM-RELATIVE-PATHNAME"
   "SYSTEM-DEPENDS-ON" "SYSTEM-DEFSYSTEM-DEPENDS-ON"
   ;; operations
   "LOAD-SYSTEM" "REQUIRE-SYSTEM" "TEST-SYSTEM" "OPERATE" "OOS" "PERFORM"))

(defpackage "ASDF-USER"
  (:use "COMMON-LISP" "ASDF" "UIOP"))

;;; =====================================================================
;;; 2.  UIOP version arithmetic
;;;
;;; The implementations are compiled, in lib/install-tarball.lisp
;;; (%IT-PARSE-VERSION / %IT-VERSION< / %IT-VERSION<=, which follow UIOP's
;;; own LEXICOGRAPHIC< definition: a strict prefix is LESS, so "3.1" <
;;; "3.1.2" and (version<= "3.1" "3.3.7") is true).  These are the names.
;;; =====================================================================

(defun uiop::parse-version (s &optional on-error)
  "UIOP:PARSE-VERSION — dotted version STRING to a list of integers.
   ON-ERROR is accepted for signature compatibility and ignored: the
   compiled parser returns NIL for an unparsable version, which is the
   value every caller here already guards on."
  (declare (ignore on-error))
  (%it-parse-version s))

(defun uiop::version< (x y) (%it-version< x y))
(defun uiop::version<= (x y) (%it-version<= x y))
(defun uiop::version= (x y) (and (%it-version<= x y) (%it-version<= y x)))

(defun asdf::version-satisfies (version required)
  "ASDF:VERSION-SATISFIES — true when VERSION is at least REQUIRED.
   Quicklisp's setup.lisp asks exactly this of (asdf-version) before it will
   use an ASDF that is already present; without it the check fails and setup
   tries to load an ASDF of its own."
  (and (stringp version) (stringp required) (uiop::version<= required version)))

;;; =====================================================================
;;; 2b.  UIOP's portability surface -- the part programs actually call
;;;
;;; Measured over operandi's 27-system closure: getenv, read-file-string,
;;; split-string, string-prefix-p, getcwd, chdir, temporary-directory,
;;; tmpize-pathname, native-namestring, emptyp, first-/last-char ... and
;;; run-program.  The same honesty rule as the rest of this file: each one
;;; does the real thing or SIGNALS.  getcwd/chdir are syscalls in the hosted
;;; floor (net/hosted-sockets-post.lisp), looked up when called.
;;;
;;; RUN-PROGRAM AND FRIENDS SIGNAL.  Modus has no fork and no exec, by design
;;; (see SB-EXT:RUN-PROGRAM in net/sb-sys-shim.lisp); whether a hosted image
;;; should grow a process spawner is a decision, not a gap to paper over.
;;; =====================================================================

(defun asdf::%surface-pending-p (name)
  "Is package NAME one a deferred surface (the CLI's SB-*, Genera, ASDF) builds
   at its first lookup, not yet looked up?"
  (and (boundp '*%deferred-packages*)
       (assoc name *%deferred-packages* :test #'string-equal)
       t))

(defun uiop::getenv (name)
  "The value of environment variable NAME, or NIL -- SB-EXT:POSIX-GETENV's answer
   where the SB surface is installed, so a change made by SB-POSIX:SETENV / PUTENV
   is seen, as on SBCL."
  (let ((n (asdf::%string-of name))
        ;; not while SB-EXT is pending: the lookup would install the SB
        ;; surface, and nothing can have called SB-POSIX:SETENV before it
        (pg (and (not (asdf::%surface-pending-p "SB-EXT"))
                 (find-package "SB-EXT") (find-symbol "POSIX-GETENV" "SB-EXT"))))
    (if (and pg (fboundp pg)) (funcall pg n) (%cli-getenv n))))

(defun (setf uiop::getenv) (value name)
  "Set environment variable NAME to VALUE, as UIOP's DEFSETF does on SBCL:
   SB-POSIX:SETENV, overwriting.  UIOP:GETENV sees the change, and so does a
   child that RUN-PROGRAM / LAUNCH-PROGRAM starts afterwards.  It was undefined:
   (setf (uiop:getenv ..) ..) called the missing UIOP::SET-GETENV."
  (funcall (find-symbol "SETENV" "SB-POSIX") (asdf::%string-of name) value 1)
  value)

(defun %uiop-child-environment ()
  "The environment a child gets: NIL, meaning this process's own envp as it
   booted, unless SB-POSIX:SETENV / PUTENV / UNSETENV changed something; then
   SB-EXT:POSIX-ENVIRON's NAME=VALUE list, which has the changes applied.  Not
   while the SB surface is pending: nothing can have called SETENV before it."
  (let ((ch (and (not (asdf::%surface-pending-p "SB-POSIX"))
                 (find-package "SB-POSIX")
                 (find-symbol "*ENVIRONMENT-CHANGES*" "SB-POSIX"))))
    (and ch (boundp ch) (symbol-value ch)
         (funcall (find-symbol "POSIX-ENVIRON" "SB-EXT")))))

(defun uiop::quit (&optional (code 0) (finish-output t))
  "Exit with CODE, flushing the standard streams first unless FINISH-OUTPUT
   is NIL -- output still buffered at exit_group(2) is lost."
  (when finish-output
    (ignore-errors (finish-output *standard-output*))
    (ignore-errors (finish-output *error-output*)))
  (%cli-exit code))

(defun uiop::getenvp (name)
  (let ((v (uiop::getenv name))) (and v (plusp (length v)))))

(defun uiop::ensure-directory-pathname (x)
  "X as a directory pathname (a namestring gains its trailing slash)."
  (let ((s (if (stringp x) x (namestring x))))
    (pathname (if (and (plusp (length s)) (char= (char s (- (length s) 1)) #\/))
                  s
                  (concatenate 'string s "/")))))

(defun uiop::getcwd ()
  "The process's current directory, as a directory pathname."
  ;; %SBS-GETCWD is AOT code in the hosted floor, reached by NAME (it is not a
  ;; symbol in any package, so FIND-SYMBOL cannot see it); an image without
  ;; the floor answers UNDEFINED-FUNCTION, turned into a plain statement here.
  ;; With no OS (bare metal) the image's own current directory is
  ;; *DEFAULT-PATHNAME-DEFAULTS*, which CHDIR below sets there; it was an
  ;; error, and Lem's REPL (START-LISP-REPL) stopped on it.
  (let ((s (handler-case (%sbs-getcwd) (undefined-function (c) c nil))))
    (uiop::ensure-directory-pathname
     (or s (let ((d (namestring *default-pathname-defaults*)))
             (if (plusp (length d)) d "/"))))))

(defun uiop::chdir (x)
  "Change the process's current directory to X."
  (let ((r (handler-case (%sbs-chdir (if (stringp x) x (namestring x)))
             (undefined-function (c) c
               ;; no OS: the directory is the image's own (see GETCWD)
               (setq *default-pathname-defaults* (uiop::ensure-directory-pathname x))
               (return-from uiop::chdir t)))))
    (if (< r 0)
        (error "UIOP:CHDIR: cannot change to ~A (errno ~D)" x (- 0 r))
        t)))

(defun uiop::temporary-directory ()
  "$TMPDIR as a directory pathname, else /tmp/."
  (let ((d (uiop::getenv "TMPDIR")))
    (uiop::ensure-directory-pathname (if (and d (plusp (length d))) d "/tmp/"))))

(defun uiop::tmpize-pathname (x)
  "A sibling of X whose name is unique enough for a temporary file."
  (let ((p (pathname x)))
    (make-pathname :name (format nil "~A-tmp~36R~36R" (or (pathname-name p) "tmp")
                                 (random 1000000000) (get-universal-time))
                   :defaults p)))

(defun uiop::read-file-string (file &rest keys)
  "The contents of FILE as a string.  KEYS (:external-format …) are accepted;
   Modus's file streams have one external format."
  (declare (ignore keys))
  (with-open-file (in file)
    (let ((out (make-string-output-stream)))
      (loop (let ((c (read-char in nil nil)))
              (if c (write-char c out) (return nil))))
      (get-output-stream-string out))))

(defun uiop::read-file-lines (file &rest keys)
  (declare (ignore keys))
  (with-open-file (in file)
    (let ((acc nil))
      (loop (let ((l (read-line in nil nil)))
              (if l (setq acc (cons l acc)) (return (nreverse acc))))))))

(defun uiop::split-string (string &key max (separator '(#\Space #\Tab)))
  "UIOP's: split STRING at any character in SEPARATOR (a sequence of
   characters, or one character).  Empty pieces are kept.  With MAX, at most
   MAX pieces, split from the END, the FIRST piece keeping the rest -- UIOP's
   documented behaviour, not the one people guess."
  (let ((seps (if (characterp separator) (list separator) (coerce separator 'list)))
        (end (length string))
        (acc nil)
        (count 1))
    (let ((i (- end 1)))
      (loop
        (when (< i 0) (return nil))
        (when (and max (>= count max)) (return nil))
        (when (member (char string i) seps)
          (setq acc (cons (subseq string (+ i 1) end) acc))
          (setq end i)
          (setq count (+ count 1)))
        (setq i (- i 1))))
    (cons (subseq string 0 end) acc)))

(defun uiop::string-prefix-p (prefix string)
  (let ((p (string prefix)) (s (string string)))
    (and (<= (length p) (length s)) (string= p s :end2 (length p)))))

(defun uiop::string-suffix-p (string suffix)
  (let ((s (string string)) (x (string suffix)))
    (and (<= (length x) (length s)) (string= x s :start2 (- (length s) (length x))))))

(defun uiop::emptyp (x)
  (or (null x) (and (typep x 'sequence) (zerop (length x)))))

(defun uiop::first-char (s) (and (stringp s) (plusp (length s)) (char s 0)))
(defun uiop::last-char (s) (and (stringp s) (plusp (length s)) (char s (- (length s) 1))))

(defun uiop::pathname-directory-pathname (x)
  "X with its name, type and version dropped: the directory it is in."
  (and x (make-pathname :name nil :type nil :version nil :defaults (pathname x))))

(defun uiop::pathname-parent-directory-pathname (x)
  "The directory containing directory X (X itself at the root)."
  (let* ((s (string-right-trim "/" (namestring (uiop::ensure-directory-pathname x))))
         (cut (position #\/ s :from-end t)))
    (pathname (if cut (subseq s 0 (+ cut 1)) "/"))))

(defun uiop::subdirectories (dir)
  "The directories directly inside DIR, as namestrings ending in /."
  (directory (concatenate 'string (namestring (uiop::ensure-directory-pathname dir)) "*/")))

(defun uiop::directory-files (dir &optional (pattern "*.*"))
  "The FILES directly inside DIR matching PATTERN -- not its subdirectories.
   DIRECTORY returns a wild match that is a directory in directory form (name NIL,
   as SBCL does: %GLOB-RESULT-PATHNAME), so those go; a name SUBDIRECTORIES also
   finds goes too, for a listing that gave one without its trailing /.  Before the
   first test every subdirectory came back as a file whose FILE-NAMESTRING is \"\"
   (cairn's STATUS saw 71 untracked \"\" in a clean clone of modus)."
  (let* ((d (namestring (uiop::ensure-directory-pathname dir)))
         (subs (mapcar (lambda (s) (string-right-trim "/" (namestring s)))
                       (uiop::subdirectories d))))
    (remove-if (lambda (f) (or (null (pathname-name f))
                               (member (string-right-trim "/" (namestring f)) subs
                                       :test (function string=))))
               (directory (concatenate 'string d pattern)))))

;;; Four more programs reach for (operandi's SendFile and its chat deletion, loom's file pages):
;;; PROBE-FILE of the name as a directory is what tells a directory from a file here -- a regular
;;; file named with a trailing / is not found.
(defun uiop::file-exists-p (x)
  "X's truename when it names a file that is not a directory, else NIL."
  (let ((p (and x (ignore-errors (probe-file x)))))
    (and p
         (not (ignore-errors (probe-file (concatenate 'string (string-right-trim "/" (namestring p)) "/"))))
         p)))
(defun uiop::directory-exists-p (x)
  "X's truename (in directory form) when it names a directory, else NIL."
  (and x (ignore-errors
          (probe-file (concatenate 'string (string-right-trim "/" (namestring x)) "/")))))
(defun uiop::delete-file-if-exists (x)
  "Delete the file X if there is one (cairn's partial files and stale refs); T if it did."
  (when (and x (uiop::file-exists-p x))
    (delete-file x)
    t))
(defun uiop::truenamize (x)
  "X's truename when it exists, else X merged with *DEFAULT-PATHNAME-DEFAULTS*."
  (or (ignore-errors (truename x)) (merge-pathnames x)))
(defun uiop::ensure-pathname (x &rest keys)
  (declare (ignore keys))
  (cond ((null x) nil) ((pathnamep x) x) (t (pathname x))))

(defun uiop::native-namestring (x) (and x (namestring x)))
(defun uiop::parse-native-namestring (s &rest keys)
  (declare (ignore keys))
  (and s (pathname s)))
(defun uiop::merge-pathnames* (specified &optional (defaults *default-pathname-defaults*))
  (merge-pathnames specified defaults))

(defun %uiop-no-processes (name)
  (error "UIOP:~A: this Modus image has no processes to run (no fork, no exec)." name))

;;; RUN-PROGRAM and friends over the hosted fork/execve layer
;;; (net/hosted-process.lisp, x86-64 hosted images).  An image without it keeps
;;; the honest error above.  Supported, as UIOP defines them:
;;;   COMMAND        a list (program + args) or a string (run by /bin/sh -c)
;;;   :INPUT         NIL (/dev/null), T / :INTERACTIVE (inherit), a file, a stream
;;;   :OUTPUT        NIL, T / :INTERACTIVE, :STRING, :LINES, a file, a stream
;;;   :ERROR-OUTPUT  the same, plus :OUTPUT (2>&1)
;;;   :IF-OUTPUT-EXISTS / :IF-ERROR-OUTPUT-EXISTS  :SUPERSEDE (default), :APPEND, :ERROR
;;;   :DIRECTORY, :IGNORE-ERROR-STATUS
;;; Returns (values output error-output exit-code); a death by signal N is 128+N.

(define-condition uiop::subprocess-error (error)
  ((code :initarg :code :reader uiop::subprocess-error-code)
   (command :initarg :command :reader uiop::subprocess-error-command)
   (process :initarg :process :initform nil :reader uiop::subprocess-error-process))
  (:report (lambda (c s)
             (format s "Subprocess ~S exited with error code ~A"
                     (uiop::subprocess-error-command c) (uiop::subprocess-error-code c)))))

(defclass uiop::process-info ()
  ((pid :initarg :pid :reader uiop::process-info-pid)
   (input :initarg :input :initform nil :reader uiop::process-info-input)
   (output :initarg :output :initform nil :reader uiop::process-info-output)
   (error-output :initarg :error-output :initform nil :reader uiop::process-info-error-output)
   (code :initform nil :accessor %pinfo-code)
   (closes :initarg :closes :initform nil :accessor %pinfo-closes)))

(defun %uiop-can-spawn-p () (fboundp '%proc-spawn))

(defun %uiop-argv (command)
  (if (stringp command)
      (list "/bin/sh" "-c" command)
      (mapcar (lambda (x) (if (pathnamep x) (namestring x) (princ-to-string x))) command)))

(defun %uiop-file-designator-p (x) (or (stringp x) (pathnamep x)))

(defun %uiop-open-or-error (path mode)
  (let ((fd (%proc-open (namestring path) mode)))
    (when (< fd 0) (error "UIOP:RUN-PROGRAM: cannot open ~A (errno ~D)" path (- fd)))
    fd))

(defun %uiop-in-fd (input closes)
  "stdin for the child: (values fd closes temp-file our-write-fd)."
  (cond
    ((eq input :stream)
     ;; LAUNCH-PROGRAM's :STREAM: the child reads a pipe whose write end we keep.
     ;; Both ends are O_CLOEXEC, so the child does not inherit our end and sees
     ;; EOF when we close it.
     (let ((p (%proc-pipe)))
       (unless p (error "UIOP:LAUNCH-PROGRAM: pipe failed"))
       (values (car p) (cons (car p) closes) nil (cdr p))))
    ((null input) (let ((fd (%uiop-open-or-error "/dev/null" :input))) (values fd (cons fd closes) nil)))
    ((or (eq input t) (eq input :interactive)) (values -1 closes nil))
    ((%uiop-file-designator-p input)
     (let ((fd (%uiop-open-or-error input :input))) (values fd (cons fd closes) nil)))
    ((streamp input)
     ;; Copied to a file first: writing a pipe while draining two others is
     ;; a deadlock waiting for a large input.
     (let ((tmp (namestring (uiop::tmpize-pathname
                             (merge-pathnames "uiop-input" (uiop::temporary-directory))))))
       (with-open-file (o tmp :direction :output :if-exists :supersede)
         (loop for line = (read-line input nil nil)
               while line do (write-line line o)))
       (let ((fd (%uiop-open-or-error tmp :input))) (values fd (cons fd closes) tmp))))
    (t (error "UIOP:RUN-PROGRAM: unsupported :INPUT ~S" input))))

(defun %uiop-out-fd (spec if-exists closes)
  "A child output fd for SPEC: (values fd closes pipe-read-fd)."
  (cond
    ((null spec) (let ((fd (%uiop-open-or-error "/dev/null" :supersede))) (values fd (cons fd closes) -1)))
    ((or (eq spec t) (eq spec :interactive)) (values -1 closes -1))
    ((%uiop-file-designator-p spec)
     (when (and (eq if-exists :error) (probe-file spec))
       (error "UIOP:RUN-PROGRAM: output file ~A exists" spec))
     (let ((fd (%uiop-open-or-error spec (if (eq if-exists :append) :append :supersede))))
       (values fd (cons fd closes) -1)))
    ((or (eq spec :string) (eq spec :lines) (eq spec :stream) (streamp spec))
     (let ((p (%proc-pipe)))
       (unless p (error "UIOP:RUN-PROGRAM: pipe failed"))
       (values (cdr p) (cons (cdr p) closes) (car p))))
    (t (error "UIOP:RUN-PROGRAM: unsupported output ~S" spec))))

(defun %uiop-deliver (spec bytes)
  (let ((text (%it-utf8-bytes-to-string bytes)))
    (cond ((eq spec :string) text)
          ((eq spec :lines)
           (let ((lines nil) (start 0) (n (length text)))
             (loop
               (when (>= start n) (return (nreverse lines)))
               (let ((e (or (position #\Newline text :start start) n)))
                 (push (subseq text start e) lines)
                 (setq start (+ e 1))))))
          ((streamp spec) (write-string text spec) nil)
          (t nil))))

(defun %uiop-start (who command input output error-output if-output-exists
                    if-error-output-exists directory)
  "Spawn COMMAND.  (values pid out-read-fd err-read-fd temp-input in-write-fd)."
  (unless (%uiop-can-spawn-p) (%uiop-no-processes who))
  (let* ((argv (%uiop-argv command))
         (prog (%proc-find-program (car argv)))
         (closes nil))
    (unless prog (error "UIOP:~A: program ~S not found on PATH" who (car argv)))
    (multiple-value-bind (in c1 tmp in-w) (%uiop-in-fd input closes)
      (setq closes c1)
      (multiple-value-bind (out c2 out-r) (%uiop-out-fd output if-output-exists closes)
        (setq closes c2)
        (multiple-value-bind (err c3 err-r)
            (if (eq error-output :output)
                (values (if (< out 0) 1 out) closes -1)
                (%uiop-out-fd error-output if-error-output-exists closes))
          (setq closes c3)
          (let* ((dir (and directory
                           (namestring (uiop::ensure-directory-pathname directory))))
                 (env (%uiop-child-environment))
                 ;; a changed environment goes to the child as its envp
                 ;; (SETENV's changes reached no child before: the boot envp went)
                 (pid (if (and env (fboundp '%proc-spawn-2))
                          (%proc-spawn-2 prog argv env dir in out err nil)
                          (%proc-spawn prog argv dir in out err))))
            ;; The child holds its own copies now; ours would keep pipes open.
            (dolist (fd closes) (%proc-close fd))
            (when (< pid 0)
              (%proc-close out-r) (%proc-close err-r) (when in-w (%proc-close in-w))
              (error "UIOP:~A: fork failed (errno ~D)" who (- pid)))
            (values pid out-r err-r tmp in-w)))))))

(defun uiop::run-program (command &key input output error-output
                                    (if-output-exists :supersede)
                                    (if-error-output-exists :supersede)
                                    directory ignore-error-status
                          &allow-other-keys)
  (multiple-value-bind (pid out-r err-r tmp)
      (%uiop-start "RUN-PROGRAM" command input output error-output
                   if-output-exists if-error-output-exists directory)
    (let* ((got (%proc-drain out-r err-r))
           (code (%proc-wait pid t)))
      (%proc-close out-r) (%proc-close err-r)
      (when tmp (ignore-errors (delete-file tmp)))
      (let ((out (%uiop-deliver output (car got)))
            (err (if (eq error-output :output) nil (%uiop-deliver error-output (cdr got)))))
        (when (and (not ignore-error-status) (not (eql code 0)))
          (error 'uiop::subprocess-error :code code :command command))
        (values out err code)))))

(defun uiop::launch-program (command &key input output error-output
                                       (if-output-exists :supersede)
                                       (if-error-output-exists :supersede)
                                       directory
                             &allow-other-keys)
  "Start COMMAND without waiting.  INPUT, OUTPUT and ERROR-OUTPUT may be files,
   NIL, T (inherited) or :STREAM, which makes a pipe whose other end is
   PROCESS-INFO-INPUT / -OUTPUT / -ERROR-OUTPUT.  WAIT-PROCESS collects the exit
   code.  :STRING, :LINES and stream objects are RUN-PROGRAM's, not this one's."
  (when (or (member output '(:string :lines)) (member error-output '(:string :lines))
            (streamp output) (streamp error-output) (streamp input))
    (error "UIOP:LAUNCH-PROGRAM: :STRING, :LINES and stream objects are RUN-PROGRAM's; use :STREAM"))
  (multiple-value-bind (pid out-r err-r tmp in-w)
      (%uiop-start "LAUNCH-PROGRAM" command input output error-output
                   if-output-exists if-error-output-exists directory)
    (flet ((in-stream (fd keep) (if (and keep (>= fd 0)) (%make-file-stream-full fd 0)
                                    (progn (%proc-close fd) nil))))
      (make-instance 'uiop::process-info
                     :pid pid :closes (and tmp (list tmp))
                     :input (and in-w (%make-file-stream-full in-w 1))
                     :output (in-stream out-r (eq output :stream))
                     :error-output (in-stream err-r (eq error-output :stream))))))

(defun uiop::close-streams (p)
  "Close whichever of P's three streams LAUNCH-PROGRAM made."
  (dolist (s (list (uiop::process-info-input p) (uiop::process-info-output p)
                   (uiop::process-info-error-output p)))
    (when s (ignore-errors (close s)))))

(defun uiop::wait-process (p)
  (or (%pinfo-code p)
      (let ((code (%proc-wait (uiop::process-info-pid p) t)))
        (dolist (f (%pinfo-closes p)) (ignore-errors (delete-file f)))
        (setf (%pinfo-code p) code))))

(defun uiop::process-alive-p (p)
  (and (null (%pinfo-code p))
       (let ((code (%proc-wait (uiop::process-info-pid p) nil)))
         (if code (progn (setf (%pinfo-code p) code) nil) t))))

(defun uiop::terminate-process (p &key urgent)
  (when (null (%pinfo-code p))
    (%proc-kill (uiop::process-info-pid p) (if urgent 9 15))))

(defun uiop::delete-directory-tree (dir &key (validate nil validate-p) (if-does-not-exist :error))
  "UIOP:DELETE-DIRECTORY-TREE: delete DIR and everything under it.  As UIOP's,
   VALIDATE must be supplied and true (T, or a predicate DIR must satisfy), DIR
   must be an absolute directory pathname, and the root is refused outright.
   Symbolic links are deleted, not followed (DIRECTORY here does not follow
   them).  IF-DOES-NOT-EXIST: :ERROR or :IGNORE.  Returns DIR's pathname, as UIOP
   does, or NIL when it was absent and ignored."
  (let* ((d (uiop::ensure-directory-pathname dir))
         (s (namestring d)))
    (unless (and validate-p validate
                 (or (eq validate t) (funcall validate d)))
      (error "UIOP:DELETE-DIRECTORY-TREE: refusing ~A without :VALIDATE" s))
    ;; absolute: /... or, on Windows, X:/...; and not a root, / or X:/
    (unless (or (and (plusp (length s)) (char= (char s 0) #\/) (string/= s "/"))
                (and (> (length s) 3) (alpha-char-p (char s 0)) (char= (char s 1) #\:)
                     (member (char s 2) '(#\/ #\\))))
      (error "UIOP:DELETE-DIRECTORY-TREE: refusing ~A (not an absolute non-root directory)" s))
    (if (not (probe-file d))
        (if (eq if-does-not-exist :ignore)
            nil
            (error "UIOP:DELETE-DIRECTORY-TREE: ~A does not exist" s))
        (labels ((walk (d)
                   (dolist (sub (uiop::subdirectories d)) (walk (pathname sub)))
                   (dolist (f (uiop::directory-files d)) (delete-file f))
                   (let ((r (%sys-rmdir (string-right-trim "/" (namestring d)))))
                     (when (< r 0)
                       (error "UIOP:DELETE-DIRECTORY-TREE: rmdir ~A failed (errno ~D)"
                              (namestring d) (- r))))))
          (walk d)
          d))))                           ; UIOP returns the directory

;;; =====================================================================
;;; 2c.  The rest of the UIOP the org's code calls
;;;
;;; A census (2026-11-27) of every uiop: name in the org's repos found 21 this
;;; image lacked; cl-deposits' restart suite stopped on the first,
;;; RENAME-FILE-OVERWRITING-TARGET.  test/run-uiop-gaps.sh checks each against
;;; SBCL's real UIOP, line for line.
;;; =====================================================================

(defvar uiop::*compile-file-warnings-behaviour* :warn)
(defvar uiop::*compile-file-failure-behaviour* :error) ; UIOP's value on SBCL
(defvar uiop::*image-restore-hook* nil)

(defun uiop::call-image-restore-hook ()
  "Run *IMAGE-RESTORE-HOOK*'s functions in order.  A modus image restored from
   a core does not call it by itself."
  (dolist (f uiop::*image-restore-hook*) (funcall f))
  nil)

(defun uiop::command-line-arguments (&optional (arguments nil argp))
  "The arguments after the program's own: SB-EXT:*POSIX-ARGV* without argv[0],
   which is what UIOP answers on SBCL (`sbcl --script f a b' => (\"a\" \"b\"))."
  (if argp
      arguments
      (cdr (symbol-value (find-symbol "*POSIX-ARGV*" "SB-EXT")))))

(defun uiop::os-macosx-p () (and (member :darwin *features*) t))
(defun uiop::os-unix-p () (and (or (member :unix *features*) (member :linux *features*)
                                   (member :darwin *features*)) t))
(defun uiop::os-windows-p () (and (or (member :win32 *features*) (member :windows *features*)) t))

(defun %uiop-empty-component-p (x)
  (or (null x) (eq x :unspecific) (and (stringp x) (zerop (length x)))))

(defun uiop::directory-pathname-p (p)
  "P (as a pathname) when it names a directory -- no name and no type -- else NIL."
  (let ((pn (pathname p)))
    (and (%uiop-empty-component-p (pathname-name pn))
         (%uiop-empty-component-p (pathname-type pn))
         pn)))

(defun uiop::subpathp (maybe-subpath base)
  "MAYBE-SUBPATH relative to directory BASE, when it is under BASE; else NIL."
  (let ((s (namestring maybe-subpath))
        (b (namestring (uiop::ensure-directory-pathname base))))
    (and (uiop::string-prefix-p b s)
         (pathname (subseq s (length b))))))

(defun uiop::parse-unix-namestring (name &key ensure-directory type &allow-other-keys)
  "NAME, a Unix namestring, as a pathname; a directory one when ENSURE-DIRECTORY,
   with TYPE as its type when TYPE is given and NAME has none."
  (cond ((null name) nil)
        ((pathnamep name) name)
        (ensure-directory (uiop::ensure-directory-pathname name))
        (t (let ((p (pathname name)))
             (if (and type (%uiop-empty-component-p (pathname-type p)))
                 (make-pathname :type type :defaults p)
                 p)))))

(defun uiop::default-temporary-directory () (uiop::temporary-directory))

(defun %uiop-join (dir more)
  "DIR followed by the components MORE: every one but the last is a directory,
   the last a file unless it ends in /, as UIOP's resolve-location reads them."
  (let ((s (namestring (uiop::ensure-directory-pathname dir))))
    (loop for (m . rest) on more
          for ms = (if (pathnamep m) (namestring m) (asdf::%string-of m))
          do (setq s (concatenate 'string s
                                  (if rest (string-right-trim "/" ms) ms)
                                  (if rest "/" ""))))
    (pathname s)))

(defun %uiop-env-dir (var fallback)
  (let ((v (uiop::getenv var)))
    (if (and v (plusp (length v)))
        (uiop::ensure-directory-pathname v)
        (merge-pathnames fallback (user-homedir-pathname)))))

(defun uiop::xdg-cache-home (&rest more) (%uiop-join (%uiop-env-dir "XDG_CACHE_HOME" ".cache/") more))
(defun uiop::xdg-config-home (&rest more) (%uiop-join (%uiop-env-dir "XDG_CONFIG_HOME" ".config/") more))

(defun uiop::xdg-config-dirs (&rest more)
  (let ((v (uiop::getenv "XDG_CONFIG_DIRS")))
    (mapcar (lambda (d) (%uiop-join d more))
            (if (and v (plusp (length v)))
                (remove "" (uiop::split-string v :separator '(#\:)) :test #'equal)
                (list "/etc/xdg/")))))

(defun uiop::xdg-config-pathnames (&rest more)
  "XDG-CONFIG-HOME then each of XDG-CONFIG-DIRS, each followed by MORE."
  (cons (apply #'uiop::xdg-config-home more) (apply #'uiop::xdg-config-dirs more)))

(defun uiop::slurp-stream-string (input &key stripped &allow-other-keys)
  "Every remaining character of INPUT, as a string (whitespace-trimmed if STRIPPED)."
  (let ((out (make-string-output-stream)))
    (loop (let ((c (read-char input nil nil)))
            (if c (write-char c out) (return nil))))
    (let ((s (get-output-stream-string out)))
      (if stripped (string-trim '(#\Space #\Tab #\Newline #\Return) s) s))))

(defun uiop::copy-file (input output &key &allow-other-keys)
  "Copy the bytes of file INPUT to file OUTPUT, replacing OUTPUT."
  (with-open-file (in input :element-type '(unsigned-byte 8))
    (with-open-file (out output :direction :output :element-type '(unsigned-byte 8)
                                :if-exists :supersede :if-does-not-exist :create)
      (let ((buf (make-array 65536 :element-type '(unsigned-byte 8))))
        (loop (let ((n (read-sequence buf in)))
                (when (zerop n) (return nil))
                (write-sequence buf out :end n))))))
  t)

(defun uiop::rename-file-overwriting-target (source target)
  "Rename SOURCE to TARGET, replacing TARGET if it exists (rename(2) does)."
  (rename-file source target))

(defun %uiop-strip-keys (keys drop)
  (loop for (k v) on keys by #'cddr unless (member k drop) append (list k v)))

(defun uiop::call-with-output-file (pathname thunk &rest keys
                                    &key (if-exists :error) (if-does-not-exist :create)
                                    &allow-other-keys)
  (with-open-stream (s (apply #'open pathname :direction :output
                              :if-exists if-exists :if-does-not-exist if-does-not-exist
                              (%uiop-strip-keys keys '(:if-exists :if-does-not-exist :direction))))
    (funcall thunk s)))

(defmacro uiop::with-output-file ((var pathname &rest keys) &body body)
  "Open PATHNAME for output (by default :IF-EXISTS :ERROR, as UIOP's) as VAR."
  `(uiop::call-with-output-file ,pathname (lambda (,var) ,@body) ,@keys))

(defun uiop::call-with-temporary-file (thunk &key want-stream-p directory prefix suffix
                                                 (type "tmp") keep (element-type 'character)
                                       &allow-other-keys)
  "Make a fresh file in DIRECTORY (default the temporary directory) and call THUNK
   with (STREAM PATHNAME) -- STREAM open for output when WANT-STREAM-P, else NIL.
   The file is deleted afterwards, even on a non-local exit, unless KEEP."
  (let* ((dir (uiop::ensure-directory-pathname (or directory (uiop::temporary-directory))))
         (path (loop for p = (merge-pathnames
                              (make-pathname :name (format nil "~A~36R~36R~@[~A~]"
                                                           (or prefix "tmp") (random 1000000000)
                                                           (get-universal-time) suffix)
                                             :type type)
                              dir)
                     unless (probe-file p) return p)))
    (unwind-protect
         (let ((stream (open path :direction :output :if-exists :supersede
                                  :if-does-not-exist :create :element-type element-type)))
           (if want-stream-p
               (unwind-protect (funcall thunk stream path) (close stream))
               (progn (close stream) (funcall thunk nil path))))
      (unless keep (when (probe-file path) (delete-file path))))))

(defmacro uiop::with-temporary-file ((&key (stream nil streamp) (pathname nil)
                                           directory prefix suffix (type "tmp") keep
                                           (element-type ''character) &allow-other-keys)
                                     &body body)
  (let ((s (or stream (gensym "STREAM"))) (p (or pathname (gensym "PATHNAME"))))
    `(uiop::call-with-temporary-file
      (lambda (,s ,p) (declare (ignorable ,s ,p)) ,@body)
      :want-stream-p ,streamp :directory ,directory :prefix ,prefix :suffix ,suffix
      :type ,type :keep ,keep :element-type ,element-type)))

(defun uiop::call-with-current-directory (dir thunk)
  "Call THUNK with the process in directory DIR (and *DEFAULT-PATHNAME-DEFAULTS*
   bound to it), then go back."
  (if (null dir)
      (funcall thunk)
      (let ((here (uiop::getcwd))
            (d (uiop::ensure-directory-pathname dir)))
        (uiop::chdir d)
        (unwind-protect
             (let ((*default-pathname-defaults* d)) (funcall thunk))
          (uiop::chdir here)))))

(defmacro uiop::with-current-directory ((&optional dir) &body body)
  `(uiop::call-with-current-directory ,dir (lambda () ,@body)))

(defun %uiop-reexport (name from)
  "Export from package NAME every external symbol of the packages FROM."
  (let ((to (find-package name)))
    (dolist (f from)
      (do-external-symbols (sym (find-package f))
        (let ((here (find-symbol (symbol-name sym) to)))
          (unless (eq here sym) (shadowing-import sym to))
          (export sym to))))))

(defmacro uiop::define-package (name &rest options)
  "UIOP's DEFINE-PACKAGE as DEFPACKAGE: :MIX is :USE (without UIOP's conflict
   resolution), :REEXPORT / :USE-REEXPORT / :MIX-REEXPORT also export the named
   packages' external symbols, :RECYCLE and :UNINTERN are ignored."
  (let ((use nil) (reexport nil) (std nil) (saw-use nil))
    (dolist (o options)
      (case (car o)
        ((:use) (setq saw-use t use (append use (cdr o))))
        ((:mix) (setq saw-use t use (append use (cdr o))))
        ((:reexport) (setq reexport (append reexport (cdr o))))
        ((:use-reexport :mix-reexport)
         (setq saw-use t use (append use (cdr o)) reexport (append reexport (cdr o))))
        ((:recycle :unintern) nil)
        (t (push o std))))
    `(eval-when (:compile-toplevel :load-toplevel :execute)
       (defpackage ,name ,@(when saw-use `((:use ,@use))) ,@(reverse std))
       ,@(when reexport `((%uiop-reexport ',name ',reexport)))
       (find-package ',name))))

(defun asdf::%string-of (x)
  "A string designator (string / symbol / character) as a STRING.  Written
   out rather than calling CL:STRING so nothing here depends on which
   designator shapes Modus's STRING happens to accept."
  (cond ((stringp x) x)
        ((symbolp x) (symbol-name x))
        (t (princ-to-string x))))

;;; NOTE the parameter is ERRORP, not UIOP's own ERROR.  CL keeps variable
;;; and function namespaces apart so `(error …)' inside a binding of ERROR
;;; is legal Lisp, but this file is EVALUATED by Modus and there is no
;;; reason to make a shadowed CL:ERROR the thing being tested.  Callers pass
;;; the argument positionally, so the name is not part of the interface.
(defun uiop::find-symbol* (name package &optional (errorp t))
  "UIOP:FIND-SYMBOL* — the symbol NAME in PACKAGE, signalling when absent
   unless ERRORP is NIL.  NAME and PACKAGE are string designators."
  (let* ((p (find-package (asdf::%string-of package)))
         (s (and p (find-symbol (asdf::%string-of name) p))))
    (cond (s s)
          (errorp (error "UIOP:FIND-SYMBOL*: no symbol ~A in package ~A" name package))
          (t nil))))

(defun uiop::symbol-call (package name &rest args)
  "UIOP:SYMBOL-CALL — call the function named NAME in PACKAGE.  Used by
   .asd :perform clauses (ieee-floats and iterate both end with one)."
  (apply (symbol-function (uiop::find-symbol* name package)) args))
;;; ---------------------------------------------------------------------
;;; 2d.  What Lem calls.  Each found missing when Lem's core loaded
;;;      (2026-12-17), written to UIOP's documented behaviour.
;;; ---------------------------------------------------------------------

(defun uiop::ensure-list (x) (if (listp x) x (list x)))

(defun uiop::strcat (&rest strings)
  "UIOP:STRCAT — concatenate STRINGS (characters allowed) into a string."
  (apply #'concatenate 'string
         (mapcar (lambda (p) (if (characterp p) (string p) (or p ""))) strings)))

(defun uiop::println (x &optional (stream *standard-output*))
  (princ x stream) (terpri stream) (values))

(defun uiop::directory-separator-for-host (&optional host)
  (declare (ignore host))
  (if (uiop::os-windows-p) #\\ #\/))

(defun uiop::print-backtrace (&key (stream *debug-io*) condition count &allow-other-keys)
  "UIOP:PRINT-BACKTRACE — CONDITION (when given), then the frames MODUS:BACKTRACE
   walks where the image has one (hosted; net/hosted-backtrace.lisp)."
  (when condition (format stream "~&~A~%" condition))
  (let ((bt (find-symbol "BACKTRACE" "MODUS")))
    (when (and bt (fboundp bt))
      (funcall bt stream (or count 60))))
  nil)

(defun uiop::absolute-pathname-p (p)
  (and p (let ((d (pathname-directory (pathname p))))
           (and (consp d) (eq (car d) :absolute)))
       t))

(defun uiop::relative-pathname-p (p)
  (and p (let ((d (pathname-directory (pathname p))))
           (or (null d) (and (consp d) (eq (car d) :relative))))
       t))

(defun uiop::file-pathname-p (p)
  "A pathname with a name (or type): a file, not a directory."
  (and p (let ((pn (pathname p)))
           (or (let ((n (pathname-name pn))) (and n (not (equal n ""))))
               (pathname-type pn)))
       (pathname p)))

(defun uiop::truename* (p)
  (and p (handler-case (truename p) (error (c) nil))))

(defun uiop::resolve-symlinks (p) (or (uiop::truename* p) p))

(defun uiop::pathname-equal (a b)
  (cond ((and (null a) (null b)) t)
        ((or (null a) (null b)) nil)
        (t (string= (namestring (pathname a)) (namestring (pathname b))))))

(defun uiop::pathname-root (p)
  (make-pathname :directory '(:absolute) :name nil :type nil :version nil
                 :defaults (pathname p)))

(defun uiop::ensure-absolute-pathname (p &optional (defaults *default-pathname-defaults*) on-error)
  (declare (ignore on-error))
  (let ((p (pathname p)))
    (if (uiop::absolute-pathname-p p)
        p
        (merge-pathnames p (cond ((functionp defaults) (funcall defaults))
                                 (defaults defaults)
                                 (t (uiop::getcwd)))))))

(defun uiop::enough-pathname (maybe-subpath base-pathname)
  "MAYBE-SUBPATH relative to BASE-PATHNAME's directory, when it is under it."
  (let ((s (namestring maybe-subpath))
        (d (and base-pathname
                (namestring (uiop::pathname-directory-pathname base-pathname)))))
    (pathname (if (and d (> (length s) (length d)) (string= d s :end2 (length d)))
                  (subseq s (length d))
                  s))))

(defun uiop::subpathname (pathname subpath &key type)
  "UIOP:SUBPATHNAME — SUBPATH (a relative unix namestring) under PATHNAME's
   directory, with TYPE when given."
  (let ((sub (if (stringp subpath)
                 (uiop::parse-unix-namestring subpath :type type)
                 (pathname subpath))))
    (merge-pathnames sub (uiop::pathname-directory-pathname pathname))))

(defun uiop::directory* (pathname-spec &rest keys)
  (declare (ignore keys))
  (directory pathname-spec))

(defun uiop::collect-sub*directories (directory collectp recursep collector)
  (labels ((walk (d)
             (when (funcall collectp d) (funcall collector d))
             (dolist (s (uiop::subdirectories d))
               (when (funcall recursep s) (walk s)))))
    (walk (uiop::ensure-directory-pathname directory))))

(defun uiop::delete-empty-directory (directory)
  (if (and (null (uiop::directory-files directory)) (null (uiop::subdirectories directory)))
      (uiop::delete-directory-tree directory :validate t)
      (error "UIOP:DELETE-EMPTY-DIRECTORY: ~A is not empty" directory)))

(defun uiop::read-file-forms (file &key count &allow-other-keys)
  (with-open-file (s file)
    (let ((acc nil) (i 0))
      (loop
        (when (and count (>= i count)) (return))
        (let ((f (read s nil s)))
          (when (eq f s) (return))
          (push f acc)
          (setq i (+ i 1))))
      (nreverse acc))))

(defun uiop::read-file-form (file &key (at 0) &allow-other-keys)
  (let ((n (if (integerp at) at 0)))
    (nth n (uiop::read-file-forms file :count (+ n 1)))))

(defun uiop::hostname () (machine-instance))

(defun uiop::xdg-data-home (&rest more)
  (%uiop-join (%uiop-env-dir "XDG_DATA_HOME" ".local/share/") more))

(defmacro uiop::if-let (bindings &body (then-form &optional else-form))
  "UIOP:IF-LET — bind, and take THEN-FORM when every value is true."
  (let ((bs (if (and (consp bindings) (symbolp (car bindings))) (list bindings) bindings)))
    `(let ,bs
       (if (and ,@(mapcar #'car bs)) ,then-form ,else-form))))

(define-modify-macro uiop::appendf (&rest lists) append)

(defmacro uiop::while-collecting ((&rest collectors) &body body)
  "UIOP:WHILE-COLLECTING — each COLLECTOR is a local function that collects its
   argument; the form returns each collected list, in order, as values."
  (let ((vars (mapcar (lambda (c) (gensym (symbol-name c))) collectors)))
    `(let ,(mapcar #'list vars (make-list (length vars)))
       (flet ,(mapcar (lambda (c v) `(,c (x) (push x ,v) x)) collectors vars)
         ,@body)
       (values ,@(mapcar (lambda (v) `(nreverse ,v)) vars)))))

;;; UIOP's own packages, which libraries also name (uiop/os:getcwd): each
;;; exports every name UIOP does.
(dolist (p '("UIOP/OS" "UIOP/PATHNAME" "UIOP/FILESYSTEM" "UIOP/RUN-PROGRAM" "UIOP/UTILITY"
             "UIOP/STREAM" "UIOP/IMAGE" "UIOP/CONFIGURATION" "UIOP/PACKAGE" "UIOP/DRIVER"
             "UIOP/LISP-BUILD" "UIOP/LAUNCH-PROGRAM" "UIOP/COMMON-LISP"))
  (let ((pkg (or (find-package p) (make-package p :use nil))))
    (do-external-symbols (s "UIOP") (import s pkg) (export s pkg))))

;;; =====================================================================
;;; 3.  Conditions
;;; =====================================================================

(define-condition asdf::missing-component (error)
  ((requires :initform "(unnamed)" :initarg :requires :reader asdf::missing-requires)
   (parent :initform nil :initarg :parent :reader asdf::missing-parent))
  ;; ASDF's own wording, so an error message reads the same on both.
  (:report (lambda (c s)
             (format s "Component ~S not found~@[ in ~A~]"
                     (asdf::missing-requires c)
                     (let ((p (asdf::missing-parent c)))
                       (when p (asdf::coerce-name p)))))))

(define-condition asdf::missing-dependency (asdf::missing-component)
  ((required-by :initarg :required-by :reader asdf::missing-required-by))
  (:report (lambda (c s)
             (format s "Component ~S not found~@[ in ~A~], required by ~A"
                     (asdf::missing-requires c)
                     (let ((p (asdf::missing-parent c)))
                       (when p (asdf::coerce-name p)))
                     (asdf::missing-required-by c)))))

;;; =====================================================================
;;; 4.  The component / operation class namespace
;;;
;;; A .asd routinely SUBCLASSES these — named-readtables.asd opens with
;;;   (defclass named-readtables-source-file (cl-source-file) ())
;;; — and mgl-pax uses the SYMBOL `asdf:system' as a documentation
;;; locative type in ~60 places.  So the classes have to exist and to be
;;; real classes, not bare symbols.
;;;
;;; Only SYSTEM carries slots: Modus's loader never instantiates a
;;; per-file component object (it works from the .asd form directly), so a
;;; slotted CL-SOURCE-FILE would be a shape Modus never fills in.  The
;;; empty classes are a NAMESPACE that subclassing works against, which is
;;; the whole of what the corpus asks of them.
;;;
;;; The system's mutable "has it been loaded" bit is a CONS in the STATE
;;; slot rather than a writable slot, so nothing here depends on SETF of a
;;; CLOS slot accessor.
;;; =====================================================================

(defclass asdf::component () ())
(defclass asdf::source-file (asdf::component) ())
(defclass asdf::cl-source-file (asdf::source-file) ())
(defclass asdf::static-file (asdf::source-file) ())
(defclass asdf::module (asdf::component) ())

(defclass asdf::system (asdf::module)
  ((name        :initarg :name        :reader asdf::component-name)
   (source-file :initarg :source-file :reader asdf::%system-source-file)
   (form        :initarg :form        :reader asdf::%system-form)
   (state       :initarg :state       :reader asdf::%system-state)))

(defclass asdf::operation () ())
(defclass asdf::prepare-op (asdf::operation) ())
(defclass asdf::compile-op (asdf::operation) ())
(defclass asdf::load-op (asdf::operation) ())
(defclass asdf::test-op (asdf::operation) ())

(defun asdf::component-loaded-p (c)
  "True once C's components have been loaded into this image.  C is a system
   or, as in ASDF, its name; NIL for a name no system has."
  (let ((sys (cond ((typep c 'asdf::system) c)
                   ((or (stringp c) (symbolp c)) (asdf::find-system c nil)))))
    (and sys (car (asdf::%system-state sys)) t)))

(defun asdf::%set-loaded (c v)
  (rplaca (asdf::%system-state c) v)
  v)

;;; =====================================================================
;;; 5.  Version advertisement
;;;
;;; *ASDF-VERSION* is a claim about the INTERFACE LEVEL this file
;;; implements a subset of — the same kind of claim net/genera-compat.lisp
;;; makes with :GENERA, and bounded the same way: by the KNOWN DEGENERACIES
;;; list at the bottom of this file.  It is NOT a claim to be carrying
;;; ASDF 3.3.7's implementation.
;;;
;;; The features matter as much as the number: the guard at the head of
;;; split-sequence.asd is `(or #+asdf3.1 (version<= …))', so with the
;;; feature absent the version function is never even consulted.  Pushed at
;;; the END of installation (%INIT-ASDF-INTERFACE), after every package,
;;; class and function above exists — so no reader conditional can select
;;; an ASDF branch whose support has not been installed yet.
;;; =====================================================================

(defvar asdf::*asdf-version* nil)

(defun asdf::asdf-version ()
  "The ASDF interface level Modus implements a subset of, as a version
   string.  See KNOWN DEGENERACIES for what that subset is."
  asdf::*asdf-version*)

;;; =====================================================================
;;; 6.  The registry
;;;
;;; ASDF keeps every system it has seen, whether or not it is loaded, and
;;; FIND-SYSTEM returns the SAME object for the same name.  So does this:
;;; the registry is an alist of (NAME-STRING . SYSTEM), and a system enters
;;; it from exactly two places —
;;;
;;;   * lib/install-tarball.lisp, through *IT-REGISTER-HOOK*, when an
;;;     archive install finishes.  The system is registered LOADED,
;;;     because it is.
;;;   * ASDF:FIND-SYSTEM, when it locates a <name>.asd on
;;;     *CENTRAL-REGISTRY*.  Registered NOT loaded — that is what
;;;     LOAD-SYSTEM is for.
;;;
;;; MVM Active Limitation 7 does not bite here (this file is EVALUATED at
;;; boot, so defvar initforms do run), but the specials are SETQ'd
;;; explicitly in %INIT-ASDF-INTERFACE anyway, matching the convention used
;;; everywhere else in the tree.
;;; =====================================================================

(defvar asdf::*registered-systems* nil)   ; alist (NAME . SYSTEM)
(defvar asdf::*systems-loading* nil)      ; names currently being loaded
(defvar asdf::*central-registry* nil)     ; list of directories holding .asd
;; The ASDF-2-era search hook.  Quicklisp's setup PUSHes its dist searcher
;; here, which needs the variable to exist first.  Not reset by
;; %INIT-ASDF-INTERFACE: whatever a client installed must survive.
(defvar asdf::*system-definition-search-functions* nil)

(defun asdf::coerce-name (x)
  "ASDF:COERCE-NAME — a system designator to its canonical string name.
   A SYSTEM answers with its own name; a STRING is verbatim; a SYMBOL is
   DOWNCASED (%IT-STRING-DESIGNATOR, the rule the loader already uses —
   without the downcase `(:module src …)' resolves to \"SRC/\")."
  (if (typep x 'asdf::system)
      (asdf::component-name x)
      (%it-string-designator x)))

(defun asdf::primary-system-name (name)
  "ASDF:PRIMARY-SYSTEM-NAME — the part of NAME before the first \"/\".
   `(primary-system-name \"foo/test\")' => \"foo\"."
  (let* ((s (asdf::coerce-name name))
         (n (length s))
         (i 0)
         (cut nil))
    (loop
      (when (or cut (>= i n)) (return nil))
      (when (char= (char s i) #\/) (setq cut i))
      (setq i (+ i 1)))
    (if cut (subseq s 0 cut) s)))

(defun asdf::%registry-drop (alist name)
  (let ((acc nil))
    (dolist (e alist)
      (unless (string= (car e) name) (setq acc (cons e acc))))
    (nreverse acc)))

(defun asdf::registered-system (name)
  "ASDF:REGISTERED-SYSTEM — the SYSTEM object for NAME if it has already
   been seen, else NIL.  Never consults *CENTRAL-REGISTRY*; never signals."
  (let ((n (asdf::coerce-name name)) (found nil))
    (dolist (e asdf::*registered-systems*)
      (when (and (null found) (string= (car e) n)) (setq found (cdr e))))
    found))

(defun asdf::registered-systems ()
  "ASDF:REGISTERED-SYSTEMS — the names of all systems seen so far."
  (let ((acc nil))
    (dolist (e asdf::*registered-systems*) (setq acc (cons (car e) acc)))
    (nreverse acc)))

(defun asdf::clear-system (name)
  "ASDF:CLEAR-SYSTEM — forget NAME, so the next FIND-SYSTEM re-reads its
   .asd.  Returns T if something was forgotten.  NOTE the degeneracy: this
   forgets the DEFINITION, it cannot unload the code already evaluated
   into the image."
  (let* ((n (asdf::coerce-name name))
         (had (asdf::registered-system n)))
    (setq asdf::*registered-systems*
          (asdf::%registry-drop asdf::*registered-systems* n))
    (if had t nil)))

(defun asdf::%register (name ds source-file loaded)
  "Enter a system in the registry and return the SYSTEM object.  DS is the
   DEFSYSTEM form as READ; SOURCE-FILE is the .asd path, or NIL for an
   archive install (which has no on-disk .asd)."
  (let ((sys (make-instance 'asdf::system
                            :name (asdf::coerce-name name)
                            ;; Its TRUENAME, as ASDF records it: Quicklisp's local-projects
                            ;; holds symlinks to .asd files, and a system's components are
                            ;; beside the real file, not beside the link.
                            :source-file (and source-file
                                              (or (ignore-errors (namestring (truename source-file)))
                                                  source-file))
                            :form ds
                            :state (list loaded))))
    (setq asdf::*registered-systems*
          (cons (cons (asdf::coerce-name name) sys)
                (asdf::%registry-drop asdf::*registered-systems*
                                      (asdf::coerce-name name))))
    sys))

(defun asdf::%define-archived (name ds)
  "*IT-DEFINE-HOOK*: a system an archive's .asd defines, entered not loaded unless the
   registry has it already (a system of the same archive installed earlier stays loaded)."
  (unless (assoc (asdf::coerce-name name) asdf::*registered-systems* :test #'string-equal)
    (asdf::%register name ds nil nil)))

(defun asdf::%register-installed (name ds source-file)
  "*IT-REGISTER-HOOK* — INSTALL-TARBALL calls this when a system's
   components have been loaded out of an archive."
  (prog1 (asdf::%register name ds source-file t)
    ;; the fix-ups ASDF:LOAD-SYSTEM runs after a system loads, for an archive's too
    (asdf::%apply-system-quirks (asdf::coerce-name name))))

;;; =====================================================================
;;; 7.  Finding a system on disk
;;;
;;; Classic ASDF central-registry lookup: for each directory D on
;;; *CENTRAL-REGISTRY*, is there a D/<name>.asd?  No directory scan is
;;; needed or done — the path is computed, exactly as ASDF computes it.
;;;
;;; *CENTRAL-REGISTRY* starts EMPTY.  Seeding it with a guess (a Quicklisp
;;; tree, say) would make FIND-SYSTEM's answer depend on the machine rather
;;; than on what the image was told, and would quietly resolve a system the
;;; caller never pointed us at.  Callers push their own directories.
;;; =====================================================================

(defun asdf::%registry-dir (d)
  "A *CENTRAL-REGISTRY* entry as a directory string ending in exactly one
   \"/\"."
  ;; NAMESTRING, not PRINC-TO-STRING: a pathname entry (what Quicklisp and
  ;; most callers push) prints as its raw instance under PRINC.
  (let ((s (if (stringp d) d (namestring d))))
    (cond ((= (length s) 0) "")
          ((char= (char s (- (length s) 1)) #\/) s)
          (t (concatenate 'string s "/")))))

(defvar asdf::*%default-source-registry-exclusions*
  '(".bzr" ".cdv" "~.dep" "~.dot" "~.nib" "~.plst" ".git" ".hg" ".pc" ".svn" "CVS" "RCS"
    "SCCS" "_darcs" "_sgbak" "autom4te.cache" "cover_db" "_build")
  "ASDF's *DEFAULT-SOURCE-REGISTRY-EXCLUSIONS*: directories a :tree scan never enters
   unless the spec's own (:exclude ...) replaces the list.")

(defvar asdf::*%source-registry-initialized* nil
  "True once the source registry has been read -- by INITIALIZE-SOURCE-REGISTRY, or by the
   first lookup, which reads it itself as SBCL's ASDF does.")

(defun asdf::%ensure-source-registry ()
  "Read the source registry (CL_SOURCE_REGISTRY) once, on first use.  SBCL's ASDF does this
   lazily the first time it looks a system up; modus read it only when
   INITIALIZE-SOURCE-REGISTRY was called, so CL_SOURCE_REGISTRY was silently ignored by any
   script that did not call it."
  ;; APPENDED, not pushed in front: in SBCL's ASDF *CENTRAL-REGISTRY* is searched before the
  ;; source registry, so a script that sets it keeps its precedence over the environment.
  ;; (An explicit INITIALIZE-SOURCE-REGISTRY still puts its directories first, as before.)
  (unless asdf::*%source-registry-initialized*
    (setq asdf::*%source-registry-initialized* t)
    (let ((dirs (ignore-errors (asdf::%source-registry-dirs '(:source-registry :inherit-configuration)))))
      (dolist (d dirs)
        (unless (member d asdf::*central-registry* :test #'equal)
          (setq asdf::*central-registry* (append asdf::*central-registry* (list d))))))))

(defun asdf::%locate-asd (name)
  "Path of the .asd defining NAME, searching *CENTRAL-REGISTRY* in order,
   or NIL.  A secondary system \"foo/test\" lives in foo.asd, so the
   PRIMARY name is what is looked for."
  (asdf::%ensure-source-registry)
  (let ((base (asdf::primary-system-name name)) (found nil))
    (dolist (d asdf::*central-registry*)
      (when (null found)
        (let ((p (concatenate 'string (asdf::%registry-dir d) base ".asd")))
          (when (%it-file-exists-p p) (setq found p)))))
    found))

(defun asdf::%register-from-asd (name path)
  "Read the .asd at PATH, find NAME's DEFSYSTEM in it, register it as NOT
   loaded, and return the SYSTEM.  The file's other DEFSYSTEMs are registered
   too, where their names are not yet, as loading an .asd does in ASDF: an .asd
   may define a system under another primary name (glass-apps.asd's Modus
   stand-ins for async-process and dexador), found only once the file is read."
  (let* ((forms (%it-read-asd-forms (%it-slurp-text path) path))
         (ds (%it-find-defsystem forms (asdf::coerce-name name) t)))
    (when (null ds)
      (error 'asdf::missing-component :requires (asdf::coerce-name name)))
    (dolist (form forms)
      (when (and (consp form) (symbolp (car form))
                 (string= (symbol-name (car form)) "DEFSYSTEM")
                 (not (eq form ds)))
        (let ((n (asdf::coerce-name (%it-string-designator (cadr form)))))
          (unless (asdf::registered-system n)
            (asdf::%register n form path nil)))))
    (asdf::%register name ds path nil)))

(defun asdf::load-asd (pathname &key name)
  "ASDF:LOAD-ASD — register every system the .asd at PATHNAME defines, from
   that file, replacing what was registered under those names, and load none of
   them.  NAME, if given, is accepted as ASDF accepts it.  Lem's site-init
   writes its own .asd and registers it this way."
  (declare (ignore name))
  (let* ((path (namestring (merge-pathnames pathname)))
         (forms (%it-read-asd-forms (%it-slurp-text path) path))
         (n nil))
    (dolist (form forms)
      (when (and (consp form) (symbolp (car form))
                 (string= (symbol-name (car form)) "DEFSYSTEM"))
        (setq n (asdf::coerce-name (%it-string-designator (cadr form))))
        (asdf::%register n form path nil)))
    t))

(defun asdf::%search-fns-locate (n)
  "Consult ASDF::*SYSTEM-DEFINITION-SEARCH-FUNCTIONS* — the ASDF-2-era
   hook quicklisp pushes QL-DIST::SYSTEM-DEFINITION-SEARCHER onto.  That
   searcher ensure-installs the release (tarball fetch + untar) and
   answers the installed .asd's pathname.  The variable is defined at
   RUNTIME (by ql's setup / the genera shim), so read it defensively;
   a searcher error is a miss."
  (let ((fns (handler-case asdf::*system-definition-search-functions*
               (t (c) nil)))
        (hit nil))
    (dolist (f fns hit)
      (when (null hit)
        (let ((r (handler-case (funcall f n) (t (c) nil))))
          (when r (setq hit r)))))))

(defun asdf::find-system (name &optional (error-p t))
  "ASDF:FIND-SYSTEM — the SYSTEM object for NAME.  Already-seen systems
   answer from the registry (so the object is EQ across calls); otherwise
   the .asd is located on *CENTRAL-REGISTRY* and read.  Signals
   ASDF:MISSING-COMPONENT when the system cannot be found, unless ERROR-P
   is NIL, in which case NIL."
  (let* ((n (asdf::coerce-name name))
         (hit (asdf::registered-system n)))
    (cond
      (hit hit)
      (t (let ((path (asdf::%locate-asd n)))
           (cond
             (path (if error-p
                       (asdf::%register-from-asd n path)
                       ;; the .asd is there but may not define N ("foo/nonsense")
                       (handler-case (asdf::%register-from-asd n path)
                         (asdf::missing-component () nil))))
             (t
              ;; Registry + central-registry missed: run the runtime
              ;; search functions (quicklisp integration — see
              ;; %search-fns-locate).  A hit is the .asd's pathname.
              ;; Search for the PRIMARY name, as for *CENTRAL-REGISTRY*:
              ;; Quicklisp's searcher only answers a name that matches the
              ;; .asd file's own, so "seal/http" is found as seal.asd.
              (let ((spath (asdf::%search-fns-locate
                            (asdf::primary-system-name n))))
                (cond
                  (spath (asdf::%register-from-asd
                          n (handler-case (namestring spath)
                              (t (c) spath))))
                  (error-p (error 'asdf::missing-component :requires n))
                  (t nil))))))))))

;;; =====================================================================
;;; 8.  Loading
;;;
;;; This is where the interface meets Modus's loader.  The component walk
;;; is %IT-ORDERED-PATHS — the SAME function INSTALL-TARBALL uses, so a
;;; system loaded from a directory and the same system loaded from a
;;; tarball see identical :if-feature filtering, identical :pathname
;;; handling and identical dependency order.  There is one component
;;; walker in this image.
;;; =====================================================================

(defun asdf::system-depends-on (sys)
  "ASDF:SYSTEM-DEPENDS-ON — the :DEPENDS-ON list of SYS's definition, as
   written.  Entries may be plain designators or dependency FORMS such as
   `(:feature :corman (:require \"threads\"))'; see %DEP-NAMES for the
   ones the loader can act on."
  (%it-plist-get (cddr (asdf::%system-form sys)) :depends-on))

(defun asdf::system-defsystem-depends-on (sys)
  "ASDF:SYSTEM-DEFSYSTEM-DEPENDS-ON — systems needed to READ this
   definition.  Modus never EVALUATES a .asd (it reads and interprets the
   form), so nothing acts on this; it is reported, not honoured."
  (%it-plist-get (cddr (asdf::%system-form sys)) :defsystem-depends-on))

(defun asdf::%source-registry-dirs (spec &optional from-env)
  "The directories a source-registry SPEC names, in order.  Understands
   (:tree DIR) -- DIR and every directory under it holding a .asd, except
   under an EXCLUDED directory --, (:directory DIR), (:exclude NAME...) and
   (:also-exclude NAME...), and :inherit-configuration, which reads the
   CL_SOURCE_REGISTRY environment variable when it holds a form.  Other
   directives (:default-registry ...) are ignored.
   EXCLUSIONS are directory names: a .asd whose path below its tree passes
   through one is not registered.  They start as ASDF's defaults (.git, _darcs
   ...); :exclude replaces them, :also-exclude adds to them, and every one in
   the spec applies to every :tree in it, wherever it is written -- SBCL's ASDF
   honours an :exclude written after its :tree, which is how every bin/ file in
   the org writes it.  Before this, exclusions were ignored, so a tree scan found
   a repo's vendored copies (cl-consensus/deps/seal, an old seal with no
   seal/http) ahead of the real sibling.
   FROM-ENV is true while expanding CL_SOURCE_REGISTRY itself: there
   :inherit-configuration means the defaults, not the variable again (a value
   ending in :inherit-configuration -- the usual shape -- would otherwise
   re-read itself forever)."
  (let* ((out '())
         (directives (if (and (consp spec) (eq (car spec) :source-registry)) (cdr spec) spec))
         (excluded (copy-list asdf::*%default-source-registry-exclusions*)))
    (dolist (d directives)
      (when (consp d)
        (case (car d)
          (:exclude (setq excluded (copy-list (cdr d))))
          (:also-exclude (setq excluded (append excluded (cdr d)))))))
    (dolist (d directives)
      (cond
        ((and (consp d) (eq (car d) :tree))
         (let* ((root (uiop::ensure-directory-pathname (cadr d)))
                (depth (length (pathname-directory root))))
           (dolist (asd (directory (merge-pathnames "**/*.asd" root)))
             (unless (some (lambda (part) (and (stringp part) (member part excluded :test #'string=)))
                           (nthcdr depth (pathname-directory asd)))
               (pushnew (make-pathname :name nil :type nil :defaults asd) out :test #'equal)))))
        ((and (consp d) (eq (car d) :directory))
         (pushnew (uiop::ensure-directory-pathname (cadr d)) out :test #'equal))
        ((and (eq d :inherit-configuration) (not from-env))
         (let ((env (uiop::getenv "CL_SOURCE_REGISTRY")))
           (when (and (stringp env) (plusp (length env)) (char= (char env 0) #\())
             (dolist (x (asdf::%source-registry-dirs (read-from-string env) t))
               (pushnew x out :test #'equal)))))))
    (nreverse out)))

(defun asdf::initialize-source-registry (&optional spec)
  "ASDF:INITIALIZE-SOURCE-REGISTRY over this ASDF's *CENTRAL-REGISTRY*: every
   directory SPEC names (see %SOURCE-REGISTRY-DIRS) goes to the FRONT of the
   registry, in order, so it wins over earlier entries.  With no SPEC, the
   CL_SOURCE_REGISTRY environment variable is read."
  (setq asdf::*%source-registry-initialized* t)
  (let ((dirs (asdf::%source-registry-dirs (or spec '(:source-registry :inherit-configuration)))))
    (setq asdf::*central-registry*
          (append dirs (remove-if (lambda (x) (member x dirs :test #'equal))
                                  asdf::*central-registry*)))
    dirs))

;;; ASDF/SOURCE-REGISTRY, as upstream ASDF names it: *SOURCE-REGISTRY* is a table from system
;;; name to its .asd, and ENSURE-SOURCE-REGISTRY fills it.  Tools list what can be loaded from it
;;; -- micros (Lem's swank) reads the table's keys for its system list, and the file that does
;;; so did not even read here.  This ASDF finds a system by walking *CENTRAL-REGISTRY*, so the
;;; table is that walk done for every .asd at once, refilled at each ENSURE-SOURCE-REGISTRY.
;;; The names are made at load time: the build's source gate reads this file with SBCL, whose
;;; own ASDF has a package of that name without them.
(defvar asdf::*%source-registry-table* (make-hash-table :test 'equal)
  "Primary system name -> the pathname of its .asd, the first on *CENTRAL-REGISTRY*.")

(defun asdf::%fill-source-registry (&optional parameter)
  "Fill the table from the registry's directories (reading CL_SOURCE_REGISTRY first, once, as a
   lookup does).  PARAMETER, upstream's, is accepted and ignored."
  (declare (ignore parameter))
  (asdf::%ensure-source-registry)
  (let ((table asdf::*%source-registry-table*))
    (clrhash table)
    (dolist (d asdf::*central-registry*)
      (dolist (f (ignore-errors (directory (concatenate 'string (asdf::%registry-dir d) "*.asd"))))
        (let ((name (pathname-name f)))
          (when (and name (null (gethash name table)))
            (setf (gethash name table) f)))))
    table))

(defun asdf::%sysdef-source-registry-search (system)
  "The .asd SYSTEM's primary name is defined in, as a pathname, or NIL."
  (let ((p (asdf::%locate-asd (asdf::coerce-name system))))
    (and p (pathname p))))

(let ((p (or (find-package "ASDF/SOURCE-REGISTRY") (make-package "ASDF/SOURCE-REGISTRY" :use '()))))
  (let ((table (intern "*SOURCE-REGISTRY*" p))
        (ensure (intern "ENSURE-SOURCE-REGISTRY" p))
        (search (intern "SYSDEF-SOURCE-REGISTRY-SEARCH" p)))
    (export (list table ensure search) p)
    (proclaim (list 'special table))
    (setf (symbol-value table) asdf::*%source-registry-table*)
    (setf (fdefinition ensure) (fdefinition 'asdf::%fill-source-registry))
    (setf (fdefinition search) (fdefinition 'asdf::%sysdef-source-registry-search))
    (setf (fdefinition 'asdf::ensure-source-registry) (fdefinition 'asdf::%fill-source-registry))))

(defun asdf::component-version (sys)
  "ASDF:COMPONENT-VERSION — the :VERSION string of SYS's definition, or NIL.
   Only a literal string is answered; a computed version such as
   (:read-file-form \"version.sexp\") is not evaluated and reads as NIL.
   Libraries ask for it at read time (hunchentoot's *HUNCHENTOOT-VERSION* is
   #.(asdf:component-version (asdf:find-system :hunchentoot)))."
  (let ((v (%it-plist-get (cddr (asdf::%system-form sys)) :version)))
    (and (stringp v) v)))

(defun asdf::%featurep (x)
  "A feature expression against *FEATURES*: a symbol (compared by name, as
   the reader does for #+), or (:not E), (:and E...), (:or E...)."
  (cond
    ((and x (symbolp x))
     (let ((hit nil))
       (dolist (f *features* hit)
         (when (and (symbolp f) (string= (symbol-name f) (symbol-name x)))
           (setq hit t)))))
    ((and (consp x) (symbolp (car x)))
     (let ((op (symbol-name (car x))))
       (cond
         ((string= op "NOT") (not (asdf::%featurep (cadr x))))
         ((string= op "AND") (let ((r t))
                               (dolist (e (cdr x) r)
                                 (unless (asdf::%featurep e) (setq r nil)))))
         ((string= op "OR") (let ((r nil))
                              (dolist (e (cdr x) r)
                                (when (asdf::%featurep e) (setq r t)))))
         (t nil))))
    (t nil)))

(defun asdf::%dep-name (d)
  "The system a single :DEPENDS-ON entry D requires, or NIL.
     name                    -> name
     (:version name v)       -> name  (the version is not checked)
     (:feature expr dep)     -> dep's name when EXPR holds, else NIL
     (:require module)       -> NIL   (a host module; Modus has none)"
  (cond
    ((stringp d) (asdf::coerce-name d))
    ((and d (symbolp d)) (asdf::coerce-name d))
    ((and (consp d) (symbolp (car d)))
     (let ((op (symbol-name (car d))))
       (cond
         ((string= op "VERSION") (asdf::%dep-name (cadr d)))
         ((string= op "FEATURE") (when (asdf::%featurep (cadr d))
                                   (asdf::%dep-name (caddr d))))
         (t nil))))
    (t nil)))

(defun asdf::%dep-names (sys)
  "The systems SYS's :DEPENDS-ON requires, in order (see %DEP-NAME).
   Dependency FORMS used to be dropped wholesale, which silently skipped a
   PRESENT :feature -- com.inuoe.jzon's (:feature (:not :ecl) float-features)
   left float-features unloaded, and every jzon file then failed to READ its
   first float-features: symbol."
  (let ((acc nil))
    (dolist (d (asdf::system-depends-on sys))
      (let ((n (asdf::%dep-name d)))
        (when n (setq acc (cons n acc)))))
    (nreverse acc)))

(defun asdf::%as-system (x)
  "X if it is a SYSTEM, else the system it names (FIND-SYSTEM, which signals)."
  (if (typep x 'asdf::system) x (asdf::find-system x)))

(defun asdf::system-source-file (sys)
  "ASDF:SYSTEM-SOURCE-FILE -- the .asd a system was read from.  SYS may be a
   system or its NAME, as in ASDF: quri's etld.lisp asks by keyword at READ
   time (#.), and a reader-only accessor answered NO-APPLICABLE-METHOD and
   discarded the rest of the file."
  (asdf::%system-source-file (asdf::%as-system sys)))

(defun asdf::%system-source-dirstring (sys)
  "The directory of SYS's .asd as a STRING with a trailing \"/\" -- for an archive
   installed from memory, the archive's own directory (*IT-ARCHIVE-SYSTEM-DIRS*), which
   that archive's files are served from (*%MEMORY-FILES*).  What this file's own path
   arithmetic concatenates."
  (let ((f (if (asdf::%archive-dir sys)
               (ignore-errors (asdf::system-source-file sys))
               (asdf::system-source-file sys))))
    (or (and f (%it-dirname f)) (asdf::%archive-dir sys))))

(defun asdf::%archive-dir (sys)
  (let* ((name (ignore-errors (if (or (stringp sys) (symbolp sys))
                                  (asdf::coerce-name sys)
                                  (asdf::component-name sys))))
         (primary (and name (subseq name 0 (or (position #\/ name) (length name))))))
    (and primary
         (cdr (or (assoc name *it-archive-system-dirs* :test #'string-equal)
                  (assoc primary *it-archive-system-dirs* :test #'string-equal))))))

(defun asdf::system-source-directory (sys)
  "ASDF:SYSTEM-SOURCE-DIRECTORY — the directory of SYS's .asd, as a PATHNAME (ASDF's
   contract; it was a string).  NIL for an archive install, which has no on-disk .asd."
  (let ((d (asdf::%system-source-dirstring sys)))
    (and d (pathname d))))

(defun asdf::system-relative-pathname (sys name)
  "ASDF:SYSTEM-RELATIVE-PATHNAME — NAME resolved against SYS's source
   directory."
  (let ((d (asdf::%system-source-dirstring sys)))
    (when (null d)
      (error "ASDF:SYSTEM-RELATIVE-PATHNAME: system ~A has no source directory (it was installed from an archive)."
             (asdf::component-name sys)))
    ;; A pathname NAME is common (#p"data/x.dat") and must go through NAMESTRING.
    (pathname (concatenate 'string d (cond ((stringp name) name)
                                           ((pathnamep name) (namestring name))
                                           (t (princ-to-string name)))))))

(defvar asdf::*%file-loader* nil
  "NIL, or a function of a component file's path that answers T when it has
   loaded that file itself -- from a compiled layer of a pea (lib/pea.lisp)
   -- so the source is not read.  NIL from it means: read the source.")

(defun asdf::%load-system-files (sys)
  "Load SYS's components, in dependency order, from its source directory."
  (let* ((form (asdf::%system-form sys))
         (dir (asdf::%system-source-dirstring sys)))
    (when (null dir)
      (error "ASDF:LOAD-SYSTEM: system ~A was installed from an archive and has no source directory to reload from."
             (asdf::component-name sys)))
    (let ((sys-dir (concatenate 'string dir
                                (%it-dir-prefix
                                 (%it-plist-get (cddr form) :pathname)))))
      (dolist (p (%it-ordered-paths form))
        (let ((full (concatenate 'string sys-dir p ".lisp")))
          (cond
            ;; a compiled layer of a pea has it (lib/pea.lisp)
            ((and asdf::*%file-loader* (funcall asdf::*%file-loader* full)))
            ((%it-file-exists-p full)
             ;; Named only under *LOAD-VERBOSE*, as LOAD names a file: SBCL's ASDF says
             ;; nothing by default, and a command whose systems load on first use
             ;; printed every source path ahead of its own output (`bin/marmot --help').
             (when *load-verbose* (princ "    ") (princ full) (terpri) (finish-output))
             ;; A FORM THAT CANNOT BE READ IS AN ERROR, as in ASDF (the file fails to
             ;; compile).  The tarball loader's read error ends the file -- the stream
             ;; is at an unknown offset -- and it used to print "REST OF FILE
             ;; DISCARDED" and go on, so a system with one unreadable form (an SBCL-
             ;; internal symbol, say) lost the rest of that file and reported success.
             ;; *LOAD-PATHNAME* and *LOAD-TRUENAME* name the file being loaded, as LOAD
             ;; binds them: cl-mustache reads `#.(... (merge-pathnames "version.lisp-expr"
             ;; *load-truename*))' and found the OUTER script's directory instead.
             (let ((before (%it-read-errors))
                   (saved-lp *load-pathname*)
                   (saved-lt *load-truename*))
               (setq *load-pathname* (pathname full))
               (setq *load-truename* (pathname full))
               (unwind-protect (%it-eval-source (%it-slurp-text full) p)
                 (setq *load-pathname* saved-lp)
                 (setq *load-truename* saved-lt))
               (unless (= before (%it-read-errors))
                 (error "ASDF:LOAD-SYSTEM: ~A: a form in ~A could not be read (the reader error is printed above); the rest of that file was not loaded."
                        (asdf::component-name sys) full))))
            ;; A MISSING SOURCE FILE IS AN ERROR, as in ASDF.  It used to print
            ;; "(missing: ...)" and go on, so a system whose every file was looked
            ;; for in the wrong directory -- a symlinked .asd whose TRUENAME did not
            ;; follow the link -- loaded nothing and reported success.
            (t
             (error "ASDF:LOAD-SYSTEM: ~A: source file ~A does not exist"
                    (asdf::component-name sys) full))))))))

(defun asdf::%remove-name (n list)
  (let ((acc nil))
    (dolist (x list) (unless (string= x n) (setq acc (cons x acc))))
    (nreverse acc)))

(defun asdf::%fset-in (pkg name fn)
  "Install FN as PKG::NAME's function, if that symbol exists."
  (let ((s (and (find-package pkg) (find-symbol name pkg))))
    (when s (setf (fdefinition s) fn))
    s))

(defun asdf::%quirk-float-features ()
  "float-features has a branch per implementation and none for modus, so its
   float<->bits functions signal \"Implementation not supported.\" -- and jzon
   prints and reads every JSON number through them.  modus stores a double as
   hi/lo 32-bit halves (%FLOAT-HI32 / %FLOAT-LO32, %MAKE-TYPED-FLOAT) and has
   IEEE32 conversions (%SINGLE->BITS / %BITS->SINGLE).  They are redefined by
   EVALUATING DEFUNs, not by setting function cells: float-features DECLAIMs
   them INLINE, so callers expand the stored source, which only a new DEFUN
   replaces."
  (let ((p (find-package "ORG.SHIRAKUMO.FLOAT-FEATURES")))
    (when p
      (flet ((def (name lambda-list body)
               (let ((s (find-symbol name p)))
                 (when s (eval (list 'defun s lambda-list body))))))
        (def "DOUBLE-FLOAT-BITS" '(f)
          '(let ((d (float f 1d0)))
             (logior (ash (logand (%float-hi32 d) 4294967295) 32)
                     (logand (%float-lo32 d) 4294967295))))
        (def "LONG-FLOAT-BITS" '(f)
          '(let ((d (float f 1d0)))
             (logior (ash (logand (%float-hi32 d) 4294967295) 32)
                     (logand (%float-lo32 d) 4294967295))))
        (def "BITS-DOUBLE-FLOAT" '(bits)
          '(%make-typed-float (ash bits -32) (logand bits 4294967295) 'double-float))
        (def "BITS-LONG-FLOAT" '(bits)
          '(%make-typed-float (ash bits -32) (logand bits 4294967295) 'double-float))
        (def "SINGLE-FLOAT-BITS" '(f) '(%single->bits f))
        (def "BITS-SINGLE-FLOAT" '(b) '(%bits->single b)))
      (let ((s (find-symbol "WITH-FLOAT-TRAPS-MASKED" p)))
        (when s
          (eval (list 'defmacro s '(traps &body body)
                      '(declare (ignore traps))
                      '(cons 'progn body))))))))

(defun asdf::%quirk-bt-thread-wrapper ()
  "See %QUIRK-BORDEAUX-THREADS."
  (let ((p (find-package "BORDEAUX-THREADS-2"))
        (share (find-symbol "SHARE" "MODUS")))
    (when (and p share (fboundp share) (find-symbol "ESTABLISH-DYNAMIC-ENV" p))
      (let ((*package* p))
        (eval (read-from-string "
(defun %modus-share-condition (c)
  (handler-case (modus:share c)
    (error () (modus:share (make-condition 'simple-error
                                           :format-control \"~A\"
                                           :format-arguments (list (princ-to-string c)))))))"))
        (eval (read-from-string "
(defun establish-dynamic-env (thread function special-bindings trap-conditions)
  (let* ((bindings (compute-special-bindings special-bindings))
         (specials (mapcar #'car bindings))
         (values (mapcar (lambda (f) (eval (cdr f))) bindings)))
    (named-lambda %establish-dynamic-env-wrapper ()
      (progv specials values
        (with-slots (%lock %return-values %exit-condition native-thread)
            thread
          (flet ((record-condition (c)
                   (with-lock-held (%lock)
                     (setf %exit-condition (%modus-share-condition c))))
                 (run-function ()
                   (let ((*current-thread* nil))
                     (with-lock-held (%lock)
                       (setf *current-thread* (%get-thread-wrapper (%current-thread))))
                     (let ((retval
                             (multiple-value-list (funcall function))))
                       (with-lock-held (%lock)
                         (setf %return-values (modus:share retval)))
                       retval))))
            (unwind-protect
                 (if trap-conditions
                     (handler-case
                         (values-list (run-function))
                       (condition (c)
                         (record-condition c)))
                     (handler-bind
                         ((condition #'record-condition))
                       (values-list (run-function))))
              (when (fboundp 'remove-thread-wrapper)
                (funcall 'remove-thread-wrapper native-thread)))))))))"))))))

(defun asdf::%quirk-bordeaux-threads ()
  "bordeaux-threads takes its GENERA backend here (modus presents as Genera), and
   that backend's condition wait -- v2's %CONDITION-WAIT and v1's CONDITION-WAIT,
   the same code twice -- is wrong in two ways for any caller: it returns
   EXPIRED-P -- T after a TIMEOUT, where the API promises T only for a
   notification -- so every `wait until notified or timed out' loop on modus spun
   forever (cl-nostr's FETCH-EVENTS hung its caller); and it re-acquires the lock
   only when notified, so a timed-out waiter left WITH-LOCK-HELD releasing a lock it
   did not hold.  The replacements return T only when notified, always re-acquire,
   and take a timed-out waiter off the queue so a later notify is not spent on it.
   Each is installed only if its package has the Genera struct accessor, i.e. only
   over the Genera backend.

   And bt2's thread wrapper, ESTABLISH-DYNAMIC-ENV, stores the thread's return
   values and any condition it signals into the THREAD instance, which belongs to
   the thread that called MAKE-THREAD.  A worker's list stored there is the store
   modus's shared-store guard refuses, so every BT2:JOIN-THREAD returned NIL and
   the worker died printing why.  The replacement stores MODUS:SHARE copies, and
   for a condition that cannot be copied, a SIMPLE-ERROR carrying its text."
  (asdf::%quirk-bt-thread-wrapper)
  (dolist (spec '(("BORDEAUX-THREADS-2" "
(defun %condition-wait (cv lock timeout)
  (check-type cv condition-variable)
  (check-type lock %lock)
  (%modus-condition-wait cv timeout
                         (lambda () (%release-lock lock))
                         (lambda () (%acquire-lock lock t nil))))")
                  ("BORDEAUX-THREADS" "
(defun condition-wait (condition-variable lock &key timeout)
  (check-type condition-variable condition-variable)
  (check-type lock lock)
  (%modus-condition-wait condition-variable timeout
                         (lambda () (release-lock lock))
                         (lambda () (acquire-lock lock))))")))
    (let ((p (find-package (first spec))))
      (when (and p (find-symbol "CONDITION-VARIABLE-WAITERS" p))
        (let ((*package* p))
          (eval (read-from-string "
(defun %modus-condition-wait (cv timeout release acquire)
  (let ((waiter (cons scl:*current-process* nil)))
    (process:atomic-updatef (condition-variable-waiters cv)
                            #'(lambda (waiters) (append waiters (scl:ncons waiter))))
    (let ((expired? t))
      (unwind-protect
           (progn
             (funcall release)
             (process:block-with-timeout timeout \"Waiting\"
                                         #'(lambda (waiter expired?-loc)
                                             (when (not (null (cdr waiter)))
                                               (setf (sys:location-contents expired?-loc) nil)
                                               t))
                                         waiter (sys:value-cell-location 'expired?))
             (not expired?))
        (when expired?
          (process:atomic-updatef (condition-variable-waiters cv)
                                  #'(lambda (waiters) (remove waiter waiters))))
        (funcall acquire)))))"))
          (eval (read-from-string (second spec))))))))

(defun asdf::%quirk-usocket ()
  "usocket has a backend per implementation and none for modus; it took the GENERA one
   (modus advertises :GENERA), whose file does not even read here, so the system failed to
   load.  *SYSTEM-FEATURE-MASKS* hides :GENERA from usocket's components, so it loads with
   no backend, and this installs one over modus's SB-BSD-SOCKETS: IPv4 TCP and UDP, and
   WAIT-FOR-INPUT by poll(2).  No IPv6, no connect or read timeouts (the shim's connect
   blocks).  Carried here rather than in usocket: the backend leans on modus internals."
  (let ((p (find-package "USOCKET")))
    (when p
      (let ((*package* p))
        (load (make-string-input-stream "
(defun %modus-quad (host)
  \"HOST (string, vector or integer) as an sb-bsd-sockets #(a b c d) vector.\"
  (cond ((and (vectorp host) (not (stringp host))) host)          ; a quad, not a string
        ((integerp host) (hbo-to-vector-quad host))
        ((eq host *wildcard-host*) #(0 0 0 0))
        (t (car (get-hosts-by-name (host-to-hostname host))))))

(defun handle-condition (condition &optional (socket nil) (host-or-ip nil))
  \"Map an SB-BSD-SOCKETS condition onto usocket's.\"
  (declare (ignore host-or-ip))
  (typecase condition
    (sb-bsd-sockets:connection-refused-error
     (error 'connection-refused-error :socket socket))
    (sb-bsd-sockets:address-in-use-error
     (error 'address-in-use-error :socket socket))
    (sb-bsd-sockets:socket-error
     (error 'unknown-error :socket socket :real-error condition))
    (t nil)))

(defun get-hosts-by-name (name)
  (with-mapped-conditions (nil name)
    (sb-bsd-sockets:host-ent-addresses (sb-bsd-sockets:get-host-by-name name))))

(defun get-host-by-address (address)
  (declare (ignore address))
  (unsupported 'get-host-by-address 'modus))

(defun socket-connect-internal (host &key port (protocol :stream) (element-type 'character)
                                          timeout deadline (nodelay t)
                                          local-host local-port
                                     &allow-other-keys)
  (declare (ignore timeout))
  (when deadline (unsupported 'deadline 'socket-connect))
  (let* ((sock (make-instance 'sb-bsd-sockets:inet-socket
                              :type protocol
                              :protocol (if (eq protocol :datagram) :udp :tcp)))
         (ok nil) usocket)
    (unwind-protect
         (progn
           (when (or local-host local-port)
             (sb-bsd-sockets:socket-bind sock (%modus-quad (or local-host *wildcard-host*))
                                         (or local-port *auto-port*)))
           (ecase protocol
             (:stream
              (with-mapped-conditions (nil host)
                (when nodelay
                  (ignore-errors (setf (sb-bsd-sockets:sockopt-tcp-nodelay sock) t)))
                (sb-bsd-sockets:socket-connect sock (%modus-quad host) port))
              (setf usocket (make-stream-socket
                             :socket sock
                             :stream (sb-bsd-sockets:socket-make-stream
                                      sock :input t :output t :element-type element-type))))
             (:datagram
              (setf usocket (make-datagram-socket sock))
              (when (and host port)
                (with-mapped-conditions (usocket host)
                  (sb-bsd-sockets:socket-connect sock (%modus-quad host) port)
                  (setf (connected-p usocket) t)))))
           (setf ok t))
      (unless ok (ignore-errors (sb-bsd-sockets:socket-close sock))))
    usocket))

(defun socket-listen-internal (host &key port reuseaddress
                                         (reuse-address nil reuse-address-supplied-p)
                                         (backlog 5) (element-type 'character))
  (let ((sock (make-instance 'sb-bsd-sockets:inet-socket :type :stream :protocol :tcp))
        (reuse (if reuse-address-supplied-p reuse-address reuseaddress)))
    (handler-case
        (with-mapped-conditions (nil host)
          (when reuse (setf (sb-bsd-sockets:sockopt-reuse-address sock) t))
          (sb-bsd-sockets:socket-bind sock (%modus-quad (or host *wildcard-host*)) port)
          (sb-bsd-sockets:socket-listen sock backlog)
          (make-stream-server-socket sock :element-type element-type))
      (error (c)
        (ignore-errors (sb-bsd-sockets:socket-close sock))
        (error c)))))

(defmethod socket-accept ((usocket stream-server-usocket) &key element-type)
  (with-mapped-conditions (usocket)
    (let ((sock (sb-bsd-sockets:socket-accept (socket usocket))))
      (when sock
        (make-stream-socket
         :socket sock
         :stream (sb-bsd-sockets:socket-make-stream
                  sock :input t :output t
                  :element-type (or element-type (element-type usocket))))))))

(defmethod socket-close ((usocket usocket))
  (with-mapped-conditions (usocket)
    (sb-bsd-sockets:socket-close (socket usocket))))

(defmethod socket-close ((usocket stream-usocket))
  (with-mapped-conditions (usocket)
    (ignore-errors (close (socket-stream usocket)))
    (sb-bsd-sockets:socket-close (socket usocket))))

(defmethod socket-shutdown ((usocket stream-usocket) direction)
  (with-mapped-conditions (usocket)
    (sb-bsd-sockets:socket-shutdown (socket usocket) :direction direction)))

(defmethod socket-send ((usocket datagram-usocket) buffer size &key host port (offset 0))
  (let ((buf (if (zerop offset) buffer (subseq buffer offset (+ offset size)))))
    (with-mapped-conditions (usocket host)
      (if (and host port)
          (sb-bsd-sockets:socket-send (socket usocket) buf size
                                      :address (list (%modus-quad host) port))
          (sb-bsd-sockets:socket-send (socket usocket) buf size)))))

(defmethod socket-receive ((usocket datagram-usocket) buffer length &key element-type)
  (declare (ignore element-type))
  (with-mapped-conditions (usocket)
    (sb-bsd-sockets:socket-receive (socket usocket) buffer length)))

(defmethod get-local-name ((usocket usocket))
  (sb-bsd-sockets:socket-name (socket usocket)))
(defmethod get-peer-name ((usocket stream-usocket))
  (sb-bsd-sockets:socket-peername (socket usocket)))
(defmethod get-local-address ((usocket usocket))
  (nth-value 0 (get-local-name usocket)))
(defmethod get-peer-address ((usocket stream-usocket))
  (nth-value 0 (get-peer-name usocket)))
(defmethod get-local-port ((usocket usocket))
  (nth-value 1 (get-local-name usocket)))
(defmethod get-peer-port ((usocket stream-usocket))
  (nth-value 1 (get-peer-name usocket)))

;;; wait-for-input: poll each waiter in turn, in slices, until one is ready or
;;; the timeout runs out.  A stream with bytes already buffered counts as ready.
(defun %setup-wait-list (wait-list) (declare (ignore wait-list)))
(defun %add-waiter (wait-list waiter) (declare (ignore wait-list waiter)))
(defun %remove-waiter (wait-list waiter) (declare (ignore wait-list waiter)))

(defun %modus-ready-p (waiter)
  (or (and (stream-usocket-p waiter)
           (ignore-errors (listen (socket-stream waiter))))
      (let ((fd (sb-bsd-sockets:socket-file-descriptor (socket waiter))))
        (and fd (> (modus-int::%sbs-poll-in fd 0) 0)))))

(defun wait-for-input-internal (wait-list &key timeout)
  (let* ((slice-ms 10)
         (budget (and timeout (max 0 (round (* timeout 1000))))))
    (loop
      (let ((any nil))
        (dolist (w (wait-list-waiters wait-list))
          (setf (state w) (if (%modus-ready-p w) :read nil))
          (when (state w) (setf any t)))
        (when (or any (and budget (<= budget 0)))
          (return wait-list))
        (sleep (/ slice-ms 1000))
        (when budget (decf budget slice-ms))))))
"))))))

(defun asdf::%quirk-trivial-cltl2 ()
  "trivial-cltl2 USEs one package per implementation for the CLtL2 environment
   functions and names none for modus, so TRIVIAL-CLTL2 exported eight undefined
   names.  trivia's (TRIVIAL-CLTL2:DEFINE-DECLARATION OPTIMIZER ...) was then read
   as a function call and failed with OPTIMIZER unbound.  Modus keeps no record of
   lexical declarations an interface could hand back, so these answer the GLOBAL
   environment and the honest CLtL2 \"nothing known\" for the rest:
   DECLARATION-INFORMATION of a user declaration is NIL (trivia then uses its
   default optimizer), VARIABLE-INFORMATION is :CONSTANT, :SPECIAL for a bound
   global, :SYMBOL-MACRO or NIL; AUGMENT-ENVIRONMENT returns the environment
   unchanged; ENCLOSE evaluates the lambda; PARSE-MACRO builds the expander
   lambda with DESTRUCTURING-BIND."
  (let ((p (find-package "TRIVIAL-CLTL2")))
    (when p
      (let ((*package* p))
        (load (make-string-input-stream "
(defmacro compiler-let (bindings &body body)
  (list* 'let bindings
         (list 'declare (cons 'special (mapcar (lambda (b) (if (consp b) (car b) b)) bindings)))
         body))
(defun variable-information (symbol &optional env)
  (cond ((and (symbolp symbol) (constantp symbol)) (values :constant nil nil))
        ((and env (macroexpand-1 symbol env) (not (eq (macroexpand-1 symbol env) symbol)))
         (values :symbol-macro t nil))
        ((boundp symbol) (values :special nil nil))
        (t (values nil nil nil))))
(defun function-information (name &optional env)
  (cond ((and (symbolp name) (special-operator-p name)) (values :special-form nil nil))
        ((and (symbolp name) (macro-function name env)) (values :macro nil nil))
        ((fboundp name) (values :function nil nil))
        (t (values nil nil nil))))
(defun declaration-information (name &optional env)
  (declare (ignore env))
  (case name
    (optimize (list (list 'speed 1) (list 'safety 1) (list 'debug 1) (list 'space 1)
                    (list 'compilation-speed 1)))
    (t nil)))
(defun augment-environment (env &rest keys) (declare (ignore keys)) env)
(defmacro define-declaration (decl-name lambda-list &body body)
  (declare (ignore lambda-list body))
  (list 'progn (list 'proclaim (list 'quote (list 'declaration decl-name)))
        (list 'quote decl-name)))
(defun parse-macro (name lambda-list body &optional env)
  (declare (ignore name env))
  (let ((form (gensym \"FORM\")) (e (gensym \"ENV\")))
    (list 'lambda (list form e) (list 'declare (list 'ignorable e))
          (list* 'destructuring-bind lambda-list (list 'cdr form) body))))
(defun enclose (lambda-expression &optional env)
  (declare (ignore env))
  (coerce lambda-expression 'function))
"))))))

(defun asdf::%quirk-closer-mop ()
  "closer-mop imports the MOP from one package per implementation and names none for
   modus, so CLOSER-MOP came up with its own symbols for ENSURE-CLASS,
   CLASS-DIRECT-SUBCLASSES, CLASS-SLOTS ... all undefined (Lem's modes died at
   C2MOP:ENSURE-CLASS).  Modus publishes its MOP as SB-MOP (net/sb-mop-shim.lisp);
   this gives every exported CLOSER-MOP name closer-mop left undefined the definition
   of the SB-MOP name it spells, function or class.  A name SB-MOP lacks stays
   undefined: the fix for it belongs in mvm/cl-clos.lisp."
  (let ((c2 (find-package "CLOSER-MOP"))
        (mop (find-package "SB-MOP")))
    (when (and c2 mop)
      (do-external-symbols (s c2)
        (multiple-value-bind (m status) (find-symbol (symbol-name s) mop)
          (when (and status (not (eq m s)))
            (when (and (fboundp m) (not (fboundp s)) (not (macro-function m)))
              (setf (fdefinition s) (fdefinition m)))
            (when (and (find-class m nil) (not (find-class s nil)))
              (setf (find-class s) (find-class m)))))))))

(defvar asdf::*system-feature-masks*
  '(("usocket" "genera"))
  "System name -> feature names its own components' :IF-FEATURE sees as absent (see
   *IT-MASKED-FEATURES*).")

(defvar asdf::*system-quirks*
  '(("float-features" . asdf::%quirk-float-features)
    ("bordeaux-threads" . asdf::%quirk-bordeaux-threads)
    ("usocket" . asdf::%quirk-usocket)
    ("closer-mop" . asdf::%quirk-closer-mop)
    ("trivial-cltl2" . asdf::%quirk-trivial-cltl2))
  "System name -> a function run right after that system loads: the fix-ups
   for libraries that have a branch per implementation and none for modus.")

(defun asdf::%apply-system-quirks (name)
  (let ((q (assoc name asdf::*system-quirks* :test #'string-equal)))
    (when q (handler-case (funcall (cdr q)) (serious-condition (c) nil)))))

(defun asdf::%jit-loaded-system ()
  "Translate what the system just loaded to native code.  Loaded source is
   installed as INTERPRETER TRAMPOLINES and nothing made it native until a
   program happened to start a thread (%MAKE-NATIVE-THREAD runs JIT-EAGER):
   natrium's X25519 took 11 s interpreted and 0.4 s native, SHA-256 100x, and
   TLS could not finish a ClientHello before the server hung up.  After each
   system rather than once at the end, so a later system's load-time calls
   into an earlier one run native too.  JIT-EAGER translates only what is new.
   MODUS_NO_LOAD_JIT=1 turns it off; a JIT failure never fails the load."
  ;; RAISED, not run: the outermost LOAD runs it between two toplevel forms
  ;; (mvm/cl-eval.lisp, DEFERRED JIT) -- running it here replaced the
  ;; still-executing Quicklisp functions under their own frames.
  (let ((off (%cli-getenv "MODUS_NO_LOAD_JIT")))
    (unless (and off (> (length off) 0) (not (string= off "0")))
      (setq *%jit-pending* t)))
  nil)

(defvar asdf::*system-aliases*
  '(("sqlite" . "sqlite-pure/cl-sqlite"))
  "System name -> the pure-Lisp system that provides the same package and API
   on modus.  Modus has no FFI, so a library that binds a C library (cl-sqlite
   over CFFI/libsqlite3) cannot load; its drop-in replacement can.  An alias
   applies only when the replacement can actually be found, so an image
   without it still reports the original system.")

(defun asdf::%system-alias (name)
  (let* ((n (if (stringp name) name (string-downcase (string name))))
         (a (assoc n asdf::*system-aliases* :test #'string-equal)))
    (if (and a (handler-case (asdf::find-system (cdr a) nil) (error (c) nil)))
        (cdr a)
        name)))

(defun asdf::load-system (name &rest keys)
  "ASDF:LOAD-SYSTEM — load NAME and everything it depends on, and return T.

   Backed by Modus's loader end to end: FIND-SYSTEM to get the definition,
   %IT-ORDERED-PATHS to order the components, %IT-EVAL-SOURCE to load each
   one.  A system already loaded (including one installed by
   INSTALL-TARBALL) is a no-op returning T, as in ASDF.  A system that
   cannot be found SIGNALS — it does not quietly return NIL.

   KEYS (:force, :verbose, …) are accepted for signature compatibility and
   ignored; see KNOWN DEGENERACIES."
  (declare (ignore keys))
  ;; Gray streams are installed on first use (net/sb-gray-shim.lisp), by the
  ;; first file that names them (mvm/fasl.lisp %GRAY-STREAMS-FOR-TEXT), not
  ;; before every system: most libraries never touch one.
  (setq name (asdf::%system-alias name))
  (let* ((sys (asdf::find-system name t))
         (n (asdf::component-name sys)))
    (cond
      ((asdf::component-loaded-p sys) t)
      ;; A dependency cycle: we are already inside this system's load.
      ;; ASDF signals; returning T here would be a lie, but so would
      ;; recursing forever, and the cycle is in the LIBRARY's .asd.
      ((member n asdf::*systems-loading* :test #'string=)
       (error "ASDF:LOAD-SYSTEM: circular dependency on system ~A." n))
      (t
       (setq asdf::*systems-loading* (cons n asdf::*systems-loading*))
       ;; One compilation unit for the system and its dependencies, as ASDF's
       ;; PERFORM-PLAN: a function a later file defines is not warned of, and
       ;; the unit says at its end which names are still undefined.  Nested
       ;; LOAD-SYSTEMs join the outer unit.
       (with-compilation-unit ()
       (unwind-protect
            (progn
              (dolist (d (asdf::%dep-names sys)) (asdf::load-system d))
              ;; this system's own files see its masked features as absent
              (let ((saved *it-masked-features*))
                (setq *it-masked-features*
                      (cdr (assoc n asdf::*system-feature-masks* :test #'string-equal)))
                (unwind-protect (asdf::%load-system-files sys)
                  (setq *it-masked-features* saved)))
              (asdf::%set-loaded sys t)
              (asdf::%apply-system-quirks n)
              (asdf::%jit-loaded-system))
         (setq asdf::*systems-loading*
               (asdf::%remove-name n asdf::*systems-loading*))))
       t))))


;;; REQUIRE of a system, as SBCL's ASDF answers it (its MODULE-PROVIDE-ASDF on
;;; SB-EXT:*MODULE-PROVIDER-FUNCTIONS*): a module name that names a findable system
;;; loads that system.  So library code can say (require :cl-base64) rather than
;;; (ql:quickload :cl-base64), which only works where Quicklisp is loaded and may fetch.
(defun asdf::%module-provide-asdf (module)
  (let ((n (string-downcase (string module))))
    (when (asdf::find-system n nil)
      (asdf::load-system n)
      t)))
(pushnew 'asdf::%module-provide-asdf *module-provider-functions*)
(defun asdf::require-system (name &rest keys)
  "ASDF:REQUIRE-SYSTEM — LOAD-SYSTEM unless already loaded."
  (declare (ignore keys))
  (let ((sys (asdf::find-system name nil)))
    (if (and sys (asdf::component-loaded-p sys)) t (asdf::load-system name))))

(defun asdf::operate (operation component &rest keys)
  "ASDF:OPERATE — Modus implements exactly one operation, LOAD-OP (and its
   LOAD-SYSTEM spelling), because loading source is the only thing its
   loader does.  Anything else SIGNALS rather than pretending to plan a
   compile."
  (declare (ignore keys))
  (let ((op (if (symbolp operation) (symbol-name operation)
                (princ-to-string operation))))
    (cond ((or (string-equal op "LOAD-OP") (string-equal op "LOAD-SYSTEM")
               (string-equal op "LOAD-SOURCE-OP") (string-equal op "PREPARE-OP"))
           (asdf::load-system component))
          ((or (string-equal op "TEST-OP") (string-equal op "TEST-SYSTEM"))
           (asdf::test-system component))
          (t (error "ASDF:OPERATE: Modus implements LOAD-OP and TEST-OP only; ~A has no implementation (there is no compile/FASL phase)." op)))))

;;; TEST-SYSTEM.  Every repo's bin/test is (asdf:test-system "X"), and every X declares its tests the
;;; same two ways: X's :IN-ORDER-TO ((TEST-OP (TEST-OP "X/test"))), and X/test's :PERFORM (TEST-OP (O C)
;;; ...) -- a body that runs the suite and SIGNALS on a failure (test-op ignores what PERFORM returns).
;;; Modus reads the DEFSYSTEM form as data, so the test plan is read from it the same way: load the
;;; system, test (or load) what its test-op's :IN-ORDER-TO names, then evaluate its test-op :PERFORM
;;; body with O a TEST-OP and C the system.  It was undefined, and every bin/test failed on modus.
(defun asdf::%system-option-values (sys key)
  "Every value KEY has in SYS's DEFSYSTEM options, in order."
  (let ((opts (cddr (asdf::%system-form sys))) (out nil))
    (loop (when (or (null opts) (null (cdr opts))) (return (nreverse out)))
          (when (eq (car opts) key) (push (cadr opts) out))
          (setq opts (cddr opts)))))

(defun asdf::%op-named-p (x name)
  "Is X the operation NAME however it is spelled -- TEST-OP, ASDF:TEST-OP, :TEST-OP?"
  (and (symbolp x) x (string-equal (symbol-name x) name)))

(defun asdf::%test-system (name seen)
  (let* ((sys (asdf::find-system name)) (n (asdf::component-name sys)))
    (unless (member n (car seen) :test (function string=))
      (push n (car seen))
      (asdf::load-system n)
      ;; :in-order-to ((test-op (test-op "x/test") (load-op "y" ...)) ...)
      (dolist (io (asdf::%system-option-values sys :in-order-to))
        (dolist (clause io)
          (when (and (consp clause) (asdf::%op-named-p (car clause) "TEST-OP"))
            (dolist (dep (cdr clause))
              (when (consp dep)
                (dolist (d (cdr dep))
                  (cond ((asdf::%op-named-p (car dep) "TEST-OP") (asdf::%test-system d seen))
                        ((asdf::%op-named-p (car dep) "LOAD-OP") (asdf::load-system d)))))))))
      ;; :perform (test-op [qualifier] (o c) . body)
      (dolist (pf (asdf::%system-option-values sys :perform))
        (when (and (consp pf) (asdf::%op-named-p (car pf) "TEST-OP"))
          (let* ((rest (cdr pf))
                 (rest (if (and (consp rest) (car rest) (symbolp (car rest))) (cdr rest) rest)))
            (funcall (compile nil (list* 'lambda (car rest) (cdr rest)))
                     (make-instance 'asdf::test-op) sys)))))))

(defun asdf::test-system (name &rest keys)
  "ASDF:TEST-SYSTEM -- run NAME's tests as its DEFSYSTEM declares them (above).  Signals what they
   signal; T otherwise."
  (declare (ignore keys))
  (asdf::%test-system name (list nil))
  t)

(defun asdf::oos (operation component &rest keys)
  "ASDF:OOS — OPERATE's older spelling."
  (declare (ignore keys))
  (asdf::operate operation component))

(defun asdf::perform (operation component)
  "ASDF:PERFORM — NOT IMPLEMENTED, and signals so.  PERFORM is the hook
   into ASDF's plan/compile machinery; Modus loads source directly and has
   no plan to perform steps of.  A .asd's `:perform' clauses and
   `(defmethod perform :around …)' methods are READ and ignored."
  (error "ASDF:PERFORM is not implemented on Modus (~S on ~S).  Modus's loader evaluates source directly; there is no operation plan."
         operation component))

;;; =====================================================================
;;; 9.  DEFSYSTEM
;;;
;;; Modus's loader READS a .asd and interprets the DEFSYSTEM form as data;
;;; it never evaluates one.  But `asdf:defsystem' must still be defined,
;;; because a .asd loaded any OTHER way — a plain `(load "foo.asd")', or a
;;; defsystem typed at the REPL — evaluates it.  So: evaluating a
;;; DEFSYSTEM registers the definition (not loaded), which is precisely
;;; what real ASDF's DEFSYSTEM does.
;;; =====================================================================

(defmacro asdf::defsystem (name &rest options)
  `(asdf::%register ',name (list* 'asdf::defsystem ',name ',options) nil nil))

;;; =====================================================================
;;; 10.  Installation
;;; =====================================================================

(defun asdf::%install-features ()
  "Advertise the ASDF interface levels.  The read-time guard in
   split-sequence.asd / bordeaux-threads.asd is
   `(or #+asdf3.1 (version<= \"3.1\" (asdf-version)))' — WITHOUT the
   feature the version call is deleted by the reader and never runs, so
   the feature is load-bearing on its own."
  (when (boundp '*features*)
    (dolist (f (list :asdf :asdf2 :asdf3 :asdf3.1 :asdf3.2 :asdf3.3))
      (unless (member f *features*)
        (setq *features* (cons f *features*))))))

(defun asdf::%init-asdf-interface ()
  (setq asdf::*asdf-version* "3.3.7")
  (setq asdf::*registered-systems* nil)
  (setq asdf::*systems-loading* nil)
  (setq asdf::*central-registry* nil)
  ;; Make INSTALL-TARBALL announce what it installs, so ASDF:FIND-SYSTEM /
  ;; ASDF:COMPONENT-LOADED-P tell the truth about archive installs and
  ;; mgl-pax's autoload stubs stop re-loading a system that is already in.
  (setq *it-register-hook* (function asdf::%register-installed))
  (setq *it-define-hook* (function asdf::%define-archived))
  ;; Real ASDF counts itself and UIOP as systems that are already loaded, and
  ;; libraries depend on them by name (a :depends-on ("uiop") is common).
  (dolist (n (list "asdf" "uiop"))
    (asdf::%register n (list 'asdf::defsystem n) nil t))
  ;; SBCL contrib modules whose packages this image provides natively.  On
  ;; SBCL they are ASDF systems (seal's :depends-on ("sb-bsd-sockets")); here
  ;; they are already in the image, so they are registered as loaded -- but
  ;; only when the package really exists, as it does not on every target --
  ;; or will at its first lookup: ASDF can be installed before the SB surface.
  (dolist (pair (list (cons "sb-bsd-sockets" "SB-BSD-SOCKETS")
                      (cons "sb-posix" "SB-POSIX")))
    (when (or (asdf::%surface-pending-p (cdr pair)) (find-package (cdr pair)))
      (asdf::%register (car pair) (list 'asdf::defsystem (car pair)) nil t)))
  (asdf::%install-features)
  t)

(asdf::%init-asdf-interface)

;;; =====================================================================
;;; KNOWN DEGENERACIES  (what an ASDF entry point will and will not do)
;;;
;;;  * NO COMPILATION, NO FASLs, NO PLAN.  Modus loads source.  ASDF:PERFORM
;;;    signals; ASDF:OPERATE accepts only LOAD-OP-shaped operations and
;;;    signals on anything else; a .asd's :perform clauses and its
;;;    `(defmethod perform :around ((o compile-op) …))' methods are read and
;;;    ignored.  :in-order-to is likewise not honoured.
;;;
;;;  * LOAD-SYSTEM'S KEYWORD ARGUMENTS ARE IGNORED.  :force, :force-not,
;;;    :verbose and friends are accepted so calls compile, and do nothing.
;;;    In particular there is no way to force a reload; CLEAR-SYSTEM forgets
;;;    a DEFINITION but cannot unload code already evaluated into the image.
;;;
;;;  * *CENTRAL-REGISTRY* IS THE ONLY SEARCH MECHANISM, and it starts empty.
;;;    ASDF's source-registry (~/.config/common-lisp/source-registry.conf,
;;;    CL_SOURCE_REGISTRY, the tree/directory DSL) is not implemented, and
;;;    neither is the output-translations layer.  A caller must push the
;;;    directories it wants searched.
;;;
;;;  * SECONDARY SYSTEMS ARE LOOKED UP, NOT INFERRED.  "foo/test" is sought
;;;    in foo.asd (PRIMARY-SYSTEM-NAME), which is right; but
;;;    package-inferred-system — where "foo/bar" means the FILE foo/bar.lisp
;;;    with dependencies read out of its defpackage — is not implemented.
;;;
;;;  * VERSIONS ARE NOT CHECKED.  :version in a defsystem is not read, and a
;;;    dependency written (:version "foo" "1.2") loads "foo" without checking
;;;    the version.  UIOP:VERSION< / VERSION<= themselves
;;;    are real and correct; nothing calls them on your behalf.
;;;
;;;  * ASDF-VERSION IS AN INTERFACE-LEVEL CLAIM, bounded by this list — the
;;;    same kind of claim net/genera-compat.lisp makes with :GENERA.  Code
;;;    that reader-conditionalises on #+asdf3.1 to pick which ASDF ENTRY
;;;    POINT to call will be right; code that assumes the machinery behind
;;;    those entry points will not.
;;;
;;;  * COMPONENT OBJECTS EXIST ONLY FOR SYSTEMS.  ASDF:CL-SOURCE-FILE and
;;;    friends are real classes so a .asd can subclass them, but Modus never
;;;    instantiates one: the loader works from the DEFSYSTEM form directly.
;;;    ASDF:COMPONENT-NAME therefore only ever answers for a SYSTEM.
;;; =====================================================================
