;;;; sb-sys-shim.lisp — SB-BSD-SOCKETS, SB-POSIX, SB-SYS, SB-EXT and SB-ALIEN.
;;;;
;;;; Evaluated at boot from a baked source string, for the same reason
;;;; net/sb-thread-shim.lisp and net/genera-compat.lisp are: it defines symbols
;;;; in packages the HOST reading the build already owns, and a defpackage
;;;; evaluated host-side would collide with SBCL's own.
;;;;
;;;; PORTABLE-SHAPED, NOT GLASS-SHAPED.  Each function takes the arguments
;;;; SBCL's does.  Where it does not, it says PARTIAL at the definition.
;;;;
;;;; ================= THE PARTIAL LIST, IN ONE PLACE =================
;;;;   SOCKET-MAKE-STREAM  :TIMEOUT and :EXTERNAL-FORMAT are accepted and
;;;;                       ignored; :BUFFERING is accepted and ignored (modus's
;;;;                       fd streams are always buffered).  :INPUT/:OUTPUT are
;;;;                       real.  Both nil defaults to an I/O stream, as SBCL.
;;;;   INET6-SOCKET        NOT IMPLEMENTED.  modus's address builder is
;;;;                       sockaddr_in only; a v6 socket signals rather than
;;;;                       quietly binding v4.
;;;;   SOCKET-BIND on a LOCAL-SOCKET
;;;;                       IMPLEMENTED (sockaddr_un), path limited to 107 bytes.
;;;;                       Abstract-namespace paths (leading NUL) are NOT.
;;;;   GET-HOST-BY-NAME    Resolves through modus's own DNS; returns a host-ent
;;;;                       with ONE address.  No aliases, no v6, no /etc/hosts.
;;;;   SOCKET-ERROR        The condition hierarchy is CONNECTION-REFUSED-ERROR,
;;;;                       ADDRESS-IN-USE-ERROR and the base SOCKET-ERROR only.
;;;;                       Any other errno signals the base with its number.
;;;;   SB-POSIX:STAT       Returns a stat object carrying MODE, UID, GID, INO,
;;;;                       SIZE and nothing else.  The other 20 fields are not
;;;;                       read out of the buffer, and asking for one signals
;;;;                       rather than answering 0.
;;;;   SB-EXT:RUN-PROGRAM  hosted x86-64 only (net/hosted-process.lisp).  :PTY T,
;;;;                       :WAIT, :ENVIRONMENT, :DIRECTORY, :SEARCH, and NIL / T /
;;;;                       :STREAM / a file for :INPUT :OUTPUT :ERROR.  A Lisp
;;;;                       stream to copy through, :STATUS-HOOK, :PRESERVE-FDS
;;;;                       signal.  No SIGCHLD: status is collected when asked.
;;;;   SB-ALIEN            Only the shape glass uses: WITH-ALIEN over INT and
;;;;                       (ARRAY INT n), ADDR, DEREF, CAST, and ALIEN-FUNCALL
;;;;                       of an EXTERN-ALIEN naming a function modus knows how
;;;;                       to issue as a SYSCALL.  "getsockopt" and "ioctl" are
;;;;                       known; any other name signals.  There is no libc and
;;;;                       no dynamic linking here, so this is emulation of two
;;;;                       call sites, not an FFI.
;;;; ==================================================================

(defpackage "SB-POSIX"
  (:use)
  (:export "STAT" "STAT-MODE" "STAT-UID" "STAT-GID" "STAT-INO" "STAT-SIZE"
           "S-ISDIR" "S-ISSOCK" "S-ISREG" "CHMOD" "UNLINK" "GETUID" "GETPID"
           "RENAME" "FTRUNCATE" "SYSCALL-ERROR" "ENOENT" "GETENV" "SETENV" "UNSETENV"
           "TERMIOS" "TCGETATTR" "TCSETATTR" "TERMIOS-IFLAG" "TERMIOS-OFLAG"
           "TERMIOS-CFLAG" "TERMIOS-LFLAG" "TERMIOS-CC"
           "TCSANOW" "TCSADRAIN" "TCSAFLUSH" "ECHO" "ICANON" "ISIG" "IEXTEN" "ECHOE"
           "ICRNL" "OPOST" "ONLCR" "VMIN" "VTIME" "VINTR" "VEOF"
           ;; the 2026-11-27 census of what org code calls
           "OPEN" "CLOSE" "FSYNC" "FSTAT" "LSTAT" "SYMLINK" "READLINK" "RMDIR" "CHDIR"
           "KILL" "GETGID" "PUTENV" "S-ISLNK"
           "STAT-MTIME" "STAT-CTIME" "STAT-ATIME" "STAT-DEV" "STAT-NLINK"
           "O-RDONLY" "O-WRONLY" "O-RDWR" "O-CREAT" "O-EXCL" "O-TRUNC" "O-APPEND"
           "O-NONBLOCK" "EACCES" "EAGAIN" "EEXIST" "EINTR" "ECONNREFUSED"))

(defpackage "SB-SYS"
  (:use)
  (:export "FD-STREAM" "FD-STREAM-P" "FD-STREAM-FD" "MAKE-FD-STREAM"
           "WITH-PINNED-OBJECTS" "ENABLE-INTERRUPT"
           "INTERACTIVE-INTERRUPT" "IO-TIMEOUT" "DEADLINE-TIMEOUT" "WITHOUT-INTERRUPTS"))

;;; SB-UNIX: the signal numbers SB-SYS:ENABLE-INTERRUPT takes (beacon ignores SIGPIPE with
;;; them).  Only the ones Linux and Darwin number alike.
(defpackage "SB-UNIX"
  (:use)
  (:export "SIGHUP" "SIGINT" "SIGPIPE" "SIGALRM" "SIGTERM"))

(defpackage "SB-ALIEN"
  (:use)
  (:export "INT" "UNSIGNED-LONG" "UNSIGNED-INT" "LONG" "CHAR" "C-STRING" "VOID"
           "SHORT" "UNSIGNED-SHORT" "UNSIGNED-CHAR"
           "ARRAY" "WITH-ALIEN" "ADDR" "DEREF" "CAST" "EXTERN-ALIEN"
           "ALIEN-FUNCALL" "ALIEN-SIZE"))

;;; SB-EXT IS CREATED HERE, and the first draft of this file said it was not.
;;; MEASURED: `(find-package "SB-EXT")' answers NIL in a built ./modus — the
;;; image has %CLI-GETENV and SYS-EXIT under their own names and no SB-EXT
;;; package at all, so a form saying `sb-ext:posix-getenv' fails AT READ TIME.
;;; glass says it 34 times.
(defpackage "SB-EXT"
  (:use)
  (:export "POSIX-GETENV" "*EXIT-HOOKS*" "EXIT" "QUIT" "GC"
           "*INVOKE-DEBUGGER-HOOK*" "RUN-PROGRAM"
           "PROCESS-PTY" "PROCESS-KILL" "PROCESS-ALIVE-P" "PROCESS-EXIT-CODE"
           "PROCESS-WAIT" "PROCESS-INPUT" "PROCESS-OUTPUT" "PROCESS-ERROR"
           "PROCESS-PID" "PROCESS-STATUS" "PROCESS-CLOSE" "PROCESS-P"
           "OCTETS-TO-STRING" "STRING-TO-OCTETS"
           "DOUBLE-FLOAT-POSITIVE-INFINITY" "DOUBLE-FLOAT-NEGATIVE-INFINITY"
           "SINGLE-FLOAT-POSITIVE-INFINITY" "SINGLE-FLOAT-NEGATIVE-INFINITY"
           "SEED-RANDOM-STATE" "SPIN-LOOP-HINT"
           ;; the browser stack (weft, shuttle, loom) reaches for these
           "FLOAT-NAN-P" "FLOAT-INFINITY-P" "GET-TIME-OF-DAY"
           "MAKE-WEAK-POINTER" "WEAK-POINTER-VALUE" "PARSE-NATIVE-NAMESTRING" "NATIVE-NAMESTRING"
           "WITH-TIMEOUT" "TIMEOUT" "GET-BYTES-CONSED"
           "WORD" "ATOMIC-INCF" "ATOMIC-DECF"
           "WITH-LOCKED-HASH-TABLE" "HASH-TABLE-SYNCHRONIZED-P" "POSIX-ENVIRON"
           "*GC-RUN-TIME*" "BYTES-CONSED-BETWEEN-GCS" "*AFTER-GC-HOOKS*"))

;;; EXIT and QUIT are MODUS's (lib/cli-toplevel.lisp exports them at startup, so
;;; `(exit)' works in CL-USER without installing this file): SB-EXT re-exports
;;; those symbols rather than its own, so a package using MODUS and SB-EXT has
;;; no conflict, and SB-EXT:EXIT below defines the one symbol.
(dolist (n (list "EXIT" "QUIT"))
  (let ((ms (find-symbol n "MODUS")) (es (find-symbol n "SB-EXT")))
    (when (and ms (not (eq ms es)))
      (when es (unintern es "SB-EXT"))
      (import ms "SB-EXT")
      (export ms "SB-EXT"))))

;;; SB-UNICODE: the one name shuttle's regular expressions use (\p{...}).
(defpackage "SB-UNICODE"
  (:use)
  (:export "GENERAL-CATEGORY"))

;;; SB-KERNEL and SB-INT: only the float-bits and float-trap names portable numeric code reaches
;;; for (mill reads ONNX tensors with them; ieee-floats-style code does the same).
(defpackage "SB-KERNEL"
  (:use)
  (:export "MAKE-SINGLE-FLOAT" "MAKE-DOUBLE-FLOAT" "SINGLE-FLOAT-BITS"
           "DOUBLE-FLOAT-HIGH-BITS" "DOUBLE-FLOAT-LOW-BITS" "%FUN-NAME" "DYNAMIC-USAGE"))

(defpackage "SB-INT"
  (:use)
  (:export "WITH-FLOAT-TRAPS-MASKED" "GET-FLOATING-POINT-MODES" "SET-FLOATING-POINT-MODES" "ENCAPSULATE" "UNENCAPSULATE" "ENCAPSULATED-P"
           "STRERROR"))

;;; OCTETS-TO-STRING / STRING-TO-OCTETS — SBCL's byte<->text conversions, for
;;; UTF-8 (the default) and Latin-1.  cassette reads WebM tag strings with the
;;; first.  UTF-8 decoding is lenient, as for library sources (lib/install-
;;; tarball.lisp %IT-UTF8-BYTES-TO-STRING): a malformed byte reads as Latin-1.
(defun sb-ext::octets-to-string (octets &key (external-format :utf-8) (start 0) end)
  (let* ((end (or end (length octets)))
         (bytes (subseq octets start end)))
    (if (member external-format '(:latin-1 :latin1 :iso-8859-1 :ascii))
        (map 'string (function code-char) bytes)
        (%it-utf8-bytes-to-string bytes))))

(defun sb-ext::string-to-octets (string &key (external-format :utf-8) (start 0) end null-terminate)
  (let* ((end (or end (length string)))
         (latin (member external-format '(:latin-1 :latin1 :iso-8859-1 :ascii)))
         (out nil))
    (loop for i from start below end
          do (let ((c (char-code (char string i))))
               (cond ((or latin (< c #x80)) (push (logand c 255) out))
                     ((< c #x800) (push (logior #xC0 (ash c -6)) out)
                                  (push (logior #x80 (logand c #x3F)) out))
                     ((< c #x10000) (push (logior #xE0 (ash c -12)) out)
                                    (push (logior #x80 (logand (ash c -6) #x3F)) out)
                                    (push (logior #x80 (logand c #x3F)) out))
                     (t (push (logior #xF0 (ash c -18)) out)
                        (push (logior #x80 (logand (ash c -12) #x3F)) out)
                        (push (logior #x80 (logand (ash c -6) #x3F)) out)
                        (push (logior #x80 (logand c #x3F)) out)))))
    (when null-terminate (push 0 out))
    (coerce (nreverse out) '(vector (unsigned-byte 8)))))

;;; ============================================================
;;; SB-ALIEN — two libc calls, emulated as syscalls
;;; ============================================================
;;;
;;; modus is a static ELF issuing raw syscalls.  It has no libc, no dynamic
;;; linker and no way to take the address of a C function, so sb-alien AS A
;;; FACILITY is not shimmable and this does not pretend to shim it.  What it
;;; does is make the TWO forms glass actually writes work:
;;;
;;;   getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &ucred, &len)  — src/socket.lisp
;;;   ioctl(fd, SIOCOUTQ, &n)                                — src/socket.lisp
;;;
;;; both of which are ordinary syscalls (55 and 16).  EXTERN-ALIEN of a name
;;; this file knows returns a CLOSURE that issues that syscall; ALIEN-FUNCALL
;;; applies it.  EXTERN-ALIEN of any other name SIGNALS at macroexpansion —
;;; loudly, at the point of use, naming the function — rather than returning
;;; something that would fail later somewhere else.
;;;
;;; GLASS ALREADY HANDLES THE SIGNAL.  Both call sites are wrapped in
;;; `(handler-case … (error () nil/0))' and both document the fallback as the
;;; correct answer for a platform without the facility.  So even the unknown-name
;;; path degrades the way glass's author intended.
;;;
;;; THE MEMORY IS PER-CPU AND THE BINDINGS ARE A BUMP.  WITH-ALIEN needs bytes a
;;; syscall can be handed a pointer to; a Lisp object cannot be one, because this
;;; collector copies.  %ALIEN-SCRATCH is 256 bytes at the top of this CPU's
;;; per-CPU block; nesting bumps a cursor inside it and unwinds on the way out.

(defvar *alien-cursor* 0
  "Bytes handed out of this CPU's alien scratch.  PARTIAL: it is one number for
   the process, not one per CPU, so two threads inside WITH-ALIEN at the same
   moment can both advance it — which wastes scratch but cannot alias, because
   the BASE is per-CPU and the cursor only ever grows within a nest.  It is
   restored by the unwind, so a balanced nest returns it to 0.")

(defun %alien-alloc (bytes)
  "BYTES of raw, zeroed, per-CPU scratch.  Signals if the scratch is exhausted
   rather than returning an address inside somebody else's bytes."
  (let ((base (%alien-scratch)))
    (if (zerop base)
        (error "sb-alien: no per-CPU scratch (the thread page is not mapped).")
        (let ((a (+ base *alien-cursor*)))
          (if (> (+ *alien-cursor* bytes) 256)
              (error "sb-alien: WITH-ALIEN nested past 256 bytes of scratch.")
              (progn (setq *alien-cursor* (+ *alien-cursor* bytes))
                     (%ha-zero a (+ a bytes))
                     a))))))

(defun %alien-type-bytes (type)
  "How many bytes a supported alien type occupies.  Signals for a type this
   shim does not implement, rather than guessing 8."
  (cond ((eq type 'sb-alien:int) 4)
        ((eq type 'sb-alien:unsigned-int) 4)
        ((eq type 'sb-alien:short) 2)
        ((eq type 'sb-alien:unsigned-short) 2)
        ((eq type 'sb-alien:unsigned-char) 1)
        ((eq type 'sb-alien:long) 8)
        ((eq type 'sb-alien:unsigned-long) 8)
        ((eq type 'sb-alien:char) 1)
        ((and (consp type) (eq (car type) 'sb-alien:array))
         (* (%alien-type-bytes (cadr type)) (caddr type)))
        (t (error "sb-alien: unsupported type ~S on modus." type))))

(defun %alien-load (a type)
  "The value of the scalar alien TYPE stored at A: INT and LONG sign-extended, as C reads them."
  (cond ((eq type 'sb-alien:int)
         (let ((v (mem-ref a :u32))) (if (>= v #x80000000) (- v #x100000000) v)))
        ((eq type 'sb-alien:unsigned-int) (mem-ref a :u32))
        ((eq type 'sb-alien:long)
         (let ((v (mem-ref a :u64))) (if (>= v #x8000000000000000) (- v #x10000000000000000) v)))
        ((eq type 'sb-alien:unsigned-long) (mem-ref a :u64))
        ((eq type 'sb-alien:char) (let ((v (mem-ref a :u8))) (if (>= v 128) (- v 256) v)))
        ((eq type 'sb-alien:unsigned-char) (mem-ref a :u8))
        ((eq type 'sb-alien:short) (let ((v (mem-ref a :u16))) (if (>= v 32768) (- v 65536) v)))
        ((eq type 'sb-alien:unsigned-short) (mem-ref a :u16))
        (t (error "sb-alien: unsupported scalar type ~S on modus." type))))

(defun %alien-store (a type v)
  (cond ((or (eq type 'sb-alien:int) (eq type 'sb-alien:unsigned-int))
         (setf (mem-ref a :u32) (logand v #xFFFFFFFF)))
        ((or (eq type 'sb-alien:long) (eq type 'sb-alien:unsigned-long))
         (setf (mem-ref a :u64) (logand v #xFFFFFFFFFFFFFFFF)))
        ((or (eq type 'sb-alien:char) (eq type 'sb-alien:unsigned-char))
         (setf (mem-ref a :u8) (logand v #xFF)))
        ((or (eq type 'sb-alien:short) (eq type 'sb-alien:unsigned-short))
         (setf (mem-ref a :u16) (logand v #xFFFF)))
        (t (error "sb-alien: unsupported scalar type ~S on modus." type)))
  v)

(defsetf %alien-load (a type) (v) `(%alien-store ,a ,type ,v))

(defmacro sb-alien:with-alien (bindings &body body)
  "(WITH-ALIEN ((name type [initial]) …) body), with SBCL's meaning: a SCALAR alien
   variable (INT, LONG, …) READS AS ITS VALUE and SETF stores into it, and (ADDR name)
   is the address of its bytes.  An ARRAY variable stands for its address, so DEREF
   with an index is a load from it.

   IT USED TO BIND EVERY NAME TO THE RAW ADDRESS.  That suited this file's own tests,
   which wrote (DEREF n), but SBCL code reads an int variable as plain N -- cl-transport's
   SOCKET-UNSENT-BYTES returns N -- and on modus that N was a pointer: every send queue
   read as ~1.4e14 bytes, so session audio and the microphone judged themselves backed
   up on every send, and a window manager keyed on the backlog would never draw a window."
  (let ((saved (gensym "CUR")) (binds nil) (inits nil) (macros nil) (addrs nil) (arrays nil)
        (rest bindings))
    (loop
      (when (null rest) (return nil))
      (let* ((b (car rest)) (name (car b)) (type (cadr b))
             (scalar (not (and (consp type) (eq (car type) 'sb-alien:array))))
             (a (if scalar (gensym (symbol-name name)) name)))
        (setq binds (cons (list a (list '%alien-alloc (list '%alien-type-bytes (list 'quote type))))
                          binds))
        (if scalar
            (progn
              (setq macros (cons (list name (list '%alien-load a (list 'quote type))) macros))
              (setq addrs (cons (cons name a) addrs)))
            (setq arrays (cons (cons name (cadr type)) arrays)))
        (when (cddr b)
          (setq inits (cons (if scalar
                                (list '%alien-store a (list 'quote type) (caddr b))
                                (list 'setf (list 'mem-ref a :u32) (caddr b)))
                            inits))))
      (setq rest (cdr rest)))
    `(let ((,saved *alien-cursor*))
       (unwind-protect
            (let* ,(reverse binds)
              ,@(reverse inits)
              (macrolet ((sb-alien:addr (place)
                           (let ((hit (assoc place ',addrs)))
                             (if hit (cdr hit) place)))
                         ;; DEREF of an array bound HERE knows its element type: an
                         ;; (ARRAY UNSIGNED-SHORT 4) is read and SETF'd 2 bytes at a
                         ;; time (struct winsize).  Anything else is the 32-bit DEREF.
                         (sb-alien:deref (place &optional (index 0))
                           (let ((hit (assoc place ',arrays)))
                             (if hit
                                 (list '%alien-load
                                       (list '+ place (list '* index (%alien-type-bytes (cdr hit))))
                                       (list 'quote (cdr hit)))
                                 (list '%alien-deref32 place index)))))
                (symbol-macrolet ,(reverse macros)
                  ,@body)))
         (setq *alien-cursor* ,saved)))))

(defmacro sb-alien:addr (place) place)
(defmacro sb-alien:cast (thing type) (declare (ignore type)) thing)

(defun %alien-deref32 (address index) (mem-ref (+ address (* index 4)) :u32))
(defun %alien-set-deref32 (address index v)
  (setf (mem-ref (+ address (* index 4)) :u32) (logand v #xFFFFFFFF))
  v)
(defsetf %alien-deref32 (address index) (v) `(%alien-set-deref32 ,address ,index ,v))
;;; Inside WITH-ALIEN, SETF reaches the local DEREF macro (which knows the element
;;; width) and not this: a local macro shadows a global setf expander.  modus's
;;; SETF did not know that until mvm/compiler.lisp's *MACROLET-NAMES*, and an
;;; (ARRAY UNSIGNED-SHORT 4)'s element 1 was stored 32 bits wide at byte 4.
(defsetf sb-alien:deref (address &optional (index 0)) (v) `(%alien-set-deref32 ,address ,index ,v))

(defun sb-alien:deref (address &optional (index 0))
  "Read the INDEXth 32-bit int at ADDRESS.  PARTIAL: this shim's WITH-ALIEN only
   ever hands out INT and (ARRAY INT n), the two shapes glass uses, so DEREF is
   a 32-bit load.  A wider alien type would need the width carried alongside the
   address, which is a real alien-type representation and is not this."
  (mem-ref (+ address (* index 4)) :u32))

(defmacro sb-alien:extern-alien (name type)
  "A callable standing for the C function NAME.  Only names modus can issue as a
   syscall are known; anything else signals AT MACROEXPANSION, naming what was
   asked for.  Note this is the OPPOSITE of ignoring it: an unknown extern that
   returned a dummy would fail somewhere else entirely."
  (declare (ignore type))
  (cond
    ((equal name "getsockopt")
     ;; getsockopt(fd, level, optname, optval, optlen).  The only optname glass
     ;; asks for is SO_PEERCRED, whose answer is three ints; %SBS-PEERCRED reads
     ;; them from AOT code and this deposits them where the caller's DEREF will
     ;; look.  A different optname gets the generic 4-byte %SBS-GETOPT.
     '(lambda (fd level optname optval optlen)
       optlen
       (if (and (= level 1) (= optname 17))
           (let ((pid (%sbs-peercred fd 0)))
             (if (< pid 0)
                 -1
                 (progn (setf (mem-ref optval :u32) pid)
                        (setf (mem-ref (+ optval 4) :u32) (%sbs-peercred fd 1))
                        (setf (mem-ref (+ optval 8) :u32) (%sbs-peercred fd 2))
                        0)))
           (let ((v (%sbs-getopt fd level optname)))
             (if (< v 0) -1 (progn (setf (mem-ref optval :u32) v) 0))))))
    ((equal name "ioctl")
     '(lambda (fd request argp)
       (let ((v (%sbs-ioctl-int fd request)))
         (if (< v 0) -1 (progn (setf (mem-ref argp :u32) v) 0)))))
    ;; AN UNKNOWN NAME SIGNALS WHEN IT IS CALLED, NOT WHEN IT IS EXPANDED.
    ;; The first version signalled at macroexpansion, which is louder and is
    ;; WRONG: it makes a whole file unloadable because of a form in a branch
    ;; that never runs, and glass wraps both of its extern-alien call sites in
    ;; a handler-case that a compile-time error cannot reach.  Expanding to a
    ;; function that signals keeps the error at the call site, where the
    ;; caller\'s handler can see it and take the documented fallback.
    (t `(lambda (&rest args)
          args
          (error "sb-alien:extern-alien ~S: modus has no libc and no dynamic ~
                  linking.  Only getsockopt and ioctl are emulated as syscalls."
                 ,name)))))

(defmacro sb-alien:alien-funcall (fn &rest args) `(funcall ,fn ,@args))

;;; ============================================================
;;; SB-SYS — the fd behind a stream
;;; ============================================================
;;;
;;; SB-SYS:FD-STREAM MUST BE A TYPE AND NOT A CLASS.  glass asks
;;; `(typecase thing … (sb-sys:fd-stream (sb-sys:fd-stream-fd thing)))' about
;;; streams modus made, which are not CLOS instances and never will be, so a
;;; DEFCLASS of that name would answer NIL for every stream in the image.  A
;;; DEFTYPE over a predicate answers about the object that is actually there.

(defun sb-sys::%fd-stream-p (x)
  (if (streamp x) (if (= (%stream-type x) 9) (>= (%fs-fd x) 0) nil) nil))

(deftype sb-sys:fd-stream () '(satisfies sb-sys::%fd-stream-p))

(defun sb-sys:fd-stream-p (x) (sb-sys::%fd-stream-p x))
(defun sb-sys:fd-stream-fd (stream) (%fs-fd stream))

(defun sb-sys:wait-until-fd-usable (fd direction &optional timeout serve-events)
  "Wait until FD is ready for DIRECTION (:input or :output), at most TIMEOUT
   seconds (NIL: no limit).  T when ready, NIL on timeout.  Both are poll(2): POLLIN, or
   POLLOUT for :output.  (Output used to be answered T at once, so a caller asking whether a
   full socket would take more, as non-blocking writers do, was told yes and then blocked.)
   SERVE-EVENTS is accepted and ignored -- there is no serve-event loop."
  serve-events
  (let ((ms (if timeout (max 0 (round (* timeout 1000))) -1)))
    (if (eq direction :output)
        (if (fboundp '%sbs-wait-writable)
            (> (funcall '%sbs-wait-writable fd ms) 0)
            t)
        (> (%sbs-poll-in fd ms) 0))))

(defun sb-sys:make-fd-stream (fd &key input output (element-type 'character)
                                      buffering external-format timeout name)
  "A stream over an existing descriptor.  :EXTERNAL-FORMAT is UTF-8 (the default)
   or :LATIN-1 (a byte per character).  :BUFFERING, :TIMEOUT and :NAME are
   accepted and ignored — modus's fd streams are always buffered, never time out
   and are not named."
  buffering timeout name
  (%make-file-stream-full fd
                          (cond ((and input (not output)) 0)
                                ((and output (not input)) 1)
                                (t 2))
                          element-type
                          external-format))

(defmacro sb-sys:with-pinned-objects (objects &body body)
  "PARTIAL AND HONEST: modus's collector COPIES, and there is no pinning
   primitive reachable from Lisp, so this DOES NOT PIN.  It is a PROGN.  It is
   provided because portable code wraps address-taking in it, and the code that
   would then take an address goes through sb-alien, which on modus never hands
   out the address of a Lisp object in the first place — so nothing here can
   observe the difference.  Do not use it to justify taking one."
  (declare (ignore objects))
  `(progn ,@body))

;;; ============================================================
;;; SB-POSIX
;;; ============================================================
;;;
;;; A stat buffer is 144 bytes on x86-64.  The fields this reads, by offset:
;;;   +0x00 st_dev  +0x08 st_ino  +0x10 st_nlink  +0x18 st_mode (u32)
;;;   +0x1C st_uid (u32)  +0x20 st_gid (u32)  +0x30 st_size

(defclass sb-posix::stat-result ()
  ((mode :initarg :mode :accessor sb-posix:stat-mode)
   (uid  :initarg :uid  :accessor sb-posix:stat-uid)
   (gid  :initarg :gid  :accessor sb-posix:stat-gid)
   (ino  :initarg :ino  :accessor sb-posix:stat-ino)
   (size :initarg :size :accessor sb-posix:stat-size)
   (mtime :initarg :mtime :accessor sb-posix:stat-mtime)
   (ctime :initarg :ctime :accessor sb-posix:stat-ctime)
   (atime :initarg :atime :accessor sb-posix:stat-atime)
   (dev :initarg :dev :accessor sb-posix:stat-dev)
   (nlink :initarg :nlink :accessor sb-posix:stat-nlink)))

(define-condition sb-posix:syscall-error (error)
  ((errno :initarg :errno :initform 0 :reader sb-posix::syscall-errno)))

(defun %sb-stat-result (field)
  "A STAT-RESULT from FIELD, a function of a field number (%SBS-STAT-WORD's) that
   answers that field or -errno; SYSCALL-ERROR if the first read fails."
  (let ((mode (funcall field 0)))
    (if (< mode 0)
        (error 'sb-posix:syscall-error :errno (- 0 mode))
        (make-instance 'sb-posix::stat-result
                       :mode mode :uid (funcall field 1) :gid (funcall field 2)
                       :ino (funcall field 3) :size (funcall field 4)
                       :mtime (funcall field 5) :ctime (funcall field 6)
                       :atime (funcall field 7) :dev (funcall field 8)
                       :nlink (funcall field 9)))))

(defun %sb-path-string (pathname) (if (stringp pathname) pathname (namestring pathname)))

(defun sb-posix:stat (pathname)
  "stat(2).  Signals SB-POSIX:SYSCALL-ERROR on failure, as SBCL\'s does; a
   caller distinguishes `no such file\' from `a file with mode 0\' by catching,
   not by comparing to NIL.  The syscall is issued from AOT code — see THE
   SYSCALL FLOOR in net/hosted-sockets-post.lisp.  PARTIAL: mode, uid, gid,
   ino, size, the three times (seconds), dev and nlink are read out of the
   buffer; the rest are there and not exposed."
  (let ((path (%sb-path-string pathname)))
    (%sb-stat-result (lambda (which) (%sbs-stat-field path which)))))

(defun sb-posix:lstat (pathname)
  "lstat(2): STAT of the link itself, not what it points to."
  (let ((path (%sb-path-string pathname)))
    (%sb-stat-result (lambda (which) (%sbs-stat-field path which 6)))))

(defun sb-posix:fstat (fd)
  "fstat(2) on a raw descriptor (or a stream with one)."
  (let ((fd (if (integerp fd) fd (sb-sys:fd-stream-fd fd))))
    (%sb-stat-result (lambda (which) (%sbs-fstat-field fd which)))))

(defun sb-posix:s-isdir  (mode) (= (logand mode #xF000) #x4000))
(defun sb-posix:s-issock (mode) (= (logand mode #xF000) #xC000))
(defun sb-posix:s-isreg  (mode) (= (logand mode #xF000) #x8000))
(defun sb-posix:s-islnk  (mode) (= (logand mode #xF000) #xA000))

(defun sb-posix:chmod (pathname mode)
  "chmod(2)."
  (let ((r (%sbs-chmod (if (stringp pathname) pathname (namestring pathname))
                       mode)))
    (if (< r 0) (error 'sb-posix:syscall-error :errno (- 0 r)) 0)))

(defun sb-posix:unlink (pathname)
  "unlink(2)."
  (let ((r (%sbs-unlink (if (stringp pathname) pathname (namestring pathname)))))
    (if (< r 0) (error 'sb-posix:syscall-error :errno (- 0 r)) 0)))

(defun sb-posix:rename (oldpath newpath)
  "rename(2), through the image's own %SYS-RENAME (RENAME-FILE's floor), so the
   per-arch syscall number lives in one place.  cl-consensus's mempool and block
   store write a temporary file and rename it over the real one."
  (flet ((s (p) (if (stringp p) p (namestring p))))
    (let ((r (%sys-rename (s oldpath) (s newpath))))
      (if (and (integerp r) (< r 0)) (error 'sb-posix:syscall-error :errno (- 0 r)) 0))))

(defun sb-posix:ftruncate (fd length)
  "ftruncate(2) on a raw descriptor, through net/hosted-storage.lisp's
   %SYS-FTRUNCATE."
  (let ((r (%sys-ftruncate fd length)))
    (if (and (integerp r) (< r 0)) (error 'sb-posix:syscall-error :errno (- 0 r)) 0)))

(defun sb-posix:getuid () (%sbs-getuid))
(defun sb-posix:getpid () (%sbs-getpid))
(defconstant sb-posix:enoent 2)
;;; ---- termios, and ioctl on a pointer ---------------------------------------------
;;;
;;; TCGETS / TCSETS{,W,F} (#x5401..#x5404) on the kernel's struct termios: four
;;; u32 flag words (iflag oflag cflag lflag), c_line, then 19 control characters
;;; -- 36 bytes, x86-64 Linux.  A TERMIOS is that, as Lisp values; the ioctls are
;;; AOT (net/hosted-process.lisp, %PROC-IOCTL-BUF), as every syscall here must be.

(defclass sb-posix:termios ()
  ((iflag :initarg :iflag :initform 0 :accessor sb-posix:termios-iflag)
   (oflag :initarg :oflag :initform 0 :accessor sb-posix:termios-oflag)
   (cflag :initarg :cflag :initform 0 :accessor sb-posix:termios-cflag)
   (lflag :initarg :lflag :initform 0 :accessor sb-posix:termios-lflag)
   (line :initarg :line :initform 0 :accessor %termios-line)
   (cc :initarg :cc :initform (make-array 19 :initial-element 0) :accessor sb-posix:termios-cc)))

(defconstant sb-posix:tcsanow 0)
(defconstant sb-posix:tcsadrain 1)
(defconstant sb-posix:tcsaflush 2)
(defconstant sb-posix:isig #o1)
(defconstant sb-posix:icanon #o2)
(defconstant sb-posix:echo #o10)
(defconstant sb-posix:echoe #o20)
(defconstant sb-posix:iexten #o100000)
(defconstant sb-posix:icrnl #o400)
(defconstant sb-posix:opost #o1)
(defconstant sb-posix:onlcr #o4)
(defconstant sb-posix:vintr 0)
(defconstant sb-posix:veof 4)
(defconstant sb-posix:vtime 5)
(defconstant sb-posix:vmin 6)

(defun %posix-fd (fd)
  (cond ((integerp fd) fd)
        ((streamp fd) (sb-sys:fd-stream-fd fd))
        (t (error "sb-posix: ~S is not a file descriptor" fd))))

(defun %termios-u32 (b i)
  (+ (aref b i) (* 256 (aref b (+ i 1))) (* 65536 (aref b (+ i 2))) (* 16777216 (aref b (+ i 3)))))

(defun sb-posix:tcgetattr (fd)
  "tcgetattr(3): FD's terminal settings as a TERMIOS.  Signals SYSCALL-ERROR (ENOTTY
   for something that is not a terminal), as SBCL's does."
  (unless (fboundp '%proc-ioctl-buf)
    (error "sb-posix:tcgetattr: this modus image has no terminal layer (hosted x86-64 only)."))
  (let* ((r (%proc-ioctl-buf (%posix-fd fd) #x5401 36 nil))
         (b (cdr r)))
    (when (< (car r) 0) (error 'sb-posix:syscall-error :errno (- 0 (car r))))
    (let ((cc (make-array 19)))
      (dotimes (i 19) (setf (aref cc i) (aref b (+ 17 i))))
      (make-instance 'sb-posix:termios
                     :iflag (%termios-u32 b 0) :oflag (%termios-u32 b 4)
                     :cflag (%termios-u32 b 8) :lflag (%termios-u32 b 12)
                     :line (aref b 16) :cc cc))))

(defun sb-posix:tcsetattr (fd actions termios)
  "tcsetattr(3): ACTIONS is TCSANOW, TCSADRAIN or TCSAFLUSH."
  (let ((b (make-array 36 :element-type '(unsigned-byte 8) :initial-element 0)))
    (flet ((put (i v) (dotimes (k 4) (setf (aref b (+ i k)) (logand (ash v (* -8 k)) 255)))))
      (put 0 (sb-posix:termios-iflag termios)) (put 4 (sb-posix:termios-oflag termios))
      (put 8 (sb-posix:termios-cflag termios)) (put 12 (sb-posix:termios-lflag termios))
      (setf (aref b 16) (%termios-line termios))
      (dotimes (i 19) (setf (aref b (+ 17 i)) (logand (aref (sb-posix:termios-cc termios) i) 255))))
    (let ((r (car (%proc-ioctl-buf (%posix-fd fd) (+ #x5402 (case actions (1 1) (2 2) (t 0))) 36 b))))
      (if (< r 0) (error 'sb-posix:syscall-error :errno (- 0 r)) 0))))

(defun sb-posix::ioctl-with-pointer-arg (fd request pointer)
  "ioctl(2) with a pointer argument: an address SB-ALIEN handed out (WITH-ALIEN, ADDR).
   SBCL's own non-variadic entry point, which code reaches for because ioctl is variadic
   (see glass's term-pty.lisp)."
  (let ((r (%proc-ioctl-addr (%posix-fd fd) request pointer)))
    (if (< r 0) (error 'sb-posix:syscall-error :errno (- 0 r)) r)))

;;; ============================================================
;;; SB-EXT additions
;;; ============================================================
;;;
;;; Defined INTO modus's existing SB-EXT rather than into a new package of that
;;; name; see the note above the defpackage forms.

(defvar sb-ext:*exit-hooks* nil
  "PARTIAL: the list exists and can be pushed onto, and NOTHING RUNS IT.  modus
   has no exit-hook mechanism.  glass's only use (src/socket.lisp:467-477,
   unlinking UNIX socket files) is documented there as a courtesy rather than
   the mechanism, so a hook that never runs loses a courtesy — but a caller that
   believes cleanup happened should read this line.")

;;; SB-EXT:WITH-TIMEOUT -- PARTIAL.  SBCL interrupts the body with a timer
;;; signal.  modus has no timer interrupt, so this cannot stop a body that never
;;; returns.  It runs BODY and, if it took longer than SECONDS, signals
;;; SB-EXT:TIMEOUT once it does return.  It catches "too slow", not "infinite":
;;; a real hang still needs an outer limit (the caller's process timeout).
;;; Without it at all, every call was an UNDEFINED-FUNCTION, which a
;;; handler-case catching SERIOUS-CONDITION silently counts as an outcome
;;; (cl-consensus's fuzz gate counted every parse as "rejected" and passed).
(define-condition sb-ext:timeout (serious-condition)
  ((seconds :initarg :seconds :initform nil :reader %timeout-seconds))
  (:report (lambda (c s) (format s "Timeout occurred~@[ after ~a seconds~]."
                                 (%timeout-seconds c)))))

(defmacro sb-ext:with-timeout (seconds &body body)
  (let ((lim (gensym "LIM")) (t0 (gensym "T0")))
    `(let ((,lim ,seconds) (,t0 (get-internal-real-time)))
       (multiple-value-prog1 (progn ,@body)
         (when (and ,lim (> (- (get-internal-real-time) ,t0)
                            (* ,lim internal-time-units-per-second)))
           (error 'sb-ext:timeout :seconds ,lim))))))

(defvar sb-posix::*environment-changes* nil
  "What SB-POSIX:SETENV and UNSETENV have changed since boot, newest first:
   (NAME . VALUE), VALUE NIL for an unset.  POSIX-GETENV answers from here
   before the environment modus booted with.")

(defun sb-ext:posix-getenv (name)
  "The environment variable NAME, or NIL.  modus reads its environment through
   %CLI-GETENV; this is the SBCL spelling of the same question.  A change made
   by SB-POSIX:SETENV or UNSETENV is answered first."
  (let ((c (assoc name sb-posix::*environment-changes* :test #'string=)))
    (if c (cdr c) (%cli-getenv name))))

(defun sb-posix:getenv (name)
  "getenv(3): NAME's value as a string, or NIL -- what SB-EXT:POSIX-GETENV answers, so a change
   made by SB-POSIX:SETENV / UNSETENV is seen.  It was missing: (sb-posix:getenv \"HOME\") was an
   UNDEFINED-FUNCTION while SETENV worked."
  (sb-ext:posix-getenv name))

(defun sb-posix:setenv (name value overwrite)
  "setenv(3): NAME is VALUE from now on, unless NAME is set and OVERWRITE is 0.
   Returns 0.  PARTIAL: the change is this image's -- POSIX-GETENV sees it;
   the process's own environ block, which %CLI-GETENV reads, does not, nor
   does a child process.  A NAME that is empty or
   holds #\\= is refused with EINVAL (22), as setenv(3) refuses it."
  (when (or (zerop (length name)) (find #\= name))
    (error 'sb-posix:syscall-error :errno 22))
  (when (or (not (eql overwrite 0)) (null (sb-ext:posix-getenv name)))
    (setq sb-posix::*environment-changes*
          (acons (copy-seq name) (copy-seq value)
                 (remove name sb-posix::*environment-changes*
                         :key #'car :test #'string=))))
  0)

(defun sb-posix:unsetenv (name)
  "unsetenv(3): NAME is unset from now on.  Returns 0.  PARTIAL as SETENV is."
  (when (or (zerop (length name)) (find #\= name))
    (error 'sb-posix:syscall-error :errno 22))
  (setq sb-posix::*environment-changes*
        (acons (copy-seq name) nil
               (remove name sb-posix::*environment-changes* :key #'car :test #'string=)))
  0)

(defvar sb-ext:*invoke-debugger-hook* nil
  "Run by INVOKE-DEBUGGER ahead of *DEBUGGER-HOOK*, and by BREAK (which binds
   *DEBUGGER-HOOK* to NIL), with this bound to NIL while it runs -- as SBCL does.
   PARTIAL: an error nobody handles does not reach it; modus\'s toplevel has its own path.")

(defun sb-ext:exit (&key (code 0) abort timeout)
  "exit_group(2).  :ABORT and :TIMEOUT are accepted and ignored — modus has no
   other threads to unwind or wait for at exit, and never runs *EXIT-HOOKS*
   (see below), so the two spellings do the same thing.  The standard streams
   are flushed first, as SBCL's unwind does (not on :ABORT): output still
   buffered at exit_group(2) is lost."
  timeout
  (unless abort
    (ignore-errors (finish-output *standard-output*))
    (ignore-errors (finish-output *error-output*)))
  (%cli-exit code))

(defun sb-ext:quit (&key (unix-status 0) recklessly-p)
  "The pre-1.0.57 spelling of EXIT."
  (unless recklessly-p
    (ignore-errors (finish-output *standard-output*))
    (ignore-errors (finish-output *error-output*)))
  (%cli-exit unix-status))

;;; SB-EXT:GET-BYTES-CONSED -- bytes allocated since boot.  The hosted x86-64
;;; collector keeps the count of every finished cycle in one word
;;; (translate-x64.lisp +X64-BYTES-CONSED-ADDR+, #x10000D38, stored <<1 so the
;;; :U64 read is the number); the cycle in progress is the active region's
;;; allocation pointer above its from-space start (region block +0, stored raw,
;;; so its :U64 read is half the address).  PARTIAL: another thread's region
;;; contributes what its finished collections consed, not its current cycle.
;;; Elsewhere the collector keeps no such word, and this SIGNALS rather than
;;; answering 0: a "nothing was allocated" reading passes every allocation
;;; bound a test asserts.
(defun sb-ext:get-bytes-consed ()
  (unless (and (member :x86-64 *features*) (member :linux *features*))
    (error "sb-ext:get-bytes-consed: this modus image does not count allocation ~
            (hosted x86-64 Linux only)."))
  (+ (mem-ref #x10000D38 :u64)
     (- (get-alloc-ptr) (* 2 (mem-ref (%gc-region) :u64)))))

;;; SB-EXT:WORD -- the machine word as an unsigned integer type.
(deftype sb-ext:word () '(unsigned-byte 64))

;;; SB-EXT:ATOMIC-INCF / ATOMIC-DECF -- add to PLACE as one indivisible step and
;;; return the OLD value, as SBCL does, for any SETF-able place (SBCL allows a
;;; struct slot of type WORD, an AREF of a WORD vector, CAR / CDR).  The step
;;; runs under net/cooperative-atomics.lisp's process-wide atomics lock when
;;; threads are live (the same lock %ATOMIC-INCF takes), else plainly.
;;; PARTIAL: no modular wraparound -- SBCL wraps a WORD place at 2^64 and a
;;; fixnum one at the fixnum range; here the sum is exact.  Atomic only against
;;; other ATOMIC-INCF / ATOMIC-DECF of the place, not against a plain SETF of
;;; it (no compare-exchange instruction; see that file).  COMPARE-AND-SWAP is
;;; deliberately NOT provided, for the reason that file gives.
(defmacro %sb-atomic-add (place delta)
  (let ((d (gensym "D")) (old (gensym "OLD")))
    `(let ((,d ,delta) (,old nil))
       (if (= (%rt-threads-live-p) 0)
           (progn (setq ,old ,place) (setf ,place (+ ,old ,d)))
           (progn
             (%atomics-acquire)
             (unwind-protect (progn (setq ,old ,place) (setf ,place (+ ,old ,d)))
               (%atomics-release))))
       ,old)))
(defmacro sb-ext:atomic-incf (place &optional (diff 1)) `(%sb-atomic-add ,place ,diff))
(defmacro sb-ext:atomic-decf (place &optional (diff 1)) `(%sb-atomic-add ,place (- ,diff)))

(defun sb-ext:gc (&rest options)
  "Force one collection of THIS thread\'s active region.  :FULL and :GEN are
   accepted and ignored: modus\'s collector is a single-generation copier per
   region, so there is no less-than-full collection to ask for."
  options
  (%gc-collect-here)
  nil)

;;; ---- floats as bits (SB-KERNEL), SBCL's spellings ------------------------------------------
;;;
;;; modus boxes every float with an IEEE-64 payload (a single-float is rounded to single
;;; precision but stored wide), so these go through the prelude's converters: %BITS->SINGLE and
;;; %SINGLE->BITS for the 32-bit pattern, %FLOAT-HI32/LO32 for a double's halves.  Signedness is
;;; SBCL's: SINGLE-FLOAT-BITS and DOUBLE-FLOAT-HIGH-BITS are signed 32-bit, the low half unsigned.

(defun %sb-signed32 (u) (if (logbitp 31 u) (- u 4294967296) u))

;;; The name a function reports (backtraces, documentation tools, test
;;; frameworks ask for it): mvm/cl-eval.lisp %FUNCTION-NAME.
(defun sb-kernel:%fun-name (f) (%function-name f))

(defun sb-kernel:make-single-float (bits)
  "The single-float whose IEEE-32 pattern is BITS (a signed or unsigned 32-bit integer)."
  (%bits->single (logand bits 4294967295)))

(defun sb-kernel:single-float-bits (f)
  "F's IEEE-32 pattern as a signed 32-bit integer."
  (%sb-signed32 (%single->bits f)))

(defun sb-kernel:make-double-float (hi lo)
  "The double-float with IEEE-64 high half HI (signed 32-bit) and low half LO (unsigned)."
  (%make-typed-float hi lo 'double-float))

(defun sb-kernel:double-float-high-bits (f)
  (%sb-signed32 (%float-hi32 (if (typep f 'double-float) f (float f 1d0)))))

(defun sb-kernel:double-float-low-bits (f)
  (%float-lo32 (if (typep f 'double-float) f (float f 1d0))))

(defvar sb-ext:double-float-positive-infinity (%make-typed-float #x7FF00000 0 'double-float))
(defvar sb-ext:double-float-negative-infinity (%make-typed-float #xFFF00000 0 'double-float))
(defvar sb-ext:single-float-positive-infinity (%make-typed-float #x7FF00000 0 'single-float))
(defvar sb-ext:single-float-negative-infinity (%make-typed-float #xFFF00000 0 'single-float))

;;; SBCL's FP mode plist, the part modus has: :ROUNDING-MODE (MXCSR.RC / FPCR.RMode,
;;; %SET-FP-ROUNDING-MODE).  Traps are always masked here (see WITH-FLOAT-TRAPS-MASKED),
;;; so :TRAPS reads () and setting it is ignored, as are the other keys.
(defparameter *%sb-rounding-modes* '(:nearest :negative-infinity :positive-infinity :zero))

(defun sb-int:get-floating-point-modes ()
  (let ((m (%set-fp-rounding-mode 0)))
    (%set-fp-rounding-mode m)
    (list :traps nil :rounding-mode (nth m *%sb-rounding-modes*)
          :current-exceptions nil :accrued-exceptions nil :fast-mode nil)))

(defun sb-int:set-floating-point-modes (&key (rounding-mode nil rp) &allow-other-keys)
  (when rp
    (let ((m (position rounding-mode *%sb-rounding-modes*)))
      (unless m (error "unknown rounding mode ~s" rounding-mode))
      (%set-fp-rounding-mode m)))
  (values))

(defmacro sb-int:with-float-traps-masked ((&rest traps) &body body)
  "BODY.  modus runs with every IEEE exception masked (MXCSR is never unmasked), so an overflow
   or a 0/0 already yields the infinity or NaN that masking asks for; TRAPS is accepted and
   ignored."
  (declare (ignore traps))
  `(progn ,@body))

(defun sb-ext:seed-random-state (&optional state)
  "A random state seeded by STATE: an integer seeds it, T or NIL gives a fresh one, a random
   state is copied.  modus's random state is (7770005 seed): see RANDOM-STATE-P."
  (cond ((integerp state) (list (%marker :random-state) (logand state #x3FFFFFFF)))
        ((or (null state) (eq state t)) (make-random-state t))
        (t (make-random-state state))))

(defun sb-ext:spin-loop-hint ()
  "A spin-wait's courtesy to the CPU (PAUSE on x86).  Nothing here: correctness never rests on it."
  nil)

;;; ---- RUN-PROGRAM ---------------------------------------------------------------
;;;
;;; SBCL's process interface over net/hosted-process.lisp's fork/exec (hosted
;;; x86-64; an image without it signals, saying so).  What is here:
;;;   PROGRAM        a path; with :SEARCH T, looked up on $PATH as execvp does
;;;   ARGS           strings (argv[0] is PROGRAM, as SBCL makes it)
;;;   :WAIT          T (default): return when it has exited; NIL: at once
;;;   :PTY T         a new pseudo-terminal: the child is a session leader with
;;;                  the slave as controlling terminal and as fds 0-2;
;;;                  PROCESS-PTY is an I/O fd-stream on the master
;;;   :INPUT :OUTPUT :ERROR
;;;                  NIL (/dev/null), T (inherit this process's), :STREAM (a
;;;                  pipe: PROCESS-INPUT / -OUTPUT / -ERROR), a pathname or
;;;                  string (a file; :IF-OUTPUT-EXISTS :APPEND appends);
;;;                  :ERROR :OUTPUT joins stderr to stdout.  Under :PTY,
;;;                  anything left NIL is the pty, as on SBCL.
;;;   :ENVIRONMENT   a list of "NAME=value" (default: this process's)
;;;   :DIRECTORY     the child's working directory
;;;   :EXTERNAL-FORMAT  :LATIN-1 / :UTF-8 for the streams made here
;;;                  A Lisp STREAM (with :WAIT T): its contents are the child's
;;;                  stdin, or the child's output is copied into it -- through a
;;;                  temporary file, so a child filling stdout and stderr at once
;;;                  cannot deadlock against a reader of one of them.
;;; PARTIAL: :PTY as a stream, a Lisp stream with :WAIT NIL (SBCL copies those in
;;; the background), :STATUS-HOOK and :PRESERVE-FDS signal rather than being dropped.  There is
;;; no SIGCHLD handler: a child's status is collected when asked for
;;; (PROCESS-ALIVE-P, -STATUS, -EXIT-CODE, -WAIT), and a child nobody asks about
;;; stays a zombie until then.  Not a registry the asking could be automatic
;;; from: only the thread that started a child may wait for it, and on modus a
;;; thread cannot keep its own objects anywhere global.

;;; The accessors are %PROCESS-*, and SBCL's names are functions over them: a
;;; :CONC-NAME of SB-EXT::PROCESS- would make the accessor and the exported
;;; function one symbol, and the first draft's (defun sb-ext:process-pid (p)
;;; (sb-ext::process-pid p)) was a function calling itself.
(defstruct (sb-ext::%process (:constructor %make-process) (:predicate sb-ext:process-p)
                             (:conc-name %process-))
  pid pty input output error (status :running) exit-code)

(defun %sb-proc-poll (proc hang)
  "Collect PROC's exit if it has exited (or, with HANG, when it does)."
  (when (eq (%process-status proc) :running)
    (let ((code (%proc-wait (%process-pid proc) hang)))
      (when code
        (setf (%process-exit-code proc) (if (>= code 128) (- code 128) code)
              (%process-status proc) (cond ((< code 0) :exited)
                                                  ((>= code 128) :signaled)
                                                  (t :exited))))))
  proc)

(defun %sb-fd-stream (fd dir external-format)
  (sb-sys:make-fd-stream fd :input (member dir '(:input :io)) :output (member dir '(:output :io))
                            :external-format (or external-format :default)))

(defun %sb-copy-stream (from to)
  "Every character of FROM, to TO."
  (let ((buf (make-string 4096)))
    (loop (let ((n (read-sequence buf from)))
            (when (zerop n) (return))
            (write-string buf to :end n)))))

(defun %sb-temp-path (dir)
  (format nil "/tmp/modus-run-program-~D-~D-~(~A~)" (sb-posix:getpid) (random 1000000000) dir))

(defun sb-ext:run-program (program args &key (wait t) pty input output (error nil error-given)
                                        environment directory search external-format
                                        (if-input-does-not-exist :error)
                                        (if-output-exists :supersede)
                                        (if-error-exists :supersede)
                                        status-hook preserve-fds
                                        &allow-other-keys)
  if-input-does-not-exist
  (unless (fboundp '%proc-spawn-2)
    (error "sb-ext:run-program: this modus image has no process layer (only the hosted ~
            x86-64 image starts programs)."))
  (when (or status-hook preserve-fds (and pty (not (eq pty t))))
    (error "sb-ext:run-program: :STATUS-HOOK, :PRESERVE-FDS and a stream :PTY are not ~
            implemented on modus."))
  (let* ((program (namestring program))
         (path (if search (%proc-find-program program) program))
         (args (mapcar (lambda (a) (if (stringp a) a (princ-to-string a))) args))
         (closes '()) (keep '()) (master nil) (tty nil)
         (temps '()) (copies '())     ; temporary files; (path . stream) to copy out after
         (in -1) (out -1) (err -1) (in-s nil) (out-s nil) (err-s nil))
    (unless path (error "sb-ext:run-program: ~S not found on PATH" program))
    (labels ((fail (fmt &rest a) (dolist (fd closes) (%proc-close fd))
               (dolist (fd keep) (%proc-close fd))
               (dolist (f temps) (ignore-errors (delete-file f)))
               (apply (function error) fmt a))
             (open-fd (spec mode)
               (let ((fd (%proc-open (namestring spec) mode)))
                 (when (< fd 0) (fail "sb-ext:run-program: cannot open ~A (errno ~D)" spec (- fd)))
                 (push fd closes) fd))
             (child-fd (spec dir exists)
               ;; (values fd-for-the-child parent-end-of-a-pipe-or-NIL)
               (cond ((eq spec t) (values -1 nil))
                     ((null spec) (if master (values -1 nil)
                                      (values (open-fd "/dev/null" (if (eq dir :input) :input :supersede)) nil)))
                     ((eq spec :stream)
                      (let ((pp (%proc-pipe)))
                        (unless pp (fail "sb-ext:run-program: pipe failed"))
                        (if (eq dir :input)
                            (progn (push (car pp) closes) (push (cdr pp) keep) (values (car pp) (cdr pp)))
                            (progn (push (cdr pp) closes) (push (car pp) keep) (values (cdr pp) (car pp))))))
                     ((or (stringp spec) (pathnamep spec))
                      (values (open-fd spec (cond ((eq dir :input) :input)
                                                  ((eq exists :append) :append)
                                                  (t :supersede)))
                              nil))
                     ((streamp spec)
                      (unless wait
                        (fail "sb-ext:run-program: a Lisp stream as ~(~A~) needs :WAIT T on modus" dir))
                      (let ((path (%sb-temp-path dir)))
                        (push path temps)
                        (if (eq dir :input)
                            (with-open-file (f path :direction :output :if-exists :supersede
                                                    :external-format (or external-format :default))
                              (%sb-copy-stream spec f))
                            (push (cons path spec) copies))
                        (values (open-fd path (if (eq dir :input) :input :supersede)) nil)))
                     (t (fail "sb-ext:run-program: ~S as ~(~A~) is not implemented on modus" spec dir)))))
      (when pty
        (let ((pt (%proc-openpt)))
          (unless (consp pt) (fail "sb-ext:run-program: no pseudo-terminal (errno ~D)" (- pt)))
          (setq master (car pt) tty (format nil "/dev/pts/~D" (cdr pt)))
          (push master keep)))
      (multiple-value-bind (fd pe) (child-fd input :input nil)
        (setq in fd) (when pe (setq in-s (%sb-fd-stream pe :output external-format))))
      (multiple-value-bind (fd pe) (child-fd output :output if-output-exists)
        (setq out fd) (when pe (setq out-s (%sb-fd-stream pe :input external-format))))
      (if (and error-given (eq error :output))
          (setq err (if (>= out 0) out 1))
          (multiple-value-bind (fd pe) (child-fd error :error if-error-exists)
            (setq err fd) (when pe (setq err-s (%sb-fd-stream pe :input external-format)))))
      (let ((pid (%proc-spawn-2 path (cons program args) environment
                                (and directory (namestring directory)) in out err tty)))
        ;; The child holds its own copies now; ours would keep pipes open.
        (dolist (fd closes) (%proc-close fd))
        (when (< pid 0)
          (dolist (fd keep) (%proc-close fd))
          (dolist (f temps) (ignore-errors (delete-file f)))
          (error "sb-ext:run-program: fork failed (errno ~D)" (- pid)))
        (let ((proc (%make-process :pid pid :input in-s :output out-s :error err-s
                                   :pty (and master (%sb-fd-stream master :io external-format)))))
          (when wait (%sb-proc-poll proc t))
          ;; :ERROR :OUTPUT with a stream :OUTPUT shares one file: copy each path once
          (unwind-protect
               (let ((done '()))
                 (dolist (c (reverse copies))
                   (unless (member (car c) done :test #'string=)
                     (push (car c) done)
                     (with-open-file (f (car c) :external-format (or external-format :default))
                       (%sb-copy-stream f (cdr c))))))
            (dolist (f temps) (ignore-errors (delete-file f))))
          proc)))))

(defun sb-ext:process-pid (p) (%process-pid p))
(defun sb-ext:process-pty (p) (%process-pty p))
(defun sb-ext:process-input (p) (%process-input p))
(defun sb-ext:process-output (p) (%process-output p))
(defun sb-ext:process-error (p) (%process-error p))

(defun sb-ext:process-status (p) (%process-status (%sb-proc-poll p nil)))
(defun sb-ext:process-alive-p (p) (eq (sb-ext:process-status p) :running))
(defun sb-ext:process-exit-code (p) (%process-exit-code (%sb-proc-poll p nil)))

(defun sb-ext:process-wait (p &optional check-for-stopped)
  "Wait for P to exit; P."
  check-for-stopped
  (%sb-proc-poll p t))

(defun sb-ext:process-kill (p signal &optional (whom :pid))
  "Send SIGNAL to P (:PID), or to its process group (:PROCESS-GROUP / :PTY-PROCESS-GROUP:
   a :PTY child leads its own).  T if the kernel took it."
  (and (eq (%process-status p) :running)
       (>= (%proc-kill (if (eq whom :pid) (%process-pid p) (- (%process-pid p)))
                       signal)
           0)))

(defun sb-ext:process-close (p)
  "Close P's streams."
  (dolist (s (list (%process-pty p) (%process-input p)
                   (%process-output p) (%process-error p)))
    (when s (ignore-errors (close s))))
  p)

;;; ============================================================
;;; THE FEATURES
;;; ============================================================

;;; ---- SB-DEBUG: backtraces ---------------------------------------------------------
;;;
;;; The frame chain, named (net/hosted-backtrace.lisp).  Called from a HANDLER-BIND handler
;;; it shows the stack at the error, as on SBCL:
;;;   (handler-bind ((error (lambda (c) (sb-debug:print-backtrace :count 20)))) ...)
;;; An image without the walker (not hosted x86-64) prints nothing rather than failing.

(unless (find-package "SB-DEBUG") (make-package "SB-DEBUG" :use nil))

(defun sb-debug::list-backtrace (&key (count 60) &allow-other-keys)
  (if (fboundp '%backtrace-list) (%backtrace-list count) nil))

(defun sb-debug::print-backtrace (&key (stream *error-output*) (count 60) &allow-other-keys)
  (when (fboundp '%print-backtrace) (%print-backtrace stream count))
  nil)

(defun modus::backtrace (&optional (stream *error-output*) (count 60))
  "Print the stack -- each frame as NAME+OFFSET for code in the image, JIT@ADDR for code
   compiled at run time -- innermost first."
  (sb-debug::print-backtrace :stream stream :count count))

(defun modus::condition-backtrace (&optional condition (stream *error-output*))
  "Print the stack CONDITION came from, innermost first: a hardware fault's (a trap from
   compiled code: a memory fault, a type check, the shared-store guard) always, a signalled
   error's when MODUS:*CAPTURE-BACKTRACES* was on.  With no condition, this thread's last
   fault.  A HANDLER-CASE has unwound by the time its clause runs, so MODUS:BACKTRACE there
   shows the handler's stack; this shows the error's."
  (when (fboundp '%print-fault-backtrace) (%print-fault-backtrace stream condition))
  nil)

(defun modus::condition-backtrace-list (&optional condition)
  (if (fboundp '%fault-backtrace-list) (%fault-backtrace-list condition) nil))

(export (list (intern "PRINT-BACKTRACE" "SB-DEBUG") (intern "LIST-BACKTRACE" "SB-DEBUG")) "SB-DEBUG")
(export (list (intern "BACKTRACE" "MODUS") (intern "CONDITION-BACKTRACE" "MODUS")
              (intern "CONDITION-BACKTRACE-LIST" "MODUS"))
        "MODUS")
;; The switch is HOSTED-BACKTRACE's special; MODUS:*CAPTURE-BACKTRACES* is that symbol.
(when (find-symbol "*CAPTURE-BACKTRACES*" (symbol-package '%backtrace-list))
  (import (find-symbol "*CAPTURE-BACKTRACES*" (symbol-package '%backtrace-list)) "MODUS")
  (export (find-symbol "*CAPTURE-BACKTRACES*" (symbol-package '%backtrace-list)) "MODUS"))


;;; ---- the browser stack's SBCL surface (weft, shuttle, loom), 2026-11-18 ------------------------

(defun sb-ext:float-nan-p (x) (and (floatp x) (/= x x)))

(defun sb-ext:float-infinity-p (x)
  (and (floatp x) (= x x) (> (abs x) most-positive-double-float)))

;; SB-EXT:*POSIX-ARGV* IS CLI-TOPLEVEL'S *POSIX-ARGV*: the same symbol, so a read sees what the
;; command line held (element 0 the program, SBCL's own options dropped) and a SETF or LET of it
;; is seen by both names.  It used to exist only as MODUS-INT::*POSIX-ARGV*, so every
;; `sb-ext:*posix-argv*' in portable code read as an unbound fresh symbol.
(let ((s (find-symbol "*POSIX-ARGV*" (symbol-package '%cli-collect-argv))))
  (when (and s (not (find-symbol "*POSIX-ARGV*" "SB-EXT")))
    (import s "SB-EXT")
    (export s "SB-EXT")))

(defun sb-ext:get-time-of-day ()
  "(values seconds microseconds) since the Unix epoch, both halves from ONE CLOCK_REALTIME reading,
   as gettimeofday(2) gives them.  The microseconds used to come from the monotonic clock while the
   seconds came from the wall clock, so (+ (* s 1000000) us) jumped by up to a second either way:
   beacon's store-load log printed a negative duration."
  (let ((ns (%clock-gettime-ns 0)))
    (when (or (not (integerp ns)) (<= ns 0))
      (error "SB-EXT:GET-TIME-OF-DAY: this image has no wall clock"))
    (multiple-value-bind (s rem) (floor ns 1000000000)
      (values s (floor rem 1000)))))

;;; A weak pointer that holds its object STRONGLY: modus's collectors keep no weak references, so
;;; the honest answer is "still there".  A cache keyed through one never shrinks, which is the cost.
(defun sb-ext:make-weak-pointer (object) (list :weak-pointer object))
(defun sb-ext:weak-pointer-value (wp)
  (if (and (consp wp) (eq (car wp) :weak-pointer)) (values (second wp) t) (values nil nil)))

;;; A namestring needs no escaping on modus (its reader of pathnames treats no character
;;; specially), so the native form is the namestring.  cairn passes it to sb-posix.
(defun sb-ext:native-namestring (pathname &key as-file)
  (declare (ignore as-file))
  (namestring pathname))

(defun sb-ext:parse-native-namestring (string &optional host defaults &key as-directory)
  (declare (ignore host))
  (let ((s (if (and as-directory (plusp (length string))
                    (char/= (char string (1- (length string))) #\/))
               (concatenate 'string string "/")
               string)))
    (if defaults (merge-pathnames s defaults) (pathname s))))

(defun sb-unicode:general-category (c)
  "C's Unicode general category, as SBCL's keywords -- from the character predicates modus has and
   a table of the common punctuation and symbols, not the Unicode database: ASCII and Latin-1 exactly,
   letters and digits of other scripts by their case, the rest :SO."
  (let ((code (char-code c)))
    (cond ((or (< code 32) (<= 127 code 159)) :cc)
          ((or (= code 32) (= code #xA0) (= code #x1680) (<= #x2000 code #x200A)
               (= code #x202F) (= code #x205F) (= code #x3000)) :zs)
          ((= code #x2028) :zl) ((= code #x2029) :zp)
          ((digit-char-p c) :nd)
          ((upper-case-p c) :lu) ((lower-case-p c) :ll)
          ((alpha-char-p c) :lo)
          ((find c "([{") :ps) ((find c ")]}") :pe)
          ((char= c #\-) :pd) ((char= c #\_) :pc)
          ((find c "!\"#%&'*,./:;?@\\") :po)
          ((find c "+<=>|~") :sm) ((char= c #\$) :sc) ((find c "^`") :sk)
          ((<= #x300 code #x36F) :mn)
          ((<= #xE000 code #xF8FF) :co)
          (t :so))))


;;; ---- signals: SB-SYS:ENABLE-INTERRUPT ------------------------------------------------------

(defconstant sb-unix:sighup 1)
(defconstant sb-unix:sigint 2)
(defconstant sb-unix:sigpipe 13)
(defconstant sb-unix:sigalrm 14)
(defconstant sb-unix:sigterm 15)

(defun sb-sys:enable-interrupt (signal handler)
  "SBCL's (ENABLE-INTERRUPT SIGNAL HANDLER) for HANDLER :IGNORE (SIG_IGN) and :DEFAULT (SIG_DFL),
   through rt_sigaction.  NIL, as SBCL.  PARTIAL: a Lisp handler FUNCTION is not supported --
   modus has no way to run Lisp from an asynchronous signal -- and signals an error rather than
   installing nothing.  So do the signals the runtime itself catches (SIGILL, SIGBUS, SIGFPE,
   SIGSEGV: they become Lisp conditions), and a refused rt_sigaction (SIGKILL, a bad number)."
  (unless (and (integerp signal) (< 0 signal 65))
    (error "SB-SYS:ENABLE-INTERRUPT: ~S is not a signal number" signal))
  (when (member signal '(4 7 8 11))
    (error "SB-SYS:ENABLE-INTERRUPT: signal ~D is modus's own (faults become Lisp conditions); ~
            it cannot be given another disposition" signal))
  (let ((disposition (cond ((eq handler :ignore) 1)
                           ((eq handler :default) 0)
                           (t (error "SB-SYS:ENABLE-INTERRUPT: modus cannot run a Lisp handler ~
                                      (~S) for signal ~D; only :IGNORE and :DEFAULT are supported"
                                     handler signal)))))
    (let ((r (%set-signal-disposition signal disposition)))
      (when (< r 0)
        (error "SB-SYS:ENABLE-INTERRUPT: rt_sigaction(~D, ~S) failed, errno ~D" signal handler (- r)))
      nil)))

;;; ============================================================
;;; THE 2026-11-27 CENSUS: what the org's code calls and modus lacked
;;; ============================================================
;;;
;;; Every sb-*: name in the org's repos was asked of SBCL and of modus.  These are
;;; the ones used outside #+sbcl and with an honest meaning here.  Not provided, by
;;; design: SAPs and SB-ALIEN beyond the subset above (modus hands out no
;;; addresses of Lisp objects), and SB-UNIX's raw-descriptor calls, which org code
;;; only ever calls with a SAP.  test/run-sb-census.sh checks them against SBCL.

;;; ---- SB-POSIX: raw descriptors, links, processes ----------------------------------

(defconstant sb-posix:o-rdonly 0)
(defconstant sb-posix:o-wronly 1)
(defconstant sb-posix:o-rdwr 2)
(defconstant sb-posix:o-creat #o100)
(defconstant sb-posix:o-excl #o200)
(defconstant sb-posix:o-trunc #o1000)
(defconstant sb-posix:o-append #o2000)
(defconstant sb-posix:o-nonblock #o4000)
(defconstant sb-posix:eintr 4)
(defconstant sb-posix:eagain 11)
(defconstant sb-posix:eacces 13)
(defconstant sb-posix:eexist 17)
(defconstant sb-posix:econnrefused 111)

(defun %sb-posix-result (r)
  (if (and (integerp r) (< r 0)) (error 'sb-posix:syscall-error :errno (- 0 r)) r))

(defun sb-posix:open (pathname flags &optional (mode #o666))
  "open(2): a raw descriptor, or SYSCALL-ERROR."
  (%sb-posix-result (%sbs-open-path (%sb-path-string pathname) flags mode)))

(defun sb-posix:close (fd)
  "close(2) on a raw descriptor."
  (%sb-posix-result (%sbs-close fd))
  0)

(defun sb-posix:fsync (fd)
  "fsync(2): FD (a descriptor, or a stream with one)'s data is on the disk."
  (%sb-posix-result (%sbs-fsync (if (integerp fd) fd (sb-sys:fd-stream-fd fd))))
  0)

(defun sb-posix:symlink (oldpath newpath)
  "symlink(2): NEWPATH becomes a symbolic link to OLDPATH."
  (%sb-posix-result (%sbs-symlink (%sb-path-string oldpath) (%sb-path-string newpath)))
  0)

(defun sb-posix:readlink (pathname)
  "readlink(2): the link's target, a string."
  (%sb-posix-result (%sbs-readlink (%sb-path-string pathname))))

(defun sb-posix:rmdir (pathname)
  (%sb-posix-result (%sys-rmdir (string-right-trim "/" (%sb-path-string pathname))))
  0)

(defun sb-posix:chdir (pathname)
  (%sb-posix-result (%sbs-chdir (%sb-path-string pathname)))
  0)

(defun sb-posix:kill (pid signal) (%sb-posix-result (%sbs-kill pid signal)) 0)
(defun sb-posix:getgid () (%sbs-getgid))

(defun sb-posix:putenv (string)
  "putenv(3) of a NAME=VALUE string: SETENV, with SETENV's PARTIAL (POSIX-GETENV
   and UIOP:GETENV see it, a child process does not)."
  (let ((i (position #\= string)))
    (unless (and i (plusp i)) (error 'sb-posix:syscall-error :errno 22))
    (sb-posix:setenv (subseq string 0 i) (subseq string (+ i 1)) 1)))

;;; ---- SB-EXT -----------------------------------------------------------------------

(defvar %sb-locked-ht-mutex nil
  "The one recursive lock WITH-LOCKED-HASH-TABLE takes, for every table: made on
   first use, in shared memory so a worker may be the one to make it.")

(defun %sb-locked-ht-mutex ()
  (or %sb-locked-ht-mutex
      (progn
        (%mutex-lock (%sb-registry-lock))
        (unwind-protect
             (or %sb-locked-ht-mutex
                 (setq %sb-locked-ht-mutex
                       (%sb-locked (256) (sb-thread:make-mutex :name "with-locked-hash-table"))))
          (%mutex-unlock (%sb-registry-lock))))))

(defun %sb-call-with-locked-hash-table (table thunk)
  (declare (ignore table))
  (sb-thread:with-recursive-lock ((%sb-locked-ht-mutex)) (funcall thunk)))

(defmacro sb-ext:with-locked-hash-table ((hash-table) &body body)
  "BODY with HASH-TABLE locked against other threads.  One recursive lock serves
   every table (SBCL has one per table): correct, and coarser."
  `(%sb-call-with-locked-hash-table ,hash-table (lambda () ,@body)))

(defun sb-ext:hash-table-synchronized-p (hash-table)
  "True when HASH-TABLE was made with :SYNCHRONIZED true.  modus records it and
   otherwise treats every table alike: a table is mutated only by the thread that
   made it, so there is nothing for it to synchronise."
  (unless (hash-table-p hash-table) (error 'type-error :datum hash-table :expected-type 'hash-table))
  (and (%ht-synchronized-p hash-table) t))

(defun sb-ext:posix-environ ()
  "The environment as a list of NAME=VALUE strings: the process's own, with
   SETENV / PUTENV / UNSETENV's changes applied."
  (let* ((argc (%cli-argc))
         (envp (+ (%cli-argv-base) (* 8 (+ argc 1))))
         (out nil) (i 0))
    (loop
      (let ((ptr (%cli-read-ptr (+ envp (* 8 i)))))
        (when (eql ptr 0) (return nil))
        (let ((e (%cli-cstr-at ptr))) (when e (push e out))))
      (setq i (+ i 1)))
    (setq out (nreverse out))
    (dolist (c (reverse sb-posix::*environment-changes*))
      (let ((prefix (concatenate 'string (car c) "=")))
        (setq out (remove-if (lambda (e) (and (>= (length e) (length prefix))
                                              (string= prefix e :end2 (length prefix))))
                             out))
        (when (cdr c) (setq out (append out (list (concatenate 'string prefix (cdr c))))))))
    out))

(defvar sb-ext:*gc-run-time* 0
  "SBCL's run time spent collecting.  modus does not count it: always 0.")

(defvar sb-ext:*after-gc-hooks* nil
  "SBCL runs these after each collection.  modus's collector calls no Lisp, so
   they are never run here.")

(defun %sb-hosted-x64-p () (and (member :x86-64 *features*) (member :linux *features*) t))

(defun sb-ext:bytes-consed-between-gcs ()
  "The allocation that fills this thread's heap from empty: its semispace's size.
   (SBCL's is the nursery's; modus's collector runs when a semispace fills.)"
  (unless (%sb-hosted-x64-p)
    (error "sb-ext:bytes-consed-between-gcs: hosted x86-64 Linux only."))
  (* 2 (mem-ref (+ (%gc-region) #x10) :u64)))

(defun sb-kernel:dynamic-usage ()
  "Bytes in use in this thread's heap: what has been allocated since its last
   collection, survivors included."
  (unless (%sb-hosted-x64-p)
    (error "sb-kernel:dynamic-usage: hosted x86-64 Linux only."))
  (- (get-alloc-ptr) (* 2 (mem-ref (%gc-region) :u64))))

;;; ---- SB-INT: ENCAPSULATE, as TRACE and test stubs use it --------------------------

(defvar %sb-encapsulations nil
  "((NAME BASE (TYPE . FUNCTION) ...) ...): each encapsulated name, its own
   definition, and its layers, newest first.")

(defun %sb-encapsulation-entry (name) (assoc name %sb-encapsulations :test #'equal))

(defun %sb-install-encapsulations (name)
  (let* ((e (%sb-encapsulation-entry name))
         (f (second e)))
    (dolist (layer (reverse (cddr e)))
      (let ((inner f) (fn (cdr layer)))
        (setq f (lambda (&rest args) (apply fn inner args)))))
    (setf (fdefinition name) f)))

(defun sb-int:encapsulate (name type function)
  "Wrap NAME's definition: calls to NAME become (FUNCTION original-function . args).
   TYPE names the layer, for UNENCAPSULATE; encapsulating again with the same TYPE
   replaces that layer."
  (let ((e (%sb-encapsulation-entry name)))
    (unless e
      (setq e (list name (fdefinition name)))
      (push e %sb-encapsulations))
    (setf (cddr e) (cons (cons type function) (remove type (cddr e) :key #'car :test #'eq)))
    (%sb-install-encapsulations name)
    name))

(defun sb-int:unencapsulate (name type)
  "Remove NAME's TYPE layer; with none left, NAME is its own definition again."
  (let ((e (%sb-encapsulation-entry name)))
    (when e
      (setf (cddr e) (remove type (cddr e) :key #'car :test #'eq))
      (%sb-install-encapsulations name)
      (unless (cddr e)
        (setq %sb-encapsulations (remove e %sb-encapsulations)))))
  name)

(defun sb-int:encapsulated-p (name type)
  (and (assoc type (cddr (%sb-encapsulation-entry name)) :test #'eq) t))

(defun sb-int:strerror (&optional (errno 0))
  "The text for ERRNO, for the numbers modus's own errors carry."
  (case errno
    (1 "Operation not permitted") (2 "No such file or directory") (4 "Interrupted system call")
    (5 "Input/output error") (9 "Bad file descriptor") (11 "Resource temporarily unavailable")
    (12 "Cannot allocate memory") (13 "Permission denied") (17 "File exists")
    (20 "Not a directory") (21 "Is a directory") (22 "Invalid argument")
    (28 "No space left on device") (32 "Broken pipe") (36 "File name too long")
    (98 "Address already in use") (104 "Connection reset by peer")
    (110 "Connection timed out") (111 "Connection refused") (115 "Operation now in progress")
    (t (format nil "Unknown error ~D" errno))))

;;; ---- SB-SYS -----------------------------------------------------------------------

(define-condition sb-sys:interactive-interrupt (serious-condition) ()
  (:documentation "SBCL's condition for a Ctrl-C.  modus never signals it (it runs no
   Lisp from a signal); defined so handlers for it compile."))

(define-condition sb-sys:deadline-timeout (sb-ext:timeout) ())

(define-condition sb-sys:io-timeout (stream-error sb-ext:timeout)
  ((direction :initarg :direction :initform nil :reader sb-sys::io-timeout-direction)))

(defmacro sb-sys:without-interrupts (&body body)
  "BODY.  modus delivers no asynchronous interrupts to Lisp, so there is nothing to defer."
  `(progn ,@body))
