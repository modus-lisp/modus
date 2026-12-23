;;;; cli-toplevel.lisp — a shared, SBCL-faithful command-line front end for the
;;;; HOSTED (Linux-ELF) Modus images.
;;;;
;;;; North star: an SBCL user can almost drop in Modus for the portable code we
;;;; support — same flags, same left-to-right semantics, same muscle memory.
;;;;
;;;; A hosted build (x64-ql, aarch64-linux, generic) makes this its entry point
;;;; with essentially ONE call:
;;;;
;;;;     (cli-toplevel)
;;;;
;;;; from kernel-main, in place of the old bespoke `%ql-repl' / argv1-load
;;;; driver.  It:
;;;;   1. reads the FULL argv (argc + every argv[]) off the initial process
;;;;      stack (see %cli-collect-argv), exposing it as *POSIX-ARGV* (a list,
;;;;      element 0 = program name, exactly like SBCL);
;;;;   2. parses SBCL toplevel options left-to-right, interleaving --eval/--load;
;;;;   3. loads the userinit rc (~/.modusrc) before an INTERACTIVE repl only;
;;;;   4. either enters the stdin REPL or exits (--script / --non-interactive).
;;;;
;;;; Bare-metal serial / SSH REPLs are OUT of scope: no argv, no filesystem.
;;;;
;;;; Depends on: the full CL runtime (read, read-from-string, load,
;;;; make-string-input-stream, %sys-stat-exists, %make-file-stream-full,
;;;; write-string-serial, write-char-serial, write-object, sys-exit), plus
;;;; mem-ref and gc.lisp's %gc-stack-base (= the initial RSP, saved by the boot
;;;; stub) — used to walk the live initial process stack for argv and envp.

;;; ===========================================================================
;;; argv / envp — read the FULL vector off the initial process stack
;;; ===========================================================================
;;;
;;; The Linux loader hands the entry stub  RSP -> [argc, argv[0], argv[1], ...,
;;; NULL, envp[0], ..., NULL, auxv...].  boot-linux-x64's stub saves that
;;; initial RSP raw to [0x10000058] (stack_base) and argc to [0x10000200].
;;; The stack pages stay mapped for the whole process, so we walk the original
;;; vectors at runtime with mem-ref — NO boot-stub change is needed to get the
;;; FULL argv; only argv[0..2] were ever copied into fixed BSS.
;;;
;;; mem-ref convention (see mvm/gc.lisp): a :u64 LOAD returns the raw 64-bit
;;; word placed into a fixnum whose machine word IS those bits, so the Lisp
;;; VALUE reads back as raw>>1; symmetrically, a mem-ref ADDRESS operand is
;;; SHR'd by one at runtime, so the Lisp value passed as an address must equal
;;; the REAL byte address.  Hence: to read a pointer stored on the stack we
;;; pass the real slot address and DOUBLE the (halved) pointer we get back
;;; before dereferencing it.  %cli-cstr-at reads a NUL-terminated C string at a
;;; REAL byte address into a fresh Lisp string.


(defun %cli-exit (code)
  "Exit the CLI process with CODE, writing buffered file output first
   (cl-fileio %FS-FLUSH-ALL).  SYS-EXIT itself is an inline trap, so it
   cannot do this; every exit of the hosted CLI and of the SB-EXT / UIOP
   quit shims goes through here."
  (%fs-flush-all)
  (sys-exit code))

(defun %cli-cstr-at (addr)
  "Read a NUL-terminated C string at raw byte ADDR into a fresh Lisp string, decoding it
   as UTF-8 (as SBCL decodes argv and the environment under a UTF-8 locale: `--eval
   '\"été\"'' is three characters, not five).  A malformed sequence's lead byte stands for
   itself.  Returns \"\" for an empty string; the caller guarantees ADDR is non-NULL."
  (let ((len 0) (nchars 0))
    ;; measure: bytes, and characters (every byte that is not a continuation byte)
    (let ((i 0))
      (loop
        (let ((b (mem-ref (+ addr i) :u8)))
          (when (= b 0) (return nil))
          (unless (= (logand b #xC0) #x80) (setq nchars (+ nchars 1)))
          (setq i (+ i 1)))
        (setq len i)))
    (let ((s (%make-string-array nchars)) (i 0) (k 0))
      (loop
        (when (or (>= i len) (>= k nchars)) (return s))
        (let* ((b (mem-ref (+ addr i) :u8))
               (n (cond ((< b #x80) 0) ((= (logand b #xE0) #xC0) 1)
                        ((= (logand b #xF0) #xE0) 2) ((= (logand b #xF8) #xF0) 3) (t 0)))
               (c (cond ((= n 1) (logand b #x1F)) ((= n 2) (logand b #x0F))
                        ((= n 3) (logand b #x07)) (t b)))
               (j 1))
          (loop
            (when (> j n) (return nil))
            (let ((cb (if (< (+ i j) len) (mem-ref (+ addr i j) :u8) 0)))
              (if (= (logand cb #xC0) #x80)
                  (setq c (logior (ash c 6) (logand cb #x3F)))
                  ;; truncated sequence: the lead byte stands for itself
                  (progn (setq c b) (setq n (- j 1)) (return nil))))
            (setq j (+ j 1)))
          (aset s k c)
          (setq k (+ k 1))
          (setq i (+ i 1 n)))))))

(defun %cli-read-ptr (slot)
  "The C pointer stored at raw byte address SLOT, as an exact integer.
   NOT (* 2 (mem-ref slot :u64)): a :u64 load hands back the raw word AS the
   Lisp value, so a char* at an ODD address is not a fixnum at all -- its low
   bit is a tag bit -- and doubling it either signals or drops that bit.
   Whether an argv/envp string starts on an odd byte depends on the lengths of
   every string before it, so a one-character-longer $PWD decided whether this
   process could read its environment (and with it, whether the genera / sb
   shims installed at boot).  Two :u32 loads are exact on every little-endian
   target."
  (+ (mem-ref slot :u32) (* 4294967296 (mem-ref (+ slot 4) :u32))))

(defun %cli-argc ()
  "The process argc, stored by the boot stub at 0x10000200."
  (mem-ref #x10000200 :u32))

(defvar *cli-argv-base* nil
  "argv[0]'s slot, recorded by a runtime that moves region 0's stack base
   (COROUTINES-START, before its first transfer), or NIL: then
   %CLI-ARGV-BASE computes it from that base.  A transfer points region 0's
   stack base at the stack it enters, so a coroutine computing it walks its
   own stack as argv and envp: GETENV answered NIL, or faulted on whatever
   the walk read as a pointer.")

(declaim (overridable %cli-argv-base))
(defun %cli-argv-base ()
  "Real byte address of argv[0]'s slot = initial-RSP + 8 (RSP holds argc).
   %gc-stack-base returns the raw RSP right-shifted by one (a u64 load stores
   the raw bits into a fixnum whose machine word IS those bits, so the Lisp
   value = raw>>1).  Double it to recover the real RSP, then +8 past argc.
   The result is the REAL byte address, which is exactly what mem-ref's
   address operand wants (mem-ref SHRs the tagged machine word back).
   Region 0's base, not the active region's: in an actor the active region
   is the actor's, and getenv from an actor walked its stack as envp."
  (or *cli-argv-base* (+ (* 2 (%gc-stack-base-0)) 8)))

(declaim (overridable %cli-collect-argv))
(defun %cli-collect-argv ()
  "Return the process arguments as a list of strings — element 0 is the
   program name (argv[0]), like SBCL's *posix-argv*.  Reads every argv[i]
   off the live initial stack, so it is not limited to argv[0..2]."
  (let ((argc (%cli-argc))
        (base (%cli-argv-base))
        (acc nil)
        (i 0))
    (loop
      (when (>= i argc) (return (reverse acc)))
      ;; mem-ref :u64 returns the raw char* right-shifted by one (the u64-load
      ;; convention: raw bits land in a fixnum whose value = raw>>1); double it
      ;; back to the REAL byte address for %cli-cstr-at.
      (let ((ptr (%cli-read-ptr (+ base (* 8 i)))))
        (if (eql ptr 0)
            (return (reverse acc))          ; defensive: NULL before argc
            (push (%cli-cstr-at ptr) acc)))
      (setq i (+ i 1)))))

(defun %cli-env-value-at (ptr name nlen)
  "The value of the envp entry at PTR when it reads NAME=..., else NIL.  NAME's
   NLEN characters are all codes 1..127, so each is its one UTF-8 byte and a
   mismatch -- the entry's NUL included -- is found before reading past it."
  (let ((k 0))
    (loop
      (when (>= k nlen)
        (return (if (= (mem-ref (+ ptr nlen) :u8) 61) (%cli-cstr-at (+ ptr nlen 1)) nil)))
      (unless (= (mem-ref (+ ptr k) :u8) (char-code (char name k))) (return nil))
      (setq k (+ k 1)))))

(defun %cli-ascii-name-p (name)
  (let ((n (length name)) (k 0))
    (loop
      (when (>= k n) (return t))
      (let ((c (char-code (char name k))))
        (unless (and (>= c 1) (<= c 127) (/= c 61)) (return nil)))
      (setq k (+ k 1)))))

(declaim (overridable %cli-getenv))
(defun %cli-getenv (name)
  "Look up environment variable NAME on the initial stack's envp vector
   (which immediately follows argv's NULL terminator).  Returns the value
   string, or NIL if unset.

   An ASCII NAME is compared with each entry's bytes in place, and only the
   value found is decoded: every entry used to be decoded into a fresh string,
   twice over for UTF-8, and SUBSEQed before the comparison -- a program that
   asks per form (cortez's loader, of every TI Explorer form) spent 1% of its
   time here.  Any other NAME goes the old way, %CLI-GETENV-DECODED."
  (if (and (stringp name) (%cli-ascii-name-p name))
      (let* ((argc (%cli-argc))
             (base (%cli-argv-base))
             (envp (+ base (* 8 (+ argc 1))))
             (nlen (length name))
             (i 0))
        (loop
          (let ((ptr (%cli-read-ptr (+ envp (* 8 i)))))
            (when (eql ptr 0) (return nil))
            (let ((v (%cli-env-value-at ptr name nlen)))
              (when v (return v))))
          (setq i (+ i 1))))
      (%cli-getenv-decoded name)))

(defun %cli-getenv-decoded (name)
  "%CLI-GETENV for any NAME: each entry decoded, then compared."
  (let* ((argc (%cli-argc))
         (base (%cli-argv-base))
         ;; envp starts after argv[0..argc-1] AND the NULL terminator slot.
         (envp (+ base (* 8 (+ argc 1))))
         (prefix (concatenate 'string name "="))
         (plen (length prefix))
         (i 0))
    (loop
      (let ((ptr (%cli-read-ptr (+ envp (* 8 i)))))
        (when (eql ptr 0) (return nil))     ; envp NULL terminator
        (let ((entry (%cli-cstr-at ptr)))
          (when (and entry (>= (length entry) plen)
                     (string= (subseq entry 0 plen) prefix))
            (return (subseq entry plen)))))
      (setq i (+ i 1)))))

;;; *POSIX-ARGV* — the SBCL-equivalent global, readable from user code.
;;; ---------------------------------------------------------------------------
;;; THE FILE THIS PROCESS CAME FROM: Actually Portable Executable segments
;;; (scripts/make-ape.lisp).  modus.com ends in a trailer naming segments -- the
;;; Linux image, a main.lisp, the sources -- and, run with no arguments, loads its
;;; main.lisp instead of starting the REPL.  A plain binary has no trailer and
;;; behaves exactly as before.
;;;
;;; Trailer: the file's last 32 bytes are "MODUSAPE", the directory's offset and
;;; length (each 8 bytes, little-endian) and 8 zero bytes.  The directory is the
;;; text of a list ((NAME OFFSET LENGTH) ...).
;;; ---------------------------------------------------------------------------

(declaim (overridable %ape-self-path))
(defun %ape-self-path ()
  "The file this process was started from when that is a modus.com, else NIL.  On Unix
   the file's shell header runs a cached copy of the Linux image and names the file in
   MODUS_APE.  Windows runs the file itself, and overrides this (net/win32-self.lisp)."
  (let ((v (%cli-getenv "MODUS_APE")))
    (and v (plusp (length v)) v)))

(defun %ape-u64 (b i)
  (let ((v 0))
    (dotimes (k 8 v) (setq v (+ v (ash (aref b (+ i k)) (* 8 k)))))))

(defun %ape-read-directory (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((len (file-length s))
          (tail (make-array 32 :element-type '(unsigned-byte 8))))
      (when (>= len 32)
        (file-position s (- len 32))
        (read-sequence tail s)
        (when (every (lambda (c i) (= (char-code c) (aref tail i)))
                     "MODUSAPE" '(0 1 2 3 4 5 6 7))
          (let* ((off (%ape-u64 tail 8)) (n (%ape-u64 tail 16))
                 (text (make-array n :element-type '(unsigned-byte 8))))
            (file-position s off)
            (read-sequence text s)
            (let ((*read-eval* nil))
              (read-from-string (map 'string #'code-char text)))))))))

(defvar *%ape-directory* :unread)

(defun ape-file ()
  "The modus.com this process was started from, or NIL."
  (%ape-self-path))

(defun ape-segments ()
  "The segments of the modus.com this process came from, ((NAME OFFSET LENGTH) ...),
   or NIL."
  (when (eq *%ape-directory* :unread)
    (setq *%ape-directory*
          (let ((path (%ape-self-path)))
            (and path (handler-case (%ape-read-directory path) (error () nil))))))
  *%ape-directory*)

(defun ape-segment (name)
  "The bytes of the segment NAME of this process's modus.com, as an octet vector, or NIL."
  (let ((e (assoc name (ape-segments) :test #'string=)))
    (when e
      (with-open-file (s (ape-file) :element-type '(unsigned-byte 8))
        (let ((b (make-array (third e) :element-type '(unsigned-byte 8))))
          (file-position s (second e))
          (read-sequence b s)
          b)))))

(defun %ape-main ()
  "Load the main.lisp segment, if this process came from a modus.com that has one; T if
   it did.  CLI-TOPLEVEL calls this when its first argument is not an option."
  (let ((m (ape-segment "main.lisp")))
    (when m
      (load (make-string-input-stream (map 'string #'code-char m)))
      t)))

(defvar *cli-command-line* nil
  "The whole command line, as %CLI-COLLECT-ARGV read it at startup: unlike
   *POSIX-ARGV* it keeps the toplevel options (--script FILE).  The image
   configuration record reads the build script from it where there is no
   /proc/self/cmdline (Windows; lib/image-config.lisp %IMAGE-BUILD-SCRIPT).")

(defvar *posix-argv* nil
  "List of the process's command-line arguments, element 0 = program name.
   Populated by CLI-TOPLEVEL at startup.  Mirrors SB-EXT:*POSIX-ARGV*.")

;;; ===========================================================================
;;; small helpers
;;; ===========================================================================

(defun %cli-msg (s)          (write-string-serial s))
(defun %cli-nl ()            (write-char-serial 10))
(defun %cli-line (s)         (write-string-serial s) (write-char-serial 10))

(defun %cli-flag-p (arg name)
  "True if ARG (a string) equals NAME."
  (and (stringp arg) (string= arg name)))

(defun %cli-home-rc-path (userinit)
  "The rc file path: USERINIT if non-NIL, else $HOME/.modusrc (or ./.modusrc
   if HOME is unavailable)."
  (if userinit
      userinit
      (let ((home (%cli-getenv "HOME")))
        (if (and home (> (length home) 0))
            (concatenate 'string home "/.modusrc")
            ".modusrc"))))

(defun %cli-eval-string (str)
  "Read and evaluate every form in STR (via a string input stream so we get
   correct multi-form advancement), printing nothing (SBCL's --eval is
   silent unless the form itself prints)."
  (let ((in (make-string-input-stream str))
        (eof (list 'eof)))
    (loop
      (let ((form (read in nil eof)))
        (when (eq form eof) (return nil))
        (eval form)))))

(defun %cli-load-file (path)
  "Load PATH (a Lisp source file) via the runtime LOAD (mvm-eval).

   WS5 #203 gap 3: Modus's LOAD reports an escaping toplevel condition and then
   CONTINUES to the next form — right for the ANSI harness, wrong here.  SBCL
   aborts the load at the first error and exits nonzero; before this, a broken
   file loaded 'successfully' and `--script' always exited 0, so a failing load
   was indistinguishable from a working one except by reading the diagnostic
   line.  Opt into the abort (see *LOAD-ABORT-ON-ERROR* in mvm/cl-eval.lisp)
   and re-signal, so the caller's handler-case does the SBCL thing: report and
   exit 1 non-interactively.  The specific condition has already been printed
   loudly by %report-escaping-condition at the point it escaped."
  (setq *load-abort-on-error* t)
  (setq *load-error-condition* nil)
  (load path)
  (when *load-error-condition*
    (setq *load-error-condition* nil)
    (error "load aborted: unhandled error in a toplevel form")))

;;; ===========================================================================
;;; version / help banners
;;; ===========================================================================

(defun %cli-print-version ()
  (%cli-line "Modus 0.1 (hosted CLI; self-hosted MVM, mvm-eval)"))

(defun %cli-print-help ()
  (%cli-line "Usage: modus [options] [--end-toplevel-options args...]")
  (%cli-line "")
  (%cli-line "Toplevel options (processed left-to-right):")
  (%cli-line "  --eval FORM / -e FORM   read and evaluate FORM (repeatable)")
  (%cli-line "  --load FILE / -l FILE   load FILE (repeatable; interleaves with --eval)")
  (%cli-line "  --script [FILE]         run FILE (or stdin), no rc, no banner, then exit")
  (%cli-line "  --kiln [COMMAND ...]    run the kiln this file carries (--kiln help)")
  (%cli-line "  --non-interactive       exit after --eval/--load instead of a REPL")
  (%cli-line "  --quit                  synonym for --non-interactive")
  (%cli-line "  --noinform              suppress the startup banner")
  (%cli-line "  --userinit FILE         load FILE as the user init file (rc)")
  (%cli-line "  --no-userinit           do not load any user init file")
  (%cli-line "  --sysinit FILE          load FILE as the system init file")
  (%cli-line "  --no-sysinit            do not load any system init file")
  (%cli-line "  --version               print version and exit")
  (%cli-line "  --help                  print this help and exit")
  (%cli-line "  --end-toplevel-options  stop parsing; remaining args go to *posix-argv*")
  (%cli-line "")
  (%cli-line "With no options, Modus enters an interactive REPL on stdin."))

(defun %cli-unknown-flag (flag)
  "Report an unknown --flag and exit nonzero, like SBCL."
  (%cli-msg "Modus: unknown toplevel option: ")
  (%cli-line flag)
  (%cli-line "Try --help for a list of options.")
  (%cli-exit 1))

;;; ===========================================================================
;;; the REPL (moved here from ql-shim's %ql-repl so it is shared)
;;; ===========================================================================

(defun %cli-write-via (fn obj)
  "Write (FN OBJ), a string from the CL printer, to stdout; when the printer fails, the boot
   printer WRITE-OBJECT, which knows no ratios, prints :A as A and a condition as its slot
   vector -- the serial REPL's %SREPL-WRITE-VIA, without the budget."
  (let ((s (handler-case (funcall fn obj) (t (c) nil))))
    (if (stringp s)
        (%cli-msg s)
        (handler-case (write-object obj) (t (c2) (%cli-msg "<unprintable>"))))))

(defun %cli-skip-bom (in)
  "Drop a byte-order mark (U+FEFF) at the head of IN.  Windows PowerShell writes one into a
   pipe, and read takes it for the start of a symbol, so the first form was an unbound
   variable."
  (handler-case (let ((c (peek-char nil in nil nil)))
                  (when (and c (= (char-code c) #xFEFF)) (read-char in)))
    (t (c) nil)))

(defun %cli-sbcl-exit (&key (code 0) abort timeout)
  "SB-EXT:EXIT before the SBCL shims are in (net/sb-sys-shim.lisp has the same)."
  timeout
  (unless abort
    (ignore-errors (finish-output *standard-output*))
    (ignore-errors (finish-output *error-output*)))
  (%cli-exit code))

(defun %cli-sbcl-quit (&key (unix-status 0) recklessly-p)
  "SB-EXT:QUIT, the pre-1.0.57 spelling of EXIT."
  (unless recklessly-p
    (ignore-errors (finish-output *standard-output*))
    (ignore-errors (finish-output *error-output*)))
  (%cli-exit unix-status))

(defun %cli-user-exit-names ()
  "SBCL's CL-USER uses SB-EXT, so `(exit)' ends a session there; ours uses MODUS and CL, and
   `(exit)' was an undefined function.  MODUS exports EXIT and QUIT, and the SB-EXT the shims
   make (net/sb-sys-shim.lisp) re-exports these same symbols, so using both packages is no
   conflict.  Not by asking for SB-EXT here: that lookup installs every deferred surface, and
   did so at every start (1.7 s of an x64 one).  Done at startup: a toplevel form in a baked
   file does not run in the saved image."
  (handler-case
      (let ((m (find-package "MODUS")))
        (when m
          (dolist (e (list (cons "EXIT" (function %cli-sbcl-exit))
                           (cons "QUIT" (function %cli-sbcl-quit))))
            (let ((s (intern (car e) m)))
              (unless (fboundp s)
                (set-symbol-function s (cdr e))
                (when (boundp (quote *symbol-function-table*))
                  (puthash (concatenate (quote string) "MODUS::" (car e))
                           *symbol-function-table* (cdr e))))
              (export s m)))))
    (t (c) nil)))

(declaim (overridable %cli-repl))
(defun %cli-repl (banner-p)
  "Interactive read-eval-print loop over stdin (fd 0).  When BANNER-P, print
   the startup banner first.  Ctrl-D (EOF) exits.  A value prints as PRIN1 does, an error
   as its report (PRINC), as the serial REPL prints them."
  (when banner-p
    (%cli-line "Modus REPL (hosted).  Ctrl-D to exit."))
  (let ((in (%make-file-stream-full 0 0))
        (eof (list 'eof))
        (first t))
    (loop
      (%cli-msg "> ")
      (when first (setq first nil) (%cli-skip-bom in))
      (let ((form (handler-case (read in nil eof)
                    (t (c)
                      (%cli-line "READ-ERROR")
                      eof))))
        (when (eq form eof) (%cli-nl) (return-from %cli-repl nil))
        (handler-case
            (let ((v (eval form)))
              (%cli-write-via (function prin1-to-string) v) (%cli-nl))
          (t (c)
            (%cli-msg "ERROR: ")
            (%cli-write-via (function princ-to-string) c)
            (%cli-nl)))))))

;;; ===========================================================================
;;; --script mode
;;; ===========================================================================

(defun %cli-run-script (path)
  "Non-interactive script run.  PATH is the file to load, or NIL / \"-\" for
   stdin.  No rc, no banner.  An uncaught error → exit(1).  Clean → exit(0)."
  (handler-case
      (progn
        (cond
          ;; --kiln: the script is this file's kiln/main.lisp segment (dist's modus.exe
          ;; carries kiln and its git, cairn, appended as segments -- kiln/boot/bundle.lisp).
          ((eq path :kiln)
           (let ((m (ape-segment "kiln/main.lisp")))
             (unless m
               (%cli-line "Modus: this modus carries no kiln (dist's modus.exe does)")
               (%cli-exit 2))
             ;; as a --script file loads: the first toplevel error aborts, and exits 1
             (%cli-load-file (make-string-input-stream (map 'string #'code-char m)))))
          ((or (null path) (string= path "-"))
            ;; stdin: read+eval every form from fd 0 until EOF.  Errors
            ;; propagate to the handler-case below (this loop has no swallow),
            ;; which is already SBCL's --script behaviour: abort, exit 1.
            (let ((in (%make-file-stream-full 0 0))
                  (eof (list 'eof)))
              (%cli-skip-bom in)
              (loop
                (let ((form (read in nil eof)))
                  (when (eq form eof) (return nil))
                  (eval form)))))
          (t
            ;; File: %cli-load-file turns LOAD's report-and-continue into an
            ;; abort + re-signal (WS5 #203 gap 3), so a script whose Nth form
            ;; dies stops there and exits nonzero instead of running on to the
            ;; end and exiting 0.
            (if *cli-script-wrapper*
                (funcall *cli-script-wrapper* (lambda () (%cli-load-file path)))
                (%cli-load-file path))))
        (%cli-exit 0))
    (t (c)
      (%cli-msg "Modus: unhandled error in --script")
      (%cli-nl)
      (handler-case (progn (%cli-msg "  ") (%cli-write-via (function princ-to-string) c) (%cli-nl))
        (t (c2) nil))
      (%cli-exit 1))))

;;; ===========================================================================
;;; the toplevel driver
;;; ===========================================================================
;;;
;;; State collected while parsing (no structs to keep the compiled shape
;;; simple): a reversed list of deferred (:eval . STR) / (:load . PATH) actions
;;; run in left-to-right order, plus the interactive/banner/rc decisions.

(defun %cli-run-actions (actions)
  "Run the deferred --eval/--load ACTIONS in order.  Each is (KIND . ARG)."
  (dolist (a actions)
    (cond
      ((eq (car a) :eval) (%cli-eval-string (cdr a)))
      ((eq (car a) :load) (%cli-load-file (cdr a))))))

(defun cli-toplevel ()
  "The shared hosted-CLI entry point.  Reads argv off the stack, parses
   SBCL-style toplevel options left-to-right, loads the userinit rc before an
   interactive REPL, and either runs the REPL or exits.  Call this from
   kernel-main."
  ;; #306: boot is over — enable the JIT's late-bound call bridge for
  ;; everything the user loads (it stays OFF through boot; see *jit-bridge-on*).
  (setq *jit-bridge-on* t)
  ;; boot is over: %LENIENT-HIT may now look at MODUS_LENIENT_LOG, and an
  ;; arity-census build's prologues may record (net/hosted-backtrace.lisp)
  (setq *%lenient-state* 0)
  ;; look at MODUS_LENIENT_LOG now, writing out what boot noted
  (when (fboundp '%lenient-record) (funcall (symbol-function '%lenient-record) nil))
  (when (fboundp '%arity-census-arm) (funcall (symbol-function '%arity-census-arm)))
  ;; Expose the full argv as *posix-argv* (element 0 = program name).
  (setq *posix-argv* (%cli-collect-argv))
  (setq *cli-command-line* *posix-argv*)
  (let* ((all *posix-argv*)
         (args (cdr all))                 ; drop program name
         (actions nil)                    ; reversed list of (:eval/:load . x)
         (script-mode nil)
         (script-file nil)
         (interactive t)                  ; enter REPL unless told otherwise
         (banner t)
         (userinit nil)                   ; explicit --userinit path
         (load-rc t)                      ; load ~/.modusrc before interactive
         (rest-args nil))                 ; args after --end-toplevel-options
    ;; ---- parse loop -------------------------------------------------------
    (loop
      (when (null args) (return nil))
      (let ((arg (car args)))
        (cond
          ;; --core FILE: consumed by kernel-main BEFORE this toplevel ran (the
          ;; snapshot restore, lib/save-image.lisp); only skip it here.  Anywhere
          ;; but argv[1] it did nothing, so say so rather than run un-restored.
          ((%cli-flag-p arg "--core")
           (unless (%core-requested-p)
             (%cli-line "Modus: --core must be the first argument")
             (%cli-exit 1))
           (setq args (cddr args)))
          ;; SBCL RUNTIME options, which SBCL's C runtime consumes before
          ;; Lisp starts.  --dynamic-space-size is read by the boot stub of
          ;; the ports that size their heap at startup (68k, PowerPC, ARM32);
          ;; elsewhere the heap is fixed and the option is accepted and has
          ;; no effect.  Either way it is not a toplevel option to reject.
          ((or (%cli-flag-p arg "--dynamic-space-size")
               (%cli-flag-p arg "--control-stack-size")
               (%cli-flag-p arg "--tls-limit"))
           (setq args (if (cdr args) (cddr args) nil)))
          ((or (%cli-flag-p arg "--end-runtime-options")
               (%cli-flag-p arg "--merge-core-pages")
               (%cli-flag-p arg "--no-merge-core-pages"))
           (setq args (cdr args)))
          ;; --eval / -e FORM
          ((or (%cli-flag-p arg "--eval") (%cli-flag-p arg "-e"))
           (setq args (cdr args))
           (when (null args)
             (%cli-line "Modus: --eval requires an argument")
             (%cli-exit 1))
           (push (cons :eval (car args)) actions)
           (setq args (cdr args)))
          ;; --load / -l FILE
          ((or (%cli-flag-p arg "--load") (%cli-flag-p arg "-l"))
           (setq args (cdr args))
           (when (null args)
             (%cli-line "Modus: --load requires an argument")
             (%cli-exit 1))
           (push (cons :load (car args)) actions)
           (setq args (cdr args)))
          ;; --script [FILE]
          ((%cli-flag-p arg "--script")
           (setq script-mode t
                 banner nil
                 load-rc nil
                 interactive nil)
           (setq args (cdr args))
           ;; Optional FILE argument: the next token, unless it starts a flag.
           (when (and args (not (and (> (length (car args)) 0)
                                     (char= (char (car args) 0) #\-))))
             (setq script-file (car args))
             (setq args (cdr args)))
           ;; SBCL: --script's remaining args become script args.  We stop
           ;; option parsing here (the script owns the rest).
           (setq rest-args args)
           (setq args nil))
          ;; --non-interactive / --quit
          ;; --kiln [COMMAND ...]: like --script, with this file's kiln as the script and
          ;; every later argument kiln's.
          ((%cli-flag-p arg "--kiln")
           (setq script-mode t banner nil load-rc nil interactive nil
                 script-file :kiln
                 rest-args (cdr args)
                 args nil))
          ((or (%cli-flag-p arg "--non-interactive") (%cli-flag-p arg "--quit"))
           (setq interactive nil
                 load-rc nil)
           (setq args (cdr args)))
          ;; --noinform
          ((%cli-flag-p arg "--noinform")
           (setq banner nil)
           (setq args (cdr args)))
          ;; --userinit FILE
          ((%cli-flag-p arg "--userinit")
           (setq args (cdr args))
           (when (null args)
             (%cli-line "Modus: --userinit requires an argument")
             (%cli-exit 1))
           (setq userinit (car args))
           (setq args (cdr args)))
          ;; --no-userinit
          ((%cli-flag-p arg "--no-userinit")
           (setq load-rc nil)
           (setq args (cdr args)))
          ;; --sysinit FILE — accepted; loaded if present (best-effort).
          ((%cli-flag-p arg "--sysinit")
           (setq args (cdr args))
           (when (null args)
             (%cli-line "Modus: --sysinit requires an argument")
             (%cli-exit 1))
           ;; Defer as a load action so it interleaves correctly.
           (push (cons :load (car args)) actions)
           (setq args (cdr args)))
          ;; --no-sysinit — accepted, no-op (Modus has no system rc).
          ((%cli-flag-p arg "--no-sysinit")
           (setq args (cdr args)))
          ;; --version
          ((%cli-flag-p arg "--version")
           (%cli-print-version)
           (%cli-exit 0))
          ;; --help
          ((%cli-flag-p arg "--help")
           (%cli-print-help)
           (%cli-exit 0))
          ;; --end-toplevel-options / bare --
          ((or (%cli-flag-p arg "--end-toplevel-options")
               (%cli-flag-p arg "--"))
           (setq rest-args (cdr args))
           (setq args nil))
          ;; Unknown --flag → error + nonzero exit.
          ((and (> (length arg) 1) (char= (char arg 0) #\-)
                (not (string= arg "-")))
           (%cli-unknown-flag arg))
          ;; A bare non-flag token: SBCL treats a leftover token as the start
          ;; of the trailing args (implicit end of options).
          (t
           (setq rest-args args)
           (setq args nil)))))
    ;; ---- fold trailing args into *posix-argv* ----------------------------
    ;; SBCL's *posix-argv* keeps program name + the args AFTER the toplevel
    ;; options.  Rebuild it as (program-name . rest-args).
    (setq *posix-argv* (cons (car all) rest-args))
    ;; ---- a modus.com with no arguments, or a command word, runs its main.lisp
    ;; (which reads the words from *CLI-COMMAND-LINE*); options still go to the
    ;; toplevel, so modus.com --eval ... is modus --eval ...
    (when (or (null (cdr all))
              (let ((a (cadr all))) (and (plusp (length a)) (char/= (char a 0) #\-))))
      (handler-case (when (%ape-main) (%cli-exit 0))
        (t (c)
          (%cli-msg "modus.com: ")
          (handler-case (write-object c) (t (c2) (%cli-msg "<condition>")))
          (%cli-nl)
          (%cli-exit 1))))
    (%cli-user-exit-names)
    ;; ---- dispatch ---------------------------------------------------------
    (cond
      ;; --script: honour any preceding --eval/--load (left-to-right), then
      ;; run the file/stdin and exit (no rc, no banner).
      (script-mode
       (%cli-run-actions (reverse actions))
       (%cli-run-script script-file))     ; exits
      ;; Otherwise: run deferred actions, maybe rc, then REPL or exit.
      (t
       (handler-case (%cli-run-actions (reverse actions))
         (t (c)
           ;; An error in --eval/--load is reported; in non-interactive mode
           ;; it is fatal (SBCL exits nonzero), interactively we continue.
           (%cli-msg "Modus: error during --eval/--load: ")
           (%cli-write-via (function princ-to-string) c)
           (%cli-nl)
           (unless interactive (%cli-exit 1))))
       (cond
         (interactive
          ;; userinit rc, only interactively and only when not disabled.
          (when load-rc
            (let ((rc (%cli-home-rc-path userinit)))
              (when (%sys-stat-exists rc)
                (handler-case (load rc)
                  (t (c)
                    (%cli-msg "Modus: error loading rc file ")
                    (%cli-line rc))))))
          (handler-case (%cli-repl banner) (t (c) nil))
          (%cli-exit 0))
         (t
          ;; --non-interactive / --quit with no script: exit cleanly.
          (%cli-exit 0)))))))
