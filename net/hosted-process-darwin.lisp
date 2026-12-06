;;;; hosted-process-darwin.lisp — running programs from the macOS CLI, in Darwin's own calls.
;;;;
;;;; Every other system call a Darwin image makes is a LINUX AArch64 call that the host
;;;; translates through its syscall slot.  Process creation cannot be: a fork has to happen
;;;; in the image's own code or the child comes back inside the host.  So these use the
;;;; NATIVE Darwin call that the AArch64 translator makes of SYSCALL6 with #x2000000 + N
;;;; (translate-aarch64, A NATIVE DARWIN SYSTEM CALL), with Darwin's numbers, constants and
;;;; structs (checked against the macOS SDK's sys/syscall.h, sys/signal.h, sys/fcntl.h):
;;;;
;;;;   fork 2, wait4 7, kill 37, pipe 42, sigaction 46, sigprocmask 48, execve 59,
;;;;   chdir 12, dup2 90, fcntl 92 (F_SETFD 2, FD_CLOEXEC 1), poll 230, open 5, exit 1.
;;;;   struct __sigaction { handler; tramp; sigset_t mask (u32); int flags } -- all zero is
;;;;   SIG_DFL.  SIG_SETMASK is 3 and a sigset_t is 32 bits.
;;;;
;;;; Baked after net/hosted-process.lisp and net/hosted-process-a64.lisp (last-defun-wins).
;;;;
;;;; THE CHILD RUNS NO LISP AT ALL.  hosted-process.lisp's child runs a few syscalls on
;;;; fixnums, which is safe on Linux because CLONE_VFORK stops the parent until the exec.
;;;; Darwin has no such fork: vfork from a raw SVC is SIGSYS (measured), and fork leaves
;;;; the parent running.  A worker thread's stack is a MAP_SHARED mapping, which a fork
;;;; child SHARES, so a child running Lisp there would run on the parent's live stack.  So
;;;; the parent writes the child's whole life down first, as a SYSCALL PROGRAM -- dup2 the
;;;; fds, chdir, reset SIGPIPE and the mask, execve -- and the fork trap's child executes
;;;; it from registers and exits 127 when it ends.  A failed chdir or execve ends it.
;;;;
;;;; AND THE CHILD MUST HAVE THE CODE THAT RUNS IT.  The macOS host maps the image's code
;;;; with VM_INHERIT_NONE (vessel's host/macos/modus-shim.c, mach_vm_remap), so a fork child has no
;;;; image code at all and dies the instant fork returns into it (SIGILL, measured: every
;;;; child, status 132).  So before forking the image marks its own code range
;;;; VM_INHERIT_COPY with minherit(2) (250): the child then gets the same signed pages.
;;;; minherit over a range with holes succeeds (probed), so the range is a generous bound,
;;;; 512 MB from the code base, below the runtime data region a gigabyte up.
;;;;
;;;; Pseudo-terminals are not done here: %PROC-OPENPT and a :TTY spawn signal an error.

(defun %proc-code-inherited ()
  "minherit(code base, 512 MB, VM_INHERIT_COPY): a fork child keeps the image's code."
  (syscall6 (%proc-darwin-call 250) (logand (%layout :code-base #x400000) (lognot #x3FFF))
            #x20000000 1 0 0 0))

(defun %proc-pipe ()
  "pipe(2) with both ends FD_CLOEXEC: (read-fd . write-fd), or NIL.  Darwin has no
   pipe2, so the flag is set just after; the trap returns the two fds packed."
  (let ((r (syscall6 (%proc-darwin-call 42) 0 0 0 0 0 0)))
    (if (< r 0)
        nil
        (let ((rd (logand r #xFFFFFFFF))
              (wr (ash r -32)))
          (syscall6 (%proc-darwin-call 92) rd 2 1 0 0 0)    ; fcntl(F_SETFD, FD_CLOEXEC)
          (syscall6 (%proc-darwin-call 92) wr 2 1 0 0 0)
          (cons rd wr)))))

(defun %proc-wait (pid hang)
  "wait4 PID.  Returns the exit code (128+N for death by signal N), -1 when there
   is no such child, or NIL when HANG is false and it is still running.  EINTR is
   retried.  The status word is encoded as on Linux."
  (let ((buf (%proc-scratch 8)))
    (if (= buf 0)
        nil
        (let ((res nil))
          (loop
            ;; A waiting wait4 is a stop-the-world safe region (hosted-process.lisp).
            (let ((r (if hang
                         (%gc-safe-syscall6 (%proc-darwin-call 7) pid buf 0 0 0 0)
                         (syscall6 (%proc-darwin-call 7) pid buf 1 0 0 0))))   ; WNOHANG 1
              (cond
                ((= r -4) nil)                            ; EINTR: again
                ((< r 0) (setq res -1) (return nil))      ; ECHILD etc.
                ((= r 0) (setq res nil) (return nil))     ; WNOHANG, running
                (t (let ((st (mem-ref buf :u32)))
                     (setq res (if (= (logand st #x7F) 0)
                                   (logand (ash st -8) #xFF)
                                   (+ 128 (logand st #x7F))))
                     (return nil))))))
          (%proc-unmap buf 8)
          res))))

(defun %proc-kill (pid sig)
  "kill(2).  SIGKILL 9 and SIGTERM 15, what UIOP sends, are the same numbers as Linux."
  (syscall6 (%proc-darwin-call 37) pid sig 0 0 0 0))

(defun %proc-op (prog i n a b c fatal)
  "Record I of the syscall program at PROG: Darwin call N on A B C.  FATAL: the child
   exits 127 if it fails."
  (let ((r (+ prog (* 64 i))))
    (%proc-put64 r n)
    (%proc-put64 (+ r 8) a)
    (%proc-put64 (+ r 16) b)
    (%proc-put64 (+ r 24) c)
    (%proc-put64 (+ r 32) 0)
    (%proc-put64 (+ r 40) 0)
    (%proc-put64 (+ r 48) 0)
    (%proc-put64 (+ r 56) (if fatal 1 0))
    (+ i 1)))

(defun %proc-op-dup (prog i fd target)
  "The record that makes FD the child's TARGET: dup2, or, when FD already is TARGET,
   clearing its FD_CLOEXEC (dup2 of a descriptor onto itself leaves the flag set, and
   exec would close it)."
  (if (= fd target)
      (%proc-op prog i 92 fd 2 0 nil)
      (%proc-op prog i 90 fd target 0 nil)))

(defun %proc-spawn-2 (path args env dir in out err tty)
  "fork+exec PATH (a resolved program path) with argv ARGS (strings, ARGS[0]
   included), environment ENV (\"NAME=value\" strings; NIL: this process's own), in
   directory DIR (string or NIL), stdin/stdout/stderr = IN, OUT, ERR (fds, or -1 to
   inherit).  TTY must be NIL here.  Returns the pid, or -errno."
  (when tty
    (error "Modus on macOS cannot give a child a pseudo-terminal yet (posix_openpt is Linux-only here)"))
  (let* ((nargs (length args))
         (nenv (length env))
         (nprog 8)
         (bytes (+ 64 (* 64 nprog) (* 8 (+ nargs 1)) (* 8 (+ nenv 1))
                   (+ 1 (%proc-utf8-len path))
                   (if dir (+ 1 (%proc-utf8-len dir)) 0)
                   (let ((s 0)) (dolist (a args s) (setq s (+ s 1 (%proc-utf8-len a)))))
                   (let ((s 0)) (dolist (a env s) (setq s (+ s 1 (%proc-utf8-len a)))))))
         (buf (%proc-scratch bytes)))
    (if (= buf 0)
        -12
        (let* ((sig buf)                                  ; 64 zero bytes: a __sigaction, a sigset_t
               (prog (+ buf 64))
               (argv (+ prog (* 64 nprog)))
               (envv (+ argv (* 8 (+ nargs 1))))
               (p (+ envv (* 8 (+ nenv 1))))
               (path-addr p)
               (dir-addr 0))
          (setq p (%proc-put-cstr path p))
          (when dir (setq dir-addr p) (setq p (%proc-put-cstr dir p)))
          (let ((i 0))
            (dolist (a args)
              (%proc-put64 (+ argv (* 8 i)) p)
              (setq p (%proc-put-cstr a p))
              (setq i (+ i 1)))
            (%proc-put64 (+ argv (* 8 i)) 0))
          (let ((i 0))
            (dolist (a env)
              (%proc-put64 (+ envv (* 8 i)) p)
              (setq p (%proc-put-cstr a p))
              (setq i (+ i 1)))
            (%proc-put64 (+ envv (* 8 i)) 0))
          ;; The child's life, in order; the scratch is zeroed, so the record after the
          ;; last is the program's end.
          (let ((i 0))
            (when (>= in 0) (setq i (%proc-op-dup prog i in 0)))
            (when (>= out 0) (setq i (%proc-op-dup prog i out 1)))
            (when (>= err 0) (setq i (%proc-op-dup prog i err 2)))
            (when dir (setq i (%proc-op prog i 12 dir-addr 0 0 t)))          ; chdir
            (setq i (%proc-op prog i 46 13 sig 0 nil))                          ; SIGPIPE -> SIG_DFL
            (setq i (%proc-op prog i 48 3 (+ sig 32) 0 nil))                    ; SIG_SETMASK, empty
            (%proc-op prog i 59 path-addr argv (if env envv (%proc-envp)) t))   ; execve
          (%proc-code-inherited)
          (let ((pid (syscall6 (%proc-darwin-call 2) prog 0 0 0 0 0)))
            ;; Only the parent comes back.  The child keeps its own mapping of BUF.
            (%proc-unmap buf bytes)
            pid)))))

(defun %proc-spawn (path args dir in out err)
  "hosted-process.lisp's %PROC-SPAWN: this process's own environment, no terminal."
  (%proc-spawn-2 path args nil dir in out err nil))

(defun %proc-openpt ()
  (error "Modus on macOS cannot open a pseudo-terminal yet (posix_openpt is Linux-only here)"))
