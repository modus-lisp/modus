;;;; hosted-process-a64.lisp — net/hosted-process.lisp on hosted AArch64 (Linux and macOS).
;;;;
;;;; hosted-process.lisp is written in x86-64 syscall numbers, and the AArch64 syscall
;;;; traps remap them (translate-aarch64 *AARCH64-LINUX-SYSCALL-REMAP*: clone, execve,
;;;; wait4, pipe2, dup2 -> dup3, chdir, kill, rt_sigaction, rt_sigprocmask, setsid,
;;;; exit_group ...).  So on Linux AArch64 most of it runs as it is.  This file, baked
;;;; AFTER it (last-defun-wins), replaces the functions whose AArch64 call has a different
;;;; SHAPE: AArch64 has no open, access or poll, only openat, faccessat and ppoll.  Each is
;;;; issued in its x86-64 *AT form (openat 257, faccessat 269, ppoll 271), which has the
;;;; AArch64 shape and is remapped 1:1.
;;;;
;;;; On macOS the process calls themselves are native (net/hosted-process-darwin.lisp,
;;;; baked after this file).  What is here serves both: the Darwin arm of each number is
;;;; chosen at compile time by (%LAYOUT-IF :DARWIN ...), so a Linux image holds no Darwin
;;;; code and the reverse.
;;;;
;;;; THE CHILD STILL RUNS ONLY SYSCALLS ON FIXNUMS (hosted-process.lisp's header): the
;;;; Linux child below adds a call to %PROC-DUP-TO, which is syscalls and comparisons.

(defun %proc-o-cloexec () (%layout-if :darwin #x1000000 #x80000))

(defun %proc-darwin-call (n) (+ #x2000000 n))   ; a native Darwin call (translate-aarch64)

(defun %proc-executable-p (path)
  "faccessat(AT_FDCWD, PATH, X_OK) = 0.  (The macOS host translates faccessat.)"
  (let* ((n (+ 1 (%proc-utf8-len path)))
         (buf (%proc-scratch n))
         (ok (and (> buf 0)
                  (progn (%proc-put-cstr path buf)
                         (= 0 (syscall6 269 -100 buf 1 0 0 0))))))
    (%proc-unmap buf n)
    ok))

(defun %proc-open (path mode)
  "Open PATH for the child: MODE :input, :supersede or :append.  fd or -errno.
   Linux: openat(AT_FDCWD, ...) with Linux's O_* values.  macOS: open(2) itself with
   Darwin's (O_CREAT #x200, O_TRUNC #x400, O_APPEND 8, O_CLOEXEC #x1000000)."
  (let* ((n (+ 1 (%proc-utf8-len path)))
         (buf (%proc-scratch n)))
    (if (= buf 0)
        -12
        (let ((flags (cond ((eq mode :input) 0)
                           ((eq mode :append) (%layout-if :darwin (logior 1 #x200 8) (logior 1 64 1024)))
                           (t (%layout-if :darwin (logior 1 #x200 #x400) (logior 1 64 512))))))
          (%proc-put-cstr path buf)
          (let ((fd (%layout-if :darwin
                                (syscall6 (%proc-darwin-call 5) buf (logior flags (%proc-o-cloexec)) 420 0 0 0)
                                (syscall6 257 -100 buf (logior flags (%proc-o-cloexec)) 420 0 0))))
            (%proc-unmap buf n)
            fd)))))

(defun %proc-dup-to (fd target)
  "Make FD the child's descriptor TARGET.  dup2 -- dup3 with flags 0 on AArch64, which
   refuses FD = TARGET; then the descriptor is already there and only its FD_CLOEXEC
   must go (every fd this layer opens has it), or exec would close it.  Child-safe."
  (if (= fd target)
      (syscall3 72 fd 2 0)                    ; fcntl(F_SETFD, 0)
      (syscall3 33 fd target 0)))

(defun %proc-child (path-addr argv-addr envp dir-addr in out err sig-addr)
  "hosted-process.lisp's child, with %PROC-DUP-TO.  Syscalls on fixnums only."
  (when (>= in 0) (%proc-dup-to in 0))
  (when (>= out 0) (%proc-dup-to out 1))
  (when (>= err 0) (%proc-dup-to err 2))
  (when (> dir-addr 0)
    (when (< (syscall3 80 dir-addr 0 0) 0) (syscall3 231 127 0 0)))
  (syscall6 13 13 sig-addr 0 8 0 0)        ; SIGPIPE -> SIG_DFL
  (syscall6 14 2 sig-addr 0 8 0 0)         ; SIG_SETMASK, empty
  (syscall3 59 path-addr argv-addr envp)
  (syscall3 231 127 0 0))

(defun %proc-poll-pair (pfd)
  "Wait, without a timeout, for one of the two pollfds at PFD.  Blocking, so a
   stop-the-world safe region.  Linux: ppoll(fds, 2, NULL, NULL); macOS: poll(2)."
  (%layout-if :darwin
              (%gc-safe-syscall6 (%proc-darwin-call 230) pfd 2 -1 0 0 0)
              (%gc-safe-syscall6 271 pfd 2 0 0 0 0)))

(defun %proc-drain (fd1 fd2)
  "Read FD1 and FD2 (-1 = none) to EOF together, so a child filling one pipe
   never deadlocks against us reading the other.  Returns (bytes1 . bytes2),
   each an (unsigned-byte 8) vector.  hosted-process.lisp's loop over
   %PROC-POLL-PAIR."
  (let* ((cap 65536)
         (buf (%proc-scratch (+ cap 16)))
         (pfd (+ buf cap))
         (o1 (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
         (o2 (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
         (a fd1) (b fd2))
    (when (= buf 0) (return-from %proc-drain (cons o1 o2)))
    (loop
      (when (and (< a 0) (< b 0)) (return nil))
      ;; struct pollfd {int fd; short events; short revents} x2; POLLIN = 1, on
      ;; both systems.  A negative fd is ignored by poll(2) and ppoll(2).
      (setf (mem-ref pfd :u32) (logand a #xFFFFFFFF))
      (setf (mem-ref (+ pfd 4) :u32) 1)
      (setf (mem-ref (+ pfd 8) :u32) (logand b #xFFFFFFFF))
      (setf (mem-ref (+ pfd 12) :u32) 1)
      (let ((r (%proc-poll-pair pfd)))
        (when (>= r 0)
          (let ((ra (mem-ref (+ pfd 6) :u16))
                (rb (mem-ref (+ pfd 14) :u16)))
            (when (and (>= a 0) (> ra 0))
              (let ((n (syscall3 0 a buf cap)))
                (cond ((> n 0) (dotimes (i n) (vector-push-extend (mem-ref (+ buf i) :u8) o1)))
                      ((= n -4) nil)
                      (t (setq a -1)))))
            (when (and (>= b 0) (> rb 0))
              (let ((n (syscall3 0 b buf cap)))
                (cond ((> n 0) (dotimes (i n) (vector-push-extend (mem-ref (+ buf i) :u8) o2)))
                      ((= n -4) nil)
                      (t (setq b -1)))))))))
    (%proc-unmap buf (+ cap 16))
    (cons o1 o2)))

;;; ---- pseudo-terminals, Linux AArch64 (macOS: net/hosted-process-darwin.lisp) ----

(defun %proc-openpt ()
  "posix_openpt(O_RDWR|O_NOCTTY|O_CLOEXEC) + unlockpt + ptsname: (master-fd . N),
   the slave being /dev/pts/N, or a negative errno.  hosted-process.lisp's, with
   openat for open."
  (let* ((buf (%proc-scratch 32)))
    (if (= buf 0)
        -12
        (progn
          (%proc-put-cstr "/dev/ptmx" buf)
          (let ((fd (syscall6 257 -100 buf (logior 2 #x100 (%proc-o-cloexec)) 0 0 0)))
            (if (< fd 0)
                (progn (%proc-unmap buf 32) fd)
                (progn
                  (setf (mem-ref (+ buf 16) :u32) 0)
                  (let ((r1 (syscall3 16 fd #x40045431 (+ buf 16))))
                    (setf (mem-ref (+ buf 16) :u32) 0)
                    (let ((r2 (if (< r1 0) r1 (syscall3 16 fd #x80045430 (+ buf 16)))))
                      (let ((n (mem-ref (+ buf 16) :u32)))
                        (%proc-unmap buf 32)
                        (if (< r2 0)
                            (progn (syscall3 3 fd 0 0) r2)
                            (cons fd n))))))))))))

(defun %proc-child-2 (path-addr argv-addr envp dir-addr in out err sig-addr tty-addr)
  "hosted-process.lisp's pty child, with openat for open and %PROC-DUP-TO.
   Syscalls on fixnums only."
  (when (> tty-addr 0)
    (syscall3 112 0 0 0)                              ; setsid
    (let ((t-fd (syscall6 257 -100 tty-addr 2 0 0 0))) ; O_RDWR, a controlling tty
      (when (< t-fd 0) (syscall3 231 127 0 0))
      (syscall3 16 t-fd #x540E 0)                     ; TIOCSCTTY
      (%proc-dup-to t-fd 0)
      (%proc-dup-to t-fd 1)
      (%proc-dup-to t-fd 2)
      (when (> t-fd 2) (syscall3 3 t-fd 0 0))))
  (when (>= in 0) (%proc-dup-to in 0))
  (when (>= out 0) (%proc-dup-to out 1))
  (when (>= err 0) (%proc-dup-to err 2))
  (when (> dir-addr 0)
    (when (< (syscall3 80 dir-addr 0 0) 0) (syscall3 231 127 0 0)))
  (syscall6 13 13 sig-addr 0 8 0 0)        ; SIGPIPE -> SIG_DFL
  (syscall6 14 2 sig-addr 0 8 0 0)         ; SIG_SETMASK, empty
  (syscall3 59 path-addr argv-addr envp)
  (syscall3 231 127 0 0))
