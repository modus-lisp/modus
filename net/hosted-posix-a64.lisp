;;;; hosted-posix-a64.lisp — the SB-POSIX / UIOP floor (the %SBS-* calls) on hosted AArch64.
;;;;
;;;; net/hosted-sockets-post.lisp is that floor on x86-64 and is not in the AArch64 image, so
;;;; there SB-POSIX:STAT, UIOP:GETCWD, UIOP:CHDIR ... answered UNDEFINED-FUNCTION (and
;;;; (require :asdf) warned about each).  These are the same names and contracts.  They are
;;;; COMPILED INTO THE IMAGE because the shims that call them are evaluated at runtime, and a
;;;; runtime-compiled function that issues a syscall can get the syscall number back
;;;; (hosted-sockets-post.lisp, THE SYSCALL FLOOR).
;;;;
;;;; Numbers are x86-64's, as everywhere in the runtime, in the *AT form where AArch64 has
;;;; only that (newfstatat 262, unlinkat 263, symlinkat 266, readlinkat 267, fchmodat 268,
;;;; openat 257); translate-aarch64 remaps them.  On macOS the host translates the Linux
;;;; AArch64 call, which keeps Linux's flags, signal numbers and struct stat -- what the
;;;; shims expect.  The few calls the host does not carry (fchmodat, symlinkat, getuid,
;;;; getgid, fsync) are made natively there (%PROC-DARWIN-CALL, net/hosted-process-a64).

(defun %sbs-path-cstr (path)
  "PATH as a NUL-terminated C string in this CPU's own scratch.  0 if it is too
   long -- refused rather than truncated into a different filename."
  (%cstr-percpu path))

(defun %sbs-stat-word (buf which)
  "One field of the struct stat at BUF -- the generic Linux layout, which AArch64 uses
   and the macOS host translates Darwin's into: WHICH 0 mode, 1 uid, 2 gid, 3 inode,
   4 size, 5 mtime, 6 ctime, 7 atime (seconds), 8 dev, 9 nlink."
  (cond ((= which 0) (mem-ref (+ buf 16) :u32))
        ((= which 1) (mem-ref (+ buf 24) :u32))
        ((= which 2) (mem-ref (+ buf 28) :u32))
        ((= which 3) (%gc-read64 (+ buf 8)))
        ((= which 4) (%gc-read64 (+ buf 48)))
        ((= which 5) (%gc-read64 (+ buf 88)))
        ((= which 6) (%gc-read64 (+ buf 104)))
        ((= which 7) (%gc-read64 (+ buf 72)))
        ((= which 8) (%gc-read64 buf))
        (t (mem-ref (+ buf 20) :u32))))

(defun %sbs-stat-field (path which &optional (nr 4))
  "stat(2) or, NR 6 (x86-64's lstat), lstat(2) -- newfstatat, AT_SYMLINK_NOFOLLOW for
   lstat -- returning ONE field (see %SBS-STAT-WORD).  A negative return is -errno."
  (let ((buf (%struct-scratch))
        (p (%sbs-path-cstr path)))
    (if (or (zerop buf) (zerop p))
        -36
        (let ((r (syscall6 262 -100 p buf (if (= nr 6) #x100 0) 0 0)))
          (if (< r 0) r (%sbs-stat-word buf which))))))

(defun %sbs-fstat-field (fd which)
  "fstat(2) on descriptor FD, returning ONE field, or -errno."
  (let ((buf (%struct-scratch)))
    (if (zerop buf)
        -12
        (let ((r (syscall3 5 fd buf 0)))
          (if (< r 0) r (%sbs-stat-word buf which))))))

(defun %sbs-chmod (path mode)
  (let ((p (%sbs-path-cstr path)))
    (if (zerop p)
        -36
        (%layout-if :darwin
                    (syscall6 (%proc-darwin-call 15) p mode 0 0 0 0)    ; chmod
                    (syscall6 268 -100 p mode 0 0 0)))))                ; fchmodat

(defun %sbs-unlink (path)
  (let ((p (%sbs-path-cstr path)))
    (if (zerop p) -36 (syscall6 263 -100 p 0 0 0 0))))                  ; unlinkat

;;; getcwd(2) / chdir(2), for UIOP:GETCWD and UIOP:CHDIR (net/asdf-interface.lisp).
;;; The cwd lands in this thread's 4 KB I/O staging page (%FS-IO-PAGE); a longer path
;;; answers NIL (ERANGE) rather than a truncated -- i.e. different -- directory.
(defun %sbs-getcwd ()
  (let* ((buf (%fs-io-page))
         (r (syscall3 79 buf 4000 0)))
    (if (< r 0)
        nil
        (let ((len 0))
          (loop
            (when (or (>= len 3999) (= (mem-ref (+ buf len) :u8) 0)) (return nil))
            (setq len (+ len 1)))
          (let ((s (%make-string-array len)) (i 0))
            (loop
              (when (>= i len) (return s))
              (%prim-aset s i (mem-ref (+ buf i) :u8))
              (setq i (+ i 1))))))))

(defun %sbs-chdir (path)
  (let ((p (%sbs-path-cstr path)))
    (if (zerop p) -36 (syscall3 80 p 0 0))))

(defun %sbs-getuid () (%layout-if :darwin (syscall6 (%proc-darwin-call 24) 0 0 0 0 0 0) (syscall3 102 0 0 0)))
(defun %sbs-getgid () (%layout-if :darwin (syscall6 (%proc-darwin-call 47) 0 0 0 0 0 0) (syscall3 104 0 0 0)))
(defun %sbs-getpid () (syscall3 39 0 0 0))

;;; open(2) and fsync(2) can block (a FIFO, a slow disk), so they are stop-the-world safe
;;; regions.  FLAGS are Linux's O_* values (the SB-POSIX constants); the host translates.
(defun %sbs-open-path (path flags mode)
  (let ((p (%sbs-path-cstr path)))
    (if (zerop p) -36 (%gc-safe-syscall6 257 -100 p flags mode 0 0))))
(defun %sbs-fsync (fd)
  (%layout-if :darwin
              (%gc-safe-syscall6 (%proc-darwin-call 95) fd 0 0 0 0 0)
              (%gc-safe-block-3 74 fd 0 0)))
;;; SIGNAL is a Linux number (SB-POSIX's); the macOS host translates it.
(defun %sbs-kill (pid sig) (syscall3 62 pid sig 0))

(defun %sbs-symlink (target link)
  "symlink(2): LINK becomes a symbolic link to TARGET."
  (let ((b (%struct-scratch)))
    (if (or (zerop b) (> (length target) 250))
        -36
        (progn
          (%string-to-cstr target b)
          (let ((p (%sbs-path-cstr link)))
            (if (zerop p)
                -36
                (%layout-if :darwin
                            (syscall6 (%proc-darwin-call 57) b p 0 0 0 0)       ; symlink
                            (syscall6 266 b -100 p 0 0 0))))))))               ; symlinkat

(defun %sbs-readlink (path)
  "readlink(2): the link's target as a string, or -errno."
  (let ((b (%struct-scratch))
        (p (%sbs-path-cstr path)))
    (if (or (zerop b) (zerop p))
        -36
        (let ((n (syscall6 267 -100 p b 255 0 0)))                          ; readlinkat
          (if (< n 0)
              n
              (let ((v (make-array n :element-type '(unsigned-byte 8))) (i 0))
                (loop (when (>= i n) (return nil))
                      (setf (aref v i) (mem-ref (+ b i) :u8))
                      (setq i (+ i 1)))
                (%it-utf8-bytes-to-string v)))))))
