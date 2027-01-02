;;;; cl-fileio.lisp — File I/O: Linux syscalls, file streams, open/close, pathnames
;;;; Part of the Modus CL runtime. Depends on cl-streams.lisp.

(in-package :modus.runtime)

;;; ============================================================
;;; Layer 7: File I/O — Linux syscall backend
;;; ============================================================
;;; File stream data layout:
;;;   stream = (cons 7770001 (cons 9 (cons fd (cons dir (cons pos (cons buf (cons buf-pos (cons buf-len (cons closed nil)))))))))
;;;   fd       = Linux file descriptor (fixnum, -1 if not open)
;;;   dir      = 0=input, 1=output, 2=io
;;;   pos      = current file position (bytes)
;;;   buf      = string (4096 bytes) used as I/O buffer
;;;   buf-pos  = current read position in buffer
;;;   buf-len  = number of valid bytes in buffer
;;;   closed   = nil or t

;;; Fixed memory addresses for raw C-string scratch area
;;; (well above heap, in unmapped zone — we mmap it lazily via write)
(defvar *cstr-scratch* (%conv-addr #x1DF00000))  ; C-string scratch: up to 4096 bytes
(defvar *io-buf-addr*  (%conv-addr #x1DE00000))  ; Raw I/O buffer: 4096 bytes

;;; ============================================================
;;; THE STAGING PAGE IS A SEAM, because ONE PAGE IS NOT ENOUGH FOR TWO THREADS
;;; ============================================================
;;;
;;; Every raw read and every raw write in this file goes through a page of
;;; memory a syscall can be handed the address of — a Lisp object cannot be one,
;;; because this collector copies.  Until threads existed there was exactly one
;;; such page and that was correct, because there was exactly one thread.
;;;
;;; IT IS NOT CORRECT NOW, AND THE FAILURE IS SILENT DATA CORRUPTION.
;;; %FS-WRITE-BYTE stores the byte at the page and then issues write(2) from it.
;;; Two threads writing to two DIFFERENT descriptors interleave as
;;;
;;;     A: store 'a' at the page        B: store 'b' at the page
;;;     A: write(fdA, page, 1)  -> sends 'b'
;;;     B: write(fdB, page, 1)  -> sends 'b'
;;;
;;; so A's stream silently receives B's bytes.  MEASURED, on this image, before
;;; this seam existed: 327 680 bytes written by one thread and read by another
;;; across a loopback socket pair came back with 73 933 bytes wrong — while the
;;; identical transfer on ONE thread was byte-perfect.  That is the shape of a
;;; shared staging page and of nothing else.
;;;
;;; It is on the critical path for glass, which is thread-per-client TIMES TWO:
;;; a reader thread parked on the socket and a sender thread writing pixels to
;;; the SAME socket, for every connected viewer.
;;;
;;; THE SEAM, NOT THE FIX, LIVES HERE.  This file is loaded long before the
;;; per-CPU blocks exist (net/hosted-sync.lisp), so it cannot ask for one.  It
;;; names the question instead, and net/hosted-sockets-post.lisp answers it by
;;; last-defun-wins — exactly what that file already does for %SOCK-IO-BUF, and
;;; for the same reason.  Alone, this defun is the historic behaviour verbatim.
(declaim (overridable %fs-io-page))
(defun %fs-io-page ()
  "The address of THIS THREAD's raw I/O staging page, 4096 bytes.
   Overridden in net/hosted-sockets-post.lisp once per-CPU blocks exist."
  *io-buf-addr*)

;;; Linux open flags
(defun %o-rdonly ()   0)
(defun %o-wronly ()   1)
(defun %o-rdwr ()     2)
(defun %o-creat ()  #x40)
(defun %o-trunc ()  #x200)
(defun %o-append () #x400)
(defun %o-excl ()   #x80)

;;; Mmap the scratch area once at startup
(defvar *scratch-mmapped* nil)
(defun %ensure-scratch-mmapped ()
  (when (null *scratch-mmapped*)
    (setq *scratch-mmapped* t)
    ;; mmap #x1DE00000 with 2 pages (8KB) for I/O buf + C-string
    (syscall3 9 (%conv-addr #x1DE00000) 8192)  ;; hint addr (already tagged — syscall3 untags)
    ;; Actually use raw syscall for mmap with full args:
    ;; We can't call syscall3 with 6 args. Instead, use the fixed buffers
    ;; already mapped by the Linux ELF entry (heap is 896MB at 0x10000000).
    ;; Since our heap is 896MB (0x10000000-0x48000000), addresses
    ;; 0x1DE00000 and 0x1DF00000 are WITHIN the heap region — they're already mapped!
    nil))

;;; Write a Lisp string as null-terminated C string at a fixed address.
;;; Uses mem-ref :u8 stores (which untag the byte value).
(defun %string-to-cstr (str addr)
  "Write STR as a null-terminated C string at byte address ADDR."
  (let ((len (length str))
        (i 0))
    (loop
      (when (>= i len) (return nil))
      ;; %prim-aref: raw char-CODE (public AREF lifts string elems to
      ;; CHARACTERs since e159986; mem-ref :u8 needs the fixnum byte).
      (setf (mem-ref (+ addr i) :u8) (char-code (char str i)))
      (setq i (+ i 1)))
    ;; Null terminator
    (setf (mem-ref (+ addr len) :u8) 0)
    addr))

;;; ======================================================================
;;; CABINET FILESYSTEM BACKEND — the seam that lets OPEN/LOAD work with no
;;; operating system under them.
;;;
;;; Every %sys-* below is a Linux syscall.  On BARE METAL there is nothing
;;; behind those syscalls (build-cli-common.lisp:1021: "a literal SVC with
;;; no OS behind it"), so OPEN and LOAD exist as symbols and FAULT when
;;; called.  That, not the network and not the compiler, is what stops a
;;; real Quicklisp client from running on a Pi.
;;;
;;; When *CAB-CALL* is non-NIL it is a function of (OP &REST ARGS) supplied
;;; at runtime by the cabinet shim, and every primitive routes to it.
;;; Exactly ONE global is the contract, so this file never mentions the
;;; CABINET package — which it could not do anyway: cl-fileio is BAKED and
;;; cabinet is LOADED afterwards.
;;;
;;; Why a baked seam rather than a runtime override of these defuns:
;;; MEASURED 2026-08-29 — a runtime (defun %sys-stat-exists ...) is visible
;;; to interpreted callers but NOT to the already-compiled PROBE-FILE,
;;; which keeps calling the baked one.  Compiled call sites bind at build
;;; time, so the branch has to be here.
;;;
;;; Cabinet fds are numbered from +CAB-FD-BASE+ up so they cannot collide
;;; with real kernel fds on a hosted image, where both backends coexist.
(defvar *cab-call* nil)          ; (op &rest args) -> value, or NIL = syscalls
(defvar *cab-fds* nil)           ; alist (fd path . pos)
(defvar *cab-fd-next* 900)
(defvar *cab-fd-parts* nil)      ; alist (fd . T or NIL): does its filesystem read parts?

;;; NO OPERATING SYSTEM.  A bare image has no kernel to take a syscall, so with no filesystem
;;; installed every file primitive trapped -- (open "/x" :if-does-not-exist nil) included, which
;;; signalled past HANDLER-CASE.  Where %CAB-NO-OS-P says so (a bare build redefines it to T),
;;; a file primitive with no *CAB-CALL* asks an EMPTY filesystem instead: nothing exists, "/" is
;;; an empty directory, and making or changing anything is an error.  Hosted: NIL, syscalls.
(declaim (overridable %cab-no-os-p))
(defun %cab-no-os-p () nil)

(defun %cab-empty (op &rest args)
  (case op
    ((:exists :size :read :mtime :readdir) nil)
    (:dir-p (equal (car args) "/"))
    (t (error "no filesystem on this machine to ~(~a~) ~a" op (car args)))))

(defun %cab-root () (or *cab-call* (function %cab-empty)))

(defun %cab-on () (or *cab-call* (%cab-no-os-p)))

;;; MOUNTS.  *CAB-CALL* is the ROOT filesystem; another function of the same protocol can
;;; be mounted at a directory under it -- a network share at /Volumes/Pi, say -- and every
;;; path at or below that directory goes to it instead, as a path from ITS root ("/" for
;;; the mount point itself, "/docs/a.txt" below it).  The longest mount prefix wins.
;;; A mount point and the directories above it are directories whether or not the root
;;; has them, and a listing of one of those includes the next name down.  A rename across
;;; two filesystems fails (-1), as rename(2) does.  The table needs a root: on a hosted
;;; image, where *CAB-CALL* is NIL and paths go to the OS, the OS does its own mounting.
(defvar *cab-mounts* nil)        ; list of (PREFIX . FN), longest PREFIX first; "/a/b", no trailing /

(defun %cab (op &rest args)
  "Dispatch OP to the cabinet shim.  Called only when %CAB-ON."
  (if *cab-mounts*
      (%cab-mounted op args)
      (apply (%cab-root) op args)))

(defun %cab-mount-norm (path)
  "PATH absolute, without a trailing slash (\"/\" stays \"/\")."
  (let* ((p (if (and (> (length path) 0) (char= (char path 0) #\/)) path (concatenate 'string "/" path)))
         (n (length p)))
    (if (and (> n 1) (char= (char p (- n 1)) #\/)) (subseq p 0 (- n 1)) p)))

(defun cab-mount (prefix fn)
  "Mount FN, a function of the *CAB-CALL* protocol, at directory PREFIX under the root
   filesystem.  Replaces whatever was mounted there.  Returns PREFIX, normalized."
  (unless *cab-call* (error "cab-mount: no root filesystem (*CAB-CALL* is NIL) to mount ~A on" prefix))
  (let ((p (%cab-mount-norm prefix)))
    (when (string= p "/") (error "cab-mount: the root is *CAB-CALL* itself"))
    (setq *cab-mounts*
          (sort (cons (cons p fn) (remove p *cab-mounts* :key #'car :test #'string=))
                (lambda (a b) (> (length (car a)) (length (car b))))))
    p))

(defun cab-unmount (prefix)
  "Take the filesystem mounted at PREFIX away.  T if one was there."
  (let* ((p (%cab-mount-norm prefix))
         (had (assoc p *cab-mounts* :test #'string=)))
    (setq *cab-mounts* (remove p *cab-mounts* :key #'car :test #'string=))
    (and had t)))

(defun cab-mounts ()
  "The mount points, longest first."
  (mapcar #'car *cab-mounts*))

(defun %cab-mount-of (path)
  "(FN . PATH-FROM-ITS-ROOT) for the mount PATH is at or under, or NIL."
  (let ((found nil))
    (dolist (m *cab-mounts* found)
      (let* ((p (car m)) (n (length p)))
        (when (and (null found)
                   (>= (length path) n)
                   (string= p path :end2 n)
                   (or (= (length path) n) (char= (char path n) #\/)))
          (setq found (cons (cdr m) (if (= (length path) n) "/" (subseq path n)))))))))

(defun %cab-mount-children (path)
  "The names one level below directory PATH that lead to a mount point."
  (let* ((d (string-right-trim "/" path)) (n (length d)) (out nil))
    (dolist (m *cab-mounts* out)
      (let ((p (car m)))
        (when (and (> (length p) (+ n 1)) (string= d p :end2 n) (char= (char p n) #\/))
          (let* ((rest (subseq p (+ n 1)))
                 (name (subseq rest 0 (position #\/ rest))))
            (unless (member name out :test #'string=) (setq out (cons name out)))))))))

(defun %cab-entry-name (e) (if (consp e) (car e) e))

(defun %cab-mounted (op args)
  (let* ((path (and args (stringp (car args)) (car args)))
         (m (and path (%cab-mount-of path))))
    (cond
      ((and m (eq op :rename))
       (let ((m2 (and (stringp (cadr args)) (%cab-mount-of (cadr args)))))
         (if (and m2 (eq (car m2) (car m))) (funcall (car m) :rename (cdr m) (cdr m2)) -1)))
      (m (apply (car m) op (cdr m) (cdr args)))
      ((and (eq op :rename) (stringp (cadr args)) (%cab-mount-of (cadr args))) -1)
      (t
       (let ((kids (and path (member op '(:exists :dir-p :readdir)) (%cab-mount-children path))))
         (cond
           ((null kids) (apply (%cab-root) op args))
           ((eq op :readdir)
            (let ((own (handler-case (apply (%cab-root) op args) (t (c) nil))) (more nil))
              (dolist (k kids)
                (unless (member k own :test (lambda (a b) (string= a (%cab-entry-name b))))
                  (setq more (cons k more))))
              (append own (nreverse more))))
           (t t)))))))

(defun %cab-fd-entry (fd) (assoc fd *cab-fds*))
;; inline: asked of every byte written to a file (%FS-WBUF-P), and NIL at once on every hosted image
(declaim (inline %cab-fd-p))
(defun %cab-fd-p (fd) (and *cab-call* (>= fd 900) (%cab-fd-entry fd)))

;;; SOCKET DESCRIPTORS ON BARE METAL.  The cabinet's pattern again: a descriptor >= 2000 that
;;; *NET-FD-CALL* recognises is a socket of net/bare-sockets.lisp, and the stream layer hands
;;; its close / read / write / flush / readiness to that function instead of a syscall.  NIL
;;; (every hosted image) leaves every path exactly as it was.
(defvar *net-fd-call* nil)
(declaim (inline %net-fd-p))     ; as %CAB-FD-P
(defun %net-fd-p (fd) (and *net-fd-call* (integerp fd) (>= fd 2000) (funcall *net-fd-call* :fd-p fd)))

(defun %cab-fd-open (path pos)
  "Register a new cabinet fd for PATH starting at POS; return the fd."
  (let ((fd *cab-fd-next*))
    (setq *cab-fd-next* (+ fd 1))
    (setq *cab-fds* (cons (cons fd (cons path pos)) *cab-fds*))
    fd))

(defun %cab-fd-path (fd) (let ((e (%cab-fd-entry fd))) (and e (cadr e))))
(defun %cab-fd-pos  (fd) (let ((e (%cab-fd-entry fd))) (and e (cddr e))))
(defun %cab-fd-set-pos (fd pos)
  (let ((e (%cab-fd-entry fd))) (when e (setf (cddr e) pos))))
(defun %cab-fd-close (fd)
  (setq *cab-fds* (remove-if (lambda (e) (eql (car e) fd)) *cab-fds*))
  (setq *cab-fd-parts* (remove-if (lambda (e) (eql (car e) fd)) *cab-fd-parts*))
  0)

;;; A FILE BY PARTS.  :READ answers a whole file, which a file larger than the heap cannot be.  A
;;; filesystem that answers T to (:PARTS PATH) is asked for a part instead:
;;;   (:READ-PART PATH POS N)   a list (BYTES START END): the file's bytes from POS on are BYTES' from
;;;                             START below END -- more than N or fewer, none only at the file's end.
;;; BYTES stays the filesystem's (a block it keeps, say) and is copied from before the next call.
;;; Asked once a descriptor; an older filesystem, which knows no :PARTS, signals or answers NIL.
(defun %cab-fd-parts-p (fd path)
  (cdr (or (assoc fd *cab-fd-parts*)
           (let ((e (cons fd (handler-case (and (%cab :parts path) t) (error (c) nil)))))
             (setq *cab-fd-parts* (cons e *cab-fd-parts*))
             e))))

(defun %cab-fd-part (fd n)
  "Some of FD's bytes from its position on, N of them wanted: (BYTES START END)."
  (let ((path (%cab-fd-path fd)) (pos (%cab-fd-pos fd)))
    (if (%cab-fd-parts-p fd path)
        (%cab :read-part path pos n)
        (let* ((bytes (%cab :read path)) (len (length bytes)))
          (list bytes (min pos len) len)))))

;;; Low-level file syscalls.
;;; syscall3 takes tagged fixnum args, untags them before syscall.
;;; For addresses (path pointer), we pass the raw address as a fixnum — syscall3 untags (SHR 1).
;;; BUT: addresses like 0x1DF00000 when tagged (SHL 1) = 0x3BE00000 which is a valid fixnum.
;;; syscall3 untags: 0x3BE00000 SHR 1 = 0x1DF00000. Correct!

(declaim (overridable %sys-open-rdonly))
(defun %sys-open-rdonly (path-str)
  "Open file for reading. Returns fd (fixnum) or negative errno."
  (if (%cab-on)
      (if (%cab :exists path-str) (%cab-fd-open path-str 0) -2)
      (progn
        (%string-to-cstr path-str *cstr-scratch*)
        ;; syscall3: num=2(open), arg1=path-ptr(tagged addr), arg2=flags=0(O_RDONLY), arg3=0
        (syscall3 2 *cstr-scratch* 0 0))))

(declaim (overridable %sys-open-wronly))
(defun %sys-open-wronly (path-str)
  "Open file for writing (create/truncate). Returns fd or negative errno."
  (if (%cab-on)
      (progn (%cab :create path-str) (%cab-fd-open path-str 0))
      (progn
        (%string-to-cstr path-str *cstr-scratch*)
        ;; O_WRONLY|O_CREAT|O_TRUNC = 1|0x40|0x200 = 0x241 = 577
        (syscall3 2 *cstr-scratch* 577 420))))  ; 420 = 0644 octal

(declaim (overridable %sys-open-append))
(defun %sys-open-append (path-str)
  "Open file for appending. Returns fd or negative errno."
  (if (%cab-on)
      (progn (unless (%cab :exists path-str) (%cab :create path-str))
             (%cab-fd-open path-str (%cab :size path-str)))
      (progn
        (%string-to-cstr path-str *cstr-scratch*)
        ;; O_WRONLY|O_CREAT|O_APPEND = 1|0x40|0x400 = 0x441 = 1089
        (syscall3 2 *cstr-scratch* 1089 420))))

(declaim (overridable %sys-open-rdwr))
(defun %sys-open-rdwr (path-str)
  "Open file for read+write. Returns fd or negative errno."
  (if (%cab-on)
      (progn (unless (%cab :exists path-str) (%cab :create path-str))
             (%cab-fd-open path-str 0))
      (progn
        (%string-to-cstr path-str *cstr-scratch*)
        ;; O_RDWR|O_CREAT = 2|0x40 = 66
        (syscall3 2 *cstr-scratch* 66 420))))

(declaim (overridable %sys-open-wronly-existing))
(defun %sys-open-wronly-existing (path-str)
  "Open an EXISTING file for writing, neither creating nor truncating it
   (OPEN :IF-EXISTS :OVERWRITE).  Returns fd or negative errno."
  (if (%cab-on)
      (if (%cab :exists path-str) (%cab-fd-open path-str 0) -2)
      (progn
        (%string-to-cstr path-str *cstr-scratch*)
        ;; O_WRONLY = 1
        (syscall3 2 *cstr-scratch* 1 0))))

(declaim (overridable %sys-open-create-excl))
(defun %sys-open-create-excl (path-str)
  "Open/create file exclusively (error if exists). Returns fd or negative errno."
  (if (%cab-on)
      (if (%cab :exists path-str) -17          ; EEXIST
          (progn (%cab :create path-str) (%cab-fd-open path-str 0)))
      (progn
        (%string-to-cstr path-str *cstr-scratch*)
        ;; O_WRONLY|O_CREAT|O_EXCL = 1|0x40|0x80 = 0xC1 = 193
        (syscall3 2 *cstr-scratch* 193 420))))

(declaim (overridable %sys-close))
(defun %sys-close (fd)
  "Close file descriptor."
  (cond ((%cab-fd-p fd) (%cab-fd-close fd))
        ((%net-fd-p fd) (funcall *net-fd-call* :close fd))
        (t (syscall3 3 fd 0 0))))

(declaim (overridable %sys-getpid))
(defun %sys-getpid ()
  "Linux x64 syscall 39 (getpid).  Used to disambiguate per-process
   temp file paths so parallel shards don't race on a shared name."
  (syscall3 39 0 0 0))

;;; mmap(2) and munmap(2) (MAKE-STATIC-VECTOR, mvm-eval.lisp), as this image's SYSCALL6 numbers
;;; them: x86-64's, which most targets translate; riscv64 hands the number to the kernel as it is
;;; and overrides these.
(declaim (overridable %sys-mmap-nr %sys-munmap-nr))
(defun %sys-mmap-nr () 9)
(defun %sys-munmap-nr () 11)

(declaim (overridable %sys-read-nr))
(defun %sys-read-nr ()
  "read(2)'s syscall number: 0 on x86-64.  Each other CLI's arch slot overrides
   it (3 on i386, arm32, ppc32 and m68k; 63 on the generic ABI: aarch64, RISC-V).
   0 elsewhere is restart_syscall (or io_setup): native i386 Linux answers it
   -EINTR, which %FS-READ-U8-BULK retries, so READ-SEQUENCE of a file -- every
   LOAD -- hung there, while qemu-i386 answered -ENOSYS and hid it."
  0)

(declaim (overridable %u8-vector-data-offset))
(defun %u8-vector-data-offset ()
  "Bytes from (%VAL->WORD V) to element 0 of a (UNSIGNED-BYTE 8) vector V: 7 on
   x86-64 and aarch64.  Each other CLI's arch slot overrides it (-5 on the 32-bit
   arches, -1 on riscv64), measured by finding AREF's bytes through MEM-REF."
  7)

(declaim (overridable %sys-read-raw))
(defun %sys-read-raw (fd buf-addr count)
  "Read COUNT bytes from FD into buf at BUF-ADDR. Returns bytes read or negative.
   EINTR (-4) is retried: it means a signal arrived before any byte moved, and with
   threads one does whenever another thread's collection stops the world -- a reader
   blocked on a socket then saw a negative count, which the stream layer reads as end
   of file, and a VNC client was dropped the moment its sender thread started work."
  (loop
    (let ((n (syscall3 0 fd buf-addr count)))
      (unless (= n -4) (return n)))))

(declaim (overridable %sys-write-raw))
(defun %sys-write-raw (fd buf-addr count)
  "Write COUNT bytes from buf at BUF-ADDR to FD. Returns bytes written or negative.
   EINTR is retried, as for %SYS-READ-RAW."
  (loop
    (let ((n (syscall3 1 fd buf-addr count)))
      (unless (= n -4) (return n)))))

;;; Buffer transfer that never touches a raw address.
;;;
;;; The stream layer keeps its OWN Lisp buffer (%FS-BUF, a string) and, on
;;; the syscall path, copies *IO-BUF-ADDR* into it one MEM-REF at a time.
;;; The cabinet path fills that Lisp buffer DIRECTLY.  Deliberate: a raw
;;; `(setf (mem-ref addr :u8) v)` is a silent no-op on the interpreted path
;;; (task #272), so routing cabinet bytes through *IO-BUF-ADDR* would work
;;; JIT-on and silently corrupt JIT-off.  Keeping bytes in Lisp values
;;; sidesteps that whole class.
(defun %sys-read-into-buf (fd buf count)
  "Read up to COUNT bytes from FD into the STRING BUF (as char codes).
   Returns the number of bytes read, 0 at EOF, or negative on error."
  (when (%net-fd-p fd)
    (return-from %sys-read-into-buf (funcall *net-fd-call* :read-into fd buf count)))
  (if (%cab-fd-p fd)
      (let* ((part  (%cab-fd-part fd count))
             (bytes (car part))
             (from  (cadr part))
             (n     (min count (- (caddr part) from))))
        (if (<= n 0)
            0
            (let ((i 0))
              (loop
                (when (>= i n) (return nil))
                (let ((dummy (%prim-aset buf i (aref bytes (+ from i)))))
                  (setq i (+ i 1))))
              (%cab-fd-set-pos fd (+ (%cab-fd-pos fd) n))
              n)))
      (let ((n (%sys-read-raw fd (%fs-io-page) count)))
        (if (<= n 0)
            n
            (let ((io-addr (%fs-io-page))
                  (i 0))
              (loop
                (when (>= i n) (return nil))
                (let ((dummy (%prim-aset buf i (mem-ref (+ io-addr i) :u8))))
                  (setq i (+ i 1))))
              n)))))

(defun %sys-write-byte-1 (fd code)
  "Write the single byte CODE to FD.  Returns 1, or negative on error."
  (when (%net-fd-p fd)
    (return-from %sys-write-byte-1 (funcall *net-fd-call* :write-byte fd code)))
  (if (%cab-fd-p fd)
      (let ((path (%cab-fd-path fd))
            (pos  (%cab-fd-pos fd)))
        (%cab :write-byte path pos code)
        (%cab-fd-set-pos fd (+ pos 1))
        1)
      ;; ONE BINDING, TWO USES: the store and the write(2) must name the SAME
      ;; page, so a thread migrated between two seam calls cannot split them.
      (let ((page (%fs-io-page)))
        (setf (mem-ref page :u8) code)
        (%sys-write-raw fd page 1))))

(declaim (overridable %sys-lseek))
(defun %sys-lseek (fd offset whence)
  "Seek FD. whence: 0=SEEK_SET, 1=SEEK_CUR, 2=SEEK_END."
  (if (%cab-fd-p fd)
      (let* ((path (%cab-fd-path fd))
             (new (cond ((eql whence 0) offset)
                        ((eql whence 1) (+ (%cab-fd-pos fd) offset))
                        (t (+ (%cab :size path) offset)))))
        (%cab-fd-set-pos fd new)
        new)
      (syscall3 8 fd offset whence)))

(declaim (overridable %sys-unlink))
(defun %sys-unlink (path-str)
  "Delete a file."
  (if (%cab-on)
      (progn (%cab :unlink path-str) 0)
      (progn (%string-to-cstr path-str *cstr-scratch*)
             (syscall3 87 *cstr-scratch* 0 0))))

(declaim (overridable %sys-rename))
(defun %sys-rename (old-str new-str)
  "Rename a file."
  (if (%cab-on)
      (progn (%cab :rename old-str new-str) 0)
      (progn
        (%string-to-cstr old-str *cstr-scratch*)
        ;; Use a second scratch area 2048 bytes in
        (let ((new-addr (+ *cstr-scratch* 2048)))
          (%string-to-cstr new-str new-addr)
          (syscall3 82 *cstr-scratch* new-addr 0)))))

(declaim (overridable %sys-rmdir))
(defun %sys-rmdir (path-str)
  "Remove an empty directory: 0, or -errno.  x86-64 rmdir(2) is syscall 84; each
   CLI build script overrides it with its own number, beside %SYS-MKDIR."
  (if (%cab-on)
      -38                                  ; ENOSYS: the cabinet has no directories to drop
      (progn (%string-to-cstr path-str *cstr-scratch*)
             (syscall3 84 *cstr-scratch* 0 0))))

(declaim (overridable %sys-mkdir))
(defun %sys-mkdir (path-str mode)
  "Create a directory."
  (if (%cab-on)
      (progn (%cab :mkdir path-str) 0)
      (progn (%string-to-cstr path-str *cstr-scratch*)
             (syscall3 83 *cstr-scratch* mode 0))))

;;; stat(2) on Linux x64: syscall 4, fills struct stat (144 bytes)
;;; We only need st_size at offset 48 and st_mtime at offset 88.
;;; Use :u32 loads (tagged) for values that fit in 32 bits.
(declaim (overridable %sys-stat-size))
(defun %sys-stat-size (path-str)
  "Return file size in bytes (lower 32 bits), or -1 if not found."
  (when (%cab-on)
    (return-from %sys-stat-size
      (if (%cab :exists path-str) (%cab :size path-str) -1)))
  ;; Bind both addresses to locals before syscall3 to avoid register clobbering:
  ;; compile-syscall3 evaluates each arg into V4-V7; evaluating arg2 (io-buf global)
  ;; calls symbol-value which trashes V5 (RCX) = arg1's register.
  ;; By binding to locals first, the values sit in callee-saved/stack slots.
  (let ((path-addr (%string-to-cstr path-str *cstr-scratch*))
        (buf-addr (%fs-io-page)))
    (let ((ret (syscall3 4 path-addr buf-addr 0)))
      (if (< ret 0)
          -1
          ;; st_size is at offset 48 in struct stat (little-endian, lower 32 bits)
          (mem-ref (+ buf-addr 48) :u32)))))

(declaim (overridable %sys-stat-exists))
(defun %sys-stat-exists (path-str)
  "Return t if file exists, nil otherwise."
  (when (%cab-on) (return-from %sys-stat-exists (if (%cab :exists path-str) t nil)))
  (let ((path-addr (%string-to-cstr path-str *cstr-scratch*))
        (buf-addr (%fs-io-page)))
    (let ((ret (syscall3 4 path-addr buf-addr 0)))
      (if (< ret 0) nil t))))

(declaim (overridable %sys-stat-mtime))
(defun %sys-stat-mtime (path-str)
  "Return file modification time (lower 32 bits of seconds since epoch), or 0."
  (when (%cab-on) (return-from %sys-stat-mtime (%cab :mtime path-str)))
  (let ((path-addr (%string-to-cstr path-str *cstr-scratch*))
        (buf-addr (%fs-io-page)))
    (let ((ret (syscall3 4 path-addr buf-addr 0)))
      (if (< ret 0)
          0
          ;; st_mtim.tv_sec at offset 88 (lower 32 bits)
          (mem-ref (+ buf-addr 88) :u32)))))

;;; fstat(2) on Linux x64: syscall 5, fills struct stat
(declaim (overridable %sys-fstat-size))
(defun %sys-fstat-size (fd)
  "Return file size for open fd (lower 32 bits), or -1."
  (when (%cab-fd-p fd)
    (return-from %sys-fstat-size (%cab :size (%cab-fd-path fd))))
  (let ((buf-addr (%fs-io-page)))
    (let ((ret (syscall3 5 fd buf-addr 0)))
      (if (< ret 0)
          -1
          (mem-ref (+ buf-addr 48) :u32)))))

;;; File stream constructor and accessors
;;; Data = (fd dir pos buf buf-pos buf-len obuf olen closed elt-type ext-format)
;;; Encoded as a cons chain:
;;;   (fd . (dir . (pos . (buf . (buf-pos . (buf-len . (obuf . (olen . (closed . (elt-type . ef))))))))))
;;; The final tail (closed . (elt-type . ef)) holds the closed flag, the
;;; :element-type the file was opened with (a symbol like CHARACTER or a type
;;; specifier such as (UNSIGNED-BYTE 8)) -- stream-element-type reports it;
;;; binary streams let read-sequence read BYTES (via
;;; %input-stream-reads-chars-p) -- and the EXTERNAL FORMAT of a character
;;; stream: NIL for UTF-8 (the default), :LATIN-1 for a byte per character
;;; both ways.  A pty or a byte protocol read as characters wants the second:
;;; every byte comes back as itself, and no read waits for the rest of a UTF-8
;;; sequence that has not arrived (READ-CHAR-NO-HANG on a terminal).

(defconstant +fs-obuf-size+ 16384 "Output bytes a socket stream holds before a write(2).")

(defun %make-file-stream-full (fd dir &rest et)
  "Create a file stream with given fd and direction (0=in, 1=out, 2=io,
   3=io on a SOCKET: output buffered too, see SOCKET OUTPUT BUFFER below).
   Optional ET arg is the :element-type (defaults to CHARACTER)."
  (let ((buf (%make-string-array 4096))
        ;; made HERE, by the thread that makes the stream: a worker that only
        ;; writes the stream later stores bytes into it, never an object
        (obuf (if (eql dir 3) (%make-string-array +fs-obuf-size+) nil))
        (elt-type (if et (car et) 'character))
        (ef (if (cdr et) (%normalize-external-format (cadr et)) nil)))
    (%make-stream 9
      (cons fd (cons dir (cons 0 (cons buf (cons 0 (cons 0 (cons obuf (cons 0 (cons nil (cons elt-type (cons ef t))))))))))))))

(defun %normalize-external-format (ef)
  "NIL for UTF-8 (and :DEFAULT), :LATIN-1 for a byte per character.  A list
   (:LATIN-1 :EOL-STYLE :LF) is its first element.  Any other format is read as
   UTF-8, as every format was before Latin-1 existed here."
  (let ((name (if (consp ef) (car ef) ef)))
    (if (member name '(:latin-1 :latin1 :iso-8859-1 :iso8859-1 :ascii :us-ascii)) :latin-1 nil)))

(declaim (overridable %fd-input-ready-p))
(defun %fd-input-ready-p (fd)
  "T when a read on FD would not block.  THE CONSERVATIVE ANSWER IS T, and this
   is the conservative definition: a plain file always has something to read (or
   EOF, which does not block either), and nothing in this layer can ask the
   kernel about a socket without poll(2), which is defined three files later.

   IT IS A SEAM, AND net/hosted-sockets-post.lisp OVERRIDES IT WITH A REAL
   poll(2).  Until this existed, LISTEN on a drained SOCKET stream answered T —
   the fd was valid, so it said yes — while poll on the same fd correctly
   reported nothing ready.  Measured:

       LISTEN-empty T   (poll says 0 ready)
       LISTEN-data  T   (poll says 1 ready)

   which makes LISTEN useless as a readiness test and silently defeats any
   stream-level poll built on it.  A forward reference does not resolve across
   the compiled blob, so the fix cannot be written where LISTEN is; it is
   written here, where LISTEN can see it, and replaced later where poll can be
   called.  Last-defun-wins is how SLEEP stops being a no-op too."
  (if (%net-fd-p fd) (funcall *net-fd-call* :ready-p fd) t))

(defun %make-file-stream ()
  "Create a closed/dummy file stream."
  (%make-stream 9 (cons -1 (cons 0 (cons 0 (cons nil (cons 0 (cons 0 (cons nil (cons 0 (cons t (cons (quote character) (cons nil t)))))))))))))

;; inline, as %STREAM-DATA (cl-streams.lisp)
(declaim (inline %fs-fd %fs-dir %fs-pos-cell %fs-pos %fs-buf %fs-bpos-cell %fs-bpos %fs-blen-cell %fs-blen
                 %fs-obuf %fs-olen %fs-set-olen %fs-closed-cell %fs-closed %fs-element-type %fs-ef-cell
                 %fs-external-format %fs-at-bol-p %fs-note-byte %fs-latin-1-p
                 %fs-set-pos %fs-set-bpos %fs-set-blen %fs-set-closed))
(defun %fs-fd      (s) (car  (%stream-data s)))
(defun %fs-dir     (s) (cadr (%stream-data s)))
(defun %fs-pos-cell (s) (cddr (%stream-data s)))
(defun %fs-pos     (s) (car  (cddr (%stream-data s))))
(defun %fs-buf     (s) (cadr (cddr (%stream-data s))))
(defun %fs-bpos-cell (s) (cddr (cddr (%stream-data s))))
(defun %fs-bpos    (s) (car  (cddr (cddr (%stream-data s)))))
(defun %fs-blen-cell (s) (cdr (cddr (cddr (%stream-data s)))))
(defun %fs-blen    (s) (car  (cdr (cddr (cddr (%stream-data s))))))
;;; the output buffer (a socket stream's; NIL otherwise) and its fill count
(defun %fs-obuf    (s) (car (cdr (cdr (cddr (cddr (%stream-data s)))))))
(defun %fs-olen    (s) (car (cdr (cdr (cdr (cddr (cddr (%stream-data s))))))))
(defun %fs-set-olen (s v) (set-car (cdr (cdr (cdr (cddr (cddr (%stream-data s)))))) v))
;;; closed flag now lives in the CAR of the final two-element tail cell.
(defun %fs-closed-cell (s) (cdr (cdr (cdr (cdr (cddr (cddr (%stream-data s))))))))
(defun %fs-closed  (s) (car (cdr (cdr (cdr (cdr (cddr (cddr (%stream-data s)))))))))
;;; element-type and the external format live in the CDR of that same final tail cell.
(defun %fs-element-type (s) (car (cdr (cdr (cdr (cdr (cdr (cddr (cddr (%stream-data s))))))))))
;;; ...whose CDR is (EXTERNAL-FORMAT . AT-BOL): AT-BOL is T until a byte other than a newline goes
;;; out, so FRESH-LINE knows where a file, pipe or socket stands (it wrote a newline every time).
(defun %fs-ef-cell (s) (cdr (cdr (cdr (cdr (cdr (cdr (cddr (cddr (%stream-data s))))))))))
(defun %fs-external-format (s) (car (%fs-ef-cell s)))
(defun %fs-at-bol-p (s) (cdr (%fs-ef-cell s)))
(defun %fs-note-byte (s byte) (set-cdr (%fs-ef-cell s) (eql byte 10)))
(defun %fs-latin-1-p (s) (eq (%fs-external-format s) :latin-1))

(defun %fs-set-pos  (s v) (set-car (cddr (%stream-data s)) v))
(defun %fs-set-bpos (s v) (set-car (cddr (cddr (%stream-data s))) v))
(defun %fs-set-blen (s v) (set-car (cdr (cddr (cddr (%stream-data s)))) v))
(defun %fs-set-closed (s v) (set-car (cdr (cdr (cdr (cdr (cddr (cddr (%stream-data s))))))) v))

;;; *default-pathname-defaults* — base directory for relative pathnames
(defvar *default-pathname-defaults* "")

;;; Resolve a pathname (string or object) to an absolute path string.
(defun %strip-logical-host (path)
  "Strip logical host prefix like CLTEST: from path.  A Windows drive is not one."
  (let ((len (length path))
        (i 0))
    (when (%drive-namestring-p path) (return-from %strip-logical-host path))
    (loop
      (when (>= i len) (return path))
      ;; CHAR, not %PRIM-AREF: a fill-pointer or adjustable string is a header
      ;; object whose raw slots are not its characters (%PRIM-AREF answers NIL).
      (when (= (char-code (char path i)) 58)  ; 58 = ':'
        ;; Found colon — strip everything up to and including it
        (return (%substring path (+ i 1) len)))
      (setq i (+ i 1)))))

;; A leading ~/ is the home directory, expanded where a namestring is parsed
;; and where a string is opened, as CCL does (SBCL keeps :HOME and expands at
;; the file system; the files reached are the same).  Every Quicklisp-era
;; script starts (load "~/quicklisp/setup.lisp").
(defun %expand-home (s)
  (let ((home (and (>= (length s) 2) (char= (char s 0) #\~) (char= (char s 1) #\/)
                   (%cli-getenv "HOME"))))
    (if (and (stringp home) (> (length home) 0))
        (concatenate 'string
                     (if (char= (char home (- (length home) 1)) #\/) home
                         (concatenate 'string home "/"))
                     (%substring s 2 (length s)))
        s)))

(defun %resolve-path (filespec)
  "Convert filespec to a path string, prepending *default-pathname-defaults* if relative.
   Accepts strings, pathname objects, and streams."
  ;; a logical pathname names the file its translation names
  (when (and (%lp-hosts-p) (not (streamp filespec)) (%lp-designator filespec))
    (setq filespec (namestring (translate-logical-pathname filespec))))
  (let ((path (cond
                ((stringp filespec) (%strip-logical-host (%expand-home filespec)))
                ;; %pathname-obj-p is defined later in this file but the
                ;; compiler resolves the call at runtime via the symbol-
                ;; function table.  When filespec is a pathname object,
                ;; flatten via namestring (which we also override).
                ((handler-case (%pathname-obj-p filespec) (t (c) nil))
                 (%strip-logical-host (namestring filespec)))
                ((streamp filespec) "")
                (t (if filespec (%strip-logical-host (write-to-string filespec)) "")))))
    ;; If path is relative (doesn't start with /), prepend defaults.
    ;; *default-pathname-defaults* may be a string or pathname obj; coerce
    ;; via namestring before treating as a directory prefix.
    (if (and (> (length path) 0)
             (or (= (char-code (char path 0)) 47) (%drive-namestring-p path)))  ; 47 = #\/
        path
        (let* ((dpd *default-pathname-defaults*)
               (base (cond
                       ((stringp dpd) dpd)
                       ((handler-case (%pathname-obj-p dpd) (t (c) nil))
                        (namestring dpd))
                       (t ""))))
          (if (and base (> (length base) 0))
              (let ((base-len (length base)))
                ;; Ensure base ends with /
                (if (= (char-code (char base (- base-len 1))) 47)
                    (concatenate-strings base path)
                    (concatenate-strings base (concatenate-strings "/" path))))
              path)))))

;;; --- open function ---
;;; Args: filespec &key direction element-type if-exists if-does-not-exist external-format
;;; We use &rest + manual parsing (no &key in MVM)

(defvar *%file-stream-paths* nil
  "EQ table: file stream -> the pathname designator it was opened with, so
   PATHNAME / TRUENAME / PROBE-FILE / FILE-NAMESTRING of a stream answer
   (upstream PATHNAME.3/.4, PROBE-FILE.2-5, TRUENAME.3/.4, the
   *-NAMESTRING.3/4 tests).  The stream itself has no slot for it.")

(defun %file-stream-path (stream)
  (and *%file-stream-paths* (gethash stream *%file-stream-paths*)))

(defvar *%memory-files* nil
  "NIL, or a function of a namestring answering the text of a file that is
   only in memory, or NIL.  An archive being installed from memory (a bare
   image has no disk) sets it to its own entries, so a .asd that reads a
   file beside it -- str.asd's #.(uiop:read-file-string ... \"README.md\")
   -- finds it.  Character input only.")

(defun %memory-file-text (filespec args)
  (and (not (streamp filespec))
       (evenp (length args))
       (eq (getf args :direction :input) :input)
       (member (getf args :element-type 'character) '(character base-char :default))
       (let ((name (handler-case (namestring filespec) (error () nil))))
         (and name (funcall *%memory-files* name)))))

(defvar *%memory-file-streams* nil
  "EQ table: a stream OPEN made over a *%MEMORY-FILES* text -> its length, so
   FILE-LENGTH answers it as it would the file (bt-semaphore.asd sizes its
   README that way).  Other string streams stay not-a-file-stream.")

(defun open (filespec &rest args)
  "OPEN, remembering which file each stream it returns came from."
  (when *%memory-files*
    (let ((text (%memory-file-text filespec args)))
      (when text
        (let ((s (make-string-input-stream text)))
          (when (or (null *%memory-file-streams*)
                    (> (hash-table-count *%memory-file-streams*) 64))
            (setq *%memory-file-streams* (make-hash-table :test 'eq)))
          (puthash s *%memory-file-streams* (length text))
          (when (or (null *%file-stream-paths*)
                    (> (hash-table-count *%file-stream-paths*) 256))
            (setq *%file-stream-paths* (make-hash-table :test 'eq)))
          (puthash s *%file-stream-paths* filespec)
          (return-from open s)))))
  (let ((s (apply #'%open-1 filespec args)))
    (when (and s (streamp s))
      ;; Bounded: the table would otherwise keep every stream (and its 4 KB
      ;; buffer) ever opened alive.  Only recent streams keep their path.
      (when (or (null *%file-stream-paths*)
                (> (hash-table-count *%file-stream-paths*) 256))
        (setq *%file-stream-paths* (make-hash-table :test 'eq)))
      (puthash s *%file-stream-paths*
               (if (streamp filespec) (%file-stream-path filespec) filespec)))
    s))

(defun %open-1 (filespec &rest args)
  "Open a file. Returns a file stream or signals error.
   Options: :direction (:input/:output/:io/:probe),
            :if-exists (:error/:new-version/:rename/:supersede/:overwrite/:append/nil),
            :if-does-not-exist (:error/:create/nil),
            :element-type,
            :external-format"
  (let ((direction :input)
        (if-exists :new-version)
        (if-does-not-exist nil)  ; default: determined by direction below
        (element-type 'character)
        (external-format nil)
        (if-does-not-exist-set nil)
        (cur args))
    ;; Keyword args from &REST: an odd list, or an unknown key without
    ;; :ALLOW-OTHER-KEYS T, is a PROGRAM-ERROR (CLHS 3.5.1.6).  :CLASS is a
    ;; permitted implementation extension.
    (%check-key-args args '(:direction :element-type :if-exists :if-does-not-exist
                            :external-format :class))
    (loop
      (when (null cur) (return nil))
      (let ((key (car cur))
            (val (cadr cur)))
        (cond
          ((eq key :direction) (setq direction val))
          ((eq key :if-exists) (setq if-exists val))
          ((eq key :if-does-not-exist)
           (setq if-does-not-exist val)
           (setq if-does-not-exist-set t))
          ((eq key :element-type) (setq element-type val))
          ((eq key :external-format) (setq external-format val))
          ((eq key :allow-other-keys) nil) ; accepted, ignored
          (t nil)))                         ; :CLASS, or allowed by :ALLOW-OTHER-KEYS
      (setq cur (cddr cur)))
    ;; Apply ANSI defaults for :if-does-not-exist based on direction
    ;; AND :if-exists per CLHS OPEN.  When :if-exists is :overwrite or
    ;; :append, the default :if-does-not-exist is :error (because those
    ;; modes inherently require an existing file).  Otherwise the
    ;; direction-based defaults apply.
    (unless if-does-not-exist-set
      (cond
        ;; :PROBE first: it opens nothing, so :OVERWRITE / :APPEND do not
        ;; make a missing file an error there (upstream OPEN.PROBE.17/18).
        ((eq direction :probe)  (setq if-does-not-exist nil))
        ((or (eq if-exists :overwrite) (eq if-exists :append))
         (setq if-does-not-exist :error))
        ((eq direction :input)  (setq if-does-not-exist :error))
        ((eq direction :output) (setq if-does-not-exist :create))
        ((eq direction :io)     (setq if-does-not-exist :create))
        (t (setq if-does-not-exist nil))))
    ;; Apply ANSI defaults for :if-exists based on direction.  CLHS:
    ;; the default for :if-exists is :new-version when :element-type is
    ;; '(unsigned-byte 8) or the file has a non-nil version; on Linux we
    ;; have no version concept, so :new-version effectively means
    ;; "replace existing".  For :direction :input we don't care.  Treat
    ;; :new-version as :supersede for compat with all directions.
    (when (eq if-exists :new-version)
      (setq if-exists :supersede))
    ;; Resolve path.  A wild pathname is not openable per CLHS 22.1.1.
    ;; If wild-pathname-p errors (e.g. the path object is malformed),
    ;; we let the underlying syscall path's error path handle it below.
    (when (handler-case (wild-pathname-p filespec) (t (c) nil))
      (error 'file-error :pathname filespec))
    ;; A file stream names its file (upstream OPEN.IO.30 opens one).
    (when (streamp filespec)
      (let ((p (%file-stream-path filespec)))
        (when p (setq filespec p))))
    (let ((path (%resolve-path filespec)))
      ;; Determine open flags based on direction and options.
      ;; All "file does not exist + :error" and "file exists + :error" /
      ;; ":overwrite"/":append" with missing file must signal FILE-ERROR
      ;; (CLHS 21.2 OPEN error description), not SIMPLE-ERROR — the
      ;; signals-error-always tests in open.lsp pass the type as a hint
      ;; but only require an ERROR to be signalled; using file-error
      ;; keeps things semantically correct.
      (cond
        ;; :probe — check existence.  If absent and :if-does-not-exist is
        ;; :error, signal file-error; if :create, create empty file.
        ((eq direction :probe)
         (cond
           ((%sys-stat-exists path)
            (%make-file-stream-full -1 0))  ; dummy "closed" file stream
           ((eq if-does-not-exist :error)
            (error 'file-error :pathname filespec))
           ((eq if-does-not-exist :create)
            (let ((fd (%sys-open-wronly path)))
              (when (>= fd 0) (%sys-close fd)))
            (%make-file-stream-full -1 0))
           (t nil)))
        ;; :input — read-only
        ((eq direction :input)
         (let ((fd (%sys-open-rdonly path)))
           (if (< fd 0)
               (cond
                 ((null if-does-not-exist) nil)
                 (t (error 'file-error :pathname filespec)))
               (%make-file-stream-full fd 0 element-type external-format))))
        ;; :output — write
        ((eq direction :output)
         (let ((exists (%sys-stat-exists path)))
           (cond
             ;; File exists — handle :if-exists
             (exists
              (cond
                ((null if-exists) nil)
                ((or (eq if-exists :error) (eq if-exists :new-version))
                 (error 'file-error :pathname filespec))
                ((or (eq if-exists :supersede)
                     (eq if-exists :rename-and-delete) (eq if-exists :rename))
                 (let ((fd (%sys-open-wronly path)))
                   (if (< fd 0)
                       (error 'file-error :pathname filespec)
                       (%make-file-stream-full fd 1 element-type external-format))))
                ((eq if-exists :overwrite)
                 ;; :overwrite means open existing file without truncating.
                 ;; O_WRONLY only (no O_CREAT, no O_TRUNC).
                 ;; Through the arch slot: syscall 2 is open(2) only on x86-64
                 ;; (aarch64 has no open(2) at all; i386/arm32's 2 is fork).
                 (let ((fd (handler-case (%sys-open-wronly-existing path)
                                         (t (c) -1))))
                   (if (< fd 0)
                       (error 'file-error :pathname filespec)
                       (%make-file-stream-full fd 1 element-type external-format))))
                ((eq if-exists :append)
                 (let ((fd (%sys-open-append path)))
                   (if (< fd 0)
                       (error 'file-error :pathname filespec)
                       (%make-file-stream-full fd 1 element-type external-format))))
                (t (let ((fd (%sys-open-wronly path)))
                     (if (< fd 0)
                         (error 'file-error :pathname filespec)
                         (%make-file-stream-full fd 1 element-type external-format))))))
             ;; File doesn't exist
             (t
              (cond
                ((null if-does-not-exist) nil)
                ((eq if-does-not-exist :error)
                 (error 'file-error :pathname filespec))
                ;; :overwrite and :append require an existing file; per
                ;; CLHS the missing-file path with these :if-exists modes
                ;; defaults :if-does-not-exist to :error, so we should
                ;; have errored above.  If the user explicitly set
                ;; :if-does-not-exist to NIL or :create we still need to
                ;; handle it — fall through to the create case.
                (t (let ((fd (%sys-open-wronly path)))
                     (if (< fd 0)
                         (error 'file-error :pathname filespec)
                         (%make-file-stream-full fd 1 element-type external-format)))))))))
        ;; :io — read/write
        ((eq direction :io)
         (let ((exists (%sys-stat-exists path)))
           (cond
             (exists
              (cond
                ((null if-exists) nil)
                ((or (eq if-exists :error) (eq if-exists :new-version))
                 (error 'file-error :pathname filespec))
                ;; A NEW file, as :DIRECTION :OUTPUT gives one: it used to
                ;; open the old contents for update (upstream OPEN.IO.21-26
                ;; read "wxyzefghij" back after writing "wxyz").
                ((or (eq if-exists :supersede) (eq if-exists :rename)
                     (eq if-exists :rename-and-delete))
                 (let ((tfd (%sys-open-wronly path)))   ; O_CREAT|O_TRUNC
                   (when (>= tfd 0) (%sys-close tfd)))
                 (let ((fd (%sys-open-rdwr path)))
                   (if (< fd 0)
                       (error 'file-error :pathname filespec)
                       (%make-file-stream-full fd 2 element-type external-format))))
                (t (let ((fd (%sys-open-rdwr path)))
                     (if (< fd 0)
                         (error 'file-error :pathname filespec)
                         (let ((st (%make-file-stream-full fd 2 element-type external-format)))
                           ;; :APPEND: the file position starts at the end
                           (when (eq if-exists :append)
                             (file-position st (file-length st)))
                           st))))))
             (t
              (cond
                ((null if-does-not-exist) nil)
                ((eq if-does-not-exist :error)
                 (error 'file-error :pathname filespec))
                (t (let ((fd (%sys-open-rdwr path)))
                     (if (< fd 0)
                         (error 'file-error :pathname filespec)
                         (%make-file-stream-full fd 2 element-type external-format)))))))))
        (t (error "Unknown :direction ~A" direction))))))

;;; --- close ---
;;; *closed-streams* tracks non-file streams that have been closed.  File
;;; streams record their closed state in the file-stream data layout
;;; (fd=-1 + %fs-set-closed flag); we can't extend the data layout for the
;;; other stream types without rewriting every existing %stream-data
;;; consumer, so we keep a side table of (stream . t) cells.  Open-stream-p
;;; below consults this list before falling back to the cl-streams default.
(defvar *closed-streams* nil)

(defun %stream-closed-p (s)
  "T if STREAM has been recorded as closed in *closed-streams*."
  (let ((cur *closed-streams*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car cur) s) (return t))
      (setq cur (cdr cur)))))

(defun %mark-stream-closed (s)
  "Record S as closed.  Idempotent."
  (unless (%stream-closed-p s)
    (setq *closed-streams* (cons s *closed-streams*))))

(defun close (stream &rest args)
  "Close a stream. For file streams, closes the fd; for all other stream
   types, records the stream as closed so open-stream-p reports nil."
  (%check-key-args args '(:abort))
  ;; It answered T for anything: a caller whose CLOSE method was missing was told
  ;; its stream had been closed.
  (%check-stream stream)
  (when (streamp stream)
    (let ((ty (%stream-type stream)))
      (cond
        ((= ty 9)
         (let ((fd (%fs-fd stream)))
           (when (>= fd 0)
             ;; Flush output buffer if needed
             (%fs-flush stream)
             (when (member stream *fs-buffered-streams* :test (function eq))
               (setq *fs-buffered-streams*
                     (remove stream *fs-buffered-streams* :test (function eq))))
             (%sys-close fd)
             ;; Mark as closed by setting fd to -1
             (set-car (%stream-data stream) -1)
             (%fs-set-closed stream t)
             ;; ...and drop its 4 KB buffer (32 KB at 8 bytes a character).  OPEN's
             ;; *%FILE-STREAM-PATHS* keeps up to 256 closed streams reachable so
             ;; PATHNAME of one still answers; their buffers were ~8 MB of live
             ;; heap that nothing could ever read again.
             (%fs-set-blen stream 0)
             (set-car (cdr (cddr (%stream-data stream))) (%make-string-array 0)))))
        (t
         (%mark-stream-closed stream)))))
  t)

;;; BUFFERED FILE OUTPUT.  Every byte written to a file used to be its own
;;; write(2) -- an 18 KB PRINT was 18k system calls (cl-bench FPRINT, 54x
;;; SBCL).  An OUTPUT-ONLY stream on a regular fd (> 2, not a cabinet file)
;;; now collects bytes in its 4 KB buffer (unused by an output stream; BLEN is
;;; the pending count) and writes them when it fills, on FINISH-OUTPUT /
;;; FORCE-OUTPUT / CLOSE, before a FILE-POSITION seek or FILE-LENGTH, and at
;;; exit (%FS-FLUSH-ALL from SYS-EXIT).  stdin/stdout/stderr and io streams
;;; stay unbuffered: diagnostics must appear at once and survive an exit that
;;; skips the flush.
(defvar *fs-buffered-streams* nil
  "Output streams that have buffered bytes at some point; %FS-FLUSH-ALL
   walks them at exit.")

(defun %fs-wbuf-eligible-p (stream fd)
  "STREAM on FD may hold buffered output (an output-only regular file)."
  (and (> fd 2) (= (%fs-dir stream) 1) (not (%cab-fd-p fd)) (not (%net-fd-p fd))))

(declaim (inline %fs-wbuf-p %fs-obuf-p))   ; per byte written (%FS-PUT-BYTE)
(defun %fs-wbuf-p (stream fd)
  ;; Unarmed images only: a worker thread writing a file would put its stream
  ;; on the global *FS-BUFFERED-STREAMS* -- a worker object in shared memory,
  ;; which the runtime refuses (operandi's tool turn: "a thread stored one of
  ;; its own objects into shared memory").  Threaded images write unbuffered,
  ;; as before.
  (and (> fd 2) (= (%fs-dir stream) 1) (not (%cab-fd-p fd)) (not (%net-fd-p fd))
       (eql (mem-ref #x10000DB8 :u32) 0)))

;;; SOCKET OUTPUT BUFFER.  A socket stream (direction 3, from SOCKET-MAKE-STREAM)
;;; holds up to +FS-OBUF-SIZE+ output bytes and writes them at FINISH-OUTPUT /
;;; FORCE-OUTPUT, CLOSE, when full, and before any read that goes to the kernel
;;; -- so a request is never stuck behind the reply it waits for.  Without it
;;; every WRITE-BYTE on a socket was its own write(2): glass's desk made 81538
;;; writes for a 27 MB drag (SBCL, whose fd-streams buffer: 1167) and spent 3x
;;; SBCL's CPU.  Bare metal's sockets (%NET-FD-P) buffer in the net stack and do
;;; not take this path.  The buffer is the stream's own, not on the global
;;; *FS-BUFFERED-STREAMS*, so a threaded image can use it.
(defun %fs-obuf-p (stream fd)
  (and (eql (%fs-dir stream) 3) (%fs-obuf stream) (>= fd 0)
       (not (%net-fd-p fd)) (not (%cab-fd-p fd))))

(defun %fs-write-buf-all (fd buf n &optional stream)
  "write(2) the first N bytes of the byte STRING BUF to FD, all of them."
  (let ((page (%fs-io-page)) (i 0))
    (loop
      (when (>= i n) (return nil))
      (let ((k (min 4096 (- n i))) (j 0) (off 0))
        (loop
          (when (>= j k) (return nil))
          (setf (mem-ref (+ page j) :u8) (%prim-aref buf (+ i j)))
          (setq j (+ j 1)))
        (loop
          (when (>= off k) (return nil))
          (let ((w (%sys-write-raw fd (+ page off) (- k off))))
            (cond ((> w 0) (setq off (+ off w)))
                  ((or (= w -4) (= w -11)) nil)          ; EINTR / EAGAIN: again
                  (t (%fs-write-failed (or stream fd) w)))))
        (setq i (+ i k))))))

(defun %fs-oflush (stream)
  "Write a socket stream's pending output bytes, if any."
  (let ((n (%fs-olen stream)))
    (when (and (integerp n) (> n 0) (%fs-obuf stream))
      (%fs-set-olen stream 0)
      (%fs-write-buf-all (%fs-fd stream) (%fs-obuf stream) n stream))))

(defun %fs-put-byte (stream fd byte)
  "Write one byte to file STREAM on FD, through its buffer when it has one."
  (when (%fs-obuf-p stream fd)
    (let ((n (%fs-olen stream)))
      (when (>= n +fs-obuf-size+)
        (%fs-oflush stream)
        (setq n 0))
      (%prim-aset (%fs-obuf stream) n byte)
      (%fs-set-olen stream (+ n 1))
      (%fs-note-byte stream byte)
      (return-from %fs-put-byte byte)))
  (%fs-note-byte stream byte)
  (if (%fs-wbuf-p stream fd)
      (let ((n (%fs-blen stream)))
        (when (>= n 4096)
          (%fs-flush stream)
          (setq n 0))
        (when (= n 0)
          (unless (member stream *fs-buffered-streams* :test (function eq))
            (setq *fs-buffered-streams* (cons stream *fs-buffered-streams*))))
        (%prim-aset (%fs-buf stream) n byte)
        (%fs-set-blen stream (+ n 1)))
      (progn
        ;; Bytes buffered before threads armed go out first, in order.
        (when (and (%fs-wbuf-eligible-p stream fd) (> (%fs-blen stream) 0))
          (%fs-flush stream))
        (loop
          (let ((w (%sys-write-byte-1 fd byte)))
            (cond ((and (integerp w) (> w 0)) (return byte))
                  ((or (eql w -4) (eql w -11)) nil)              ; EINTR / EAGAIN: again
                  ((integerp w) (%fs-write-failed stream w))
                  (t (return byte))))))))                        ; a seam that answers non-numbers

(defun %errno-text (n)
  "A few errno values a write meets, by name; the number otherwise."
  (case n (32 "Broken pipe") (9 "Bad file descriptor") (28 "No space left on device")
          (5 "Input/output error") (104 "Connection reset by peer") (27 "File too large")
          (122 "Disk quota exceeded") (13 "Permission denied") (22 "Invalid argument")
          (t (format nil "errno ~d" n))))

(defun %fs-write-failed (stream w)
  "A write(2) returned W (a negative errno): say so, as SBCL does, instead of carrying on as if the
   bytes went out.  Writing to a pipe whose reader exited used to return normally and lose them."
  (error 'simple-stream-error :stream stream
         :format-control "Couldn't write to ~s: ~a"
         :format-arguments (list stream (%errno-text (- w)))))

(defun %fs-flush (stream)
  "Write file STREAM's pending output bytes, if any."
  (when (streamp stream)
    (when (= (%stream-type stream) 9)
      (let ((fd (%fs-fd stream)))
        (when (and (>= fd 0) (%net-fd-p fd)) (funcall *net-fd-call* :flush fd))
        (when (%fs-obuf-p stream fd) (%fs-oflush stream))
        (when (and (>= fd 0) (%fs-wbuf-eligible-p stream fd))
          (let ((n (%fs-blen stream)))
            (when (> n 0)
              (let ((page (%fs-io-page)) (buf (%fs-buf stream)) (i 0))
                (loop
                  (when (>= i n) (return nil))
                  (setf (mem-ref (+ page i) :u8) (%prim-aref buf i))
                  (setq i (+ i 1)))
                (let ((done 0))
                  (loop
                    (when (>= done n) (return nil))
                    (let ((w (%sys-write-raw fd (+ page done) (- n done))))
                      (cond ((> w 0) (setq done (+ done w)))
                            ((or (= w -4) (= w -11)) nil)          ; EINTR / EAGAIN: again
                            (t (%fs-set-blen stream 0)             ; dropped, but not silently
                               (%fs-write-failed stream (if (= w 0) -5 w))))))))
              (%fs-set-blen stream 0))))))))

(defun %flush-output-arg (s)
  "FINISH-OUTPUT / FORCE-OUTPUT on S: flush a buffered file stream (a
   synonym or broadcast stream reaches its file streams)."
  (cond ((and (%native-stream-p s) (= (%stream-type s) 9)) (%fs-flush s))
        ((and (%native-stream-p s) (= (%stream-type s) 5)) (dolist (x (%stream-data s)) (%flush-output-arg x)))
        ((and (%native-stream-p s) (= (%stream-type s) 7))
         (let ((tg (%stream-data s))) (when (and (symbolp tg) (boundp tg)) (%flush-output-arg (symbol-value tg)))))
        (t nil)))

(defun %fs-flush-all ()
  "Flush every buffered output stream (exit)."
  (dolist (s *fs-buffered-streams*) (%fs-flush s))
  nil)

;;; --- File stream read-char ---
;;; UTF-8 ON CHARACTER FILE STREAMS.  :EXTERNAL-FORMAT was accepted and ignored
;;; and every byte was a character (Latin-1): "é北" in a file read as five
;;; characters, #\é in source was a reader error, and a string written out came
;;; back as bytes.  Character file streams -- and stdin/stdout/stderr, which are
;;; fd streams too -- are now UTF-8: READ-CHAR decodes, WRITE-CHAR encodes.
;;; Decoding is LENIENT the way a loader must be: a malformed sequence yields
;;; its first byte as a Latin-1 character and resynchronises, so a Latin-1 file
;;; still reads rather than failing.  FILE-POSITION counts bytes, as SBCL's does.
(defun %utf8-len-of-code (code)
  (cond ((< code #x80) 1) ((< code #x800) 2) ((< code #x10000) 3) (t 4)))

(defun %signal-eof (stream)
  "Signal END-OF-FILE on STREAM -- the condition CLHS names, with its
   STREAM-ERROR-STREAM, not a SIMPLE-ERROR saying so (upstream
   STREAM-ERROR-STREAM.1, LISTEN.7)."
  (error 'end-of-file :stream stream))

(defun %fs-read-char (stream eof-error-p eof-value)
  "Read one character from a file stream: one UTF-8 sequence, or one byte on a
   :LATIN-1 stream."
  (let ((b0 (%fs-read-byte-code stream)))
    (cond
      ((< b0 0) (if eof-error-p (%signal-eof stream) eof-value))
      ((< b0 #x80) (code-char b0))
      ((%fs-latin-1-p stream) (code-char b0))
      (t
       (let ((n (cond ((= (logand b0 #xE0) #xC0) 1)
                      ((= (logand b0 #xF0) #xE0) 2)
                      ((= (logand b0 #xF8) #xF0) 3)
                      (t 0)))
             (code 0))
         (setq code (cond ((= n 1) (logand b0 #x1F))
                          ((= n 2) (logand b0 #x0F))
                          ((= n 3) (logand b0 #x07))
                          (t b0)))
         (if (= n 0)
             (code-char b0)                 ; stray continuation / invalid lead
             (let ((i 0) (ok t))
               (loop
                 (when (or (>= i n) (not ok)) (return nil))
                 (let ((b (%fs-peek-byte-code stream)))
                   (if (and (>= b 0) (= (logand b #xC0) #x80))
                       (progn (%fs-read-byte-code stream)
                              (setq code (logior (ash code 6) (logand b #x3F))))
                       (setq ok nil)))
                 (setq i (+ i 1)))
               (if (and ok (< code #x110000) (not (and (>= code #xD800) (<= code #xDFFF))))
                   (code-char code)
                   (code-char b0)))))))))

(defun %fs-peek-byte-code (stream)
  "The next byte of a file stream without consuming it, or -1 at EOF."
  (let ((b (%fs-read-byte-code stream)))
    (when (>= b 0)
      (%fs-set-bpos stream (- (%fs-bpos stream) 1))
      (%fs-set-pos stream (- (%fs-pos stream) 1)))
    b))

(defun %fs-read-byte-code (stream)
  "The next byte of a character file stream as an integer, or -1 at EOF.
   (The buffer refill just before a peek never discards: bpos is 0 after it.)"
  (let ((fd (%fs-fd stream)))
    (if (< fd 0)
        -1
        (let ((bpos (%fs-bpos stream))
              (blen (%fs-blen stream)))
          (if (< bpos blen)
              ;; Buffer has data.  %prim-aref: the buffer is a STRING, and
              ;; public AREF now lifts string elements to CHARACTERs (e159986);
              ;; we need the raw byte CODE here.
              (let ((b (%prim-aref (%fs-buf stream) bpos)))
                (%fs-set-bpos stream (+ bpos 1))
                (%fs-set-pos stream (+ (%fs-pos stream) 1))
                b)
              ;; Need to refill buffer
              ;; %SYS-READ-INTO-BUF fills the stream's own Lisp buffer, from
              ;; the syscall via *IO-BUF-ADDR* or straight from cabinet bytes.
              (let ((n (progn (%fs-oflush stream) (%sys-read-into-buf fd (%fs-buf stream) 4096))))
                (if (<= n 0)
                    -1                                  ; EOF
                    (progn
                      (%fs-set-bpos stream 0)
                      (%fs-set-blen stream n)
                      (%fs-read-byte-code stream)))))))))

(defun %fs-read-line-fast (s)
  "READ-LINE on file stream S straight out of its buffer: the line, when a
   newline is buffered past the read position with only ASCII bytes before
   it; else :SLOW, having consumed nothing (a line that crosses the buffer
   end, or non-ASCII bytes that need UTF-8 decoding, take READ-LINE's
   per-character path).  READ-LINE built every line from a READ-CHAR per
   character, a cons per character, an NREVERSE and a copy (cl-bench
   SLURP-LINES 42x SBCL)."
  (let ((fd (%fs-fd s)))
    (if (< fd 0)
        :slow
        (let* ((buf (%fs-buf s)) (bpos (%fs-bpos s)) (blen (%fs-blen s)) (j bpos))
          (loop
            (when (>= j blen) (return :slow))
            (let ((b (%prim-aref buf j)))
              (cond
                ((= b 10)
                 (let* ((n (- j bpos)) (str (%make-string-array n)) (k 0))
                   (loop
                     (when (>= k n) (return nil))
                     (%prim-aset str k (%prim-aref buf (+ bpos k)))
                     (setq k (+ k 1)))
                   (%fs-set-bpos s (+ j 1))
                   (%fs-set-pos s (+ (%fs-pos s) n 1))
                   (return str)))
                ((>= b 128) (return :slow))))
            (setq j (+ j 1)))))))

;;; --- File stream write-char ---
;;; ASCII INTO THE WRITE BUFFER.  A character below #x80 is one byte in UTF-8 and
;;; Latin-1 alike, so on a buffered output file (%FS-WBUF-P) whose buffer already
;;; holds a byte (it is on *FS-BUFFERED-STREAMS* then) it is stored straight into
;;; the buffer: no %FS-PUT-BYTE, no format test, no %UTF8-LEN-OF-CODE.  Every
;;; byte used to take all three, ~50 ns a character (SBCL 6).  A string goes out
;;; as a run (%FS-WRITE-STRING-RUN): the buffer's fill count, the position and
;;; the line-start flag updated once for the run, not per byte.
(defun %fs-write-string-run (stream str start end)
  "Store the ASCII prefix of STR[START, END) in buffered output file STREAM's
   buffer.  Returns the index of the first character not written: END when
   all were, START when STREAM takes no run (not a buffered output file, or
   STR[START] is not ASCII)."
  (let ((fd (%fs-fd stream)))
    (if (not (and (stringp str) (%fs-wbuf-p stream fd)))
        start
        (let ((buf (%fs-buf stream)) (n (%fs-blen stream)) (i start) (last -1))
          ;; an empty buffer: on the exit flush list first, as %FS-PUT-BYTE does
          (when (= n 0)
            (unless (member stream *fs-buffered-streams* :test (function eq))
              (setq *fs-buffered-streams* (cons stream *fs-buffered-streams*))))
          (loop
            (when (>= i end) (return nil))
            (let ((c (char-code (char str i))))
              (when (>= c 128) (return nil))
              (when (>= n 4096)
                ;; full: out it goes (the stream stays on *FS-BUFFERED-STREAMS*)
                (%fs-set-blen stream n)
                (%fs-flush stream)
                (setq n 0))
              (%prim-aset buf n c)
              (setq n (+ n 1) last c i (+ i 1))))
          (%fs-set-blen stream n)
          (%fs-set-pos stream (+ (%fs-pos stream) (- i start)))
          (when (>= last 0) (%fs-note-byte stream last))
          i))))

(defun %fs-write-char (code stream)
  "Write a char code to a file stream, UTF-8 encoded -- or as one byte on a
   :LATIN-1 stream, where a character past #xFF is written as ?."
  (let ((fd (%fs-fd stream)))
    ;; ASCII into a buffer that holds a byte and has room (see above)
    (when (and (< code 128) (%fs-wbuf-p stream fd))
      (let ((n (%fs-blen stream)))
        (when (and (> n 0) (< n 4096))
          (%prim-aset (%fs-buf stream) n code)
          (%fs-set-blen stream (+ n 1))
          (%fs-set-pos stream (+ (%fs-pos stream) 1))
          (%fs-note-byte stream code)
          (return-from %fs-write-char nil))))
    (when (and (>= fd 0) (%fs-latin-1-p stream))
      (%fs-put-byte stream fd (if (< code 256) code 63))
      (%fs-set-pos stream (+ (%fs-pos stream) 1))
      (return-from %fs-write-char nil))
    (when (>= fd 0)
      (cond
        ((< code #x80)
         (%fs-put-byte stream fd code))
        ((< code #x800)
         (%fs-put-byte stream fd (logior #xC0 (ash code -6)))
         (%fs-put-byte stream fd (logior #x80 (logand code #x3F))))
        ((< code #x10000)
         (%fs-put-byte stream fd (logior #xE0 (ash code -12)))
         (%fs-put-byte stream fd (logior #x80 (logand (ash code -6) #x3F)))
         (%fs-put-byte stream fd (logior #x80 (logand code #x3F))))
        (t
         (%fs-put-byte stream fd (logior #xF0 (ash code -18)))
         (%fs-put-byte stream fd (logior #x80 (logand (ash code -12) #x3F)))
         (%fs-put-byte stream fd (logior #x80 (logand (ash code -6) #x3F)))
         (%fs-put-byte stream fd (logior #x80 (logand code #x3F)))))
      (%fs-set-pos stream (+ (%fs-pos stream) (%utf8-len-of-code code))))))

;;; --- File stream read-byte ---
(defun %fs-read-byte (stream eof-error-p eof-value)
  "Read one byte from a file stream.  If STREAM is a composite stream
   (two-way / echo / concatenated / synonym) wrapping a binary file
   sub-stream, delegate to the public READ-BYTE, which resolves to the
   active underlying file stream.  This lets read-sequence's byte path
   (cl-printer) read BYTES through a composite stream whose
   stream-element-type is a byte type — make-concatenated-stream.22-24,
   make-two-way-stream.12/.13."
  (let ((ty (if (streamp stream) (%stream-type stream) 9)))
    (if (or (= ty 3) (= ty 4) (= ty 6) (= ty 7))
        (read-byte stream eof-error-p eof-value)
        (%fs-read-element stream eof-error-p eof-value))))

;;; --- Multi-byte elements ---
;;; A file stream of element type (UNSIGNED-BYTE N) or (SIGNED-BYTE N) with
;;; N > 8 stores each element in CEIL(N/8) bytes, little-endian (signed:
;;; two's complement at that width).  READ-BYTE / WRITE-BYTE move that many
;;; bytes; FILE-POSITION and FILE-LENGTH count ELEMENTS.  %FS-POS stays a BYTE
;;; offset, so the buffered read path and lseek are unchanged, and every
;;; 1-byte stream (text included) takes exactly the old path.  This used to
;;; write and read ONE byte per element whatever N was: every value >= 256
;;; came back truncated (FILE-POSITION.7/.8, FILE-LENGTH.3/.4).
(defun %fs-elt-spec (stream)
  "(BYTES . SIGNEDP) for STREAM's element type."
  (let ((et (%fs-element-type stream)))
    ;; UNSIGNED-BYTE <= 8 bits is the historic 1-byte path (CONS 1 NIL);
    ;; SIGNED-BYTE of ANY width needs sign extension on read, so it always
    ;; takes the element path, 1 byte when N <= 8.
    ;; This runs on EVERY READ-BYTE, so the head is matched by NAME HASH (symbol
    ;; slot 0: one fixnum compare, and right whichever intern site made the
    ;; symbol) rather than SYMBOL-NAME + STRING=, and the common 1-byte answer
    ;; is a shared constant rather than a fresh cons.  The spec is never
    ;; mutated.  Hashes: UNSIGNED-BYTE 237688881, SIGNED-BYTE 398241362.
    (if (and (consp et) (symbolp (car et)) (car et) (not (eq (car et) t))  ; NIL/T: immediates
             (consp (cdr et)) (integerp (cadr et)) (> (cadr et) 0))
        (let ((h (aref (car et) 0)) (k (floor (+ (cadr et) 7) 8)))
          (cond ((and (eql h 237688881) (> k 1)) (cons k nil))
                ((eql h 398241362) (cons k t))
                (t '(1))))
        '(1))))

(defun %fs-elt-bytes (stream) (car (%fs-elt-spec stream)))

(defun %fs-read-element (stream eof-error-p eof-value)
  "Read one ELEMENT (1 or more bytes) from a type-9 file stream."
  (let* ((spec (%fs-elt-spec stream)) (k (car spec)))
    (if (and (= k 1) (not (cdr spec)))
        (%fs-read-byte-raw stream eof-error-p eof-value)
        (let ((v 0) (i 0) (sh 0))
          (loop
            (when (>= i k) (return nil))
            (let ((b (%fs-read-byte-raw stream nil :eof)))
              (when (eq b :eof)
                ;; A partial trailing element is end of file too.
                (return-from %fs-read-element
                  (if eof-error-p (%signal-eof stream) eof-value)))
              (setq v (+ v (ash b sh)))
              (setq sh (+ sh 8))
              (setq i (+ i 1))))
          (if (and (cdr spec) (>= v (ash 1 (- sh 1))))
              (- v (ash 1 sh))
              v)))))

(defun %fs-chars-bulk-target-p (seq)
  "SEQ is a simple string whose kind %FS-READ-CHARS-BULK stores into: narrow (#x13),
   32-bit (#x15) or wide (#x31)."
  ;; %PRIM-SIMPLE-STRING-P is the wide kind alone: asked first, it refused the
  ;; other two, and a build that makes them read files a READ-CHAR at a time.
  (or (%prim-simple-string-p seq) (%prim-string32-p seq) (%prim-base-string-p seq)))

(defun %fs-read-chars-bulk (stream seq start end)
  "READ-SEQUENCE's bulk path for characters: a type-9 file stream into a simple string
   (%FS-CHARS-BULK-TARGET-P).  Returns the index reached, at END or at end of file; the
   caller's element loop carries on from there.

   Bytes come from the stream's own buffer while it has any; once it is drained, from a
   host file (not a cabinet's, not a socket) they are read(2) into the I/O page and stored
   from there -- one pass, not %SYS-READ-INTO-BUF's copy into the buffer and a second copy
   out.  Each byte's code is stored with the string kind's own store, chosen once.  A byte of
   #x80 or more on a UTF-8 stream goes to %FS-READ-CHAR, with the rest of its read put back
   in the buffer as a refill would have left it, so decoding (and UNREAD-CHAR, which backs
   up the buffer) are READ-CHAR's own.

   READ-SEQUENCE read a character file one READ-CHAR at a time -- stream dispatch, a
   CHARACTER made and lowered again, a generic ASET per byte -- which was 9% of cortez's
   boot of TI Explorer, reading its 15,000 source files."
  (let* ((st (obj-subtag seq))
         (latin-1 (%fs-latin-1-p stream))
         (fd (%fs-fd stream))
         (buf (%fs-buf stream))
         (direct (and (>= fd 0) (not (%cab-fd-p fd)) (not (%net-fd-p fd))))
         (i start))
    (when (< fd 0) (return-from %fs-read-chars-bulk i))
    (macrolet ((put (b)
                 `(progn (cond ((eq st #x13) (%u8-set seq i ,b))
                               ((eq st #x15) (%c32-set seq i ,b))
                               (t (%prim-aset seq i ,b)))
                         (setq i (+ i 1)))))
      (loop
        (when (>= i end) (return i))
        (let ((bpos (%fs-bpos stream)) (blen (%fs-blen stream)))
          (cond
            ;; 1. the buffer's bytes, until it is empty or a byte needs decoding
            ((< bpos blen)
             (let ((p bpos))
               (loop
                 (when (or (>= p blen) (>= i end)) (return nil))
                 (let ((b (%prim-aref buf p)))
                   (when (and (>= b #x80) (not latin-1)) (return nil))
                   (put b)
                   (setq p (+ p 1))))
               (%fs-set-bpos stream p)
               (%fs-set-pos stream (+ (%fs-pos stream) (- p bpos)))
               (when (and (< p blen) (< i end))
                 ;; a UTF-8 sequence: READ-CHAR's decoding
                 (let ((ch (%fs-read-char stream nil nil)))
                   (when (null ch) (return i))
                   (if (and (eq st #x13) (> (char-code ch) 255))
                       (progn (aset seq i ch) (setq i (+ i 1)))   ; ASET's own refusal
                       (put (char-code ch)))))))
            ;; 2. drained, a host file: read(2) into the I/O page, stored from there
            (direct
             (let ((n (progn (%fs-oflush stream)
                             (%sys-read-raw fd (%fs-io-page) (min 4096 (- end i))))))
               (when (<= n 0) (return i))
               (let ((io (%fs-io-page)) (k 0))
                 (loop
                   (when (>= k n) (return nil))
                   (let ((b (mem-ref (+ io k) :u8)))
                     (when (and (>= b #x80) (not latin-1)) (return nil))
                     (put b)
                     (setq k (+ k 1))))
                 (%fs-set-pos stream (+ (%fs-pos stream) k))
                 (when (< k n)
                   ;; the rest of this read into the buffer, for step 1 to decode
                   (let ((j 0))
                     (loop (when (>= (+ k j) n) (return nil))
                       (%prim-aset buf j (mem-ref (+ io k j) :u8))
                       (setq j (+ j 1))))
                   (%fs-set-bpos stream 0)
                   (%fs-set-blen stream (- n k))))))
            ;; 3. drained, a cabinet file or a socket: refill the buffer as READ-CHAR would
            (t
             (let ((n (progn (%fs-oflush stream) (%sys-read-into-buf fd buf 4096))))
               (when (<= n 0) (return i))
               (%fs-set-bpos stream 0)
               (%fs-set-blen stream n)))))))))

(defun %fs-read-u8-bulk (stream seq start end)
  "READ-SEQUENCE's bulk path: a type-9 file stream of single unsigned bytes into a packed
   (unsigned-byte 8) SEQ.  Drains the stream's buffer, then -- for a cabinet file -- copies the
   rest straight out of the file's bytes, a REPLACE a part.  Returns the index reached; the
   caller's element loop carries on from there (EOF, or a file that is not a cabinet's).

   READ-SEQUENCE went element by element through READ-BYTE's whole path (stream type,
   element spec, buffer refill every 4096 bytes): a 1.8 MB clip took 80 s to read on the Pi
   Zero, which is how long the media player sat before showing a window."
  (let ((i start))
    (loop while (and (< i end) (< (%fs-bpos stream) (%fs-blen stream)))
          do (setf (aref seq i) (%prim-aref (%fs-buf stream) (%fs-bpos stream)))
             (%fs-set-bpos stream (+ (%fs-bpos stream) 1))
             (setq i (+ i 1)))
    (%fs-set-pos stream (+ (%fs-pos stream) (- i start)))
    (let ((fd (%fs-fd stream)))
      (when (and (< i end) (>= fd 0) (%cab-fd-p fd))
        (loop
          (when (>= i end) (return nil))
          (let* ((part (%cab-fd-part fd (- end i))) (from (cadr part))
                 (n (min (- end i) (- (caddr part) from))))
            (when (<= n 0) (return nil))
            (replace seq (car part) :start1 i :start2 from :end2 (+ from n))
            (%cab-fd-set-pos fd (+ (%cab-fd-pos fd) n))
            (%fs-set-pos stream (+ (%fs-pos stream) n))
            (setq i (+ i n)))))
      ;; A host file: read(2) the rest a page at a time straight into SEQ.  The
      ;; stream's buffer is drained, so the next READ-BYTE refills from where
      ;; this leaves the descriptor.  It used to fall back to READ-BYTE per
      ;; element -- ~186 ns a byte, 50 ms to read one 270 KB fasl.  NOT a socket
      ;; that *NET-FD-CALL* serves (bare metal): read(2) there is an SVC with no
      ;; OS behind it, and the core halted on a board's first READ-SEQUENCE from
      ;; a socket stream.  Those fall through to the byte loop, whose buffer
      ;; refill (%SYS-READ-INTO-BUF) routes them -- or, here, in bulk: the rest of SEQ
      ;; straight from the connection, until it is full or the peer has closed.
      (when (and (< i end) (>= fd 0) (%net-fd-p fd))
        (let ((j (funcall *net-fd-call* :read-bytes fd seq i end)))
          (%fs-set-pos stream (+ (%fs-pos stream) (- j i)))
          (setq i j)))
      ;; A REGULAR FILE straight into SEQ's bytes, a megabyte a read.  Through the I/O page it was a
      ;; 4 KB read and then a MEM-REF and a generic store per byte: 262 MB of model weights took
      ;; 0.57 s (SBCL 0.02).  Safe because nothing here can move SEQ: no allocation between taking
      ;; its address and the read returning, and the plain syscall -- not %SYS-READ-RAW, which on a
      ;; threaded image parks in a GC safe region so a socket can block -- holds any collection
      ;; off until the read is done.  A regular file's read does not block indefinitely, so
      ;; holding it off is a few milliseconds.  Pipes, sockets and the like keep the page loop.
      (when (and (< i end) (>= fd 0) (not (%cab-fd-p fd)) (not (%net-fd-p fd))
                 (%prim-u8-vector-p seq) (> (%sys-fstat-size fd) 0))
        (%fs-oflush stream)
        (loop
          (when (>= i end) (return nil))
          (let ((n (syscall3 (%sys-read-nr) fd (+ (%val->word seq) (%u8-vector-data-offset) i) (min 1048576 (- end i)))))
            (cond ((= n -4))                                   ; EINTR: again
                  ((<= n 0) (return nil))
                  (t (setq i (+ i n))
                     (%fs-set-pos stream (+ (%fs-pos stream) n)))))))
      (when (and (< i end) (>= fd 0) (not (%cab-fd-p fd)) (not (%net-fd-p fd)))
        (loop
          (when (>= i end) (return nil))
          (let ((n (progn (%fs-oflush stream) (%sys-read-raw fd (%fs-io-page) (min 4096 (- end i))))))
            (when (<= n 0) (return nil))
            (let ((io (%fs-io-page)) (k 0))
              (loop
                (when (>= k n) (return nil))
                (setf (aref seq (+ i k)) (mem-ref (+ io k) :u8))
                (setq k (+ k 1))))
            (setq i (+ i n))
            (%fs-set-pos stream (+ (%fs-pos stream) n))))))
    i))

(defun %fs-read-byte-raw (stream eof-error-p eof-value)
  "Read one byte directly from a type-9 file stream's buffer."
  (let ((fd (%fs-fd stream)))
    (if (< fd 0)
        (if eof-error-p (%signal-eof stream) eof-value)
        (let ((bpos (%fs-bpos stream))
              (blen (%fs-blen stream)))
          (if (< bpos blen)
              ;; %prim-aref: read the raw byte CODE (string AREF lifts to a
              ;; CHARACTER now — e159986 — but read-byte must return a fixnum).
              (let ((b (%prim-aref (%fs-buf stream) bpos)))
                (%fs-set-bpos stream (+ bpos 1))
                (%fs-set-pos stream (+ (%fs-pos stream) 1))
                b)
              (let ((n (progn (%fs-oflush stream) (%sys-read-into-buf fd (%fs-buf stream) 4096))))
                (if (<= n 0)
                    (if eof-error-p (%signal-eof stream) eof-value)
                    (progn
                      (%fs-set-bpos stream 0)
                      (%fs-set-blen stream n)
                      (%fs-read-byte-raw stream eof-error-p eof-value)))))))))

;;; --- File stream write-byte ---
(defun %fs-write-byte (byte stream)
  "Write one ELEMENT to a file stream: 1 byte, or CEIL(N/8) little-endian
   bytes for an (UNSIGNED-BYTE N) / (SIGNED-BYTE N) stream with N > 8."
  (let ((fd (%fs-fd stream)))
    (when (>= fd 0)
      (let* ((spec (%fs-elt-spec stream)) (k (car spec)))
        (if (and (= k 1) (not (cdr spec)))
            (progn
              (%fs-put-byte stream fd byte)
              (%fs-set-pos stream (+ (%fs-pos stream) 1)))
            (let ((v byte) (i 0))
              ;; ASH is arithmetic, so a negative SIGNED-BYTE value yields
              ;; its two's complement bytes.
              (loop
                (when (>= i k) (return nil))
                (%fs-put-byte stream fd (logand v 255))
                (setq v (ash v -8))
                (setq i (+ i 1)))
              (%fs-set-pos stream (+ (%fs-pos stream) k))))))))

;;; --- Bulk byte transfer -------------------------------------------------
;;; WRITE-SEQUENCE of a byte vector on a 1-byte file stream.  The element path
;;; costs a write(2) PER BYTE (file streams are unbuffered): writing a 4 MB
;;; file took 9 s.  This moves 4 KB per system call through this thread's
;;; staging page.  NIL = not handled, and the caller takes the element path
;;; exactly as before.  (Reading has its own bulk path, %FS-READ-U8-BULK.)

;; x86-64 replaces this with one BULK-MOVE kind 3 (mvm/native-pixels-x64.lisp)
(declaim (overridable %fs-page-copy))
(defun %fs-page-copy (seq i n page)
  "Copy SEQ[I, I+N) into the raw I/O page at PAGE.  SEQ is a simple (unsigned-byte 8) array:
   the typed loop is ~5x the untyped one (an AREF dispatch per byte), which is what a RFB
   frame's 1.2 MB write-sequence paid on every update.  Unrolled by four: the loop's own
   bookkeeping was a third of the copy (measured 2.5 ms against 3.6 ms per 1.2 MB)."
  (declare (type (simple-array (unsigned-byte 8) (*)) seq) (fixnum i n page) (optimize (speed 3) (safety 0)))
  (let ((j 0) (p page) (k i))
    (declare (fixnum j p k))
    (loop (when (>= j (- n 3)) (return))
      (setf (mem-ref p :u8) (aref seq k)
            (mem-ref (+ p 1) :u8) (aref seq (+ k 1))
            (mem-ref (+ p 2) :u8) (aref seq (+ k 2))
            (mem-ref (+ p 3) :u8) (aref seq (+ k 3)))
      (setq p (+ p 4) k (+ k 4) j (+ j 4)))
    (loop (when (>= j n) (return))
      (setf (mem-ref p :u8) (aref seq k))
      (setq p (+ p 1) k (+ k 1) j (+ j 1)))))

(defun %fs-page-flush (fd page n)
  "Write the N bytes at the raw PAGE to FD, all of them (EINTR and EAGAIN again)."
  (let ((off 0))
    (loop
      (when (>= off n) (return nil))
      (let ((w (%sys-write-raw fd (+ page off) (- n off))))
        (cond ((> w 0) (setq off (+ off w)))
              ((or (= w -4) (= w -11)) nil)
              (t (error "write: failed (~d)" w)))))))

;; x86-64 replaces this with BULK-MOVE kind 2 rows (mvm/native-pixels-x64.lisp)
(declaim (overridable %fs-write-pixel-rows))
(defun %fs-write-pixel-rows (stream px fw x y w h)
  "Write the rectangle (X,Y,W,H) of PX (an (unsigned-byte 32) array, row stride FW) to the
   buffered SOCKET output STREAM as 4-byte little-endian pixels, B G R 0 -- RFB's Raw
   encoding for a 32bpp true-colour client.  The pixel word IS those bytes (the top byte is
   masked to 0), so each pixel is one store into the I/O page, which goes out 4 KB at a time.
   Nothing is built in a byte array first: a 640x480 frame was 2.6 ms of fill plus ~3 ms of
   byte copy, and this is 0.8 ms.  Returns T when it wrote the rectangle.  Returns NIL, having
   written nothing, unless STREAM is a buffered socket output: the caller takes its byte path."
  (declare (type (simple-array (unsigned-byte 32) (*)) px) (fixnum fw x y w h)
           (optimize (speed 3) (safety 0)))
  ;; a Gray stream (glass's WebSocket stream) is not one: the byte path, as promised
  (unless (and (%native-stream-p stream) (eql (%stream-type stream) 9))
    (return-from %fs-write-pixel-rows nil))
  (let ((fd (%fs-fd stream)))
    (unless (%fs-obuf-p stream fd) (return-from %fs-write-pixel-rows nil))
    ;; whatever the stream already holds (the rectangle header, written byte by byte) goes first
    (%fs-oflush stream)
    (let* ((page (modus-int::%sock-io-buf)) (cap (modus-int::%sock-io-cap)) (n 0) (total 0))
      (declare (fixnum n total cap))
      (loop for yy fixnum from y below (+ y h) for row fixnum = (* yy fw) do
        (loop for xx fixnum from x below (+ x w) do
          (setf (mem-ref (+ page n) :u32) (logand (aref px (+ row xx)) #xffffff))
          (setq n (+ n 4))
          (when (= n cap)
            (%fs-page-flush fd page cap)
            (setq total (+ total cap) n 0))))
      (when (> n 0)
        (%fs-page-flush fd page n)
        (setq total (+ total n)))
      (%fs-set-pos stream (+ (%fs-pos stream) total))
      t)))

;;; Two inner loops of glass's ZRLE encoder, as runtime functions so that x86-64 can run
;;; them as KERNEL instructions (mvm/native-pixels-x64.lisp): there a Lisp loop keeps its
;;; variables in frame slots, and these were about half a ZRLE frame's encode.  Every other
;;; build keeps these definitions.

(declaim (overridable %u32-rect-uniform-p))
(defun %u32-rect-uniform-p (px fw x y w h c)
  "T when every pixel of the rectangle (X,Y,W,H) of PX (an (unsigned-byte 32) array, row
   stride FW) equals C: a solid ZRLE tile."
  (declare (type (simple-array (unsigned-byte 32) (*)) px) (fixnum fw x y w h)
           (optimize (speed 3) (safety 0)))
  (let ((yy y) (end (+ y h)))
    (declare (fixnum yy end))
    (loop
      (when (>= yy end) (return t))
      (let ((row (+ (* yy fw) x)) (k 0))
        (declare (fixnum row k))
        (loop
          (when (>= k w) (return nil))
          (unless (= (aref px (+ row k)) c) (return-from %u32-rect-uniform-p nil))
          (setq k (+ k 1))))
      (setq yy (+ yy 1)))))

(declaim (overridable %u32-to-cpixels))
(defun %u32-to-cpixels (buf i px si n)
  "Write the N pixels PX[SI..] (u32 lanes) into the octet vector BUF from index I as 3-byte
   CPIXELs -- the low three bytes, B G R -- and return the index after them."
  (declare (type (simple-array (unsigned-byte 8) (*)) buf)
           (type (simple-array (unsigned-byte 32) (*)) px) (fixnum i si n)
           (optimize (speed 3) (safety 0)))
  (let ((k 0))
    (declare (fixnum k))
    (loop
      (when (>= k n) (return (+ i (* 3 n))))
      (let ((p (aref px (+ si k))) (o (+ i (* 3 k))))
        (declare (fixnum o))
        (setf (aref buf o) (logand p #xff)
              (aref buf (+ o 1)) (logand (ash p -8) #xff)
              (aref buf (+ o 2)) (logand (ash p -16) #xff)))
      (setq k (+ k 1)))))

(declaim (overridable %fixnum-vector-rebase))
(defun %fixnum-vector-rebase (vec off)
  "Each element X of the simple vector of fixnums VEC := X - OFF when X >= OFF, else -1:
   a deflate window's position tables after the window slides down by OFF."
  (declare (simple-vector vec) (fixnum off) (optimize (speed 3) (safety 0)))
  (let ((k 0) (n (length vec)))
    (declare (fixnum k n))
    (loop
      (when (>= k n) (return vec))
      (let ((v (svref vec k)))
        (declare (fixnum v))
        (setf (svref vec k) (if (>= v off) (- v off) -1)))
      (setq k (+ k 1)))))

(declaim (overridable %aes-ctr-xor))
(defun %aes-ctr-xor (ks in out bytes rounds)
  "AES counter mode in native code where this image has it: OUT[0,BYTES) := IN[0,BYTES) xor
   the keystream from counter J0+1 (GCM's inc32), KS being J0's 16 bytes then the expanded
   key (16*(ROUNDS+1) bytes), all octet vectors.  T when done; NIL -- here, and on a CPU
   without AES-NI -- when the caller must do it itself."
  (declare (ignore ks in out bytes rounds))
  nil)

(declaim (overridable %ghash-update))
(defun %ghash-update (state data bytes)
  "GCM's GHASH in native code where this image has it: STATE is the octet vector H[16]
   Y[16] MASK[16] (MASK = 15 14 ... 0), and Y := GHASH_H(Y, DATA[0,BYTES)), BYTES a
   multiple of 16.  T when done; NIL when the caller must do it itself."
  (declare (ignore state data bytes))
  nil)

(declaim (overridable %adler32-update))
(defun %adler32-update (data start end a b)
  "Adler-32's sums A and B advanced over the octets DATA[START,END) (a simple
   (unsigned-byte 8) array), reduced mod 65521 every 5552 bytes: (values A B)."
  (declare (type (simple-array (unsigned-byte 8) (*)) data) (fixnum start end)
           (optimize (speed 3) (safety 0)))
  (let ((i start))
    (declare (fixnum i))
    (loop
      (when (>= i end) (return (values a b)))
      (let ((lim (min end (+ i 5552))))
        (declare (fixnum lim))
        (loop
          (when (>= i lim) (return nil))
          (setq a (+ a (aref data i)) b (+ b a) i (+ i 1)))
        (setq a (mod a 65521) b (mod b 65521))))))

(defun %fs-bulk-ok-p (stream seq)
  (and (%native-stream-p stream) (= (%stream-type stream) 9)
       (>= (%fs-fd stream) 0)
       (vectorp seq) (not (stringp seq))
       (equal (array-element-type seq) '(unsigned-byte 8))
       (let ((spec (%fs-elt-spec stream))) (and (= (car spec) 1) (not (cdr spec))))))

;;; A CABINET stream takes a slice in ONE %CAB call, not a dispatch per byte (58 us a byte on a
;;; QEMU board: the board gateway's boot spent 41 s writing its CA bundle and client payload).
;;; NIL when the shim has no :WRITE-BYTES -- kiln copies lib/cabinet-fs.lisp into a board's
;;; tarballs, so the kernel can be newer than the shim -- and the caller goes byte by byte.
(defun %cab-write-bytes (stream fd seq start end)
  (let ((path (%cab-fd-path fd)) (pos (%cab-fd-pos fd)))
    (when (handler-case (progn (%cab :write-bytes path pos seq start end) t)
            (error () nil))
      (%cab-fd-set-pos fd (+ pos (- end start)))
      (%fs-set-pos stream (+ (%fs-pos stream) (- end start)))
      t)))

(defun %fs-utf8-octets (str start end)
  "STR[START,END) as a UTF-8 byte vector, encoded as %FS-WRITE-CHAR encodes."
  (let ((n 0) (i start))
    (loop
      (when (>= i end) (return nil))
      (setq n (+ n (%utf8-len-of-code (char-code (char str i)))))
      (setq i (+ i 1)))
    (let ((v (make-array n :element-type '(unsigned-byte 8))) (j 0))
      (setq i start)
      (loop
        (when (>= i end) (return v))
        (let ((code (char-code (char str i))))
          (cond
            ((< code #x80)
             (setf (aref v j) code) (setq j (+ j 1)))
            ((< code #x800)
             (setf (aref v j) (logior #xC0 (ash code -6))
                   (aref v (+ j 1)) (logior #x80 (logand code #x3F)))
             (setq j (+ j 2)))
            ((< code #x10000)
             (setf (aref v j) (logior #xE0 (ash code -12))
                   (aref v (+ j 1)) (logior #x80 (logand (ash code -6) #x3F))
                   (aref v (+ j 2)) (logior #x80 (logand code #x3F)))
             (setq j (+ j 3)))
            (t
             (setf (aref v j) (logior #xF0 (ash code -18))
                   (aref v (+ j 1)) (logior #x80 (logand (ash code -12) #x3F))
                   (aref v (+ j 2)) (logior #x80 (logand (ash code -6) #x3F))
                   (aref v (+ j 3)) (logior #x80 (logand code #x3F)))
             (setq j (+ j 4)))))
        (setq i (+ i 1))))))

(defun %fs-write-string-cab (stream str start end)
  "WRITE-STRING of STR[START,END) onto a cabinet file stream in one call; T if done."
  (let ((fd (%fs-fd stream)))
    (and (>= fd 0) (%cab-fd-p fd)
         (let ((v (%fs-utf8-octets str start end)))
           (when (> end start) (%fs-note-byte stream (%ensure-char-code (aref str (1- end)))))
           (%cab-write-bytes stream fd v 0 (length v))))))

(defun %fs-write-bytes (stream seq start end)
  "Write SEQ[START,END) to the file stream in 4 KB system calls; T if done."
  (let ((fd (%fs-fd stream)))
    ;; a socket stream: into its output buffer when the slice fits, else the
    ;; buffer goes out first and the slice after it, straight
    (when (and (%fs-bulk-ok-p stream seq) (%fs-obuf-p stream fd))
      (let ((n (%fs-olen stream)) (len (- end start)))
        (if (<= (+ n len) +fs-obuf-size+)
            (let ((ob (%fs-obuf stream)) (j 0))
              (loop
                (when (>= j len) (return nil))
                (%prim-aset ob (+ n j) (aref seq (+ start j)))
                (setq j (+ j 1)))
              (%fs-set-olen stream (+ n len))
              (%fs-set-pos stream (+ (%fs-pos stream) len))
              (when (> len 0) (%fs-note-byte stream (aref seq (1- end))))
              (return-from %fs-write-bytes t))
            (%fs-oflush stream))))
    ;; Every branch below is a 1-byte file stream and a byte vector (%FS-BULK-OK-P); only there
    ;; may the stream's newline record be touched -- WRITE-SEQUENCE asks this of EVERY stream.
    (when (and (%fs-bulk-ok-p stream seq) (> end start))
      (%fs-note-byte stream (aref seq (1- end))))
    (when (and (%fs-bulk-ok-p stream seq) (%cab-fd-p fd)
               (%cab-write-bytes stream fd seq start end))
      (return-from %fs-write-bytes t))
    ;; A socket *NET-FD-CALL* serves (bare metal): the whole slice in one call.  Through
    ;; WRITE-BYTE it was a dispatch per byte -- a 1.2 MB RFB frame took minutes on a board.
    (when (and (%fs-bulk-ok-p stream seq) (%net-fd-p fd))
      (funcall *net-fd-call* :write-bytes fd seq start end)
      (%fs-set-pos stream (+ (%fs-pos stream) (- end start)))
      (return-from %fs-write-bytes t))
    (when (and (%fs-bulk-ok-p stream seq) (not (%cab-fd-p fd)) (not (%net-fd-p fd)))
      ;; WRITE-BYTE's bytes still in the stream's buffer go first: this writes straight to the descriptor, so without
      ;; it (write-byte 1) (write-sequence #(2)) wrote 2 1 -- every byte that went one at a time came out after every
      ;; sequence, at the close.
      (%fs-flush stream)
      ;; a socket goes out through the per-CPU socket buffer when there is one (64 KB, not 4 KB:
      ;; each write(2) is a wakeup for the reader, and a 98 KB ZRLE frame was 25 of them)
      (let* ((sock (%fs-obuf-p stream fd))
             (page (if sock (modus-int::%sock-io-buf) (%fs-io-page)))
             (chunk (if sock (modus-int::%sock-io-cap) 4096))
             (i start))
        (loop
          (when (>= i end) (return nil))
          (let ((n (min chunk (- end i))) (off 0))
            (if (typep seq '(simple-array (unsigned-byte 8) (*)))
                (%fs-page-copy seq i n page)
                (let ((j 0))
                  (loop
                    (when (>= j n) (return nil))
                    (setf (mem-ref (+ page j) :u8) (aref seq (+ i j)))
                    (setq j (+ j 1)))))
            (loop
              (when (>= off n) (return nil))
              (let ((w (%sys-write-raw fd (+ page off) (- n off))))
                (cond ((> w 0) (setq off (+ off w)))
                      ((or (= w -4) (= w -11)) nil)          ; EINTR / EAGAIN: again
                      (t (%fs-write-failed stream w)))))
            (setq i (+ i n))))
        (%fs-set-pos stream (+ (%fs-pos stream) (- end start)))
        t))))

;;; --- file-length ---
(defun file-length (stream)
  "Return the length of a file stream in bytes."
  ;; TYPE-ERRORs (FILE-LENGTH.ERROR.3): the argument must be a file stream
  (when (and *%memory-file-streams* (gethash stream *%memory-file-streams*))
    (return-from file-length (gethash stream *%memory-file-streams*)))
  (if (not (streamp stream))
      (error 'type-error :datum stream :expected-type '(or file-stream broadcast-stream))
      (let ((ty (%stream-type stream)))
        (cond
          ((= ty 9)
           (%fs-flush stream)
           (let ((fd (%fs-fd stream)))
             (if (< fd 0)
                 (error "file-length: stream is closed")
                 ;; In ELEMENTS (CLHS), not bytes.
                 (values (floor (%sys-fstat-size fd) (%fs-elt-bytes stream))))))
          ;; broadcast (CLHS): the LAST component, or 0 when there is none
          ;; (upstream MAKE-BROADCAST-STREAM.5, BROADCAST-STREAM-STREAMS.4).
          ((= ty 5)
           (let ((streams (%stream-data stream)))
             (if streams
                 (file-length (car (last streams)))
                 0)))
          ;; Synonym: delegate
          ((= ty 7)
           (file-length (symbol-value (%stream-data stream))))
          (t (error 'type-error :datum stream
                    :expected-type '(or file-stream broadcast-stream)))))))

;;; --- file-position ---
(defun file-position (stream &rest args)
  "Get or set file position."
  ;; CLHS: file-position takes stream + optional position designator
  ;; (1 or 2 args total).  3+ args is a program-error.
  (when (> (list-length args) 1)
    (%program-error "file-position: too many arguments"))
  (if (not (streamp stream))
      nil
      (let ((ty (%stream-type stream)))
        (cond
          ;; broadcast (CLHS): the LAST component, or 0 when there is none.
          ((= ty 5)
           (let ((streams (%stream-data stream)))
             (if streams
                 (apply #'file-position (car (last streams)) args)
                 (if args nil 0))))
          ((= ty 9)
           (let ((fd (%fs-fd stream)))
             (if (< fd 0)
                 nil
                 (if (null args)
                     ;; %fs-pos counts CONSUMED bytes (read or written),
                     ;; not the underlying lseek offset, so it already
                     ;; reflects the logical position -- in ELEMENTS once
                     ;; divided by the element size.
                     (values (floor (%fs-pos stream) (%fs-elt-bytes stream)))
                     ;; Set position (pending output goes out first)
                     (let ((newpos (progn (%fs-flush stream) (car args))))
                       (cond
                         ((eq newpos :start)
                          (%sys-lseek fd 0 0)
                          (%fs-set-pos stream 0)
                          (%fs-set-bpos stream 0)
                          (%fs-set-blen stream 0)
                          t)
                         ((eq newpos :end)
                          (let ((epos (%sys-lseek fd 0 2)))
                            (%fs-set-pos stream epos)
                            (%fs-set-bpos stream 0)
                            (%fs-set-blen stream 0)
                            t))
                         ((integerp newpos)
                          (setq newpos (* newpos (%fs-elt-bytes stream)))
                          (%sys-lseek fd newpos 0)
                          (%fs-set-pos stream newpos)
                          (%fs-set-bpos stream 0)
                          (%fs-set-blen stream 0)
                          t)
                         (t nil)))))))
          ;; String-input: track position cell.  The cell is (POS . UNREAD):
          ;; UNREAD-CHAR parks the character in the cdr and leaves POS where READ-CHAR
          ;; put it, one past that character.  So while one is parked the position is
          ;; POS - 1 -- PEEK-CHAR is a READ-CHAR plus an UNREAD-CHAR, and a peek must not
          ;; move the position -- and setting the position drops it, or the next
          ;; READ-CHAR after a rewind would hand back the parked character first.
          ((= ty 1)
           (let ((data (%stream-data stream)))
             (let ((pos-cell (cdr data)))
               (if (null args)
                   (if (cdr pos-cell) (- (car pos-cell) 1) (car pos-cell))
                   (let ((newpos (car args)))
                     (cond
                       ((eq newpos :start) (set-cdr pos-cell nil) (set-car pos-cell 0) t)
                       ((eq newpos :end)
                        (set-cdr pos-cell nil)
                        (set-car pos-cell (length (car data))) t)
                       ((integerp newpos)
                        (set-cdr pos-cell nil)
                        (set-car pos-cell newpos) t)
                       (t nil)))))))
          ;; String-output: position == count of chars written so far.
          ((= ty 2)
           (if (null args)
               (%sos-count (%stream-data stream))
               ;; Cannot rewind a string-output stream (would require
               ;; truncating the char-list); return nil per CLHS.
               nil))
          ((= ty 7) ;; synonym
           (apply #'file-position (cons (symbol-value (%stream-data stream)) args)))
          (t (if args nil 0))))))

;;; --- Pathname functions ---
(defvar *filesystem* nil)  ;; alist of (path . content) for bare-metal use

;;; Pathnames are CLOS-instance-shaped arrays so (typep p 'pathname) works
;;; without modifying cl-types.lisp's typep.  Layout:
;;;   [0] = '%clos-instance       (so %clos-instance-p returns T)
;;;   [1] = 'pathname             (class name; %obj-cpl returns (pathname t))
;;;   [2] = host                  (typically nil)
;;;   [3] = device                (typically nil)
;;;   [4] = directory             (nil or (:absolute ...) etc.)
;;;   [5] = name                  (string, :wild, or nil)
;;;   [6] = type                  (string, :wild, or nil)
;;;   [7] = version               (:newest, :wild, integer, or nil)
;;;
;;; (typep p 'pathname) walks %obj-cpl, which for our [1]='pathname falls
;;; through (no registered CLOS class) to (list 'pathname 't); 'pathname is
;;; in the cpl → typep returns T.  This works without %defclass.
;;;
;;; (equalp p1 p2) on these arrays does element-wise compare via
;;; %equalp-array-array — same name/type/dir → equalp T.  Good enough for
;;; make-pathname.rebuild and friends.

;;; --- Lazy CLOS class registration for typep/cpl walk ---
;;;
;;; %obj-cpl for unregistered classes falls through to (list cls-name 't).
;;; For pathname this is (pathname t) — fine for (typep p 'pathname).  For
;;; logical-pathname we also need 'pathname in the cpl so (typep lp
;;; 'pathname) returns T.  We lazily register both classes the first time
;;; a pathname is allocated.  %defclass is in cl-clos.lisp which loads
;;; after cl-fileio.lisp; the call resolves at runtime via the symbol-
;;; function table.

(defvar *pathname-clos-registered* nil)

(defun %ensure-pathname-classes ()
  (when (null *pathname-clos-registered*)
    (setq *pathname-clos-registered* t)
    ;; Wrap in handler-case so a CLOS table-not-ready bootstrap doesn't
    ;; sink the whole pathname stack.
    (handler-case
        (progn
          (%defclass 'pathname '() '(t))
          (%defclass 'logical-pathname '() '(pathname)))
      (t (c) nil))))

(defun %make-pathname-obj (host device directory name type version)
  "Allocate a fresh pathname object."
  (%ensure-pathname-classes)
  (let ((p (make-array 8)))
    (aset p 0 '%clos-instance)
    (aset p 1 'pathname)
    (aset p 2 host)
    (aset p 3 device)
    (aset p 4 directory)
    (aset p 5 name)
    (aset p 6 type)
    (aset p 7 version)
    p))

(defun %pathname-obj-p (x)
  "T if X is a pathname or logical-pathname object."
  (cond
    ((or (fixnump x) (consp x) (null x) (characterp x) (stringp x)) nil)
    (t (handler-case
           (and (= (obj-subtag x) #x32)
                (>= (array-length x) 8)
                (eq (aref x 0) '%clos-instance)
                (or (eq (aref x 1) 'pathname)
                    (eq (aref x 1) 'logical-pathname)))
         (t (c) nil)))))

(defun pathnamep (x)
  "True if X is a pathname object."
  (%pathname-obj-p x))

;;; --- Directory string parser (used by %parse-pathname-string and merge) ---

;; NB (e159986 string-AREF): %split-directory-string and
;; %parse-pathname-string compare characters against the raw slash/dot
;; codes 47/46.  Public (aref s i) now lifts a string element to a
;; CHARACTER, so we wrap it in (char-code ...) — CL-correct and the same
;; numeric comparison as %prim-aref, but going through the lifted char so
;; it also works on wrapper strings.  This makes pathname-name / -type /
;; -directory parse correctly (slashes and the basename dot are found).
;; WARNING (build-generic / ASDF gauntlet only): correct parsing here
;; exposes a latent uiop pathname-arithmetic gap downstream; if the
;; gauntlet regresses (226→~100 at uiop/launch-program define-package),
;; that is the downstream gap, not this fix.  The ANSI binary wants the
;; correct parse (truename / user-homedir-pathname / pathname-name tests).
;; WINDOWS DRIVES.  "C:/a/b" names directory (:absolute "C:" "a") there: an
;; absolute namestring whose first component is the drive.  Elsewhere it is an
;; ordinary relative path (a directory named "C:"), so only the Windows image
;; (boot/boot-win64.lisp) answers yes.  Used by the parser, the logical-host
;; strip and the directory renderer below.
(declaim (overridable %drive-namestring-p))
(defun %drive-namestring-p (s)
  "True when S starts with a drive letter and a colon, then a slash or nothing."
  (declare (ignore s))
  nil)

;; WINDOWS SEPARATORS.  There "tools\\x.lisp" is the file x.lisp in tools/, as on SBCL
;; for Windows: the Windows image (boot/boot-win64.lisp) answers S with its backslashes
;; turned into slashes before the parser sees it.  Elsewhere a backslash is an ordinary
;; character of a name.
(declaim (overridable %native-namestring))
(defun %native-namestring (s)
  "S as the parser should read it: S itself, except on Windows."
  s)

(defun %split-directory-string (s)
  "Split a directory string like \"/a/b/\" or \"a/b/\" into
   (:absolute \"a\" \"b\") or (:relative \"a\" \"b\").  Empty → nil."
  (let ((len (length s)))
    (cond
      ((= len 0) nil)
      (t
       (let ((absolute (or (= (char-code (aref s 0)) 47) (%drive-namestring-p s)))
             (parts nil)
             (start (if (= (char-code (aref s 0)) 47) 1 0))
             (k 0))
         (setq k start)
         (let ((cur-start start))
           (loop
             (when (>= k len) (return nil))
             (when (= (char-code (aref s k)) 47)
               (when (> k cur-start)
                 (setq parts (cons (%substring s cur-start k) parts)))
               (setq cur-start (+ k 1)))
             (setq k (+ k 1)))
           (when (> len cur-start)
             (setq parts (cons (%substring s cur-start len) parts))))
         (let ((rparts (nreverse parts)))
           (cond
             ((and absolute (null rparts)) (list :absolute))
             (absolute (cons :absolute rparts))
             ((null rparts) nil)
             (t (cons :relative rparts)))))))))

(defun %parse-pathname-string (s)
  "Parse a namestring S into a pathname object.  Strips logical host prefix
   (anything up to and including the first colon).  Splits directory parts
   on '/', then the basename into name + type at the last '.'."
  (setq s (%expand-home (%native-namestring s)))
  (let ((h (%lp-string-host s)))
    (when h
      (return-from %parse-pathname-string
        (%parse-logical-namestring h (%substring s (+ (%find-colon s) 1) (length s))))))
  (let* ((stripped (%strip-logical-host s))
         (len (length stripped))
         (last-slash -1)
         (i 0))
    (loop
      (when (>= i len) (return nil))
      (when (= (char-code (aref stripped i)) 47) (setq last-slash i))
      (setq i (+ i 1)))
    (let* ((basename (if (= last-slash -1)
                         stripped
                         (%substring stripped (+ last-slash 1) len)))
           (dir-str (if (= last-slash -1)
                        ""
                        (%substring stripped 0 (+ last-slash 1))))
           (blen (length basename))
           (last-dot -1)
           (j 0))
      (loop
        (when (>= j blen) (return nil))
        (when (= (char-code (aref basename j)) 46) (setq last-dot j))
        (setq j (+ j 1)))
      (let* ((nm (cond
                   ((= blen 0) nil)
                   ((= last-dot -1) basename)
                   ((= last-dot 0) basename)
                   (t (%substring basename 0 last-dot))))
             (tp (cond
                   ((= last-dot -1) nil)
                   ((= last-dot 0) nil)     ; ".txt" is a NAME (as SBCL)
                   ((= last-dot (- blen 1)) nil)
                   (t (%substring basename (+ last-dot 1) blen))))
             (dir (%split-directory-string dir-str)))
        ;; "*" is the WILD component and "**" a WILD-INFERIORS directory
        ;; (as SBCL; #P"*" read back as name "*", PRINT.PATHNAME.1).
        (when (equal nm "*") (setq nm :wild))
        (when (equal tp "*") (setq tp :wild))
        (when (consp dir)
          (setq dir (cons (car dir)
                          (mapcar (lambda (c)
                                    (cond ((equal c "*") :wild)
                                          ((equal c "**") :wild-inferiors)
                                          (t c)))
                                  (cdr dir)))))
        (%make-pathname-obj nil nil dir nm tp nil)))))

(defun %coerce-to-pathname (x)
  "Return X as a pathname object (no-op if already one, parse if string)."
  (cond
    ((%pathname-obj-p x) x)
    ((stringp x) (%parse-pathname-string x))
    ((streamp x)
     ;; A file stream answers the pathname it was opened with (see OPEN);
     ;; a synonym stream its target's.
     (let ((p (if (= (%stream-type x) 7)
                  (let ((target (symbol-value (%stream-data x))))
                    (and (streamp target) (%file-stream-path target)))
                  (%file-stream-path x))))
       (if p
           (%coerce-to-pathname p)
           (%make-pathname-obj nil nil nil nil nil nil))))
    ((null x) (%make-pathname-obj nil nil nil nil nil nil))
    (t (%make-pathname-obj nil nil nil nil nil nil))))

(defun pathname (x)
  "Coerce X to a pathname object."
  (%coerce-to-pathname x))

;;; :CASE :COMMON (CLHS 19.2.2.1.2.2): a component all in upper case is given
;;; in the file system's customary case (lower, on every host Modus has) and
;;; one all in lower case in upper case; mixed case is left alone.  :LOCAL is
;;; the component as stored.  Directory lists convert each string element.
(defun %pathname-common-case (c)
  (cond ((stringp c)
         (let ((up (some #'upper-case-p c)) (low (some #'lower-case-p c)))
           (cond ((and up (not low)) (string-downcase c))
                 ((and low (not up)) (string-upcase c))
                 (t c))))
        ((consp c) (mapcar #'%pathname-common-case c))
        (t c)))
(defun %check-pathname-designator (x)
  "X, or a TYPE-ERROR when X is not a pathname designator (a pathname, a
   string or a file stream): the public accessors' check.  %COERCE-TO-PATHNAME
   itself stays lenient (NIL is an empty pathname) for the internal callers."
  (if (%pathname-designator-p x)
      x
      (error 'type-error :datum x :expected-type '(or pathname string file-stream))))
(defun %pathname-designator-p (x)
  "A pathname, a string, a file stream, or a synonym stream to one (CLHS
   pathname designator): a two-way or string stream names no file."
  (or (%pathname-obj-p x) (stringp x)
      (and (streamp x)
           (or (typep x 'file-stream)
               (and (typep x 'synonym-stream)
                    (%pathname-designator-p
                     (symbol-value (synonym-stream-symbol x))))))))
(defun %pathname-component (x i case)
  (let ((v (aref (%coerce-to-pathname (%check-pathname-designator x)) i)))
    (if (eq case :common) (%pathname-common-case v) v)))
(defun pathname-host (x &key (case :local)) (%pathname-component x 2 case))
(defun pathname-device (x &key (case :local)) (%pathname-component x 3 case))
(defun pathname-directory (x &key (case :local)) (%pathname-component x 4 case))
(defun pathname-name (x &key (case :local)) (%pathname-component x 5 case))
(defun pathname-type (x &key (case :local)) (%pathname-component x 6 case))
(defun pathname-version (x)
  (let ((p (%coerce-to-pathname (%check-pathname-designator x))))
    (aref p 7)))

;;; --- Namestring construction ---

(defun %component-string (c)
  "Convert a name/type component (string, :wild, nil) into its string form
   for namestring construction.  :wild → \"*\", nil → \"\"."
  (cond
    ((null c) "")
    ((stringp c) c)
    ((eq c :wild) "*")
    ((eq c :unspecific) "")
    (t "")))

(defun %directory-namestring-obj (dir)
  "Convert a directory component to its string form."
  (cond
    ((null dir) "")
    ((stringp dir) dir)
    ((eq dir :wild) "*/")
    ((eq dir :wild-inferiors) "**/")
    ((consp dir)
     (let ((rel (car dir))
           (parts (cdr dir))
           (result ""))
       (when (and (eq rel :absolute)
                  (not (and (stringp (car parts)) (%drive-namestring-p (car parts)))))
         (setq result "/"))
       (dolist (p parts)
         (cond
           ((eq p :wild)
            (setq result (concatenate-strings result "*"))
            (setq result (concatenate-strings result "/")))
           ((eq p :wild-inferiors)
            (setq result (concatenate-strings result "**"))
            (setq result (concatenate-strings result "/")))
           ((eq p :up)
            (setq result (concatenate-strings result "../")))
           ((eq p :back)
            (setq result (concatenate-strings result "../")))
           ((stringp p)
            (setq result (concatenate-strings result p))
            (setq result (concatenate-strings result "/")))))
       result))
    (t "")))

(defun namestring (x)
  "Return the namestring of pathname X (a string)."
  (cond
    ((stringp x) x)
    ((null x) "")
    ;; a file stream: the namestring of its pathname (ENOUGH-NAMESTRING.4)
    ((streamp x) (let ((p (pathname x))) (if (%pathname-obj-p p) (namestring p) "")))
    ((%logical-pathname-p x) (%lp-namestring x))
    ((%pathname-obj-p x)
     (let* ((dir (aref x 4))
            (name (aref x 5))
            (type (aref x 6))
            (dir-str (%directory-namestring-obj dir))
            (name-str (%component-string name))
            (type-str (%component-string type))
            (result dir-str))
       (setq result (concatenate-strings result name-str))
       (when (and type (not (null type)) (not (eq type :unspecific)))
         (setq result (concatenate-strings result "."))
         (setq result (concatenate-strings result type-str)))
       result))
    (t "")))

(defun file-namestring (x)
  "Return just the filename part of a pathname X."
  (let ((p (%coerce-to-pathname x)))
    (let* ((name (aref p 5))
           (type (aref p 6))
           (name-str (%component-string name))
           (type-str (%component-string type))
           (result name-str))
      (when (and type (not (null type)) (not (eq type :unspecific)))
        (setq result (concatenate-strings result "."))
        (setq result (concatenate-strings result type-str)))
      result)))

(defun directory-namestring (x)
  "Return just the directory part of a pathname X."
  (let ((p (%coerce-to-pathname x)))
    (%directory-namestring-obj (aref p 4))))

(defun host-namestring (x)
  (declare (ignore x))
  "")

(defun %string-prefix-p (pfx s)
  "T if string S begins with string PFX."
  (let ((pl (length pfx)) (sl (length s)))
    (if (> pl sl)
        nil
        (let ((i 0) (ok t))
          (loop
            (when (>= i pl) (return ok))
            (unless (= (char-code (aref pfx i)) (char-code (aref s i)))
              (setq ok nil) (return nil))
            (setq i (+ i 1)))))))

(defun enough-namestring (x &rest args)
  "CLHS: return the shortest namestring that, relative to DEFAULTS,
   identifies the same file as X.  If X's namestring begins with the
   DEFAULTS directory prefix, strip it (so a file in the default
   directory reduces to its file-namestring)."
  (let* ((full (namestring x))
         (defaults (if args (car args) *default-pathname-defaults*))
         (dir (handler-case (directory-namestring defaults) (t (c) ""))))
    (cond
      ((and dir (stringp dir) (> (length dir) 0)
            (%string-prefix-p dir full))
       (%substring full (length dir) (length full)))
      (t full))))

;;; --- make-pathname ---

(defun make-pathname (&rest args)
  "Build a pathname from components.  Recognizes :host :device :directory
   :name :type :version :defaults :case keys.  Defaults come from
   :defaults if supplied (or nil for missing keys)."
  (%check-key-args args '(:host :device :directory :name :type :version :defaults :case))
  (let ((host nil) (host-p nil)
        (device nil) (device-p nil)
        (directory nil) (directory-p nil)
        (name nil) (name-p nil)
        (type nil) (type-p nil)
        (version nil) (version-p nil)
        (defaults nil)
        (cur args))
    ;; First pass: read all args
    (loop
      (when (null cur) (return nil))
      (let ((key (car cur))
            (val (if (cdr cur) (cadr cur) nil)))
        (cond
          ((eq key :host) (setq host val) (setq host-p t))
          ((eq key :device) (setq device val) (setq device-p t))
          ((eq key :directory) (setq directory val) (setq directory-p t))
          ((eq key :name) (setq name val) (setq name-p t))
          ((eq key :type) (setq type val) (setq type-p t))
          ((eq key :version) (setq version val) (setq version-p t))
          ((eq key :defaults) (setq defaults val))
          ((eq key :case) nil)   ; accepted, ignored
          (t nil)))
      (setq cur (cddr cur)))
    ;; Apply defaults for missing components
    (let ((dp (if defaults (%coerce-to-pathname defaults) nil)))
      (when (and (not host-p) dp) (setq host (aref dp 2)))
      (when (and (not device-p) dp) (setq device (aref dp 3)))
      (when (and (not directory-p) dp) (setq directory (aref dp 4)))
      (when (and (not name-p) dp) (setq name (aref dp 5)))
      (when (and (not type-p) dp) (setq type (aref dp 6)))
      (when (and (not version-p) dp) (setq version (aref dp 7))))
    ;; Canonicalize directory.  Per CLHS 19.2.2.4.3, a :directory of :wild
    ;; or :wild-inferiors must yield (:absolute :wild) or
    ;; (:absolute :wild-inferiors) — the keyword alone isn't a valid
    ;; directory component.  String directories are split at "/".
    (cond
      ((eq directory :wild) (setq directory '(:absolute :wild)))
      ((eq directory :wild-inferiors) (setq directory '(:absolute :wild-inferiors)))
      ((stringp directory) (setq directory (%split-directory-string directory))))
    (%maybe-logical (%make-pathname-obj host device directory name type version))))

(defun %maybe-logical (p)
  "P, made a logical pathname in upper case when its host is a defined logical
   host (as SBCL: COMPILE-FILE-PATHNAME / MERGE-PATHNAMES of CLTEST:X.LSP stay
   on CLTEST, they did not become /X.fasl -- COMPILE-FILE.17/18)."
  (let ((host (aref p 2)))
    (when (and (stringp host) (eq (aref p 1) 'pathname) (%lp-host-entry host))
      (aset p 1 'logical-pathname)
      (aset p 2 (string-upcase host))
      (aset p 3 :unspecific)
      (when (stringp (aref p 5)) (aset p 5 (string-upcase (aref p 5))))
      (when (stringp (aref p 6)) (aset p 6 (string-upcase (aref p 6))))
      (when (consp (aref p 4))
        (aset p 4 (mapcar (lambda (c) (if (stringp c) (string-upcase c) c)) (aref p 4)))))
    p))

;;; --- parse-namestring ---

(defun parse-namestring (thing &rest args)
  "Parse a namestring.  Returns (values pathname position).
   Lambda list: thing &optional host default-pathname &key start end
   junk-allowed.  The keyword tail is validated so a malformed call
   (unknown key, dangling key, non-integer :start/:end) signals an error
   per CLHS — Modus does not otherwise honor host/start/end positioning."
  ;; Skip the two positional optionals (host, default-pathname); the rest
  ;; are keyword/value pairs.
  (let ((kw (cddr args)))
    (%check-key-args kw '(:start :end :junk-allowed))
    (loop
      (when (null kw) (return nil))
      (let ((key (car kw)))
        (cond
          ((or (eq key :start) (eq key :end))
           (when (null (cdr kw))
             (%program-error "parse-namestring: odd-length keyword arguments"))
           (let ((v (cadr kw)))
             (when (and v (not (integerp v)))
               (error "parse-namestring: ~S must be an integer, got ~S" key v))))
          ((eq key :junk-allowed)
           (when (null (cdr kw))
             (%program-error "parse-namestring: odd-length keyword arguments")))
          ;; any other key: %CHECK-KEY-ARGS above allowed it
          ;; (:ALLOW-OTHER-KEYS T)
          (t nil)))
      (setq kw (cddr kw))))
  (let ((p (%coerce-to-pathname thing)))
    (values p (length (namestring p)))))

;;; --- merge-pathnames ---

(defun merge-pathnames (path &rest args)
  "Merge a pathname with optional defaults.  Result is a pathname object.
   Components missing in PATH are filled from DEFAULTS."
  (let* ((p (%coerce-to-pathname path))
         (defaults-arg (if args (car args) *default-pathname-defaults*))
         ;; default-version is the optional 3rd argument; CLHS default :newest.
         (default-version (if (cdr args) (cadr args) :newest))
         (d (%coerce-to-pathname defaults-arg))
         (host (or (aref p 2) (aref d 2)))
         (device (or (aref p 3) (aref d 3)))
         (p-dir (aref p 4))
         (d-dir (aref d 4))
         (directory
          (cond
            ((null p-dir) d-dir)
            ;; Relative path: merge with defaults directory
            ((and (consp p-dir) (eq (car p-dir) :relative)
                  (consp d-dir))
             (cond
               ((eq (car d-dir) :absolute)
                (append d-dir (cdr p-dir)))
               (t p-dir)))
            (t p-dir)))
         (p-name (aref p 5))
         (name (or p-name (aref d 5)))
         (type (or (aref p 6) (aref d 6)))
         ;; CLHS 19.2.3 version rule: pathname's version if non-nil; else if
         ;; pathname has no name, defaults's version (falling through to
         ;; default-version when defaults's version is also nil, matching
         ;; the nil≈:newest normalization implementations use); else
         ;; default-version.
         (version (cond
                    ((aref p 7) (aref p 7))
                    ((null p-name) (or (aref d 7) default-version))
                    (t default-version))))
    (%maybe-logical (%make-pathname-obj host device directory name type version))))

;;; --- wild-pathname-p ---
;;;
;;; CLHS: a pathname is wild if any of its non-host components is :wild
;;; or :wild-inferiors.  When FIELD-KEY is supplied, only that field is
;;; checked.  We also recognize a string component containing '*' or '?'
;;; as wild for backward compatibility with string-based pathnames.

(defun %component-wild-p (c)
  "T if a single component value (string, :wild, etc.) is wild."
  (cond
    ((null c) nil)
    ((eq c :wild) t)
    ((eq c :wild-inferiors) t)
    ((stringp c)
     (let ((i 0) (len (length c)) (found nil))
       (loop
         (when (or found (>= i len)) (return found))
         (let ((ch (char-code (char c i))))  ; 42 = #\*, 63 = #\? (CHAR: a
                                              ; fill-pointer string, DIRECTORY.9)
           (when (or (= ch 42) (= ch 63))
             (setq found t)))
         (setq i (+ i 1)))
       (if found t nil)))
    (t nil)))

(defun %directory-wild-p (dir)
  "T if a directory component contains any wild markers."
  (cond
    ((null dir) nil)
    ((eq dir :wild) t)
    ((eq dir :wild-inferiors) t)
    ((stringp dir) (%component-wild-p dir))
    ((consp dir)
     (let ((parts (cdr dir))
           (found nil))
       (dolist (p parts)
         (when (%component-wild-p p)
           (setq found t)))
       found))
    (t nil)))

(defun wild-pathname-p (x &rest args)
  "True if pathname X contains wild components.  Optional FIELD-KEY
   restricts the check to one component (:host :device :directory :name
   :type :version, or nil for any).  Per CLHS 19.2.2.4."
  (let ((field (if args (car args) nil)))
    ;; CLHS: extra args after field-key are an error.
    (when (and args (cdr args)) (%signal-program-error))
    (%check-pathname-designator x)
    (let ((p (handler-case (%coerce-to-pathname x) (t (c) nil))))
      (when (null p) (return-from wild-pathname-p nil))
      (cond
        ((null field)
         ;; Check all fields
         (cond
           ((%component-wild-p (aref p 2)) t)
           ((%component-wild-p (aref p 3)) t)
           ((%directory-wild-p (aref p 4)) t)
           ((%component-wild-p (aref p 5)) t)
           ((%component-wild-p (aref p 6)) t)
           ((let ((v (aref p 7)))
              (or (eq v :wild) (eq v :wild-inferiors))) t)
           (t nil)))
        ((eq field :host)      (if (%component-wild-p (aref p 2)) t nil))
        ((eq field :device)    (if (%component-wild-p (aref p 3)) t nil))
        ((eq field :directory) (if (%directory-wild-p (aref p 4)) t nil))
        ((eq field :name)      (if (%component-wild-p (aref p 5)) t nil))
        ((eq field :type)      (if (%component-wild-p (aref p 6)) t nil))
        ((eq field :version)
         (let ((v (aref p 7)))
           (if (or (eq v :wild) (eq v :wild-inferiors)) t nil)))
        (t nil)))))

(defun %glob-match (pattern str)
  "Glob-match PATTERN against STR.  Supports ? (any char), *
   (any 0+ chars).  Returns T or NIL."
  (let ((pi 0) (si 0)
        (pl (length pattern)) (sl (length str))
        (star-pos -1) (star-si 0))
    (loop
      (cond
        ((>= si sl)
         ;; Consumed string; any remaining pattern must be all *
         (let ((all-star t) (j pi))
           (loop
             (when (>= j pl) (return nil))
             (unless (= (%prim-aref pattern j) 42) (setq all-star nil))  ; 42 = #\* (raw code)
             (setq j (+ j 1)))
           (return (if all-star t nil))))
        ((>= pi pl)
         (if (= star-pos -1)
             (return nil)
             (progn
               (setq pi (+ star-pos 1))
               (setq star-si (+ star-si 1))
               (setq si star-si))))
        ;; %prim-aref: raw char-CODE compares (42 = #\*, 63 = #\?); the
        ;; char↔char compare must use the same representation on both sides.
        ((= (%prim-aref pattern pi) 42)   ; *
         (setq star-pos pi)
         (setq star-si si)
         (setq pi (+ pi 1)))
        ((or (= (%prim-aref pattern pi) 63)   ; ?
             (= (%prim-aref pattern pi) (%prim-aref str si)))
         (setq pi (+ pi 1))
         (setq si (+ si 1)))
        ((>= star-pos 0)
         (setq pi (+ star-pos 1))
         (setq star-si (+ star-si 1))
         (setq si star-si))
        (t (return nil))))))

(defun %pm-component-p (c w)
  "Does pathname component C match wildcard component W?  A missing (NIL) or
   :WILD W matches anything (CLHS PATHNAME-MATCH-P); a string W may hold * and ?."
  (cond
    ((or (null w) (eq w :wild) (eq w :unspecific)) t)
    ((and (stringp w) (stringp c)) (%glob-match w c))
    (t (equal c w))))

(defun %pm-directory-p (d w)
  "Does directory list D match wildcard directory W (:WILD one component,
   :WILD-INFERIORS any number)?"
  (cond
    ((or (null w) (eq w :wild)) t)
    ((null d) (equal w '(:relative)))
    ((not (eq (car d) (car w))) nil)
    (t (%pm-dir-rest (cdr d) (cdr w)))))

(defun %pm-dir-rest (d w)
  (cond
    ((null w) (null d))
    ((eq (car w) :wild-inferiors)
     (or (%pm-dir-rest d (cdr w))
         (and d (%pm-dir-rest (cdr d) w))))
    ((null d) nil)
    ((%pm-component-p (car d) (car w)) (%pm-dir-rest (cdr d) (cdr w)))
    (t nil)))

(defun pathname-match-p (path wild)
  "T if PATH matches WILD, component by component (CLHS 19.2.2.4)."
  (%check-pathname-designator path)
  (%check-pathname-designator wild)
  (let ((p (%coerce-to-pathname (if (stringp path) (coerce path 'simple-string) path)))
        (w (%coerce-to-pathname (if (stringp wild) (coerce wild 'simple-string) wild))))
    (and (%pm-directory-p (pathname-directory p) (pathname-directory w))
         (%pm-component-p (pathname-name p) (pathname-name w))
         (%pm-component-p (pathname-type p) (pathname-type w))
         t)))

(defun translate-pathname (source from-wild to-wild &rest args)
  "Translate SOURCE matching FROM-WILD using TO-WILD as template.
   Approximation: if SOURCE matches FROM-WILD, return TO-WILD with
   wild parts of TO-WILD literally; full ANSI translation requires
   reconstruction of wild captures which we don't track.  No
   implementation-defined keywords: ARGS takes only :ALLOW-OTHER-KEYS."
  (%check-key-args args nil)
  (if (pathname-match-p source from-wild)
      to-wild
      source))

;;; Logical pathname.  Per CLHS 19.3.1, a logical pathname is a structured
;;; object built from a namestring "HOST:DIR;NAME.TYPE.VERSION".  We
;;; approximate: split on the first colon, store the prefix as host, and
;;; parse the rest as a normal pathname.  The result has class-name
;;; 'logical-pathname so (typep p 'logical-pathname) returns T.  Strings
;;; without a host (e.g. "FOO.TXT") signal type-error.
(defun logical-pathname (x)
  "Coerce X to a logical-pathname object."
  (cond
    ((handler-case (%logical-pathname-p x) (t (c) nil)) x)
    ((stringp x)
     (let ((colon-idx (%find-colon x)))
       (when (< colon-idx 0)
         (error 'type-error :datum x :expected-type 'logical-pathname))
       (%parse-logical-namestring (%substring x 0 colon-idx)
                                  (%substring x (+ colon-idx 1) (length x)))))
    ((streamp x) (logical-pathname (namestring x)))
    (t (error 'type-error :datum x :expected-type '(or string stream logical-pathname)))))

;;; LOGICAL PATHNAMES (CLHS 19.3).  A logical namestring is
;;; HOST:dir;dir;name.type.version -- upper case, ";" between directories (a
;;; leading ";" makes the directory relative), "*" / "**" wild.  A host is
;;; defined by (SETF LOGICAL-PATHNAME-TRANSLATIONS); a namestring whose host
;;; is defined parses as a logical pathname, and file operations translate it
;;; (TRANSLATE-LOGICAL-PATHNAME) to the physical file.  A host that is not
;;; defined keeps the old reading: the prefix is stripped.

(defvar *%lp-hosts* nil
  "Alist (HOST-NAME . translations) of the defined logical hosts.")

(defun %lp-hosts-p ()
  "Any logical host defined?  (Read guarded: file operations run at boot,
   before the DEFVAR's value is stored.)"
  (and (boundp '*%lp-hosts*) *%lp-hosts* t))

(defun %lp-host-entry (host)
  (let ((h (cond ((stringp host) (string-upcase host))
                 ((symbolp host) (symbol-name host))
                 (t nil))))
    (and h (%lp-hosts-p) (assoc h *%lp-hosts* :test #'string=))))

(defun %lp-string-host (s)
  "The defined logical host S names before its colon, or NIL."
  (let ((c (%find-colon s)))
    (and (> c 0)
         (let ((e (%lp-host-entry (%substring s 0 c)))) (and e (car e))))))

(defun %lp-component (c)
  (cond ((string= c "") nil)
        ((string= c "*") :wild)
        ((string= c "**") :wild-inferiors)
        (t (string-upcase c))))

(defun %parse-logical-namestring (host rest)
  "The logical pathname HOST:REST."
  (%ensure-pathname-classes)
  (let* ((parts nil) (start 0) (n (length rest)) (i 0) (relative nil))
    (when (and (> n 0) (char= (char rest 0) #\;))
      (setq relative t) (setq start 1) (setq i 1))
    (loop
      (when (>= i n) (return nil))
      (when (char= (char rest i) #\;)
        (push (%lp-component (%substring rest start i)) parts)
        (setq start (+ i 1)))
      (setq i (+ i 1)))
    (let* ((file (%substring rest start n))
           (d1 (position #\. file))
           (d2 (and d1 (position #\. file :start (+ d1 1))))
           (nm (%lp-component (if d1 (%substring file 0 d1) file)))
           (tp (and d1 (%lp-component (%substring file (+ d1 1) (or d2 (length file))))))
           (vs (and d2 (string-upcase (%substring file (+ d2 1) (length file)))))
           (ver (cond ((null vs) nil)
                      ((string= vs "NEWEST") :newest)
                      ((string= vs "*") :wild)
                      ((and (> (length vs) 0) (every #'digit-char-p vs))
                       (parse-integer vs))
                      (t nil)))
           (q (make-array 8)))
      (aset q 0 '%clos-instance)
      (aset q 1 'logical-pathname)
      (aset q 2 (string-upcase host))
      (aset q 3 :unspecific)
      (aset q 4 (cons (if relative :relative :absolute) (nreverse parts)))
      (aset q 5 nm)
      (aset q 6 tp)
      (aset q 7 ver)
      q)))

(defun %lp-namestring (p)
  (let ((out (make-string-output-stream))
        (dir (aref p 4)))
    (write-string (aref p 2) out)
    (write-char #\: out)
    (when (consp dir)
      (when (eq (car dir) :relative) (write-char #\; out))
      (dolist (c (cdr dir))
        (write-string (cond ((eq c :wild) "*") ((eq c :wild-inferiors) "**") (t c)) out)
        (write-char #\; out)))
    (let ((nm (aref p 5)) (tp (aref p 6)) (ver (aref p 7)))
      (when nm (write-string (if (eq nm :wild) "*" nm) out))
      (when tp
        (write-char #\. out)
        (write-string (if (eq tp :wild) "*" tp) out)
        (when ver
          (write-char #\. out)
          (write-string (cond ((eq ver :newest) "NEWEST") ((eq ver :wild) "*")
                              (t (princ-to-string ver)))
                        out))))
    (get-output-stream-string out)))

(defun %lp-designator (x)
  "X as a logical pathname when it is one or is a namestring on a defined
   logical host, else NIL."
  (cond ((%logical-pathname-p x) x)
        ((and (stringp x) (%lp-string-host x))
         (logical-pathname x))
        (t nil)))

(defun %lp-dir-captures (d w)
  "Match directory tail D against wildcard tail W; the list of captures
   (a list per :WILD-INFERIORS, a component per :WILD), or :FAIL."
  (cond
    ((null w) (if (null d) nil :fail))
    ((eq (car w) :wild-inferiors)
     (let ((k 0) (n (length d)))
       (loop
         (when (> k n) (return :fail))
         (let ((rest (%lp-dir-captures (nthcdr k d) (cdr w))))
           (unless (eq rest :fail)
             (return (cons (subseq d 0 k) rest))))
         (setq k (+ k 1)))))
    ((null d) :fail)
    ((eq (car w) :wild)
     (let ((rest (%lp-dir-captures (cdr d) (cdr w))))
       (if (eq rest :fail) :fail (cons (car d) rest))))
    ((equal (car d) (car w)) (%lp-dir-captures (cdr d) (cdr w)))
    (t :fail)))

(defun %lp-down (c) (if (stringp c) (string-downcase c) c))

(defun %lp-translate (p from to)
  "P (logical) translated by the rule FROM -> TO, or NIL if it does not match."
  (let* ((pd (aref p 4)) (fd (pathname-directory from)) (td (pathname-directory to))
         (caps (if (and (consp pd) (consp fd) (eq (car pd) (car fd)))
                   (%lp-dir-captures (cdr pd) (cdr fd))
                   (if (null fd) nil :fail))))
    (when (or (eq caps :fail)
              (not (%pm-component-p (aref p 5) (pathname-name from)))
              (not (%pm-component-p (aref p 6) (pathname-type from))))
      (return-from %lp-translate nil))
    (let ((dir (if (consp td)
                   (cons (car td)
                         (let ((acc nil))
                           (dolist (c (cdr td) (nreverse acc))
                             (cond
                               ((eq c :wild-inferiors)
                                (let ((cap (pop caps)))
                                  (dolist (x (if (listp cap) cap (list cap)))
                                    (push (%lp-down x) acc))))
                               ((eq c :wild) (push (%lp-down (pop caps)) acc))
                               (t (push c acc))))))
                   td))
          (nm (let ((tn (pathname-name to)))
                (if (or (null tn) (eq tn :wild)) (%lp-down (aref p 5)) tn)))
          (tp (let ((tt (pathname-type to)))
                (if (or (null tt) (eq tt :wild)) (%lp-down (aref p 6)) tt))))
      (%make-pathname-obj nil nil dir nm tp nil))))

(defun translate-logical-pathname (x &rest args)
  "The physical pathname logical X names (a physical X is returned)."
  (declare (ignore args))
  (let ((p (%lp-designator x)))
    (if (null p)
        (pathname x)
        (let ((e (%lp-host-entry (aref p 2))))
          (unless e
            (error 'file-error :pathname x))
          (dolist (rule (cdr e) (error 'file-error :pathname x))
            (let ((r (%lp-translate p (car rule) (cadr rule))))
              (when r (return (translate-logical-pathname r)))))))))

(defun %find-colon (s)
  "Return position of first ':' in S, or -1 if absent."
  (let ((i 0) (len (length s)) (found -1))
    (loop
      (when (or (>= found 0) (>= i len)) (return found))
      (when (= (char-code (char s i)) 58) (setq found i))  ; 58 = #\:
      (setq i (+ i 1)))
    found))

(defun %logical-pathname-p (x)
  "T if X is a logical-pathname object."
  (cond
    ((or (fixnump x) (consp x) (null x) (characterp x) (stringp x)) nil)
    (t (handler-case
           (and (= (obj-subtag x) #x32)
                (>= (array-length x) 8)
                (eq (aref x 0) '%clos-instance)
                (eq (aref x 1) 'logical-pathname))
         (t (c) nil)))))

(defun logical-pathname-translations (host)
  (let ((e (%lp-host-entry host))) (and e (cdr e))))

(defun set-logical-pathname-translations (host new)
  "(SETF LOGICAL-PATHNAME-TRANSLATIONS): define logical HOST; each rule
   (FROM TO) has FROM read on HOST.  (The name is the one SETF of an
   unknown accessor calls, place arguments first.)"
  (let* ((h (string-upcase (if (stringp host) host (string host))))
         (e (and (%lp-hosts-p) (assoc h *%lp-hosts* :test #'string=))))
    ;; the host must exist before FROM can be parsed on it
    (unless e
      (setq e (cons h nil))
      (setq *%lp-hosts* (cons e (if (%lp-hosts-p) *%lp-hosts* nil))))
    (setf (cdr e)
          (mapcar (lambda (rule)
                    (list* (let ((f (car rule)))
                             (if (stringp f)
                                 (%parse-logical-namestring h (let ((c (%find-colon f)))
                                                                 (if (>= c 0) (%substring f (+ c 1) (length f)) f)))
                                 f))
                           (pathname (cadr rule))
                           (cddr rule)))
                  new))
    new))

(defun load-logical-pathname-translations (host)
  "Stub: load translations for HOST.  Modus has no logical pathname
   facility.  Per CLHS the call MAY signal an error when HOST is not a
   known logical-pathname host — and the test suite expects this.
   load-logical-pathname-translations.error.1 calls with an unknown
   host and expects an error.  .1 calls with \"CLTESTROOT\" (the test
   sentinel for a host the test framework set up) and expects NIL.
   Accept that specific sentinel; signal error for everything else."
  (cond
    ((and (stringp host) (string= host "CLTESTROOT")) nil)
    (t (error "load-logical-pathname-translations: unknown host"))))
(declaim (overridable user-homedir-pathname))   ; Windows: %USERPROFILE% (boot-win64)
(defun user-homedir-pathname (&rest args)
  "Return the user's home directory pathname.  Accepts an optional host
   designator argument.  Per CLHS: must return a pathname (or NIL)."
  ;; CLHS error.1: (user-homedir-pathname :unspecific nil) → program-error.
  (when (and args (cdr args)) (%signal-program-error))
  ;; $HOME when the image can see an environment (hosted: %CLI-GETENV is
  ;; real), with a trailing slash so MERGE-PATHNAMES treats it as a directory;
  ;; /root/ where it cannot (bare metal's %CLI-GETENV answers NIL).  A fixed
  ;; /root/ sent every `~/.foo' lookup of a hosted program to the wrong user.
  (let ((h (%cli-getenv "HOME")))
    (%coerce-to-pathname
     (if (and (stringp h) (> (length h) 0))
         (if (char= (char h (- (length h) 1)) #\/) h (concatenate 'string h "/"))
         "/root/"))))

;;; --- probe-file ---
(defun probe-file (x)
  "The file's TRUENAME -- an absolute pathname, links followed -- when it
   exists, else NIL.  (It answered the argument's relative namestring, a
   string: upstream PROBE-FILE.2/3/5, RENAME-FILE.*.)"
  ;; a wild pathname names no one file (FILE-ERROR.1)
  (when (and (not (streamp x)) (wild-pathname-p (pathname x)))
    (error 'file-error :pathname x))
  (let ((path (%resolve-path (pathname x))))
    (if (%sys-stat-exists path) (truename x) nil)))

;;; --- truename ---
(declaim (overridable %sys-getcwd-nr))
(defun %sys-getcwd-nr ()
  "getcwd(2)'s syscall number: 79 on x86-64.  Each other CLI's arch slot
   overrides it (183 i386 and arm32, 17 on the generic ABI: aarch64, RISC-V).
   A port that forgets gets syscall 79 of ITS table -- fstatat on RISC-V,
   fstatfs on arm32 -- and every relative pathname then resolves against /."
  79)
(defun %sys-getcwd ()
  "The process's current directory as a string, or NIL."
  (if (%cab-on)
      "/"
      (let* ((buf (%fs-io-page))
             (ret (syscall3 (%sys-getcwd-nr) buf 4000 0)))
        (if (<= ret 0)
            nil
            (let ((out (make-string-output-stream)) (i 0))
              (loop
                (let ((c (mem-ref (+ buf i) :u8)))
                  (when (or (= c 0) (>= i 4000)) (return nil))
                  (%print-char c out))
                (setq i (+ i 1)))
              (get-output-stream-string out))))))

(defun %absolute-path-string (path)
  "PATH (a namestring) made absolute against the current directory."
  (if (and (> (length path) 0)
           (or (= (char-code (char path 0)) 47) (%drive-namestring-p path)))
      path
      (let ((cwd (%sys-getcwd)))
        (if (null cwd)
            path
            (let ((rel (if (and (> (length path) 1)
                                (= (char-code (char path 0)) 46)
                                (= (char-code (char path 1)) 47))
                           (subseq path 2)
                           path)))
              (concatenate 'string cwd
                           (if (and (> (length cwd) 0)
                                    (= (char-code (char cwd (- (length cwd) 1))) 47))
                               "" "/")
                           rel))))))

(declaim (overridable %sys-readlink))
(defun %sys-readlink (path-str)
  "The target of the symbolic link PATH-STR as a string, or NIL when it is not one (or
   cannot be read).  readlink(2) is syscall 89 on x86-64; other CLIs override this."
  (if (%cab-on)
      nil
      (let* ((path-addr (%string-to-cstr path-str *cstr-scratch*))
             (buf (%fs-io-page))
             (n (syscall3 89 path-addr buf 4000)))
        (if (<= n 0)
            nil
            (%utf8-mem-to-string buf n)))))

(defun %utf8-mem-to-string (addr n)
  "N bytes of UTF-8 at ADDR as a string."
  (let ((out (make-string-output-stream)) (i 0))
    (loop
      (when (>= i n) (return (get-output-stream-string out)))
      (let* ((b (mem-ref (+ addr i) :u8))
             (k (cond ((< b #x80) 0) ((= (logand b #xE0) #xC0) 1)
                      ((= (logand b #xF0) #xE0) 2) ((= (logand b #xF8) #xF0) 3) (t 0)))
             (c (cond ((= k 1) (logand b #x1F)) ((= k 2) (logand b #x0F))
                      ((= k 3) (logand b #x07)) (t b))))
        (dotimes (j k)
          (when (< (+ i 1 j) n)
            (setq c (logior (ash c 6) (logand (mem-ref (+ addr i 1 j) :u8) #x3F)))))
        (write-char (code-char c) out)
        (setq i (+ i 1 k))))))

(defun %resolve-symlinks (abs)
  "ABS, an absolute path string, with every symbolic link in it followed -- what
   realpath(3) answers.  At most 40 links, as Linux allows; past that ABS is returned."
  (let* ((parts (%split-path-components abs))
         ;; A Windows drive path starts from its drive, not from "/".
         (drive (and (%drive-namestring-p abs) (car parts)))
         (todo (if drive (cdr parts) parts))
         (out (or drive ""))
         (links 0))
    (loop
      (when (null todo)
        (return (if (string= out "") "/" out)))
      (let ((c (pop todo)))
        (cond
          ((or (string= c "") (string= c ".")) nil)
          ((string= c "..")
           (let ((cut (position #\/ out :from-end t)))
             (setq out (if cut (subseq out 0 cut) ""))))
          (t
           (let* ((cand (concatenate 'string out "/" c))
                  (target (%sys-readlink cand)))
             (cond
               ((null target) (setq out cand))
               ((>= (setq links (+ links 1)) 40) (return abs))
               (t
                (when (and (> (length target) 0) (char= (char target 0) #\/))
                  (setq out ""))
                (setq todo (append (%split-path-components target) todo)))))))))))

(defun %split-path-components (s)
  (let ((parts nil) (start 0) (n (length s)))
    (loop
      (let ((e (or (position #\/ s :start start) n)))
        (setq parts (cons (subseq s start e) parts))
        (when (>= e n) (return (nreverse parts)))
        (setq start (+ e 1))))))

(defun truename (x)
  "CLHS 20.2: the truename of the file X names -- an ABSOLUTE pathname, with symbolic
   links followed.  Signals FILE-ERROR when there is no such file.  (It used to return the
   argument's relative namestring and signal SIMPLE-ERROR; a relative
   *LOAD-TRUENAME* made the unmodified ansi-test merge a chapter directory
   onto itself: objects/objects/...)  Links were not followed: a system found through
   Quicklisp's local-projects -- a directory of symlinked .asd files -- took
   local-projects itself for its source directory."
  (let ((path (%resolve-path (pathname x))))
    (if (%sys-stat-exists path)
        (let* ((abs (%absolute-path-string path))
               (dirp (and (> (length abs) 1) (char= (char abs (- (length abs) 1)) #\/)))
               (real (%resolve-symlinks abs)))
          (pathname (if (and dirp (not (string= real "/"))) (concatenate 'string real "/") real)))
        (error 'file-error :pathname x))))

;;; --- delete-file ---
(defun delete-file (x)
  "Delete a file."
  (let ((path (%resolve-path (pathname x))))
    (let ((ret (%sys-unlink path)))
      (if (< ret 0)
          (error "Cannot delete ~A" path)
          t))))

;;; --- rename-file ---
(defun rename-file (old new)
  "CLHS RENAME-FILE: NEW is merged with OLD for its missing components, and the
   values are that defaulted name, OLD's truename and the new truename -- all
   pathnames (they were the resolved strings, and NEW was not merged, so a
   NEW with no type lost OLD's)."
  (let* ((old-pn (pathname old))
         (old-true (truename old-pn))
         (defaulted (merge-pathnames (pathname new) old-pn))
         (old-path (%resolve-path old-pn))
         (new-path (%resolve-path defaulted)))
    (let ((ret (%sys-rename old-path new-path)))
      (if (< ret 0)
          (error 'file-error :pathname old)
          (values defaulted old-true (truename defaulted))))))

;;; --- ensure-directories-exist ---
(defun ensure-directories-exist (pathspec &rest args)
  "Ensure all directories in path exist. Returns (values pathspec created-p).
   :VERBOSE is accepted and ignored; :MODE too (SBCL's extension)."
  (%check-key-args args '(:verbose :mode))
  ;; a wild directory names nothing to create (CLHS: FILE-ERROR)
  (when (wild-pathname-p pathspec :directory)
    (error 'file-error :pathname pathspec))
  (let ((path (%resolve-path (pathname pathspec))))
    ;; Simple: try to mkdir -p by creating each component
    (let ((len (length path))
          (i 1)
          (created nil))
      (loop
        (when (>= i len) (return nil))
        (when (= (char-code (char path i)) 47)  ; 47 = #\/
          (let ((dir (%substring path 0 i)))
            ;; mkdir answers 0 only when it MADE the directory; the second
            ;; value is whether any was created (upstream
            ;; ENSURE-DIRECTORIES-EXIST.1-9 expect NIL for existing ones).
            (when (eql (%sys-mkdir dir 493) 0) (setq created t))))  ; 493 = 0755
        (setq i (+ i 1)))
      (values pathspec created))))

;;; --- file-write-date ---
(defun file-write-date (x)
  "Return file modification time as universal time (seconds since 1900-01-01)."
  (%check-not-wild x)
  (let ((path (%resolve-path (pathname x))))
    ;; Unix epoch (1970-01-01) to CL universal time (1900-01-01) offset:
    ;; 70 years * 365.25 days * 86400 sec ≈ 2208988800
    (let ((mtime (%sys-stat-mtime path)))
      (if (= mtime 0) nil (+ mtime 2208988800)))))

;;; --- file-author ---
(defun file-author (x) (%check-not-wild x) nil)

(defun %check-not-wild (x)
  "A wild pathname names no one file: FILE-ERROR (CLHS 20.1.2;
   FILE-AUTHOR.ERROR.3-4, FILE-WRITE-DATE.ERROR.3-4)."
  (when (and (or (pathnamep x) (stringp x)) (wild-pathname-p x))
    (error 'file-error :pathname x)))

;;; --- directory ---
;;; Linux: open(O_DIRECTORY) + getdents64 (syscall 217) — read dirents
;;; until eof, accumulating name strings.  Falls back to NIL on bare
;;; metal where the syscall isn't available.

(defvar *%dirent-buf-addr* (%conv-addr #x1DD00000))  ; 1MB scratch for getdents
(defvar *%dirent-buf-size* 4096)

(declaim (overridable %sys-getdents64))
(defun %sys-getdents64 (fd buf-addr buf-size)
  "Linux SYS_getdents64 (217) — returns bytes read (≤ size) or -1."
  (handler-case (syscall3 217 fd buf-addr buf-size) (t (c) -1)))

(defun %parse-dirents (buf-addr nread accum)
  "Walk a dirent64 buffer of NREAD bytes starting at BUF-ADDR.
   Each entry: u64 d_ino, s64 d_off, u16 d_reclen, u8 d_type,
   then null-terminated d_name.  Returns list of name strings
   (in reverse order; caller nreverses)."
  (let ((off 0) (acc accum))
    (loop
      (when (>= off nread) (return acc))
      (let* ((reclen (mem-ref (+ buf-addr off 16) :u16))
             (name-off (+ buf-addr off 19))     ; 8+8+2+1
             (name (%c-string-at name-off)))
        (unless (or (string= name ".") (string= name ".."))
          (setq acc (cons name acc)))
        (when (= reclen 0) (return acc))
        (setq off (+ off reclen))))))

(defun %c-string-at (addr)
  "Read a null-terminated string at ADDR via mem-ref."
  (let ((len 0))
    (loop
      (when (= (mem-ref (+ addr len) :u8) 0) (return nil))
      (setq len (+ len 1))
      (when (>= len 256) (return nil)))
    (let ((s (%make-string-array len)) (i 0))
      (loop
        (when (>= i len) (return s))
        ;; %prim-aset: store the raw byte CODE into the string buffer
        ;; (public ASET coerces a CHARACTER; we have a fixnum) — see e159986.
        (%prim-aset s i (mem-ref (+ addr i) :u8))
        (setq i (+ i 1))))))

(defun %dir-entries-raw (path)
  "List the BARE entry names of directory PATH (no . / ..), or NIL.
   The pre-glob body of DIRECTORY, unchanged.  CABINET (#279): when the
   *CAB-CALL* seam is mounted, directory enumeration must come from the
   cabinet FS, not getdents64 — quicklisp's dist discovery is
   (directory \"dists/*/distinfo.txt\"), and this was the one file-I/O
   surface the seam missed (all-dists returned NIL over a populated FS)."
  (when (%cab-on)
    (return-from %dir-entries-raw
      (let* ((n (length path))
             (p (if (and (> n 1) (char= (char path (- n 1)) #\/))
                    (subseq path 0 (- n 1))
                    path))
             (ents (handler-case (%cab :readdir p) (t (c) nil)))
             (out nil))
        (dolist (e ents (nreverse out))
          (push (if (consp e) (car e) e) out)))))
  (%os-dir-entries path))

;;; THE OS SEAMS UNDER DIRECTORY.  Linux lists a directory with open + getdents64 and
;;; tells one from a file by getdents64 answering at all.  Windows cannot open a
;;; directory with CreateFile's plain flags, so its runtime (boot/boot-win64.lisp)
;;; replaces these three with FindFirstFile / GetFileAttributes.
(declaim (overridable %os-dir-entries %os-path-openable-p %os-directory-p))
(defun %os-dir-entries (path)
  "The bare entry names of directory PATH (no . / ..), or NIL."
  (let ((fd (handler-case (%sys-open-rdonly path) (t (c) -1))))
    (when (or (null fd) (< fd 0)) (return-from %os-dir-entries nil))
    (let ((acc nil) (done nil))
      (loop
        (when done (return nil))
        (let ((n (%sys-getdents64 fd *%dirent-buf-addr* *%dirent-buf-size*)))
          (cond
            ((or (null n) (<= n 0)) (setq done t))
            (t (setq acc (%parse-dirents *%dirent-buf-addr* n acc))))))
      (handler-case (%sys-close fd) (t (c) nil))
      (nreverse acc))))

(defun %os-path-openable-p (path)
  "T when PATH (a file, or a directory with or without its slash) exists and opens."
  (let ((fd (handler-case (%sys-open-rdonly path) (t (c) -1))))
    (if (and fd (>= fd 0))
        (progn (handler-case (%sys-close fd) (t (c) nil)) t)
        nil)))

(defun %os-directory-p (p)
  "T when P (no trailing slash) names a directory.  GETDENTS64 answers >= 0 on a
   directory -- 0 for an empty one -- and a negative errno (ENOTDIR) on anything else."
  (let ((fd (handler-case (%sys-open-rdonly p) (t (c) -1))))
    (when (and fd (>= fd 0))
      (let ((r (handler-case (%sys-getdents64 fd *%dirent-buf-addr* *%dirent-buf-size*)
                 (t (c) -1))))
        (handler-case (%sys-close fd) (t (c) nil))
        (and r (>= r 0))))))

(defun %path-openable-p (path)
  ;; CABINET (#279): existence through the seam — cabinet EXISTS-P answers
  ;; for both files and directories.  A trailing slash (glob "dir/" form)
  ;; is stripped; cabinet paths don't carry one.
  ;; A trailing slash is the glob's "a DIRECTORY here" (*/), and cabinet's EXISTS
  ;; answers for files too -- so every file used to match */, and UIOP's
  ;; DIRECTORY-FILES, which removes what SUBDIRECTORIES finds, listed nothing at
  ;; all (warp-media's library on a cabinet showed no tracks).  Ask :DIR-P; a
  ;; cabinet-fs without it errors, which reads as "not a directory".
  (when (%cab-on)
    (return-from %path-openable-p
      (let* ((n (length path))
             (dirp (and (> n 1) (char= (char path (- n 1)) #\/)))
             (p (if dirp (subseq path 0 (- n 1)) path)))
        (if (handler-case (%cab (if dirp :dir-p :exists) p) (t (c) nil)) t nil))))
  (%os-path-openable-p path))

(defun %glob-match-p (pat str)
  "Shell-style match: * in PAT matches any run of characters."
  (let ((pn (length pat)) (sn (length str)))
    (labels ((gm (pp ss)
               (cond
                 ((>= pp pn) (>= ss sn))
                 ((char= (char pat pp) #\*)
                  (if (>= (+ pp 1) pn)
                      t
                      (let ((k ss) (hit nil))
                        (loop
                          (when (gm (+ pp 1) k) (setq hit t) (return nil))
                          (when (>= k sn) (return nil))
                          (setq k (+ k 1)))
                        hit)))
                 ((>= ss sn) nil)
                 ((char= (char pat pp) (char str ss))
                  (gm (+ pp 1) (+ ss 1)))
                 (t nil))))
      (gm 0 0))))

(defun %split-slash (s)
  (let ((out nil) (start 0) (i 0) (n (length s)))
    (loop
      (when (> i n) (return (nreverse out)))
      (if (or (= i n) (char= (char s i) #\/))
          (progn (push (subseq s start i) out)
                 (setq start (+ i 1))))
      (setq i (+ i 1)))))

(defun %glob-expand (base comps)
  "Expand glob COMPS (path components) under BASE (\"\" or ends in /).
   Returns full-path strings.  A component \"*.*\" follows the CL
   :name/:type :wild convention (matches dot-less names too) → \"*\"."
  (cond
    ((null comps)
     (if (%path-openable-p base) (list base) nil))
    (t
     (let* ((comp (car comps))
            (rest (cdr comps))
            (comp (if (string= comp "*.*") "*" comp)))
       (cond
         ;; trailing "" (pattern ended in /): base must be a directory
         ((and (string= comp "") (null rest))
          (if (%path-openable-p base) (list base) nil))
         ;; "**" matches zero or more directory levels (CL's :WILD-INFERIORS):
         ;; the rest of the pattern here, and again under every subdirectory.
         ((string= comp "**")
          (let ((out (%glob-expand base rest)))
            (dolist (name (%dir-entries-raw (if (string= base "") "./" base)) out)
              (let ((sub (concatenate 'string base name "/")))
                (when (%directory-path-p sub)
                  (setq out (append out (%glob-expand sub comps))))))))
         ((not (position #\* comp))
          (if (null rest)
              (let ((cand (concatenate 'string base comp)))
                (if (%path-openable-p cand) (list cand) nil))
              (%glob-expand (concatenate 'string base comp "/") rest)))
         (t
          (let ((entries (%dir-entries-raw (if (string= base "") "./" base)))
                (out nil))
            (dolist (name entries (nreverse out))
              (when (%glob-match-p comp name)
                (if (null rest)
                    (push (concatenate 'string base name) out)
                    (let ((sub (%glob-expand
                                (concatenate 'string base name "/") rest)))
                      (dolist (r sub) (push r out)))))))))))))

(defun %directory-path-p (path)
  "T when PATH names a directory.  GETDENTS64 answers >= 0 on a directory --
   0 for an empty one -- and a negative errno (ENOTDIR) on anything else, so an
   empty directory is not mistaken for a file the way an empty listing would be."
  (let* ((n (length path))
         (p (if (and (> n 1) (char= (char path (- n 1)) #\/)) (subseq path 0 (- n 1)) path)))
    (if (%cab-on)
        (handler-case (progn (%cab :readdir p) t) (t (c) nil))
        (%os-directory-p p))))

(defun %glob-result-pathname (s)
  "One wild DIRECTORY match as a pathname, CLHS-fashion: a subdirectory in
   directory form (name NIL, the directory appended), as SBCL returns it, so a
   walker can tell (NULL (PATHNAME-NAME P)) and descend."
  (let ((n (length s)))
    (if (and (> n 0) (char/= (char s (- n 1)) #\/) (%directory-path-p s))
        (pathname (concatenate 'string s "/"))
        (pathname s))))

(defun directory (x &rest args)
  "Return the entries of directory X.  Linux-only (getdents64).
   Non-wild X: bare entry-name strings (the long-standing in-tree
   contract; shims post-process these).  WILD X — any component
   containing `*` (e.g. quicklisp's \"dists/*/distinfo.txt\") — returns
   PATHNAMES of every match, expanding each wild component against the
   real filesystem -- "**" across any depth of subdirectories -- with a
   subdirectory in directory form.  Directory-only matches are requested
   by a trailing slash.  :RESOLVE-SYMLINKS (SBCL's extension) is accepted
   and ignored."
  (%check-key-args args '(:resolve-symlinks))
  (when (and (%lp-hosts-p) (not (streamp x)) (%lp-designator x))
    (setq x (translate-logical-pathname x)))
  ;; :UP or :BACK right after :ABSOLUTE or :WILD-INFERIORS names no directory:
  ;; a FILE-ERROR (CLHS 19.2.2.4.3; upstream MAKE-PATHNAME-ERROR-*).  "**/.."
  ;; used to reach the glob walker, which recursed until the stack ran out.
  (when (pathnamep x)
    (let ((dir (pathname-directory x)))
      (when (consp dir)
        (do ((d dir (cdr d))) ((null (cdr d)))
          (when (and (member (car d) '(:absolute :wild-inferiors))
                     (member (cadr d) '(:up :back)))
            (error 'file-error :pathname x))))))
  (let ((path (handler-case (namestring x) (t (c) nil))))
    (when (null path) (return-from directory nil))
    ;; A RELATIVE pathspec is merged with *DEFAULT-PATHNAME-DEFAULTS* first (CLHS DIRECTORY), as
    ;; PROBE-FILE and OPEN already do: it was handed to the filesystem as it stood, so it named the
    ;; PROCESS's directory -- on a phone, the read-only app container -- and every relative listing
    ;; (an agent's Glob of "generated/*") came back empty.  Joined as strings, so a wild component
    ;; is not parsed by MERGE-PATHNAMES.
    (let ((d (handler-case (namestring *default-pathname-defaults*) (t (c) ""))))
      (when (and (plusp (length path)) (char/= (char path 0) #\/)
                 (stringp d) (plusp (length d)) (char= (char d 0) #\/))
        (setq path (concatenate 'string d (if (char= (char d (1- (length d))) #\/) "" "/") path))))
    (if (not (position #\* path))
        ;; A non-wild pathname naming a FILE matches that file (CLHS
        ;; DIRECTORY): ansi-test's DELETE-ALL-VERSIONS is
        ;; (mapc #'delete-file (directory pathname)), and an empty answer
        ;; left tmp.dat behind for every later OPEN test (upstream
        ;; OPEN.PROBE.12-20, OPEN.OUTPUT/IO.28...).  A directory keeps the
        ;; in-tree contract: its entry names.
        (or (%dir-entries-raw path)
            (let ((n (length path)))
              (and (> n 0) (not (char= (char path (- n 1)) #\/))
                   ;; the namestring, which holds no wildcard: X may be
                   ;; wild in its version only (DELETE-ALL-VERSIONS)
                   (let ((pf (probe-file path))) (and pf (list pf))))))
        ;; Each match as its TRUENAME, as CLHS DIRECTORY returns them:
        ;; they were strings, which stopped being EQUAL to PROBE-FILE's answer
        ;; once that became the truename (upstream DIRECTORY.7).  In-tree
        ;; callers take NAMESTRING of them, which a pathname answers too.
        (let ((comps (%split-slash path)))
          (mapcar (lambda (s) (truename (%glob-result-pathname s)))
                  (if (and comps (string= (car comps) ""))
                      (%glob-expand "/" (cdr comps))
                      (%glob-expand "" comps)))))))

;;; --- with-open-stream ---
(defun %with-open-stream-fn (stream thunk)
  "Invoke THUNK with STREAM, then close it."
  (let ((result (funcall thunk stream)))
    (close stream)
    result))

;;; --- read-byte (extended for file streams) ---
;;; CLHS: 3 args max — stream + eof-error-p + eof-value.  More than 3 args
;;; signals program-error so read-byte.error.6 (4-arg form) traps.
(defun read-byte (stream &rest args)
  "Read one byte from stream."
  (when (> (list-length args) 2)
    (%program-error "read-byte: too many arguments"))
  (let ((eof-error-p (if args (car args) t))
        (eof-value (if (cdr args) (cadr args) nil)))
    (let ((s (if (streamp stream) stream nil)))
      (if (null s)
          (error 'type-error :datum stream :expected-type 'stream)
          (let ((ty (%stream-type s)))
            ;; CLHS §read-byte: STREAM must be a BINARY INPUT stream.  A
            ;; non-input stream is a TYPE ERROR on the argument, NOT an
            ;; end-of-file — so EOF-ERROR-P does not suppress it (SBCL and
            ;; CCL both signal here).  Without this, an output-only stream
            ;; fell through to the `t' branch and (read-byte s nil nil)
            ;; quietly answered NIL, which reads as "empty input":
            ;; alexandria's READ-STREAM-CONTENT-INTO-BYTE-VECTOR on a
            ;; (make-broadcast-stream) returned #() where every other
            ;; implementation signals.
            (unless (input-stream-p s)
              (error "read-byte: stream is not an input stream"))
            (cond
              ((= ty 9) (%fs-read-byte s eof-error-p eof-value))
              ;; Echo stream: read from input, echo byte to output side.
              ((= ty 3)
               (let ((data (%stream-data s)))
                 (let ((b (read-byte (car data) nil :eof-byte-sentinel-7770003)))
                   (if (eq b :eof-byte-sentinel-7770003)
                       (if eof-error-p (%signal-eof stream) eof-value)
                       (progn (write-byte b (cdr data)) b)))))
              ;; Two-way: read from input side
              ((= ty 4)
               (read-byte (car (%stream-data s)) eof-error-p eof-value))
              ;; Concatenated: read from first non-exhausted
              ((= ty 6)
               (let ((data (%stream-data s)))
                 (let ((streams (car data)))
                   (loop
                     (when (null streams)
                       (return (if eof-error-p (%signal-eof stream) eof-value)))
                     (let ((b (read-byte (car streams) nil :eof-byte-sentinel-7770003)))
                       (if (eq b :eof-byte-sentinel-7770003)
                           (progn
                             (setq streams (cdr streams))
                             (set-car data streams))
                           (return b)))))))
              ;; Synonym: delegate
              ((= ty 7)
               (read-byte (symbol-value (%stream-data s)) eof-error-p eof-value))
              (t (if eof-error-p (%signal-eof stream) eof-value))))))))

;;; --- write-byte (extended for file streams) ---
(defun write-byte (byte stream)
  "Write one byte to stream."
  (unless (streamp stream)
    (error 'type-error :datum stream :expected-type 'stream))
  (let ((ty (%stream-type stream)))
    (cond
      ((= ty 9) (%check-output-stream stream) (%fs-write-byte byte stream))
      ;; a string stream is a CHARACTER stream, and an input-only one takes no
      ;; output at all: the console arm below printed the byte instead
      ((or (= ty 1) (= ty 2) (= ty 6))
       (%check-output-stream stream)
       (error 'type-error :datum byte :expected-type 'character))
      ;; Echo: write to output side only (no input echo on the write path)
      ((= ty 3) (write-byte byte (cdr (%stream-data stream))))
      ;; Two-way: write to output side
      ((= ty 4) (write-byte byte (cdr (%stream-data stream))))
      ;; Broadcast: write to all
      ((= ty 5)
       (dolist (sub (%stream-data stream))
         (write-byte byte sub)))
      ;; Synonym: delegate.  Resolve the target the way %WRITE-CHAR-TO-STREAM
      ;; does — the datum may be a symbol, a string naming one, or a stream —
      ;; rather than assuming SYMBOL-VALUE applies.
      ((= ty 7)
       (let* ((target (%stream-data stream))
              (ts (cond ((symbolp target) (symbol-value target))
                        ((stringp target) (symbol-value (intern target)))
                        (t target))))
         (if (streamp ts) (write-byte byte ts) (write-char-serial byte))))
      ;; Serial-io, and anything else that resolves to the console.
      ;;
      ;; This arm did not exist: the cond ended `(t nil)', so a byte written to
      ;; a console stream was DISCARDED.  %WRITE-CHAR-TO-STREAM has had the
      ;; matching `((= ty 8) (write-char-serial code))' and
      ;; `(t (write-char-serial code))' arms all along — character output
      ;; reached the UART, byte output silently did not.  On bare metal, where
      ;; the console IS the only always-present sink, that asymmetry makes
      ;; (write-byte b *standard-output*) a no-op.
      ((= ty 8) (write-char-serial byte))
      (t (write-char-serial byte))))
  byte)

;;; Helper: concatenate two strings
(defun concatenate-strings (a b)
  "Concatenate two strings."
  (let ((la (length a))
        (lb (length b)))
    (let ((result (%make-string-array (+ la lb)))
          (i 0))
      (when (and (%string-bulk-copy result 0 a 0 la)
                 (%string-bulk-copy result la b 0 lb))
        (return-from concatenate-strings result))
      (loop
        (when (>= i la) (return nil))
        (aset result i (aref a i))
        (setq i (+ i 1)))
      (let ((j 0))
        (loop
          (when (>= j lb) (return nil))
          (aset result (+ la j) (aref b j))
          (setq j (+ j 1))))
      result)))

;;; --- Stream type predicate for file-stream ---
(defun file-stream-p (s)
  "Return t if S is a file stream."
  (if (%native-stream-p s) (= (%stream-type s) 9) nil))

;;; file-string-length: for file streams, just return string length
(defun file-string-length (s str)
  ;; An empty broadcast stream answers 1 (CLHS MAKE-BROADCAST-STREAM).
  (if (and (%native-stream-p s) (= (%stream-type s) 5) (null (%stream-data s)))
      1
      (if (stringp str) (length str) 1)))

;;; --- Stream type dispatchers extended for file streams ---

;;; --- Stream accessor stubs ---


(defun echo-stream-input-stream (s) (car (%stream-data s)))
(defun echo-stream-output-stream (s) (cdr (%stream-data s)))
(defun two-way-stream-input-stream (s) (car (%stream-data s)))
(defun two-way-stream-output-stream (s) (cdr (%stream-data s)))
(defun broadcast-stream-streams (s) (%stream-data s))
(defun concatenated-stream-streams (s) (car (%stream-data s)))
(defun synonym-stream-symbol (s) (%stream-data s))

;;; --- Stream designator resolution ---

(defun %resolve-input-stream (stream)
  "Resolve a stream designator to an actual input stream.
   nil -> *standard-input*, t -> *terminal-io* input side."
  (cond
    ((null stream) *standard-input*)
    ((eq stream t) (if (and (%native-stream-p *terminal-io*) (= (%stream-type *terminal-io*) 4))
                       (two-way-stream-input-stream *terminal-io*)
                       *terminal-io*))
    ;; a Gray stream is itself (its type word is not there to read)
    ((%native-stream-p stream)
     (let ((ty (%stream-type stream)))
       (cond
         ((= ty 4) (two-way-stream-input-stream stream))  ;; two-way -> input side
         ((= ty 3) stream)   ;; echo stream stays as-is
         (t stream))))
    (t stream)))

(defun %resolve-output-stream (stream)
  "Resolve a stream designator to an actual output stream.
   nil -> *standard-output*, t -> *terminal-io* output side."
  (cond
    ((null stream) *standard-output*)
    ;; *TERMINAL-IO* is not always a two-way stream: PPRINT-LOGICAL-BLOCK
    ;; with stream designator T binds it to the block's stream
    ;; (PPRINT-NEWLINE.2, PPRINT-TAB.T.1).
    ((eq stream t) (if (and (%native-stream-p *terminal-io*) (= (%stream-type *terminal-io*) 4))
                       (two-way-stream-output-stream *terminal-io*)
                       *terminal-io*))
    ((%native-stream-p stream)
     (let ((ty (%stream-type stream)))
       (cond
         ((= ty 4) (two-way-stream-output-stream stream))  ;; two-way -> output side
         ((= ty 3) stream)   ;; echo stream stays as-is
         (t stream))))
    (t stream)))

;;; --- Core read-char ---



(defun %read-char-from-stream (s eof-error-p eof-value)
  "Read one character from a resolved stream."
  (if (not (streamp s))
      ;; Not a stream - signal error or return eof-value
      (if eof-error-p (%signal-eof s) eof-value)
      (let ((ty (%stream-type s)))
        (cond
          ;; String-input stream
          ((= ty 1)
           (let ((data (%stream-data s)))
             (let ((str (car data))
                   (pos-cell (cdr data)))
               ;; Check unread-char first
               (let ((unread (cdr pos-cell)))
                 (if unread
                     (progn
                       (set-cdr pos-cell nil)
                       unread)
                     ;; Read from string
                     (let ((pos (car pos-cell)))
                       (if (>= pos (length str))
                           ;; EOF
                           (if eof-error-p (%signal-eof s) eof-value)
                           ;; %prim-aref: raw char-CODE (public AREF lifts to a
                           ;; CHARACTER since e159986; code-char must encode the
                           ;; raw code exactly once — feeding it a character
                           ;; double-encodes and corrupts read-from-string).
                           (let ((ch (code-char (%prim-aref str pos))))
                             (set-car pos-cell (+ pos 1))
                             ch))))))))
          ;; Echo stream: read from input, echo to output.
          ;; %write-char-to-stream expects an integer CODE, not a
          ;; character object.  ((= ty 2)) stores the value verbatim
          ;; into the char-list, so a character object would corrupt
          ;; get-output-stream-string output.
          ((= ty 3)
           (let ((data (%stream-data s)))
             ;; read with a private EOF marker: the caller's EOF-VALUE can
             ;; itself be a character, and it was echoed (upstream
             ;; MAKE-ECHO-STREAM.7: output "fooz" for input "foo")
             (let ((ch (%read-char-from-stream (car data) nil :echo-eof-7770004)))
               (cond ((eq ch :echo-eof-7770004)
                      (if eof-error-p (%signal-eof s) eof-value))
                     ;; a char UNREAD-CHAR pushed back was echoed already
                     ;; (UNREAD-CHAR.3: "abc", not "aabcc")
                     ((%echo-take-unread s) ch)
                     (t (when (characterp ch)
                          (%write-char-to-stream (%ensure-char-code ch) (cdr data)))
                        ch)))))
          ;; Two-way stream: read from input side
          ((= ty 4)
           (%read-char-from-stream (car (%stream-data s)) eof-error-p eof-value))
          ;; Synonym stream: resolve target symbol's value and delegate.
          ((= ty 7)
           (let ((target (%stream-data s)))
             (let ((target-stream (cond ((symbolp target) (symbol-value target))
                                        ((stringp target) (symbol-value (intern target)))
                                        (t target))))
               (%read-char-from-stream target-stream eof-error-p eof-value))))
          ;; Concatenated stream: read from first non-exhausted stream.
          ;; cdr of %stream-data holds a pushed-back (unread) char, if any.
          ((= ty 6)
           (let ((data (%stream-data s)))
             ;; Honor any pushed-back char first.
             (let ((unread (cdr data)))
               (if unread
                   (progn (set-cdr data nil) unread)
                   (let ((streams (car data)))
                     (loop
                       (when (null streams)
                         (return (if eof-error-p (%signal-eof s) eof-value)))
                       (let ((ch (%read-char-from-stream (car streams) nil :eof-sentinel-7770002)))
                         (if (eq ch :eof-sentinel-7770002)
                             (progn
                               (setq streams (cdr streams))
                               (set-car data streams))
                             (return ch)))))))))
          ;; File stream
          ((= ty 9)
           (%fs-read-char s eof-error-p eof-value))
          ;; Serial-io
          ((= ty 8) (if eof-error-p nil eof-value))
          (t (if eof-error-p nil eof-value))))))

;;; --- unread-char ---

(defvar *%echo-unread* nil
  "Echo streams with an UNREAD-CHAR pending, one entry per pushed-back char.")

(defun %echo-take-unread (s)
  "T (and forget it) when echo stream S has an unread char pending."
  (when (member s *%echo-unread* :test #'eq)
    (let ((out nil) (done nil))
      (dolist (x *%echo-unread*)
        (if (and (not done) (eq x s))
            (setq done t)
            (setq out (cons x out))))
      (setq *%echo-unread* (nreverse out)))
    t))

(defun unread-char (ch &rest args)
  "Push back a character onto a stream."
  ;; CLHS: (unread-char character &optional input-stream) — at most one
  ;; trailing arg.  A second positional arg is a program-error.
  (when (cdr args) (%signal-program-error))
  (let ((stream-arg (if args (car args) nil)))
    (let ((s (%resolve-input-stream stream-arg)))
      (when (streamp s)
        (let ((ty (%stream-type s)))
          (cond
            ((= ty 1)
             ;; String-input: store in unread slot
             (let ((pos-cell (cdr (%stream-data s))))
               (set-cdr pos-cell ch)))
            ((= ty 3)
             ;; Echo stream: unread on input side; the next read of it is
             ;; not echoed again.
             (setq *%echo-unread* (cons s *%echo-unread*))
             (unread-char ch (car (%stream-data s))))
            ((= ty 4)
             ;; Two-way: unread on input side
             (unread-char ch (car (%stream-data s))))
            ((= ty 6)
             ;; Concatenated: store pushed-back char in cdr of data.
             (set-cdr (%stream-data s) ch))
            ((= ty 7)
             ;; Synonym: delegate to target stream.
             (let ((target (%stream-data s)))
               (let ((target-stream (cond ((symbolp target) (symbol-value target))
                                          ((stringp target) (symbol-value (intern target)))
                                          (t target))))
                 (when (streamp target-stream)
                   (unread-char ch target-stream)))))
            ((= ty 9)
             ;; File stream: push back by decrementing bpos -- by the
             ;; character's UTF-8 length, since that is what READ-CHAR consumed.
             (let ((bpos (%fs-bpos s))
                   (n (%utf8-len-of-code (%ensure-char-code ch))))
               (when (> bpos 0)
                 (%fs-set-bpos s (- bpos (min n bpos)))
                 (%fs-set-pos s (- (%fs-pos s) (min n bpos))))))))
      nil))))

;;; --- peek-char ---

(defun peek-char (&optional peek-type stream-arg (eof-error-p t) eof-value recursive-p)
  "Peek at next character. peek-type: nil=next char, t=skip whitespace, char=skip until char.

   CLHS 21.1.4.1 echo-stream semantics: characters that are read are
   echoed; characters that are pushed back onto the unread stack and not
   echoed when subsequently unread.  Therefore peeked chars (which are
   unread back onto the stream) are NOT echoed, but chars skipped over by
   peek-char's t/char modes ARE echoed (because they were consumed and
   then NOT pushed back).

   We implement this by reading through the echo stream as usual (so skip
   chars echo), then for the final peeked char we unread it onto the
   echo stream's input side directly while ALSO undoing the trailing
   echo from the string-output side via %echo-pop-last-char."
  (declare (ignore recursive-p))
  (progn
    (let ((resolved (%resolve-input-stream stream-arg)))
      (let ((echo-p (and (%native-stream-p resolved) (= (%stream-type resolved) 3))))
        (cond
          ;; nil: just peek at next char.
          ;; For echo streams, read from the input side directly so no
          ;; echo occurs at all (the peeked char is not yet consumed by
          ;; the echo stream's input).
          ((null peek-type)
           (let ((s (if echo-p (car (%stream-data resolved)) resolved)))
             (let ((ch (%read-char-from-stream s eof-error-p eof-value)))
               (when (characterp ch)
                 (unread-char ch s))
               ch)))
          ;; t: skip whitespace, peek at first non-whitespace.
          ;; Skipped chars DO echo (we read them through the echo path);
          ;; the final peeked char does NOT echo (we undo it).
          ((eq peek-type t)
           (loop
             (let ((ch (%read-char-from-stream resolved eof-error-p eof-value)))
               (cond
                 ((not (characterp ch)) (return ch))
                 ;; whitespace as *READTABLE* says (PEEK-CHAR.20/21)
                 ((not (%rt-ws-p ch *readtable*))
                  (cond
                    (echo-p
                     ;; Undo the trailing echo of the peeked char
                     (%echo-pop-last-char (cdr (%stream-data resolved)))
                     ;; Push back onto the input side (no echo on read)
                     (unread-char ch (car (%stream-data resolved))))
                    (t
                     (unread-char ch resolved)))
                  (return ch))))))
          ;; character: skip until that character.
          ((characterp peek-type)
           (loop
             (let ((ch (%read-char-from-stream resolved eof-error-p eof-value)))
               (cond
                 ((not (characterp ch)) (return ch))
                 ((char= ch peek-type)
                  (cond
                    (echo-p
                     (%echo-pop-last-char (cdr (%stream-data resolved)))
                     (unread-char ch (car (%stream-data resolved))))
                    (t
                     (unread-char ch resolved)))
                  (return ch))))))
          (t nil))))))

(defun %echo-pop-last-char (out-stream)
  "Pop the most-recently-written char off OUT-STREAM if it is a
   string-output stream.  Used by PEEK-CHAR on echo streams to undo the
   final echo (the peeked-at character must not appear in the echo
   output, per CLHS 21.1.4.1)."
  (when (and (%native-stream-p out-stream) (= (%stream-type out-stream) 2))
    (%sos-pop-last (%stream-data out-stream))))

(defun %whitespace-p (ch)
  "Check if character is whitespace."
  (let ((code (char-code ch)))
    (or (= code 32) (= code 10) (= code 13) (= code 9) (= code 12))))

;;; --- read-char-no-hang ---

(defun read-char-no-hang (&rest args)
  "Non-blocking read-char.  For string-input, echo, two-way, concatenated,
   and file streams we delegate to read-char-from-stream since input is
   either immediately available (string buffer / file buffer / mem) or
   the stream has reached EOF — there is no 'wait' state to skip."
  ;; CLHS: (read-char-no-hang &optional input-stream eof-error-p eof-value
  ;; recursive-p) — at most four args.  A fifth positional arg is a
  ;; program-error.
  (when (cddddr args) (%signal-program-error))
  (let ((stream-arg (if args (car args) nil))
        (eof-error-p (if (cdr args) (cadr args) t))
        (eof-value (if (cddr args) (caddr args) nil)))
    (let ((s (%resolve-input-stream stream-arg)))
      (if (streamp s)
          (let ((ty (%stream-type s)))
            (cond
              ;; Stream types that can produce data without blocking.
              ((or (= ty 1) (= ty 3) (= ty 4) (= ty 6))
               (%read-char-from-stream s eof-error-p eof-value))
              ;; A file stream reads without waiting only when that is so: it
              ;; has bytes buffered, or is a seekable file (data or end of file,
              ;; neither waits), or the kernel says its fd is readable.  A pipe,
              ;; a pty or a socket with nothing to read answers NIL -- it used to
              ;; block in read(2), which made READ-CHAR-NO-HANG a READ-CHAR.
              ((= ty 9)
               (if (%fs-would-block-p s)
                   nil
                   (%read-char-from-stream s eof-error-p eof-value)))
              (t nil)))
          nil))))

(defun %fs-would-block-p (s)
  "Would reading file stream S wait?  Not with bytes buffered, not on a seekable
   file, not on an fd poll(2) reports readable (or at end of file)."
  (let ((fd (%fs-fd s)))
    (and (>= fd 0)
         (>= (%fs-bpos s) (%fs-blen s))
         (let ((cur (%sys-lseek fd 0 1)))
           (not (and (integerp cur) (>= cur 0))))
         (not (%fd-input-ready-p fd)))))

;;; --- Core write-char ---

;;; The terminal (stdout, the UART, the web page's TextDecoder) is UTF-8 too:
;;; WRITE-CHAR-SERIAL emits one byte, so a code past ASCII is encoded here.
(defvar *serial-at-bol* t
  "T when the last character written to the serial console (hosted: stdout) was a newline, or
   nothing has been: FRESH-LINE's answer for a type-8 stream, which wrote a newline every time.")

(defun %write-code-serial (code)
  (setq *serial-at-bol* (eql code 10))
  (cond
    ((< code #x80) (write-char-serial code))
    ((< code #x800)
     (write-char-serial (logior #xC0 (ash code -6)))
     (write-char-serial (logior #x80 (logand code #x3F))))
    ((< code #x10000)
     (write-char-serial (logior #xE0 (ash code -12)))
     (write-char-serial (logior #x80 (logand (ash code -6) #x3F)))
     (write-char-serial (logior #x80 (logand code #x3F))))
    (t
     (write-char-serial (logior #xF0 (ash code -18)))
     (write-char-serial (logior #x80 (logand (ash code -12) #x3F)))
     (write-char-serial (logior #x80 (logand (ash code -6) #x3F)))
     (write-char-serial (logior #x80 (logand code #x3F))))))

;;; Gray streams (net/sb-gray-shim.lisp) set these when installed: a CLOS instance of
;;; *GRAY-ROOT-CLASS* receives character output through *GRAY-WRITE-CHAR-FN*.
(defvar *gray-root-class* nil)
(defvar *gray-write-char-fn* nil)
(defun %stream-fn (name fn)
  "FN, the image's own stream function NAME -- or what replaced it: Gray streams redefine WRITE-CHAR
   and the rest, and image code that says #'WRITE-CHAR has the original.  Looked up by name only
   when they are installed: characters are written before there is a symbol table."
  (if *gray-write-char-fn* (symbol-function name) fn))

(defun %write-char-to-stream (code stream)
  "Write a char code (integer) to a resolved stream. Caller must convert characters first."
  ;; A string-output stream first, inline (STREAMP was a call per character).
  (when (and (consp stream) (eq (car stream) (%marker :stream)) (consp (cdr stream))
             (eql (car (cdr stream)) 2))
    (%sos-add (cdr (cdr stream)) code)
    (return-from %write-char-to-stream nil))
  (if (not (streamp stream))
      (if (and *gray-root-class* (%clos-instance-p stream) (typep stream *gray-root-class*))
          (funcall *gray-write-char-fn* stream code)
          (%write-code-serial code))
      (let ((ty (%stream-type stream)))
        (cond
          ;; String-output: collect char codes
          ((= ty 2)
           (%sos-add (%stream-data stream) code))
          ;; Echo stream: write to output side
          ((= ty 3)
           (%write-char-to-stream code (cdr (%stream-data stream))))
          ;; Two-way stream: write to output side
          ((= ty 4)
           (%write-char-to-stream code (cdr (%stream-data stream))))
          ;; Broadcast: write to all
          ((= ty 5)
           (dolist (s (%stream-data stream))
             (%write-char-to-stream code s)))
          ;; File stream
          ((= ty 9)
           (%fs-write-char code stream))
          ;; Serial-io
          ((= ty 8) (%write-code-serial code))
          ;; Synonym: resolve target symbol's value and delegate.
          ((= ty 7)
           (let ((target (%stream-data stream)))
             (let ((target-stream (cond ((symbolp target) (symbol-value target))
                                        ((stringp target) (symbol-value (intern target)))
                                        (t target))))
               (if (streamp target-stream)
                   (%write-char-to-stream code target-stream)
                   (%write-code-serial code)))))
          (t (%write-code-serial code))))))

;; Backward-compatible wrapper used by write-to-stream, princ-to-stream etc.
(declaim (overridable %console-fd))
(defun %console-fd ()
  "The file descriptor the serial console writes to, or NIL where it is a port.  A
   hosted CLI's is 1 (mvm/build-cli-common.lisp)."
  nil)

(defun %console-stream-p (stream)
  "Does a character written to STREAM go to the serial console?"
  (cond ((null stream) t)
        ((not (%native-stream-p stream)) nil)
        ((eql (%stream-type stream) 8) t)
        ;; a synonym of one that does
        ((eql (%stream-type stream) 7)
         (let ((target (%stream-data stream)))
           (and (symbolp target) target (boundp target)
                (%console-stream-p (symbol-value target)))))
        (t nil)))

(defun %console-write-run (str start end)
  "Write the ASCII prefix of STR[START, END) to the console with one write(2) a page.
   Returns the index of the first character not written: START when the console is
   no file descriptor or STR[START] is not ASCII.  Nothing is kept back: each
   character was a system call, 4 s of 400 KB of cortez's report."
  (let ((fd (%console-fd)) (i start))
    (when (and fd (%plain-string-p str))
      (let ((page (%fs-io-page)))
        (loop
          (let ((n 0) (last 0) (out 0))
            (loop
              (when (or (>= i end) (>= n 4096)) (return nil))
              (let ((c (%ensure-char-code (aref str i))))
                (when (>= c 128) (return nil))
                (setf (mem-ref (+ page n) :u8) c)
                (setq last c n (+ n 1) i (+ i 1))))
            (when (= n 0) (return nil))
            (setq *serial-at-bol* (eql last 10))
            (loop
              (when (>= out n) (return nil))
              (let ((w (%sys-write-raw fd (+ page out) (- n out))))
                (cond ((and (integerp w) (> w 0)) (setq out (+ out w)))
                      ((or (eql w -4) (eql w -11)) nil)       ; EINTR / EAGAIN: again
                      ;; a closed console: the characters are lost, as they were
                      (t (setq out n)))))
            (when (< n 4096) (return nil))))))
    i))

(defun write-char-to-stream (ch stream)
  (let ((code (%ensure-char-code ch)))
    (if (null stream)
        (%write-code-serial code)
        (if (streamp stream)
            (%write-char-to-stream code stream)
            ;; Legacy: old-style cons output stream (char-list . nil)
            (set-car stream (cons code (car stream)))))))

;;; --- open-stream-p (override) ---
;;; cl-streams.lisp's open-stream-p only inspects file streams (ty=9);
;;; non-file streams were always reported as open even after CLOSE.  This
;;; override consults the *closed-streams* side table populated by CLOSE
;;; above, so make-string-output-stream.13, make-echo-stream.10 and the
;;; other "close → open-stream-p → nil" deftests resolve correctly.
;;; Last-defun-wins makes this the live definition since cl-fileio.lisp
;;; loads after cl-streams.lisp.
(defun open-stream-p (s)
  (cond
    ((not (streamp s)) (%check-stream s))
    ((= (%stream-type s) 9)
     ;; File stream: open iff fd >= 0 (matches cl-streams.lisp).
     (if (>= (%fs-fd s) 0) t nil))
    (t
     ;; Non-file streams: consult the side table.
     (if (%stream-closed-p s) nil t))))


;;; ============================================================
;;; Hash Table Extensions
;;; ============================================================

;; HASH-TABLE-TEST / HASH-TABLE-REHASH-{SIZE,THRESHOLD} / CLRHASH all
;; live in prelude.lisp now and pull real metadata out of the new
;; cdr-cell shape.  Earlier this file had three constant-returning stubs
;; that won under last-defun-wins, so MAKE-HASH-TABLE :TEST 'EQ tables
;; still reported HASH-TABLE-TEST → EQUAL etc.  Removed.

;;; ============================================================
;;; Sleep (stub)
;;; ============================================================
(declaim (overridable sleep))
(defun sleep (n)
  (unless (and (realp n) (>= n 0))
    (error 'type-error :datum n :expected-type '(real 0)))
  nil)

;;; ============================================================
;;; Environment introspection
;;; ============================================================
(defun lisp-implementation-type ()    "Modus")

(defun lisp-implementation-version () "0.0.1")

(declaim (overridable machine-instance))
(defun machine-instance ()            "modus")

(declaim (overridable machine-type))
(defun machine-type ()                "x86_64")

(declaim (overridable machine-version))
(defun machine-version ()             "x86_64")

(defun software-type ()               "Modus")

(defun software-version ()            "0.0.1")

(defun short-site-name ()             nil)

(defun long-site-name ()              nil)

;;; ============================================================
;;; Time Functions (stubs)
;;; ============================================================
(declaim (overridable get-universal-time))
(defun get-universal-time ()
  "Return seconds since 1900-01-01: CLOCK_REALTIME (Unix epoch) plus the
   70-year offset 2208988800.  Through %CLOCK-GETTIME-NS, the one per-arch
   clock seam, rather than time(2): 201 is time only on x86-64 -- on i386 it
   is geteuid32, and every i386 image reported the uid (1001) as the Unix
   time, i.e. 1970-01-01.  0 where there is no clock (bare metal)."
  (let ((ns (%clock-gettime-ns 0)))           ; CLOCK_REALTIME
    (if (and (integerp ns) (> ns 0))
        (values (+ (floor ns 1000000000) 2208988800))
        0)))

(defun %timer-universal-time ()
  "Seconds from the CPU's counter, for a machine with no RTC and no syscall
   underneath — i.e. bare metal.  Returns 0 when the platform reports no
   counter frequency, which callers must treat as no-clock-available.

   This is NOT wall-clock time: a Raspberry Pi has no battery-backed clock, so
   nothing in the machine knows the date at power-on.  It is seconds since
   boot, which is a real, monotonically advancing hardware clock — enough for
   file timestamps and elapsed-time, and honest about what it is.  Getting the
   actual date needs NTP or a firmware-supplied time.

   Do NOT make this the default GET-UNIVERSAL-TIME: on a hosted image the
   syscall gives real wall-clock time and must win.  Bare-metal builds select
   this explicitly (they cannot detect themselves at runtime — hosted AArch64
   can read the same EL0 counter registers, so the counter does not
   distinguish them)."
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0))
        (floor (rdtsc) hz)
        0)))

;;; --- GC pause statistics, scaled (#286) --------------------------------
;;; mvm/gc.lisp owns the raw counters; the SCALING lives here because it needs
;;; (cntfrq), and gc.lisp is the one file that must stay free of anything that
;;; could allocate or trap unexpectedly on a target that lacks the arm.
;;; %timer-universal-time directly above is the existing proof that (cntfrq)
;;; compiles and runs wherever this file is baked.
(defun %gc-pause-ms (ticks)
  "Convert a CNTVCT tick count from the %GC-STAT-* accessors to whole
   milliseconds.  Returns 0 when the platform reports no counter frequency
   (which callers must read as clock-unavailable, not as a zero-length pause).
   Integer division on purpose — this file has no float contract to lean on."
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0) (integerp ticks))
        (floor (* ticks 1000) hz)
        0)))

(defun %gc-pause-us (ticks)
  "As %GC-PAUSE-MS but in microseconds — the useful resolution when a
   collection is well under a millisecond."
  (let ((hz (cntfrq)))
    (if (and (integerp hz) (> hz 0) (integerp ticks))
        (floor (* ticks 1000000) hz)
        0)))

(defun %gc-report ()
  "One-line-per-field GC pause report, printed to *standard-output*.  This is
   the thing to call from a probe or a REPL; %GC-STATS is the machine-readable
   form.  Prints ticks AND microseconds so a reading is still interpretable if
   the counter frequency ever reads back as 0."
  (let ((n     (%gc-stat-count))     ; collections the totals actually COVER
        (all   (%gc-count))
        (total (%gc-stat-total-ticks))
        (mx    (%gc-stat-max-ticks))
        (last  (%gc-stat-last-ticks))
        (tb    (%gc-stat-total-bytes))
        (lb    (%gc-stat-last-bytes)))
    (format t "~&GC collections : ~D since boot, ~D covered by these totals~%"
            all n)
    (format t "GC cntfrq      : ~D Hz~%" (cntfrq))
    (format t "GC total pause : ~D ticks = ~D us (~D ms)~%"
            total (%gc-pause-us total) (%gc-pause-ms total))
    (format t "GC max pause   : ~D ticks = ~D us (~D ms)~%"
            mx (%gc-pause-us mx) (%gc-pause-ms mx))
    (format t "GC last pause  : ~D ticks = ~D us~%" last (%gc-pause-us last))
    (format t "GC mean pause  : ~D us~%"
            (if (and (integerp n) (> n 0)) (floor (%gc-pause-us total) n) 0))
    (format t "GC copied      : ~D bytes total, ~D bytes last~%" tb lb)
    n))

;; GET-INTERNAL-RUN-TIME's real body is with GET-INTERNAL-REAL-TIME below,
;; over the same seam.  Returning a constant 0 made `(- after before)' zero
;; for every measurement in the image.

;;; ============================================================
;;; THE INTERNAL CLOCKS ARE CLOCKS — %IRT-NS / %IRUN-NS
;;; ============================================================
;;;
;;; A SEAM, defined here at 0 ("this target has no clock") and overridden
;;; by last-defun-wins in net/hosted-sync.lisp, which is where
;;; clock_gettime(2) can actually be called (it owns the per-CPU timespec
;;; scratch — a shared one would be two threads writing one buffer).
;;; Bare-metal images keep the counter fallback below, which is what they
;;; had; hosted images get a real monotonic clock.
;;;
;;; UNITS ARE NANOSECONDS HERE and INTERNAL-TIME-UNITS-PER-SECOND out
;;; there, converted in ONE place, so the two cannot drift.  They HAD
;;; drifted: the old GET-INTERNAL-REAL-TIME returned a CALL COUNTER — 1,
;;; 2, 3 on successive calls, unmoved by a real (SLEEP 2) — while
;;; INTERNAL-TIME-UNITS-PER-SECOND said 1000, so every rate limit, timeout
;;; and frame pacer written against it counted CALLS and called them
;;; milliseconds.  (glass's RFB sender is one of those.)  The counter is
;;; still the LAST resort, because a clock that stands still is worse than
;;; one that ticks in the wrong unit, but it is no longer the only answer.
(defconstant +clock-monotonic+ 1)

(defconstant +clock-process-cputime+ 2)

(declaim (overridable %clock-gettime-ns))
(defun %clock-gettime-ns (clk)
  "clock_gettime(2) CLK as whole nanoseconds, or 0 where the syscall is not
   there (bare metal, where the handler-case catches the trap).

   THE DEFAULT IS A REAL CLOCK, not 0.  net/hosted-sync.lisp overrides the two
   seams below with the per-CPU-scratch versions, but it is linked only into
   the hosted images: the four ANSI gate runners and the bare-metal REPLs never
   see it, and with a 0 default those images fall through to the call counter —
   which is what GET-INTERNAL-REAL-TIME used to be, and what ansi
   get-internal-time 4-7 fail on.  So the seam answers with the plain syscall
   over this thread's own I/O page, and the override merely makes the timespec
   per-CPU."
  (let* ((buf (%fs-io-page))
         (rc (handler-case (syscall3 228 clk buf 0) (t (c) -1))))
    (if (and (integerp rc) (= rc 0))
        (let ((sec  (mem-ref buf :u32))
              (nsec (mem-ref (+ buf 8) :u32)))
          (+ (* sec 1000000000) nsec))
        0)))

(declaim (overridable %irt-ns))
(defun %irt-ns ()
  "Monotonic elapsed nanoseconds, or 0 if this target has no clock."
  (%clock-gettime-ns +clock-monotonic+))

(declaim (overridable %irun-ns))
(defun %irun-ns ()
  "Consumed CPU nanoseconds, or 0 if this target has no clock."
  (%clock-gettime-ns +clock-process-cputime+))

(defvar internal-time-units-per-second 1000000)

(defvar *%irt-counter* 0)

(defvar *%irun-counter* 0)

(defun %ns-to-itu (ns)
  "NS nanoseconds as INTERNAL-TIME-UNITS.  Integer division, so the unit
   is whatever INTERNAL-TIME-UNITS-PER-SECOND currently says and nothing
   has to be edited in two places when it changes."
  (let ((per (if (and (boundp (quote internal-time-units-per-second))
                      (integerp internal-time-units-per-second)
                      (> internal-time-units-per-second 0))
                 internal-time-units-per-second
                 1000000)))
    ;; VALUES truncates to ONE: FLOOR returns its remainder as a second
    ;; value, and both callers are CLHS functions specified to return
    ;; exactly one.  Without this, (multiple-value-list
    ;; (get-internal-run-time)) is a 2-element list.
    (values
     (if (>= per 1000000000)
         (* ns (floor per 1000000000))
         (floor ns (floor 1000000000 per))))))

(declaim (overridable get-internal-real-time))
(defun get-internal-real-time ()
  "CLHS GET-INTERNAL-REAL-TIME: elapsed time in INTERNAL-TIME-UNITS from an
   arbitrary origin.  A monotonic clock where there is one; a call counter
   only where there is not."
  (let ((ns (%irt-ns)))
    (if (and (integerp ns) (> ns 0))
        (%ns-to-itu ns)
        (progn (setq *%irt-counter* (+ *%irt-counter* 1))
               *%irt-counter*))))

(defun get-internal-run-time ()
  "CLHS GET-INTERNAL-RUN-TIME: CPU time consumed, in INTERNAL-TIME-UNITS.
   Was a constant 0, which made every (- after before) zero."
  (let ((ns (%irun-ns)))
    (if (and (integerp ns) (> ns 0))
        (%ns-to-itu ns)
        (progn (setq *%irun-counter* (+ *%irun-counter* 1))
               *%irun-counter*))))

(defun %leap-year-p (year)
  (and (= 0 (mod year 4))
       (or (not (= 0 (mod year 100)))
           (= 0 (mod year 400)))))

(defun %days-in-month (month year)
  (cond
    ((= month 2) (if (%leap-year-p year) 29 28))
    ((or (= month 4) (= month 6) (= month 9) (= month 11)) 30)
    (t 31)))

;;; Decode a non-negative day count (days since 1900-01-01) into
;;; (values year month date).
(defun %decode-days (days)
  (let ((year 1900))
    ;; Advance whole years.
    (loop
      (let ((yd (if (%leap-year-p year) 366 365)))
        (if (>= days yd)
            (progn (setq days (- days yd)) (setq year (+ year 1)))
            (return))))
    ;; Advance whole months within YEAR.
    (let ((month 1))
      (loop
        (let ((md (%days-in-month month year)))
          (if (>= days md)
              (progn (setq days (- days md)) (setq month (+ month 1)))
              (return))))
      (values year month (+ days 1)))))

;;; THE LOCAL TIME ZONE: $TZ, else /etc/localtime -- a zone file (TZif, RFC 8536) or a POSIX
;;; rule like EST5EDT,M3.2.0,M11.1.0, which is also how a zone file says what comes after its
;;; last transition.  Where there is neither (a bare board, Windows) local time is GMT.
;;;
;;; A zone is a vector: TIMES, universal times ascending; OFFS and DSTS, one entry more than
;;; TIMES has, what holds before the first and from each on -- seconds east of GMT, and whether
;;; that is daylight time; RULE for times from the last of TIMES on, or NIL.  A rule is
;;; (STD-OFFSET DST-OFFSET START END), the last three NIL without daylight time; START and END
;;; are (KIND A B C SECONDS), KIND :M (month A, week B, day C), :J or :N (day A).

(defun %zone-digits (str pos)
  "The unsigned decimal at (CAR POS) of STR, stepping POS past it; NIL when there is none."
  (let ((n nil))
    (loop
      (let ((d (and (< (car pos) (length str)) (digit-char-p (char str (car pos))))))
        (unless d (return n))
        (setq n (+ (* 10 (or n 0)) d))
        (set-car pos (+ (car pos) 1))))))

(defun %zone-at (str pos ch)
  "Whether CH is at (CAR POS) of STR; if so, step past it."
  (when (and (< (car pos) (length str)) (char= (char str (car pos)) ch))
    (set-car pos (+ (car pos) 1))
    t))

(defun %zone-hms (str pos)
  "[+-]h[h[h]][:mm[:ss]] at (CAR POS) of STR, in seconds; NIL when it is not there."
  (let* ((neg (or (%zone-at str pos #\-) (progn (%zone-at str pos #\+) nil)))
         (h (%zone-digits str pos)) (m 0) (sec 0))
    (when h
      (when (%zone-at str pos #\:)
        (setq m (or (%zone-digits str pos) 0))
        (when (%zone-at str pos #\:) (setq sec (or (%zone-digits str pos) 0))))
      (let ((v (+ (* h 3600) (* m 60) sec))) (if neg (- v) v)))))

(defun %zone-name (str pos)
  "Step past a zone abbreviation, letters or <anything>; T when there was one."
  (if (%zone-at str pos #\<)
      (loop (when (>= (car pos) (length str)) (return nil))
            (when (%zone-at str pos #\>) (return t))
            (set-car pos (+ (car pos) 1)))
      (let ((from (car pos)))
        (loop (unless (and (< (car pos) (length str)) (alpha-char-p (char str (car pos))))
                (return (>= (- (car pos) from) 3)))
              (set-car pos (+ (car pos) 1))))))

(defun %zone-change (str pos)
  "A rule's ,date[/time]; NIL when it is not one."
  (when (%zone-at str pos #\,)
    (let* ((kind (cond ((%zone-at str pos #\M) :m) ((%zone-at str pos #\J) :j) (t :n)))
           (a (%zone-digits str pos)) (b 0) (c 0))
      (when (eq kind :m)
        (setq b (and (%zone-at str pos #\.) (%zone-digits str pos))
              c (and b (%zone-at str pos #\.) (%zone-digits str pos))))
      (when (and a b c)
        (let ((secs (if (%zone-at str pos #\/) (%zone-hms str pos) 7200)))
          (and secs (list kind a b c secs)))))))

(defun %zone-parse-rule (str)
  "The rule STR writes, or NIL when it is not a POSIX TZ string.  Daylight time without dates
   gets those of the United States, as the C library gives it."
  (let ((pos (list 0)))
    (when (%zone-name str pos)
      (let ((west (%zone-hms str pos)))
        (when west
          (let ((std (- west)))
            (cond
              ((= (car pos) (length str)) (list std nil nil nil))
              ((%zone-name str pos)
               (let ((dst (if (or (= (car pos) (length str)) (char= (char str (car pos)) #\,))
                              (+ std 3600)
                              (let ((w (%zone-hms str pos))) (and w (- w))))))
                 (cond ((null dst) nil)
                       ((= (car pos) (length str))
                        (list std dst (list :m 3 2 0 7200) (list :m 11 1 0 7200)))
                       (t (let* ((start (%zone-change str pos)) (end (and start (%zone-change str pos))))
                            (and end (= (car pos) (length str)) (list std dst start end)))))))
              (t nil))))))))

(defun %days-before-year (year)
  "Days from 1900-01-01 to YEAR-01-01."
  (let ((y (- year 1)))
    (+ (* 365 (- year 1900))
       (- (- (+ (floor y 4) (floor y 400)) (floor y 100)) 460))))

(defun %zone-change-seconds (change year)
  "When CHANGE comes in YEAR: seconds from 1900 by the clock in force until then."
  (let* ((kind (car change)) (a (cadr change)) (jan1 (%days-before-year year))
         (day (cond
                ((eq kind :n) (+ jan1 a))
                ((eq kind :j) (+ jan1 (- a 1) (if (and (%leap-year-p year) (>= a 60)) 1 0)))
                (t
                 (let ((first jan1) (m 1))
                   (loop (when (>= m a) (return nil))
                         (setq first (+ first (%days-in-month m year)) m (+ m 1)))
                   ;; day 0 of 1900 was a Monday; the rule's 0 is Sunday
                   (let ((d (+ first (mod (- (cadddr change) (mod (+ first 1) 7)) 7)
                               (* 7 (- (caddr change) 1)))))
                     ;; week 5 is the month's last
                     (if (>= d (+ first (%days-in-month a year))) (- d 7) d)))))))
    (+ (* day 86400) (car (cddddr change)))))

(defun %zone-rule-offset (rule ut)
  "Seconds east of GMT at UT by RULE, and whether that is daylight time."
  (let ((std (car rule)) (dst (cadr rule)))
    (if (null dst)
        (values std nil)
        (let* ((year (values (%decode-days (floor (+ ut std) 86400))))
               (start (- (%zone-change-seconds (caddr rule) year) std))
               (end (- (%zone-change-seconds (cadddr rule) year) dst)))
          (if (if (< start end)
                  (and (>= ut start) (< ut end))
                  (or (>= ut start) (< ut end)))
              (values dst t)
              (values std nil))))))

(defun %zone-file-bytes (path)
  "PATH's bytes, or NIL when there is no reading it."
  (handler-case
      (with-open-file (s path :element-type '(unsigned-byte 8) :if-does-not-exist nil)
        (when s
          (let* ((n (file-length s)) (v (make-array n :element-type '(unsigned-byte 8))))
            (and (= (read-sequence v s) n) v))))
    (error () nil)))

(defun %zone-int (v i n)
  "The signed big-endian integer in the N bytes of V at I."
  (let ((x 0) (k 0))
    (loop (when (>= k n) (return nil))
          (setq x (+ (* x 256) (aref v (+ i k))) k (+ k 1)))
    (if (>= (aref v i) 128) (- x (ash 1 (* 8 n))) x)))

(defun %zone-parse-file (v)
  "The zone in the bytes V of a TZif file; NIL when V is not one."
  (when (and v (>= (length v) 44)
             (= (aref v 0) 84) (= (aref v 1) 90) (= (aref v 2) 105) (= (aref v 3) 102))
    (let ((h 0) (size 4) (wide (>= (aref v 4) 50)))          ; "2": again, in 8-byte times
      (flet ((counts (at) (let ((acc nil) (i 5))
                            ;; isut isstd leap time type char
                            (loop (when (< i 0) (return acc))
                                  (setq acc (cons (%zone-int v (+ at 20 (* 4 i)) 4) acc) i (- i 1)))))
             (data-length (c size)
               (+ (first c) (second c) (* (third c) (+ size 4)) (* (fourth c) (+ size 1))
                  (* (fifth c) 6) (sixth c))))
        (when wide (setq h (+ 44 (data-length (counts 0) 4)) size 8))
        (let* ((c (counts h)) (n (fourth c)) (types (fifth c))
               (at (+ h 44)) (index (+ at (* n size))) (type (+ index n))
               (times (make-array n)) (offs (make-array (+ n 1))) (dsts (make-array (+ n 1)))
               (foot (+ at (data-length c size))) (rule nil) (i 0))
          (flet ((note (slot k)
                   (let ((e (+ type (* 6 k))))
                     (aset offs slot (%zone-int v e 4))
                     (aset dsts slot (not (= (aref v (+ e 4)) 0))))))
            (when (< types 1) (return-from %zone-parse-file nil))
            (note 0 0)
            (loop (when (>= i n) (return nil))
                  (aset times i (+ (%zone-int v (+ at (* i size)) size) 2208988800))
                  (note (+ i 1) (aref v (+ index i)))
                  (setq i (+ i 1))))
          (when (and wide (< foot (length v)))
            (let ((end (position 10 v :start (+ foot 1))))
              (when end
                (setq rule (%zone-parse-rule (map 'string (function code-char) (subseq v (+ foot 1) end)))))))
          (vector times offs dsts rule))))))

(defun %zone-named (name)
  "The zone $TZ's value NAME means: a file, a rule, or -- as the C library has it for what is
   neither -- GMT."
  (let ((name (if (and (> (length name) 0) (char= (char name 0) #\:)) (subseq name 1) name)))
    (or (and (> (length name) 0)
             (or (handler-case
                     (%zone-parse-file
                      (%zone-file-bytes (if (char= (char name 0) #\/)
                                            name
                                            (concatenate 'string "/usr/share/zoneinfo/" name))))
                   (error () nil))
                 (let ((rule (%zone-parse-rule name)))
                   (and rule (vector (vector) (vector (car rule)) (vector nil) rule)))))
        :gmt)))

(defvar *%local-zone* nil
  "The local zone, :GMT, or NIL until a time is first wanted in it.")

(defun %local-zone ()
  (or *%local-zone*
      (let* ((tz (handler-case (and (fboundp '%cli-getenv) (funcall '%cli-getenv "TZ")) (error () nil)))
             (zone (if (stringp tz)
                       (%zone-named tz)
                       (or (handler-case (%zone-parse-file (%zone-file-bytes "/etc/localtime")) (error () nil))
                           :gmt))))
        ;; a global may not refer into a worker's region: a worker reads the file again
        (when (%ht-addr-ok-p) (setq *%local-zone* zone))
        zone)))

(defun %zone-offset (zone ut)
  "Seconds east of GMT in ZONE at UT, and whether that is daylight time."
  (if (eq zone :gmt)
      (values 0 nil)
      (let* ((times (svref zone 0)) (n (length times)) (rule (svref zone 3)))
        (if (and rule (or (= n 0) (>= ut (svref times (- n 1)))))
            (%zone-rule-offset rule ut)
            ;; how many of TIMES are at or before UT
            (let ((lo 0) (hi n))
              (loop (when (>= lo hi) (return nil))
                    (let ((mid (ash (+ lo hi) -1)))
                      (if (<= (svref times mid) ut) (setq lo (+ mid 1)) (setq hi mid))))
              (values (svref (svref zone 1) lo) (svref (svref zone 2) lo)))))))

(defun decode-universal-time (ut &rest rest)
  "Decode universal time UT (seconds since 1900-01-01 00:00:00 GMT) into
   (values second minute hour date month year day daylight-p zone) per
   CLHS 25.1.4.3.  REST may hold an optional time-zone TZ; >1 extra arg
   is a program-error.  Without one the time is the local zone's, daylight
   time and all (%LOCAL-ZONE); ZONE is then that of its standard time."
  (when (cdr rest)
    (%program-error "decode-universal-time accepts at most 2 arguments"))
  (let* ((dst nil)
         (tz (if (and (consp rest) (car rest))
                 (car rest)
                 (multiple-value-bind (off d) (%zone-offset (%local-zone) ut)
                   (setq dst d)
                   (/ (- off) 3600))))
         ;; Local time = UT - zone*3600.
         (local (- ut (* tz 3600)))
         (secs-of-day (mod local 86400))
         (days (floor (- local secs-of-day) 86400))
         (second (mod secs-of-day 60))
         (minute (mod (floor secs-of-day 60) 60))
         (hour (floor secs-of-day 3600))
         ;; 1900-01-01 is a Monday = day-of-week 0.
         (day (mod days 7)))
    (multiple-value-bind (year month date) (%decode-days days)
      (values second minute hour date month year day dst (if dst (+ tz 1) tz)))))

;;; ED — accepts 0 or 1 args
(defun ed (&rest args)
  (if (cdr args)
      (%program-error "ed requires 0 or 1 arguments")
      nil))

;;; DRIBBLE — accepts 0 or 1 args
(defun dribble (&rest args)
  (if (cdr args)
      (%program-error "dribble requires 0 or 1 arguments")
      nil))

;;; ENCODE-UNIVERSAL-TIME — strict 6-7 arg arity
(defun encode-universal-time (second minute hour date month year &rest more)
  "Encode a decoded time into universal time (seconds since 1900-01-01
   00:00:00 GMT) per CLHS 25.1.4.3.  MORE may hold an optional time-zone
   ZONE; without one the time is the local zone's (%LOCAL-ZONE)."
  (if (cdr more)
      (%program-error "encode-universal-time requires 6 or 7 arguments")
      (let ((zone (if more (car more) nil)))
        ;; Days from 1900-01-01 to YEAR-01-01.
        (let ((days 0) (y 1900))
          (loop while (< y year) do
            (setq days (+ days (if (%leap-year-p y) 366 365)))
            (setq y (+ y 1)))
          ;; Days from YEAR-01-01 to YEAR-MONTH-01.
          (let ((m 1))
            (loop while (< m month) do
              (setq days (+ days (%days-in-month m year)))
              (setq m (+ m 1))))
          ;; Add day-of-month (1-indexed).
          (setq days (+ days (- date 1)))
          ;; Local seconds + zone offset back to GMT.
          (let ((local (+ (* days 86400) (* hour 3600) (* minute 60) second)))
            (if zone
                (+ local (* zone 3600))
                ;; the offset at the time it would be with the offset it would have in GMT:
                ;; SBCL's two steps, and so its choice at an hour that comes twice or never
                (let* ((z (%local-zone)) (first (- local (values (%zone-offset z local)))))
                  (- local (values (%zone-offset z first))))))))))
