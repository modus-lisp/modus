;;;; tools/x64-prof/x64-prof.lisp -- a sampling profiler for hosted x86-64 Linux
;;;; modus, in the image itself: no ptrace, no perf (both are often refused --
;;;; yama ptrace_scope, perf_event_paranoid), no rebuild.
;;;;
;;;;   ./modus --load tools/x64-prof/x64-prof.lisp ...
;;;;   (modus-int::prof-start "/tmp/run.samples")       ; every 4 ms of CPU
;;;;   ... the workload ...
;;;;   (modus-int::prof-stop)          ; also writes /tmp/run.samples.jitmap
;;;;   python3 tools/x64-prof/x64prof.py /tmp/run.samples ./modus
;;;;
;;;; PROF-START arms ITIMER_PROF: every USEC of process CPU time the kernel
;;;; interrupts whichever thread is running, and a SIGPROF handler -- the machine
;;;; code of handler.s, copied into an executable page -- appends one record:
;;;; [tid][n][rip][ret 1]..[ret n-1], little-endian u64s.  The returns are the
;;;; RBP chain's; each frame is read with process_vm_readv on our own pid, so a
;;;; frame pointer that lies ends the walk with an error, never a fault.
;;;;
;;;; Names: the image's functions come from nm on the executable (or a
;;;; MODUS_SYMMAP file); the JIT's from *JIT-CODE-MAP*, which PROF-STOP writes as
;;;; PATH.jitmap in MODUS_SYMMAP's row format.  A function JIT'd and then freed
;;;; before PROF-STOP is not in the map, and its samples show as ?ADDRESS.
;;;;
;;;; Everything here is raw syscalls and MEM-REF: a file stream in a threaded
;;;; image writes one byte per syscall, which made a 3.5 MB map cost half a
;;;; minute of CPU (and would put the profiler in its own profile).
(in-package :modus-int)

;;; handler.s, assembled (tools/x64-prof/make-handler.sh prints all three).
(defparameter *prof-handler-hex* "4881ec600400004989d4b8ba0000000f0548890424b8270000000f054989c74d8b6c24784d8bb424a0000000498b8424a80000004889442410bb0100000083fb7f0f83b200000049f7c5070000000f85a50000004d39f50f829c0000004c89e84c29f0483d000000100f878a000000488d842410040000488984243004000048c7842438040000100000004c89ac244004000048c7842448040000100000004c89ff488db42430040000ba010000004c8d94244004000041b8010000004531c9b8360100000f054883f810752c488b842418040000483d00100000721c488944dc10ffc3488b8424100400004c39e876084989c5e945ffffff48895c2408bfefbead7e4889e6488d14dd10000000b8010000000f054881c460040000c3b80f0000000f05")
(defparameter *prof-fd-offset* 255)
(defparameter *prof-restorer-offset* #x11d)

(defvar *prof-path* nil "The samples file of the running profile, or NIL.")

(defun prof-mmap (bytes)
  "BYTES of fresh anonymous read/write memory; its address."
  (let ((a (syscall6 9 0 bytes 3 #x22 -1 0)))
    (when (< a 4096) (error "x64-prof: mmap ~d bytes: ~d" bytes a))
    a))

(defun prof-poke-bytes (addr bytes)
  "Store the octets BYTES (a vector) at ADDR, four at a time."
  (let ((n (length bytes)))
    (dotimes (i (ceiling n 4))
      (let ((w 0))
        (dotimes (k 4)
          (let ((j (+ (* i 4) k)))
            (when (< j n) (setq w (logior w (ash (aref bytes j) (* 8 k)))))))
        (setf (mem-ref (+ addr (* i 4)) :u32) w)))))

(defun prof-poke-u64 (addr v)
  ;; Two u32 stores: a :u64 MEM-REF store of a fixnum writes it tagged.
  (setf (mem-ref addr :u32) (logand v #xFFFFFFFF))
  (setf (mem-ref (+ addr 4) :u32) (ash v -32)))

(defun prof-hex-bytes (hex)
  (let ((v (make-array (floor (length hex) 2))))
    (dotimes (i (length v) v)
      (setf (aref v i) (parse-integer hex :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

(defun prof-open (path)
  "fd of PATH, opened write-only, created, truncated, appending; mode 644."
  (let* ((b (map 'vector #'char-code (namestring path)))
         (page (prof-mmap (+ (length b) 1))))
    (prof-poke-bytes page (concatenate 'vector b #(0)))
    (let ((fd (syscall6 2 page (logior 1 #o100 #o1000 #o2000) #o644 0 0 0)))
      (syscall6 11 page (+ (length b) 1) 0 0 0 0)
      (when (< fd 0) (error "x64-prof: open ~a: ~d" path fd))
      fd)))

(defun prof-set-timer (usec)
  "ITIMER_PROF to fire every USEC of process CPU time; 0 stops it."
  (let ((tv (prof-mmap 32)))
    (prof-poke-u64 tv 0) (prof-poke-u64 (+ tv 8) usec)
    (prof-poke-u64 (+ tv 16) 0) (prof-poke-u64 (+ tv 24) usec)
    (let ((r (syscall6 38 2 tv 0 0 0 0)))
      (syscall6 11 tv 32 0 0 0 0)
      (unless (zerop r) (error "x64-prof: setitimer ~d" r)))))

(defun prof-start (path &key (usec 4000))
  "Sample every USEC microseconds of CPU time into PATH until PROF-STOP."
  (when *prof-path* (error "x64-prof: already profiling into ~a" *prof-path*))
  (let* ((fd (prof-open path))
         (code (prof-mmap 4096))
         (sa (prof-mmap 32))
         (bytes (prof-hex-bytes *prof-handler-hex*)))
    (dotimes (k 4)
      (setf (aref bytes (+ *prof-fd-offset* k)) (logand (ash fd (* -8 k)) 255)))
    (prof-poke-bytes code bytes)
    (let ((r (syscall6 10 code 4096 5 0 0 0)))           ; mprotect r-x
      (unless (zerop r) (error "x64-prof: mprotect ~d" r)))
    ;; struct sigaction: handler, flags SA_SIGINFO|SA_RESTORER|SA_RESTART, restorer, mask
    (prof-poke-u64 sa code)
    (prof-poke-u64 (+ sa 8) (logior 4 #x04000000 #x10000000))
    (prof-poke-u64 (+ sa 16) (+ code *prof-restorer-offset*))
    (prof-poke-u64 (+ sa 24) 0)
    (let ((r (syscall6 13 27 sa 0 8 0 0)))               ; rt_sigaction(SIGPROF)
      (unless (zerop r) (error "x64-prof: rt_sigaction ~d" r)))
    (setq *prof-path* (namestring path))
    (prof-set-timer usec)
    path))

(defun prof-stop ()
  "Stop sampling; write the JIT's functions to the samples path + \".jitmap\".
   The handler stays installed (SIGPROF no longer comes), so a sample in
   flight still lands."
  (prof-set-timer 0)
  (let ((path *prof-path*))
    (setq *prof-path* nil)
    (when path (prof-write-jit-map (concatenate 'string path ".jitmap")))))

(defun prof-write-all (fd addr n)
  (let ((off 0))
    (loop
      (when (>= off n) (return nil))
      (let ((w (syscall6 1 fd (+ addr off) (- n off) 0 0 0)))
        (cond ((> w 0) (setq off (+ off w)))
              ((or (eql w -4) (eql w -11)) nil)          ; EINTR (a SIGPROF), EAGAIN
              (t (error "x64-prof: write ~d" w)))))))

(defun prof-write-jit-map (path)
  "*JIT-CODE-MAP*'s functions to PATH in MODUS_SYMMAP's row format:
   virtual-addr (16 hex digits) TAB size TAB native-offset (0) TAB name."
  (let* ((text (with-output-to-string (o)
                 (format o "# virtual-addr~Csize~Cnative-offset~Cname~%" #\Tab #\Tab #\Tab)
                 (dolist (e (and (boundp '*jit-code-map*) *jit-code-map*))
                   (format o "~16,'0X~C~D~C0~C~A~%"
                           (first e) #\Tab (- (second e) (first e)) #\Tab #\Tab (third e)))))
         (fd (prof-open path))
         (n (length text))
         (chunk 65536)
         (buf (prof-mmap chunk)))
    (do ((i 0 (+ i chunk))) ((>= i n))
      (let ((k (min chunk (- n i))))
        (prof-poke-bytes buf (map 'vector #'char-code (subseq text i (+ i k))))
        (prof-write-all fd buf k)))
    (syscall6 3 fd 0 0 0 0 0)
    (syscall6 11 buf chunk 0 0 0 0)
    path))
