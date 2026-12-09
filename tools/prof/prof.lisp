;;;; tools/prof/prof.lisp -- a sampling profiler for hosted x86-64 and AArch64
;;;; Linux modus (an image hosted inside an Android app included), in the image
;;;; itself: no ptrace, no perf (both are often refused -- yama ptrace_scope,
;;;; perf_event_paranoid, an app's seccomp), no rebuild.
;;;;
;;;;   ./modus --load tools/prof/prof.lisp ...
;;;;   (modus-int::prof-start "/tmp/run.samples")       ; every 4 ms of CPU
;;;;   ... the workload ...
;;;;   (modus-int::prof-stop)          ; also writes /tmp/run.samples.jitmap
;;;;   python3 tools/prof/prof.py /tmp/run.samples ./modus
;;;;
;;;; PROF-START arms ITIMER_PROF: every USEC of process CPU time the kernel
;;;; interrupts whichever thread is running.  With :THREAD T it arms a timer on
;;;; the calling thread's own CPU clock instead, and only that thread is
;;;; sampled (in an Android app, where the process's CPU is mostly ART's and
;;;; the GPU driver's, that is the one to use).  A SIGPROF handler -- the
;;;; machine code of handler-x64.s or handler-aarch64.s, copied into an
;;;; executable page -- appends one record of little-endian u64s:
;;;;
;;;;   x86-64:   [tid][n][rip][ret 1]..[ret n-1]
;;;;   AArch64:  [tid][n][pc][lr][ret 1]..[ret n-2]
;;;;
;;;; after one header record, [0][1][magic]: magic is "MODPROF" (#x4D4F4450524F46)
;;;; shifted left 8, ORed with 1 for x86-64 or 2 for AArch64.
;;;;
;;;; The returns are the frame-pointer chain's; each frame is read with
;;;; process_vm_readv on our own pid, so a frame pointer that lies ends the walk
;;;; with an error, never a fault.
;;;;
;;;; Names: the image's functions come from nm on the executable (or a
;;;; MODUS_SYMMAP file); the JIT's from *JIT-CODE-MAP*, which PROF-STOP writes as
;;;; PATH.jitmap in MODUS_SYMMAP's row format.  A function JIT'd and then freed
;;;; before PROF-STOP is not in the map, and its samples show as ?ADDRESS.
;;;;
;;;; Everything here is raw syscalls and MEM-REF: a file stream in a threaded
;;;; image writes one byte per syscall, which made a 3.5 MB map cost half a
;;;; minute of CPU (and would put the profiler in its own profile).  The
;;;; numbers are x86-64's, which an AArch64 image's syscall trap remaps
;;;; (*AARCH64-LINUX-SYSCALL-REMAP*), except the timers' (PROF-NR).
(in-package :modus-int)

;;; The handlers, assembled: tools/prof/make-handler.sh x64|aarch64 prints the
;;; hex, the fd placeholder's offset and the restorer's offset of each.
(defparameter *prof-handlers*
  '((:x86-64
     "4881ec600400004989d4b8ba0000000f0548890424b8270000000f054989c74d8b6c24784d8bb424a0000000498b8424a80000004889442410bb0100000083fb7f0f83b200000049f7c5070000000f85a50000004d39f50f829c0000004c89e84c29f0483d000000100f878a000000488d842410040000488984243004000048c7842438040000100000004c89ac244004000048c7842448040000100000004c89ff488db42430040000ba010000004c8d94244004000041b8010000004531c9b8360100000f054883f810752c488b842418040000483d00100000721c488944dc10ffc3488b8424100400004c39e876084989c5e945ffffff48895c2408bfefbead7e4889e6488d14dd10000000b8010000000f054881c460040000c3b80f0000000f05"
     255 #x11d)
    (:arm64
     "ff0311d1e90302aa481680d2010000d4e00300f9881580d2010000d4ea0300aa2bd140f92cd940f920dd40f9e00b00f920d540f9e00f00f94d0080d2bffd01f1820400547f0940f2410400547f010ceb030400546e010ccb0f00a2d2df010feb88030054ee431091ee1302f90e0280d2ee1702f9eb1b02f9ee1f02f9e0030aaae1831091220080d2e3c31091240080d2050080d2c82180d2010000d41f4000f181010054ee0f42f9df0540f123010054ef430091ee792df8ad050091ee0b42f9df010beb69000054eb030eaadcffff17ed0700f940010018e1030091a2f17dd342400091080880d2010000d4ff031191c0035fd6681180d2010000d4efbead7e"
     252 #xf4))
  "(ARCH-FEATURE HEX FD-OFFSET RESTORER-OFFSET) per architecture.")

(defvar *prof-path* nil "The samples file of the running profile, or NIL.")
(defvar *prof-timer* nil "The POSIX timer id of a :THREAD profile, or NIL (ITIMER_PROF).")

(defun prof-arch ()
  (cond ((not (member :linux *features*))
         (error "prof: hosted Linux only (macOS has vessel's MODUS_SHIM_PROFILE)"))
        ((member :x86-64 *features*) :x86-64)
        ((member :arm64 *features*) :arm64)
        (t (error "prof: hosted x86-64 or AArch64 Linux only (*FEATURES* names neither)"))))

(defun prof-nr (x64 a64)
  "The number of a call *AARCH64-LINUX-SYSCALL-REMAP* does not map -- the
   timers: their x86-64 numbers 222 and 226 are AArch64's mmap and mprotect,
   which AArch64-only code passes raw, so they cannot be remapped."
  (if (eq (prof-arch) :arm64) a64 x64))

(defun prof-mmap (bytes)
  "BYTES of fresh anonymous read/write memory; its address."
  (let ((a (syscall6 9 0 bytes 3 #x22 -1 0)))
    (when (< a 4096) (error "prof: mmap ~d bytes: ~d" bytes a))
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
  (setf (mem-ref (+ addr 4) :u32) (logand (ash v -32) #xFFFFFFFF)))

(defun prof-hex-bytes (hex)
  (let ((v (make-array (floor (length hex) 2))))
    (dotimes (i (length v) v)
      (setf (aref v i) (parse-integer hex :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

(defun prof-open (path)
  "fd of PATH, opened write-only, created, truncated, appending; mode 644.
   openat(AT_FDCWD, ...): AArch64 has no open."
  (let* ((b (map 'vector #'char-code (namestring path)))
         (page (prof-mmap (+ (length b) 1))))
    (prof-poke-bytes page (concatenate 'vector b #(0)))
    (let ((fd (syscall6 257 -100 page (logior 1 #o100 #o1000 #o2000) #o644 0 0)))
      (syscall6 11 page (+ (length b) 1) 0 0 0 0)
      (when (< fd 0) (error "prof: open ~a: ~d" path fd))
      fd)))

(defun prof-set-timer (usec)
  "ITIMER_PROF to fire every USEC of process CPU time; 0 stops it."
  (let ((tv (prof-mmap 32)))
    (prof-poke-u64 tv (floor usec 1000000)) (prof-poke-u64 (+ tv 8) (mod usec 1000000))
    (prof-poke-u64 (+ tv 16) (floor usec 1000000)) (prof-poke-u64 (+ tv 24) (mod usec 1000000))
    (let ((r (syscall6 (prof-nr 38 103) 2 tv 0 0 0 0)))
      (syscall6 11 tv 32 0 0 0 0)
      (unless (zerop r) (error "prof: setitimer ~d" r)))))

(defun prof-start-thread-timer (usec &optional wall)
  "A timer on the calling thread's CPU clock that sends SIGPROF to this thread
   alone (timer_create(CLOCK_THREAD_CPUTIME_ID, SIGEV_THREAD_ID)); its id.
   WALL true: on CLOCK_MONOTONIC instead, so the thread is sampled while it
   waits too (a blocked read shows as the read's caller chain)."
  (let ((ev (prof-mmap 4096))
        (tid (syscall6 186 0 0 0 0 0 0)))
    ;; struct sigevent: value 8, signo 4, notify 4, tid 4 (the kernel's own layout)
    (setf (mem-ref (+ ev 8) :u32) 27)                    ; SIGPROF
    (setf (mem-ref (+ ev 12) :u32) 4)                    ; SIGEV_THREAD_ID
    (setf (mem-ref (+ ev 16) :u32) tid)
    (let ((r (syscall6 (prof-nr 222 107) (if wall 1 3) ev (+ ev 64) 0 0 0)))
      (unless (zerop r) (syscall6 11 ev 4096 0 0 0 0) (error "prof: timer_create ~d" r))
      (let ((id (mem-ref (+ ev 64) :u32))
            (ts (+ ev 128)))                             ; struct itimerspec: interval, value
        (dolist (o '(0 16))
          (prof-poke-u64 (+ ts o) (floor usec 1000000))
          (prof-poke-u64 (+ ts o 8) (* 1000 (mod usec 1000000))))
        (let ((r2 (syscall6 (prof-nr 223 110) id 0 ts 0 0 0)))
          (syscall6 11 ev 4096 0 0 0 0)
          (unless (zerop r2) (syscall6 (prof-nr 226 111) id 0 0 0 0 0) (error "prof: timer_settime ~d" r2)))
        id))))

(defun prof-write-all (fd addr n)
  (let ((off 0))
    (loop
      (when (>= off n) (return nil))
      (let ((w (syscall6 1 fd (+ addr off) (- n off) 0 0 0)))
        (cond ((> w 0) (setq off (+ off w)))
              ((or (eql w -4) (eql w -11)) nil)          ; EINTR (a SIGPROF), EAGAIN
              (t (error "prof: write ~d" w)))))))

(defun prof-start (path &key (usec 4000) thread wall)
  "Sample every USEC microseconds of CPU time into PATH until PROF-STOP: the
   whole process's CPU, or with THREAD true the calling thread's alone.  WALL
   (with THREAD) samples the thread every USEC of real time, running or not:
   where its time goes, waits included.  SA_RESTART restarts a read or write
   the signal interrupts."
  (when *prof-path* (error "prof: already profiling into ~a" *prof-path*))
  (let* ((arch (prof-arch))
         (h (or (assoc arch *prof-handlers*) (error "prof: no handler for ~a" arch)))
         (fd (prof-open path))
         (code (prof-mmap 4096))
         (sa (prof-mmap 32))
         (bytes (prof-hex-bytes (second h))))
    (dotimes (k 4)
      (setf (aref bytes (+ (third h) k)) (logand (ash fd (* -8 k)) 255)))
    (prof-poke-bytes code bytes)
    (let ((r (syscall6 10 code 4096 5 0 0 0)))           ; mprotect r-x
      (unless (zerop r) (error "prof: mprotect ~d" r)))
    (when (eq arch :arm64) (%jit-icache-flush code 4096))
    ;; struct sigaction: handler, flags SA_SIGINFO|SA_RESTORER|SA_RESTART, restorer, mask
    (prof-poke-u64 sa code)
    (prof-poke-u64 (+ sa 8) (logior 4 #x04000000 #x10000000))
    (prof-poke-u64 (+ sa 16) (+ code (fourth h)))
    (prof-poke-u64 (+ sa 24) 0)
    (let ((r (syscall6 13 27 sa 0 8 0 0)))               ; rt_sigaction(SIGPROF)
      (unless (zerop r) (error "prof: rt_sigaction ~d" r)))
    ;; The header record: tid 0, one word, "MODPROF" and the architecture (1
    ;; x86-64, 2 AArch64), so a reader knows the record layout without the image.
    (let ((hd (prof-mmap 24)))
      (prof-poke-u64 hd 0) (prof-poke-u64 (+ hd 8) 1)
      ;; bound first: as a direct argument the word met an x64 miscompile in
      ;; images before the fix of 2026-12-09 (test/ash-overflow-operand.lisp)
      (let ((magic (logior (ash #x4D4F4450524F46 8) (if (eq arch :arm64) 2 1))))
        (prof-poke-u64 (+ hd 16) magic))
      (prof-write-all fd hd 24)
      (syscall6 11 hd 24 0 0 0 0))
    (setq *prof-path* (namestring path))
    (if thread
        (setq *prof-timer* (prof-start-thread-timer usec wall))
        (prof-set-timer usec))
    path))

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

(defun prof-stop ()
  "Stop sampling; write the JIT's functions to the samples path + \".jitmap\".
   The handler stays installed (SIGPROF no longer comes), so a sample in
   flight still lands."
  (if *prof-timer*
      (progn (syscall6 (prof-nr 226 111) *prof-timer* 0 0 0 0 0) (setq *prof-timer* nil))
      (prof-set-timer 0))
  (let ((path *prof-path*))
    (setq *prof-path* nil)
    (when path (prof-write-jit-map (concatenate 'string path ".jitmap")))))
