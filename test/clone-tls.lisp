;;;; clone-tls.lisp -- WHICH PER-THREAD WINDOW A CLONED THREAD IS BORN ON.
;;;;
;;;;   ./modus --script test/clone-tls.lisp          (hosted Linux: x86-64, AArch64, riscv64)
;;;;
;;;; %SPAWN-THREAD's child starts on the window whose base the spawner left in the word at
;;;; 0x10005020, and on its PARENT's when that word is 0.  The base is a register the
;;;; kernel keeps per thread (FS base, TPIDR_EL0, tp); clone's CLONE_SETTLS sets it, so the
;;;; flag must be passed only with a base to set.  Passed always, a word of 0 put the child
;;;; on base 0: the MAIN thread's window, whoever spawned it.
;;;;
;;;; THE CHILD RUNS NO LISP.  Its entry is a few instructions, written here into an exec
;;;; page, that store the register's value and return to the stub, which ends the thread.
;;;; So nothing races, and the value is the one the thread was born with.
;;;;
;;;; THE SPAWNER HAS TO BE A WORKER.  The main thread's own base is 0, so a child of the
;;;; main thread reads 0 either way.

(defvar *page* (modus-int::%mmap-shared-page 65536))   ; +0 the value, +8 the TID word, then the stack
(defvar *code* (modus-int::%mmap-exec-page 4096))
(defvar *seen* nil)

(defun put-code ()
  (let ((i 0))
    #+x86-64
    (dolist (b (append '(#xB8 158 0 0 0                 ; mov eax, 158   arch_prctl
                         #xBF 3 #x10 0 0                ; mov edi, 0x1003   ARCH_GET_FS
                         #x48 #xBE)                     ; mov rsi, *page*
                       (loop for k below 8 collect (ldb (byte 8 (* 8 k)) *page*))
                       '(#x0F #x05                      ; syscall
                         #xC3)))                        ; ret
      (setf (modus-int::mem-ref (+ *code* i) :u8) b)
      (incf i))
    #+riscv
    (dolist (w (list #x00000297                         ; auipc t0, 0
                     #x0102B283                         ; ld t0, 16(t0)
                     #x0042B023                         ; sd tp, 0(t0)
                     #x00008067                         ; ret
                     (ldb (byte 32 0) *page*) (ldb (byte 32 32) *page*)))
      (setf (modus-int::mem-ref (+ *code* i) :u32) w)
      (incf i 4))
    #-(or x86-64 riscv)
    (dolist (w (append (loop for k below 4              ; movz/movk x1, *page*
                             collect (logior (if (= k 0) #xD2800001 #xF2800001) (ash k 21)
                                             (ash (ldb (byte 16 (* 16 k)) *page*) 5)))
                       '(#xD53BD040                     ; mrs x0, tpidr_el0
                         #xF9000020                     ; str x0, [x1]
                         #xD65F03C0)))                  ; ret
      (setf (modus-int::mem-ref (+ *code* i) :u32) w)
      (incf i 4))
    (modus-int::%jit-icache-flush *code* i)))

(defun born-with (word)
  "The base a thread spawned by this one is born with, WORD being the spawner's word at 0x10005020."
  (modus-int::%gc-write64 *page* 1)                     ; 1: no child wrote here
  (modus-int::%gc-write64 #x10005020 word)
  (let ((tid (modus-int::%spawn-thread *code* (+ *page* 65536) (+ *page* 8))))
    (loop until (zerop (modus-int::mem-ref (+ *page* 8) :u32)))
    (modus-int::%gc-write64 #x10005020 0)
    (if (> tid 0) (modus-int::%gc-read64 *page*) (list :clone tid))))

(defvar *bad* 0)
(defun chk (name got want)
  (format t "  ~A ~A = ~X~@[ (expected ~X)~]~%" (if (eql got want) "ok  " "FAIL") name got
          (if (eql got want) nil want))
  (unless (eql got want) (incf *bad*)))

(put-code)
(chk "main thread, no base prepared: the child's base" (born-with 0) 0)
(chk "main thread, a base prepared: the child's base" (born-with (+ *page* 4096)) (+ *page* 4096))
(let ((r (sb-thread:join-thread
          (sb-thread:make-thread
           (lambda ()
             (list (modus-int::%tls-self-base) (born-with 0) (born-with (+ *page* 4096))))))))
  (chk "the worker has a window of its own (1 = yes)" (if (zerop (first r)) 0 1) 1)
  (chk "worker, no base prepared: the child's base is the worker's" (second r) (first r))
  (chk "worker, a base prepared: the child's base" (third r) (+ *page* 4096)))
(format t "~A~%" (if (zerop *bad*) "clone-tls: PASS" "clone-tls: FAIL"))
(sb-ext:exit :code (if (zerop *bad*) 0 1))
