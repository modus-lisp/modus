;;;; ppcmac-sync.lisp -- the SB-THREAD shim's primitives on the bare PowerPC
;;;; Mac's threads (net/ppcmac-threads.lisp).
;;;;
;;;; A FILE OF ITS OWN BECAUSE OF THE BAKE ORDER.  net/bare-sync.lisp (vessel),
;;;; the single-threaded answers every bare image carries, is in the probe slot,
;;;; which is baked AFTER the net source -- so these definitions, when they were
;;;; the end of ppcmac-threads.lisp, lost to it by last-defun-wins (the build
;;;; said so: "redefining %MUTEX-LOCK (old: net/ppcmac-threads.lisp, new:
;;;; net/bare-sync.lisp)"), and SB-THREAD:MAKE-THREAD answered "a bare-metal
;;;; image has no threads".  build-cl-repl-common.lisp appends this file to the
;;;; probe slot after bare-sync and the Mac's own %SLEEP-MS / %SYNC-CELL, in a
;;;; net build (the threads are net source).

;;; ---------------------------------------------------------------------------
;;; THE SB-THREAD SHIM'S PRIMITIVES ON THESE THREADS.  net/sb-thread-shim.lisp
;;; (MAKE-THREAD, mutexes, wait queues, JOIN-THREAD) and MODUS:MAKE-CHANNEL sit
;;; on these; net/bare-sync.lisp's single-thread answers are replaced
;;; (last DEFUN wins), as net/bare-threads.lisp replaces them on the Pi.
;;;
;;; ONE CPU AND PREEMPTION ONLY AT A LOOP BACK-EDGE OF RUN-TIME-COMPILED CODE:
;;; these functions (image code, no safepoints) and any straight-line read-
;;; modify-write run without a switch, so a lock word is a plain load and store
;;; and the threads-live gate (#x10000DB8) stays CLOSED -- opening it would put
;;; every special binding on a per-thread binding stack ppc32 does not have.
;;; A lock or wait that cannot go on parks the thread (%CO-WAIT): the others
;;; run, and it costs no turn until its word moves.

(defun %thr-cpu () (if (%co-active-p) *co-current* 0))

;;; The lock word is 0 (free) or the holder's thread index + 1, so a lock
;;; whose holder is this thread, or a thread that has ended (CO-KILL, or an
;;; unwind that skipped the release), is taken rather than waited on forever.
;;; Before threads are up every lock is thread 0's (1), as bare-sync's are.
(defun %co-lock-free-p (v)
  (or (zerop v)
      (let ((o (- v 1)))
        (or (= o *co-current*)
            (not (and (<= 0 o) (< o (%co-max)) (= (svref *co-state* o) 1)))))))

(defun %mutex-trylock (cell)
  (if (%co-active-p)
      (if (%co-lock-free-p (%gc-read64 cell))
          (progn (%gc-write64 cell (+ *co-current* 1)) 1)
          0)
      (if (zerop (%gc-read64 cell)) (progn (%gc-write64 cell 1) 1) 0)))

(defun %mutex-lock (cell)
  (if (%co-active-p)
      (loop (let ((v (%gc-read64 cell)))
              (when (%co-lock-free-p v) (%gc-write64 cell (+ *co-current* 1)) (return 1))
              (%co-wait :cell cell v 0)))
      (progn (%gc-write64 cell 1) 1)))

(defun %mutex-unlock (cell) (%gc-write64 cell 0) 0)

(defun %sleep-ms (ms)
  (if (%co-active-p)
      (co-sleep-ms ms)
      (let ((end (+ (rdtsc) (ceiling (* (max ms 0) (cntfrq)) 1000))))
        (loop (when (>= (rdtsc) end) (return nil)))))
  nil)

(defun %cond-bump (cv)
  "Advance condition word CV (the caller holds its mutex)."
  (setf (mem-ref cv :u32) (logand (+ (mem-ref cv :u32) 1) #xFFFFFFF))
  0)
(defun %cond-signal (cv) (%cond-bump cv) 0)
(defun %cond-broadcast (cv) (%cond-bump cv) 0)
(defun %futex-wake (addr n) addr n 0)          ; a waiter is ready once its word moves

(defun %cond-wait-ms (cv mtx ms)
  "Wait, MTX released, for CV to be bumped or MS milliseconds (0: no limit);
   re-take MTX.  0 when signalled, 1 on timeout."
  (let ((seq (mem-ref cv :u32)) (r 0))
    (%mutex-unlock mtx)
    (%co-wait :word cv seq (if (> ms 0) (%co-deadline ms) 0))
    (when (= (mem-ref cv :u32) seq) (setq r 1))
    (%mutex-lock mtx)
    r))

(defun %make-native-thread (fn &rest args)
  "A thread running (APPLY FN ARGS): its number, or -1 when none is free."
  (let ((k (co-spawn (lambda () (apply fn args)) t :any)))
    (if k k -1)))

(defun %native-thread-alive-p (i)
  (if (and (%co-active-p) (integerp i) (< 0 i (%co-max)) (= (svref *co-state* i) 1)) 1 0))

(defun %join-native-thread (i &optional budget) i budget 1)

;;; Called by %PUBLISH-RUNTIME-API once the shim is installed (it is evaluated
;;; on demand): its *CURRENT-THREAD* becomes per-thread state, and the shim is
;;; told the process is up to threads -- %SB-THREADS-UP's own bring-up is the
;;; hosted one (an actor band, per-CPU regions, the gate), none of which is
;;; how threads work here.
(defun %co-sb-shim-installed ()
  (let ((p (find-package "SB-THREAD")))
    (when p
      (let ((s (find-symbol "*CURRENT-THREAD*" p)))
        (when (and s (boundp s)) (%co-add-special s)))
      ;; SET, not SETQ: the shim's DEFVAR is evaluated at run time, after this is baked
      (set (quote *sb-threads-up*) t)))
  t)

;;; The shim's MAKE-THREAD asks whether threads have heap regions of their own
;;; (the hosted runtime's per-thread regions, net/hosted-actors.lisp) before it
;;; reaps exited threads to free one.  Here every thread allocates in the one
;;; heap and a co-thread's slot is free the moment it ends: no regions, nothing
;;; to reap.
(defun %ha-layout-p () nil)
(defun %sb-reap-exited-threads () 0)

;;; ---------------------------------------------------------------------------
;;; THE STATIC REGION (mvm-eval.lisp %STATIC-ALLOC: memory no collector owns, for
;;; MAKE-STATIC-VECTOR and natrium's secret arena).  16 MB at the start of the low
;;; window, VA = PA #x0C000000..#x0FFFFFFF below the heap, which the stub maps (DBAT5)
;;; with the 224 MB heap on a G4e and says so in the boot info's +72 (boot-ppcmac.lisp
;;; +PPCMAC-LOW-WINDOW+); without it there is no static region.  The collector leaves
;;; alone a pointer outside its from-space, so a vector here is never moved.  Here, in
;;; the probe slot, because lib/save-image.lisp's default (0 0) is baked earlier and
;;; the last definition wins.
(defun %ppcmac-low-window () (mem-ref #x07F80048 :u32))
(defun %static-region ()
  (let ((w (%ppcmac-low-window)))
    (if (= w #x0C000000) (values w #x01000000) (values 0 0))))
