;;;; ppcmac-desk.lisp -- kiln's desk (vessel src/app.lisp) on the PowerPC Mac's own screen.
;;;;
;;;; The desk is the one the phones, the T420 and the PCs run: KILN-APP-MAIN, its windows, its loop.  This is the
;;;; machine's part of it, loaded after app.lisp: the screen, the pointer, the keyboard and mouse, window moves on
;;;; the graphics engine, and what is done while a frame waits (sound, the other threads, translation).
;;;; ppcmac-start.lisp, the boot payload's last entry (scripts/ppcmac-disk.lisp --payload), starts it.
;;;;
;;;; The framebuffer is the one Open Firmware set up, as the boot stub found it
;;;; (boot-ppcmac.lisp's boot info at #x07F80000: its VA under the stub's BATs,
;;;; width, height, bytes a row, depth).  At 32 bits a pixel is glass's own
;;;; (XRGB in a big-endian word); at 16, 1-5-5-5; at 8, an index into the 6x6x6
;;;; colour cube the stub put in the CLUT (36r + 6g + b).

(in-package :cl-user)

;;; The clock here is the timebase's low 29 bits (%TB), differences taken mod 2^29: fixnums always.
;;; GET-INTERNAL-REAL-TIME's microseconds pass ppc32's fixnums 537 s after boot, and from then on
;;; every look at it makes a bignum.
(defun %tb () (modus-int::%timebase-raw))
(defun %tb-since (then) (logand (- (%tb) then) #x1FFFFFFF))
(defun %tb-hz ()
  "Timebase ticks a second (the boot info keeps the rate >> 16, tagged)."
  (max 1 (* (ash (mem-ref #x07F80118 :u32) -1) 65536)))
(defvar *tb-khz* nil)
(defun %tb-khz () (or *tb-khz* (setq *tb-khz* (max 1 (floor (%tb-hz) 1000)))))
(defun %tb-ms (ticks) (floor ticks (%tb-khz)))

(defun %kiln-now () "app.lisp's clock, for this machine." (%tb))
(defun %kiln-since (then)
  "Microseconds since %KILN-NOW answered THEN, if that is not half a minute ago."
  (let ((d (%tb-since then)) (k (%tb-khz)))
    (if (< d 500000) (floor (* d 1000) k) (* 1000 (floor d k)))))

;;; --- Activity: this machine's figures ---------------------------------------
(defvar *act-jit* 0 "Ticks of this second spent translating")
(defvar *act-threads* 0 "... and in the other threads, as far as the loop sees it.")

(defvar *screen-base* #x09000000)
(defvar *screen-pitch* 4096)
(defvar *screen-w* 1024)
(defvar *screen-h* 768)
(defvar *screen-depth* 32)
(defvar *cube* (let ((v (make-array 256)))
                 (dotimes (i 256 v) (setf (svref v i) (floor (+ i 25) 51)))))

(defun screen-from-boot-info ()
  "The screen the boot stub found; NIL when there is none to draw on."
  (when (and (= (mem-ref #x07F80000 :u16) #x5050) (/= (mac-boot-info 4) 0))
    (setq *screen-base* (mac-boot-info 4) *screen-w* (mac-boot-info 8)
          *screen-h* (mac-boot-info 12) *screen-pitch* (mac-boot-info 16)
          *screen-depth* (mac-boot-info 20)
          *mac-screen-w* *screen-w* *mac-screen-h* *screen-h*
          *mac-mouse-x* (floor *screen-w* 2) *mac-mouse-y* (floor *screen-h* 2))
    t))

(declaim (inline screen-put screen-get))
(defun screen-put (a xrgb)
  (case *screen-depth*
    (32 (setf (mem-ref a :u32) xrgb))
    (16 (setf (mem-ref a :u16) (logior (ash (ldb (byte 5 19) xrgb) 10)
                                       (ash (ldb (byte 5 11) xrgb) 5)
                                       (ldb (byte 5 3) xrgb))))
    (t (setf (mem-ref a :u8) (+ (* 36 (svref *cube* (ldb (byte 8 16) xrgb)))
                                (* 6 (svref *cube* (ldb (byte 8 8) xrgb)))
                                (svref *cube* (ldb (byte 8 0) xrgb)))))))
(defun screen-get (a)
  (case *screen-depth* (32 (mem-ref a :u32)) (16 (mem-ref a :u16)) (t (mem-ref a :u8))))
(defun screen-raw-put (a v)
  (case *screen-depth* (32 (setf (mem-ref a :u32) v)) (16 (setf (mem-ref a :u16) v))
    (t (setf (mem-ref a :u8) v))))

(defun %payload-file (name)
  ;; a KERNEL function: named here, it compiles to a direct call (kernel
  ;; functions have no runtime symbol, so FIND-SYMBOL cannot see them)
  (modus-int::ppcmac-file name))

(defun desk-fonts ()
  "glass's default faces from the payload's bytes (glass/text would read them
   from scribe's directory, and a Mac booted from its disk has no files)."
  (let ((r (%payload-file "Go-Regular.ttf"))
        (b (%payload-file "Go-Bold.ttf")))
    (when r (setf glass::*font-regular* (scribe:open-font r)))
    ;; bold: its own face when the payload has one, else the regular face (the
    ;; network image leaves the bold out: TFTP's 32 MB)
    (when (or b r) (setf glass::*font-bold* (if b (scribe:open-font b) glass::*font-regular*)))
    ;; the listener's monospace face (glass/term reads it from glass's fonts/)
    (let ((m (%payload-file "IosevkaTerm-Regular.ttf")))
      (when m (setf glass-term::*term-fonts* (list (scribe:open-font m)))))
    (and r t)))

;;; The blit is the image's (PPCMAC-BLIT, translate-ppc's TRAP #x0570): one
;;; native loop for the rectangle, a word stored for each 4 pixels at 8 bits.
;;; The per-pixel SCREEN-PUT loop it replaced cost ~0.5 us a pixel on the
;;; PowerBook6,4 -- 0.4 s for an 8-bit screen.  At 8 bits a pixel's CLUT index
;;; comes from *CLUT-15*: the cube's index of each 5-5-5 colour.
(defvar *clut-15* nil)

(defun make-clut-15 ()
  (let ((v (make-array 32768 :element-type '(unsigned-byte 8))))
    (flet ((c (i pos) (let ((x (ldb (byte 5 pos) i)))
                        (svref *cube* (logior (ash x 3) (ash x -2))))))
      (dotimes (i 32768 v)
        (setf (aref v i) (+ (* 36 (c i 10)) (* 6 (c i 5)) (c i 0)))))))

(defun desk-blit (fb x0 y0 x1 y1)
  (unless *clut-15* (setq *clut-15* (make-clut-15)))
  (modus-int::ppcmac-blit (glass::fb-pixels fb) (glass::fb-width fb) *clut-15*
                          *screen-base* *screen-pitch* *screen-depth*
                          (max 0 x0) (max 0 y0) (min x1 *screen-w*) (min y1 *screen-h*)))

;;; --- the pointer ---------------------------------------------------------------
(defparameter *arrow*
  '("2          " "22         " "212        " "2112       " "21112      "
    "211112     " "2111112    " "21111112   " "211111112  " "2111111112 "
    "21111122222" "2112112    " "212 2112   " "22  2112   " "2    2112  " "     222   "))
(defvar *under* (make-array 176 :initial-element 0))
(defvar *under-at* nil)

(defun %spx (x y) (+ *screen-base* (* y *screen-pitch*) (* x (floor *screen-depth* 8))))

(defun pointer-hide ()
  (when *under-at*
    (destructuring-bind (x . y) *under-at*
      (dotimes (r 16)
        (dotimes (c 11)
          (let ((sx (+ x c)) (sy (+ y r)))
            (when (and (< sx *screen-w*) (< sy *screen-h*))
              (screen-raw-put (%spx sx sy) (svref *under* (+ (* r 11) c))))))))
    (setq *under-at* nil)))

(defun pointer-show (x y)
  (dotimes (r 16)
    (let ((line (nth r *arrow*)))
      (dotimes (c 11)
        (let ((sx (+ x c)) (sy (+ y r)))
          (when (and (< sx *screen-w*) (< sy *screen-h*))
            (let ((a (%spx sx sy)))
              (setf (svref *under* (+ (* r 11) c)) (screen-get a))
              (case (char line c)
                (#\2 (screen-put a #x000000))
                (#\1 (screen-put a #xFFFFFF)))))))))
  (setq *under-at* (cons x y)))

(defvar *fb* nil "The desk's framebuffer: what a remote viewer is sent (ppcmac-net.lisp).")
(defvar *wm* nil)
(defvar *desk-turns* 0 "Passes of the desk's loop (ppcmac-slots.lisp watches a desk on trial by them).")

(defvar *desk-accel* nil
  "True: a window move the window manager marked exact goes to the screen as
   the graphics engine's copy (ppcmac-nv NV-COPY) and only the strips it
   uncovered are blitted (app.lisp *KILN-SHOW-MOVE*).  The PowerBook's desk turns it on at boot (DESK-ACCEL).")

(defun desk-accel (&optional (on t))
  "Turn the graphics engine on for the desk (NV-INIT; NIL when there is none)."
  (setq *desk-accel* (and on (or *nv-bar0* (nv-init)) t)
        *kiln-show-move* (and *desk-accel* 'desk-show-move))
  *desk-accel*)

(defun %rect-minus (x0 y0 x1 y1 cx0 cy0 cx1 cy1)
  "The rectangle X0 Y0 X1 Y1 less CX0 CY0 CX1 CY1, as up to four (x0 y0 x1 y1)."
  (let ((cx0 (max cx0 x0)) (cy0 (max cy0 y0)) (cx1 (min cx1 x1)) (cy1 (min cy1 y1)))
    (if (or (>= cx0 cx1) (>= cy0 cy1))
        (list (list x0 y0 x1 y1))
        (remove-if (lambda (r) (or (>= (first r) (third r)) (>= (second r) (fourth r))))
                   (list (list x0 y0 x1 cy0) (list x0 cy1 x1 y1)
                         (list x0 cy0 cx0 cy1) (list cx1 cy0 x1 cy1))))))

(defun %desk-copy-on-screen (copy)
  "Replay COPY (sx sy dx dy w h) on the screen with the engine; T when done."
  (destructuring-bind (sx sy dx dy w h) copy
    (when (and *desk-accel* (>= (min sx sy dx dy) 0)
               (<= (+ (max sx dx) w) *screen-w*) (<= (+ (max sy dy) h) *screen-h*))
      (pointer-hide)                        ; else the copy would carry it along
      ;; the processor's screen writes must have landed before the engine reads
      ;; them: a read from the screen waits for every earlier write.  Without it a
      ;; fast drag on the PowerBook copied stale rows (stripes down the window).
      (modus-int::ppcmac-sync)
      (mem-ref *screen-base* :u32)
      (and (nv-copy sx sy dx dy w h) (nv-sync)))))

;;; What a remote viewer reads (vessel zero-rfbs, served by ppcmac-net's MAC-VNC-SERVE): the
;;; same three things the T420's desk keeps -- a draw counter, a stamp per row, and a ring of
;;; the columns drawn -- so a look with nothing drawn is one compare and an update copies only
;;; the band that was painted.  Kept by %KILN-BLIT-REGION and DESK-SHOW-MOVE, which see every rectangle painted.
(defvar *kz-damage* 0)
(defvar *kz-row-gen* nil)
(defvar *kz-rects* (make-array 64 :initial-element 0) "Ring of x0 x1 pairs.")
(defvar *kz-rect-next* 0)

(defun desk-stamp (x0 y0 x1 y1)
  "Rows Y0..Y1-1 (columns X0..X1-1) of *FB* were painted."
  (let ((gens (or *kz-row-gen* (setq *kz-row-gen* (make-array *screen-h* :initial-element 0))))
        (g (incf *kz-damage*))
        (k (* 2 (mod *kz-rect-next* (floor (length *kz-rects*) 2)))))
    (loop for y from (max 0 y0) below (min y1 *screen-h*) do (setf (svref gens y) g))
    (setf (svref *kz-rects* k) (max 0 x0) (svref *kz-rects* (+ k 1)) (min x1 *screen-w*))
    (incf *kz-rect-next*)))

(defun desk-show (fb x0 y0 x1 y1)
  "Columns X0..X1-1, rows Y0..Y1-1 of FB to the screen.  The pointer comes down first only when they reach it:
   taking it down for every paint made it blink at each key and at each tick of the clock."
  (when (and *under-at*
             (destructuring-bind (px . py) *under-at*
               (and (< x0 (+ px 11)) (< px x1) (< y0 (+ py 16)) (< py y1))))
    (pointer-hide))
  (desk-blit fb x0 y0 x1 y1))

(defvar *desk-painted* nil "True when this pass of the loop put something on the screen.")

(defun %kiln-blit-region (fb k x0 y0 x y w h)
  "app.lisp's, for this screen: the desk is the screen at 1x (K is 1) from its top left (X0 and Y0 are 0)."
  (declare (ignore k x0 y0))
  (setq *desk-painted* t)
  (desk-stamp x y (+ x w) (+ y h))
  (desk-show fb x y (+ x w) (+ y h)))

(defun desk-show-move (fb damage copy)
  "*KILN-SHOW-MOVE*: a window move the window manager marked exact, COPY by the engine and the rest of DAMAGE
   from FB.  T when done."
  (when (%desk-copy-on-screen copy)
    (destructuring-bind (x0 y0 x1 y1) damage
      (destructuring-bind (sx sy dx dy w h) copy
        (declare (ignore sx sy))
        (setq *desk-painted* t)
        (desk-stamp x0 y0 x1 y1)
        (dolist (r (%rect-minus x0 y0 x1 y1 dx dy (+ dx w) (+ dy h)))
          (destructuring-bind (rx0 ry0 rx1 ry1) r (desk-show fb rx0 ry0 rx1 ry1)))))
    t))

;;; --- app.lisp's calls to its platform -----------------------------------------
(defun %kiln-sys (n a b c &optional (d 0) (e 4))
  (declare (ignore b d e))
  (case n
    (1001 (case a (0 *screen-w*) (1 *screen-h*) (t 1)))
    (1002 (pointer-hide) (desk-fill c) 0)
    (1008 -1)                             ; no wait for the display's refresh
    (1010 1)                              ; no speaker for the desk's mixer (ppcmac-sound.lisp is its own)
    (t 0)))

(defun desk-fill (xrgb)
  (dotimes (y *screen-h*)
    (dotimes (x *screen-w*) (screen-put (%spx x y) xrgb))))

;;; --- input ---------------------------------------------------------------------
(defvar *desk-buttons* 0 "The buttons of the last pointer event %COALESCE-POINTER saw.")

(defun %coalesce-pointer (events)
  "EVENTS less every pointer event the next one supersedes: one with the buttons of
   the event before it and of the one after is only a position on the way.  A drag
   step costs the window manager tens of milliseconds on a G4; taken one per queued
   event, a fast drag fell behind the pointer.  Button changes and keys keep their
   order -- and a PRESS keeps its place: dropped for the motion after it, a quick
   drag pressed where the pointer had got to, off the title bar it began on."
  (loop for (e . rest) on events
        for pointer = (eq (first e) :pointer)
        for changed = (and pointer (not (eql (second e) *desk-buttons*)))
        when pointer do (setq *desk-buttons* (second e))
        unless (and pointer (not changed) rest
                    (eq (first (first rest)) :pointer)
                    (eql (second e) (second (first rest))))
          collect e))

(defvar *desk-moved* nil "True when the pointer moved since it was last drawn.")
(defvar *desk-last-idle* t "True when the last pass had no event and painted nothing.")

;;; The T420's idle hooks run between its desk's frames.  Here they run on a thread of their own
;;; (ppcmac-gateway.lisp), and one that looks at the desk's windows has that done on the desk's.
(defun %desk-thread-id () (if (modus-int::%co-active-p) modus-int::*co-current* 0))
(defvar *desk-thread* nil "The desk's thread, as %DESK-THREAD-ID has it.")
(defvar *ps-on-desk* 'desk-call "pc-session.lisp's: how its windows are looked at.")
(defvar *desk-asked* nil "A function another thread wants called on the desk's, until it has been.")
(defvar *desk-asking* (sb-thread:make-mutex :name "asking the desk"))
(defun desk-call (f)
  "F called on the desk's thread, between two passes, and waited for: its value, or NIL after ten seconds."
  (if (eql *desk-thread* (%desk-thread-id))
      (funcall f)
      (sb-thread:with-recursive-lock (*desk-asking*)
        (let* ((done nil) (v nil) (g (lambda () (unwind-protect (setq v (funcall f)) (setq done t)))))
          (setq *desk-asked* g)
          (loop repeat 1000 until done do (modus-int::%sleep-ms 10))
          (when (eq *desk-asked* g) (setq *desk-asked* nil))
          v))))

(defvar *desk-inputs* 0 "Passes that found a key or the mouse.")
(defvar *desk-on-input* nil "Called at the next of them, or NIL (ppcmac-power.lisp).")
(defun desk-take-input (desk)
  "*KILN-TAKE-INPUT*: what the keyboard and the mouse sent, to the window manager."
  (incf *desk-turns*)
  (let ((f *desk-asked*))
    (when f (setq *desk-asked* nil) (funcall f)))
  (mac-input-poll)
  (let ((es (%coalesce-pointer (loop for e = (mac-next-event) while e collect e))))
    (setq *desk-painted* nil *desk-last-idle* (null es))
    (when es
      (incf *desk-inputs*)
      (let ((f *desk-on-input*)) (when f (setq *desk-on-input* nil) (funcall f))))
    (dolist (e es (length es))
      (case (first e)
        (:pointer (setq *desk-moved* t) (%kiln-desk-pointer desk (second e) (third e) (fourth e)))
        (:key (unless (and *t4-key-filter* (funcall *t4-key-filter* (third e) (if (second e) 8 9)))
                (%kiln-desk-typed desk (second e) (third e))))))))

(defun desk-pointer-follow ()
  "The pointer drawn again, when it moved or a paint took it down."
  (when (and (or *desk-moved* (null *under-at*)) (not *t4-pointer-off*))
    (setq *desk-moved* nil)
    (pointer-hide)
    (pointer-show *mac-mouse-x* *mac-mouse-y*)))

;;; --- translation while idle ------------------------------------------------
;;; The native tier translates a function at its FIRST CALL (jit-ppc-native
;;; %NPPC-FIRST-CALL-STUB), so the first menu, the first window, the first key
;;; in the listener each paid for translating what it ran: 1.3 s for a first
;;; root menu under QEMU, 5 ms once translated.  Idle turns translate what
;;; nothing has called yet, a module at a time, through COMPILE's own step
;;; (%JIT-EAGER-ALL with a name).  Between frames, from the loop's wait.
(defvar *jit-todo* :unset "DEFUN names whose modules are still to translate.")
(defvar *desk-warm-at* nil
  "Seconds from boot to the end of the idle translation: the desk runs at full
   speed from then on (before it, a first use pays for translating what it runs).")

(defvar *idle-jit-ms* 20 "Translation one idle turn may spend, in milliseconds.")

(defvar *idle-jit-reserve* #x400000
  "Bytes of the native code area the idle translation leaves free, for what is
   CALLED later: filling it in the registry's order, a PowerBook's desk spent
   all 18 MB on SBCL shims, cram and cl-transport it never calls, and 323
   modules called later -- the window manager's pointer accessors among them --
   stayed interpreted for good (2026-12-12).  What is left past the reserve
   is translated at its first call.")

(defun %jit-area-free ()
  "Bytes left in the native code area (a lot, before the tier is up)."
  (or (ignore-errors (- modus-int::*nppc-end* modus-int::*nppc-ptr*)) #x7FFFFFF))

(defun %jit-pending-names ()
  (let ((todo nil))
    (maphash (lambda (k v) (unless (modus-int::%nppc-done-p (first v)) (push k todo)))
             modus-int::*jit-module-registry*)
    todo))

(defun desk-idle-jit ()
  "Translate pending modules for up to *IDLE-JIT-MS*.  T while any remain."
  (when (eq *jit-todo* :unset)
    (setq *jit-todo* (or (ignore-errors (%jit-pending-names)) nil)))
  (unless *jit-todo* (return-from desk-idle-jit nil))
  (let ((end (+ (get-internal-real-time)
                (* *idle-jit-ms* (floor internal-time-units-per-second 1000)))))
    (loop while (and *jit-todo* (< (get-internal-real-time) end))
          do (if (< (%jit-area-free) *idle-jit-reserve*)
                 (setq *jit-todo* nil)          ; the rest waits for a first call
                 (ignore-errors (modus-int::%jit-eager-all (pop *jit-todo*))))
             (unless (or *jit-todo* *desk-warm-at*) (desk-warm))))
  (and *jit-todo* t))

(defun desk-warm ()
  "The warm-up is over: note when, and say so -- a tone, and a line on the
   serial port."
  (setq *desk-warm-at* (floor (get-internal-real-time) internal-time-units-per-second))
  (modus-int::write-string-serial "glass.wm: warm") (modus-int::write-char-serial 10)
  ;; SOUND-TONE's closure, not one of our own: a closure like it defined in this
  ;; file (a two-note chime) broke the boot while the file loaded -- a hang, a
  ;; collector to-space overflow, once QEMU itself crashed -- though the same
  ;; defun compiles at the REPL.  Open: bis/ variants K (fails) and L (boots).
  (ignore-errors (when *snd-codec* (sound-tone 880 200))))

(defun serial-byte-waiting-p ()
  "A byte has arrived on the ESCC's channel A (RR0 bit 0): someone at a serial
   console wants the REPL."
  (logtest (mem-ref #x08013020 :u8) 1))

;;; SSH beside the desk, on cooperative threads (net/ppcmac-threads.lisp).  An
;;; image built with MODUS_NET_BUILD=1 MODUS_SSH_BUILD=1 (and MODUS_NET_NOAUTO=1:
;;; nothing networked before the desk) has the GMAC driver, the IP stack, the
;;; synchronous SSH server and the threads.  DESK-NET-START spawns one thread
;;; that asks DHCP for an address and then serves SSH; every wait of the net
;;; stack ends in IO-DELAY, which yields, and the desk (thread 0) yields once a
;;; pass.  Without such an image DESK-NET-START does nothing.
;; INTERN, not FIND-SYMBOL: a kernel function's symbol exists in MODUS-INT only
;; once something has read or interned its name (the kernel finds its functions
;; by name), so FIND-SYMBOL missed CO-SPAWN in a fresh image.
(defun %kernel-fn (name) (let ((s (intern name "MODUS-INT"))) (and (fboundp s) s)))

(defvar *desk-co-yield* nil)

(defvar *desk-yield-at* 0)
(defvar *desk-busy-yield-ms* 50
  "While the desk is busy (the last turn had input or painted), the other threads
   run at most once in this many milliseconds.  Yielding every turn gave the
   network thread ~10 ms a turn -- as much as a whole drag step took on a G4.")

(defun desk-co-yield ()
  (when *desk-co-yield*
    (let ((now (%tb)))                    ; fixnum ticks (Activity's clock, below)
      (when (or *desk-last-idle*
                (> (logand (- now *desk-yield-at*) #x1FFFFFFF)
                   (* *desk-busy-yield-ms* (floor (%tb-hz) 1000))))
        (setq *desk-yield-at* now)
        (funcall *desk-co-yield*)))))

(defvar *desk-idle-wait-ms* 4
  "How often the desk looks for input and at the sound while it waits for the next frame (the trackpad reports
   every ~14 ms).  Looking again at once, an idle PowerBook spent a fifth of the processor on the scheduler's
   switches (2026-12-12).")

(defvar *desk-wait-fns* :unset "(%CO-WAIT . %CO-DEADLINE), or NIL without threads.")

(defun desk-wait-slice (ms)
  "Wait MS, the other threads running meanwhile.  Their overrun is charged to them (Activity)."
  (when (eq *desk-wait-fns* :unset)
    (let ((w (%kernel-fn "%CO-WAIT")) (d (%kernel-fn "%CO-DEADLINE")))
      (setq *desk-wait-fns* (and w d (cons w d)))))
  (if (and *desk-wait-fns* *desk-co-yield*)
      (let ((at (%tb)))
        (funcall (car *desk-wait-fns*) :wake 0 0 (funcall (cdr *desk-wait-fns*) ms))
        ;; a wait ends at a tick of the scheduler's clock, and a PowerBook's has 281 a second: 4 ms are two, 7.1
        (let* ((hz (max 1 (modus-int::cntfrq))) (most (ceiling (* 1000 (modus-int::%co-ticks ms)) hz))
               (over (- (%tb-since at) (* (+ most 1) (%tb-khz)))))
          (when (plusp over) (incf *act-threads* over))))
      (let ((at (%tb)) (n (* ms (%tb-khz))))
        (loop until (>= (%tb-since at) n)))))

(defun %kiln-frame-wait (left)
  "app.lisp's wait for the next frame, LEFT milliseconds from now: the pointer, the sound and the other threads,
   and after an idle pass translation.  An event ends the wait of an idle desk."
  (desk-pointer-follow)
  (when *desk-painted* (setq *desk-last-idle* nil))
  (sound-pump)                            ; ppcmac-sound: refill played periods
  (let ((at (%tb)) (idle *desk-last-idle*))
    (when (and idle (desk-idle-jit)) (incf *act-jit* (%tb-since at)))
    (let ((y (%tb))) (desk-co-yield) (incf *act-threads* (%tb-since y)))
    (loop (let ((more (- left (%tb-ms (%tb-since at)))))
            (when (< more 2) (return))
            (desk-wait-slice (min more *desk-idle-wait-ms*))
            (sound-pump)
            (when idle
              (mac-input-poll)
              (when *mac-events* (return))))))
  (when (or *desk-once* (serial-byte-waiting-p)) (throw 'desk :serial)))

(defun desk-net-start ()
  ;; (not a variable named YIELD: that name is the scheduler's, MODUS-INT's)
  (let ((pipeline (%kernel-fn "RUN-NET-PIPELINE")) (boot (%kernel-fn "SSH-BOOT"))
        (serve (%kernel-fn "MAC-NET-SERVE"))      ; ppcmac-net.lisp: the T420's stack
        (spawn (%kernel-fn "CO-SPAWN")) (co-yield-fn (%kernel-fn "CO-YIELD")))
    (when (and pipeline boot spawn co-yield-fn)
      (setq *desk-co-yield* co-yield-fn)
      (funcall spawn (if serve
                         (lambda () (funcall serve))
                         (lambda () (when (funcall pipeline) (funcall boot)))))
      ;; the data volume, and the nostr gateway if its settings are there (ppcmac-gateway.lisp)
      (let* ((p (find-package "PPCMAC-GATEWAY")) (f (and p (find-symbol "BOOT" p))))
        (when (and f (fboundp f)) (funcall f))))))

(defun %act-heap-mb ()
  "(values USED SIZE): region 0's from-space, megabytes -- how far allocation has
   run into it (a fresh object's address), and its size.  With the in-place
   collector (to_start is from_start) an address says nothing: what its last
   marking found alive, in the word +PPC-IGC-LIVE+."
  (ignore-errors
   (let ((r (modus-int::%gc-region-0)) (k (modus-int::%gc-meta-scale)))
     (values (if (= (modus-int::%gc-meta-read r k) (modus-int::%gc-meta-read (+ r 8) k))
                 (ash (mem-ref #x10000E70 :u32) -20)
                 (floor (- (logand (modus-int::%val->word (make-array 1)) -16)
                           (modus-int::%gc-meta-read r k))
                        #x100000))
             (floor (modus-int::%gc-meta-read (+ r #x10) k) #x100000)))))

(defun %act-threads ()
  "(values LIVE WAITING): the cooperative threads, this one included."
  (let ((live 0) (waiting 0))
    (ignore-errors
     (when (modus-int::%co-active-p)
       (dotimes (i (modus-int::%co-max))
         (when (eql (svref modus-int::*co-state* i) 1)
           (incf live)
           (when (svref modus-int::*co-wait-on* i) (incf waiting))))))
    (values (max 1 live) waiting)))

(defun desk-activity-more (sm)
  "*KILN-ACTIVITY-MORE*: the other threads and the translation are not idle time, the heap as this collector
   counts it, and the threads."
  (let ((jit (floor (%tb-ms *act-jit*) 10)) (threads (floor (%tb-ms *act-threads*) 10)) (desk (getf sm :busy)))
    (setq *act-jit* 0 *act-threads* 0)
    (multiple-value-bind (used size) (%act-heap-mb)
      (multiple-value-bind (live waiting) (%act-threads)
        (list* :busy (min 100 (+ desk jit threads)) :desk desk :threads threads :jit jit
               :used (or used 0) :size (or size 0)
               :lines (list (format nil "Processor: desk ~D%, threads ~D%, translating ~D%~@[; warm at ~D s~]"
                                    desk threads jit *desk-warm-at*)
                            (format nil "Threads: ~D live, ~D waiting" live waiting))
               sm)))))

;;; --- the desk's start -----------------------------------------------------------
;; Memory's walk (vessel memory-app.lisp) reads the collector's kind map (translate-ppc.lisp
;; +PPC-GC-KIND-BIAS+: the kind byte of A at #x1EC00000 + A/16) -- this collector publishes no cons bitmap
(when (boundp '*mem-kind-map*) (setq *mem-kind-map* #x1EC00000))

(defun %kiln-gen-gc-start () "app.lisp's: the in-place collector needs no old space made for it." nil)

(defun desk-setup (desk dw dh)
  "app.lisp's desk-setup hook."
  (declare (ignore dh))
  (setq *wm* desk *fb* (%kiln-desk-fb desk))
  ;; Lisp: a listener in a window.  No listener thread (glass-repl:*listener* NIL):
  ;; a form is evaluated in place, on this thread -- the image's main one
  (%kiln-desk-register-app desk "Lisp" 'glass-repl:repl-app :width 640 :height 400)
  ;; as the T420's desk starts (t420-settings.lisp %T4S-FIRST-WINDOWS)
  (setq *kiln-desk-first-windows* (list (list "Station Clock" 16 48)
                                        (list "Activity" (max 16 (- dw 460 16)) 48))))

(defvar *desk-once* nil "True when the loop is to end after its first frame.")
(defun desk (&key once)
  "The desk on the screen, until a byte arrives on the serial port (it is left for the REPL to read), or for one
   frame.  \"glass.wm: up\" on the serial port says that the first is shown."
  (unless (screen-from-boot-info) (error "no screen: the firmware named no framebuffer"))
  (setq *desk-thread* (%desk-thread-id))
  (mac-input-init)
  (desk-fonts)
  (setq *kiln-wm-scale* 1
        *kiln-clock-fps* 15
        *kiln-take-input* 'desk-take-input
        *kiln-activity-more* 'desk-activity-more
        *desk-once* once *under-at* nil *kz-row-gen* nil)
  (push (lambda () (modus-int::write-string-serial "glass.wm: up") (modus-int::write-char-serial 10)) *kiln-frame-queue*)
  (pushnew 'desk-setup *kiln-desk-setup-hooks*)
  ;; the graphics engine for window moves, when there is one (checked
  ;; pixel-exact on a PowerBook6,4's NV34, 2026-12-07)
  (ignore-errors (desk-accel))
  (catch 'desk (kiln-app-main :top 0 :bottom 0 :media nil)))
