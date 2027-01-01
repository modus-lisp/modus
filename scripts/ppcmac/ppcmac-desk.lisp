;;;; ppcmac-desk.lisp -- glass.wm on the PowerPC Mac's own screen.
;;;;
;;;; The last entry of the boot payload (scripts/ppcmac-disk.lisp --payload):
;;;; glass, scribe and glass/wm-core are already loaded (natively, under the
;;;; image's PPC tier), and ppcmac-input.lisp's CUDA/ADB keyboard and mouse.
;;;; The framebuffer is the one Open Firmware set up, as the boot stub found it
;;;; (boot-ppcmac.lisp's boot info at #x07F80000: its VA under the stub's BATs,
;;;; width, height, bytes a row, depth).  At 32 bits a pixel is glass's own
;;;; (XRGB in a big-endian word); at 16, 1-5-5-5; at 8, an index into the 6x6x6
;;;; colour cube the stub put in the CLUT (36r + 6g + b).
;;;;
;;;; Each turn: CUDA's packets become pointer and key events for the window
;;;; manager, WM-TICK composites, and the damaged rectangle is copied to the
;;;; screen; the pointer is drawn over it (an RFB client draws its own; a screen
;;;; needs one), with the pixels under it put back when it moves.

(in-package :cl-user)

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

;;; --- the desk ------------------------------------------------------------------
(defvar *fb* nil)
(defvar *wm* nil)
(defvar *desk-turns* 0)
(defvar *kiln-input-at* 0 "When somebody last touched the desk (internal real time).")

;; The clock's hand sweeps: drawn at every turn of the desk it was all a G4 did.
(defvar *mac-clock-fps* 15 "How often a second the Station Clock is drawn.")
(defun mac-station-clock (fb)
  (let* ((all (multiple-value-list (funcall (find-symbol "STATION-CLOCK-APP" "GLASS.DESK") fb
                                            :zone (and (boundp '*kiln-time-zone*) (symbol-value '*kiln-time-zone*)))))
         (draw (third all)) (at nil))
    (setf (third all)
          (lambda ()
            (let ((now (%tb)))
              (when (or (null at) (>= (logand (- now at) #x1FFFFFFF) (floor (%tb-hz) (max 1 *mac-clock-fps*))))
                (setq at now)
                (funcall draw)))))
    (values-list all)))

(defun desk-make ()
  (desk-fonts)
  (setq *fb* (glass:make-framebuffer *screen-w* *screen-h* 0)
        *wm* (glass.wm:make-wm *fb*))
  ;; the desk's applications on the root menu (Media needs a player: not here)
  (dolist (a glass.desk:*standard-apps*)
    (unless (string= (first a) "Media")
      (glass.wm:wm-register-app *wm* (first a) (second a)
                                :width (getf (cddr a) :width 400) :height (getf (cddr a) :height 300))))
  ;; Lisp: a listener in a window.  No listener thread (glass-repl:*listener* NIL):
  ;; a form is evaluated in place, on this thread -- the image's main one
  (glass.wm:wm-register-app *wm* "Lisp" 'glass-repl:repl-app :width 640 :height 400)
  ;; Activity: where the processor goes, the heap, the threads (below, with DESK-PASS)
  (glass.wm:wm-register-app *wm* "Activity" 'activity-app :width 460 :height 500)
  ;; (the menu's other apps are glass.desk's; this one is there already where glass lists it)
  (unless (find "Station Clock" glass.desk:*standard-apps* :key #'first :test #'string=)
    (glass.wm:wm-register-app *wm* "Station Clock" 'mac-station-clock :width 300 :height 300))
  ;; the kiln desk's other windows that come as setup hooks (vessel memory-app.lisp: Memory)
  (dolist (h *kiln-desk-setup-hooks*)
    (ignore-errors (funcall h *wm* *screen-w* *screen-h*)))
  ;; what an app installed later registers with (vessel pc-files.lisp PC-INSTALL-PEAS)
  (setq *kiln-desk* *wm* *kiln-desk-size* (cons *screen-w* *screen-h*))
  (glass.wm:wm-redraw *wm*)
  *wm*)

;;; The kiln desk's app protocol, for its windows that load here (vessel
;;; memory-app.lisp): a register call, the setup hooks, and the frame queue --
;;; thunks run one a turn, after the turn's frame is shown (Memory's "Now" shows
;;; "Walking..." first, then walks).
(defvar *kiln-desk-setup-hooks* nil)
(defvar *kiln-frame-queue* nil)
(defvar *kiln-desk* nil)
(defvar *kiln-desk-size* nil)
(defun %kiln-desk-register-app (desk label make-fn &key (width 400) (height 300) density-aware)
  (declare (ignore density-aware))
  (glass.wm:wm-register-app desk label make-fn :width width :height height))
;; Memory's walk reads the collector's kind map (translate-ppc.lisp +PPC-GC-KIND-BIAS+:
;; the kind byte of A at #x1EC00000 + A/16) -- this collector publishes no cons bitmap
(when (boundp '*mem-kind-map*) (setq *mem-kind-map* #x1EC00000))

(defvar *desk-accel* nil
  "True: a window move the window manager marked exact goes to the screen as
   the graphics engine's copy (ppcmac-nv NV-COPY) and only the strips it
   uncovered are blitted.  The PowerBook's desk turns it on at boot (DESK-ACCEL).")

(defun desk-accel (&optional (on t))
  "Turn the graphics engine on for the desk (NV-INIT; NIL when there is none)."
  (setq *desk-accel* (and on (or *nv-bar0* (nv-init)) t)))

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
;;; the band that was painted.  Kept by DESK-PRESENT, which sees every rectangle painted.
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

(defun desk-present ()
  "Copy what the window manager painted to the screen.  The pointer comes down
   first only when the painted rectangle reaches it: taking it down for every
   paint made it blink at each key and at each tick of the clock.  A move the
   window manager marked exact is the engine's copy, when *DESK-ACCEL*."
  (multiple-value-bind (frameno d copy mark exact) (glass:fb-take-frame *fb*)
    (declare (ignore frameno mark))
    (when d
      (multiple-value-bind (x0 y0 x1 y1)
          (if (eq d :full)
              (values 0 0 *screen-w* *screen-h*)
              (values (first d) (second d) (third d) (fourth d)))
        (desk-stamp x0 y0 x1 y1)
        (let ((rects (if (and exact copy (not (eq d :full)) (%desk-copy-on-screen copy))
                         (destructuring-bind (sx sy dx dy w h) copy
                           (declare (ignore sx sy))
                           (%rect-minus x0 y0 x1 y1 dx dy (+ dx w) (+ dy h)))
                         (list (list x0 y0 x1 y1)))))
          (dolist (r rects)
            (destructuring-bind (rx0 ry0 rx1 ry1) r
              (when (and *under-at*
                         (destructuring-bind (px . py) *under-at*
                           (and (< rx0 (+ px 11)) (< px rx1) (< ry0 (+ py 16)) (< py ry1))))
                (pointer-hide))
              (desk-blit *fb* rx0 ry0 rx1 ry1)))))
      t)))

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

(defvar *desk-last-idle* t "What the last DESK-TURN returned: T when nothing happened.")

(defun desk-turn ()
  "One turn: input, the window manager, the screen.  T when nothing happened
   (no event, nothing painted): an idle turn."
  (let ((t0 (and *act-acc* (%tb))))     ; Activity's split of the turn, when it counts
    (mac-input-poll)
    (sound-pump)                          ; ppcmac-sound: refill played periods
    (incf *desk-turns*)
    (let ((moved nil) (events nil)
          (es (%coalesce-pointer (loop for e = (mac-next-event) while e collect e))))
      (when t0 (%act-add :input (%tb-since t0)) (%act-add :events (length es)) (setq t0 (%tb)))
      (loop for e in es
            do (setq events t *kiln-input-at* (get-internal-real-time))
               (case (first e)
                 (:pointer (glass.wm:wm-pointer *wm* (second e) (third e) (fourth e)) (setq moved t))
                 (:key (glass.wm:wm-key *wm* (second e) (third e)))))
      (glass.wm:wm-tick *wm*)
      (when t0 (%act-add :tick (%tb-since t0)) (setq t0 (%tb)))
      (let ((painted (desk-present)))
        ;; drawn again when it moved or a paint took it down (PAINTED alone: no)
        (when (or moved (null *under-at*))
          (pointer-hide)
          (pointer-show *mac-mouse-x* *mac-mouse-y*))
        (when t0 (%act-add :show (%tb-since t0)) (when painted (%act-add :frames 1)))
        (when *kiln-frame-queue*
          (let ((f (pop *kiln-frame-queue*)))   ; its error is its own, not the desk's end
            (handler-case (funcall f) (error (c) (desk-say "frame queue" c)))))
        (setq *desk-last-idle* (not (or events painted)))))))

;;; --- translation while idle ------------------------------------------------
;;; The native tier translates a function at its FIRST CALL (jit-ppc-native
;;; %NPPC-FIRST-CALL-STUB), so the first menu, the first window, the first key
;;; in the listener each paid for translating what it ran: 1.3 s for a first
;;; root menu under QEMU, 5 ms once translated.  Idle turns translate what
;;; nothing has called yet, a module at a time, through COMPILE's own step
;;; (%JIT-EAGER-ALL with a name).  Between turns, from DESK's loop: from inside
;;; a turn, translation broke the image (the REPL after it failed every form).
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
;;; turn.  Without such an image DESK-NET-START does nothing.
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
  "After an idle turn the desk waits this long (the other threads run meanwhile)
   before the next.  Turning again at once, an idle PowerBook desk took ~4500
   turns a second, consing ~200 bytes each (a 1.2 MB/s sawtooth) and spending a
   fifth of the processor on the scheduler's switches, for input the trackpad
   reports every ~14 ms (2026-12-12).")

(defvar *desk-wait-fns* :unset "(%CO-WAIT . %CO-DEADLINE), or NIL without threads.")

(defun desk-idle-wait ()
  "Wait *DESK-IDLE-WAIT-MS* after an idle turn -- not without the threads."
  (when (eq *desk-wait-fns* :unset)
    (let ((w (%kernel-fn "%CO-WAIT")) (d (%kernel-fn "%CO-DEADLINE")))
      (setq *desk-wait-fns* (and w d (cons w d)))))
  (when (and *desk-wait-fns* *desk-co-yield* *desk-last-idle*
             (plusp *desk-idle-wait-ms*))
    (funcall (car *desk-wait-fns*) :wake 0 0
             (funcall (cdr *desk-wait-fns*) *desk-idle-wait-ms*))))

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

;;; --- Activity ----------------------------------------------------------------
;;; The kiln desk's Activity window (vessel src/app.lisp) for this desk: the last
;;; two minutes, a sample a second, of where the processor went -- the desk's
;;; own turns, the other threads (cooperative: their time is the desk loop's
;;; DESK-CO-YIELD), translation while idle -- region 0's heap, the frames shown,
;;; and the last second's turn split into input, windows and show; the threads
;;; and the open windows as they are now.  The loop counts only while an
;;; Activity window is open (*ACT-VIEWERS*).
;;;
;;; The clock is the timebase's low 29 bits (%TB), differences taken mod 2^29:
;;; fixnums always.  GET-INTERNAL-REAL-TIME's microseconds pass ppc32's fixnums
;;; 537 s after boot, and from then every mark made a bignum -- three a turn.
(defconstant +act-len+ 120)
(defvar *act* (make-array +act-len+ :initial-element nil) "The samples, a ring.")
(defvar *act-n* 0 "Samples taken so far.")
(defvar *act-viewers* 0 "Open Activity windows.")
(defvar *act-acc* nil "The second being counted: a plist, or NIL when nobody watches.")
(defvar *act-last* 0 "When the last %ACT-MARK charged its time (a %TB).")
(defvar *act-pass-at* 0 "When this pass began (a %TB).")

(defun %tb () (modus-int::%timebase-raw))
(defun %tb-since (then) (logand (- (%tb) then) #x1FFFFFFF))
(defun %tb-hz ()
  "Timebase ticks a second (the boot info keeps the rate >> 16, tagged)."
  (max 1 (* (ash (mem-ref #x07F80118 :u32) -1) 65536)))
(defun %tb-ms (ticks) (floor ticks (max 1 (floor (%tb-hz) 1000))))

(defun %act-sample (k)
  "The Kth newest sample (0 the latest), or NIL."
  (and (< k (min *act-n* +act-len+))
       (svref *act* (mod (- *act-n* 1 k) +act-len+))))

(defun %act-start ()
  (let ((now (%tb)))
    (setq *act-last* now
          *act-acc* (list :t0 now :desk 0 :threads 0 :jit 0 :idle 0 :turns 0
                          :input 0 :events 0 :tick 0 :show 0 :frames 0 :max 0
                          :gc (modus-int::%gc-epoch)))))

(defun %act-mark (key)
  "Charge the time since the last mark to KEY."
  (when *act-acc*
    (let ((now (%tb)))
      (setf (getf *act-acc* key) (+ (getf *act-acc* key) (logand (- now *act-last*) #x1FFFFFFF)))
      (setq *act-last* now))))

(defun %act-add (key n)
  (when *act-acc* (setf (getf *act-acc* key) (+ (getf *act-acc* key) n))))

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

(defun %act-second ()
  "Once a second's counting is done: its sample into the ring, and a new second."
  (let ((s *act-acc*))
    (when s
      (let ((el (%tb-since (getf s :t0))) (hz (%tb-hz)))
        (when (>= el hz)
          (let ((per (max 1 (floor el 100))))
            (flet ((pc (key) (max 0 (min 100 (round (getf s key) per))))
                   (ms (key) (%tb-ms (getf s key))))
              (multiple-value-bind (used size) (%act-heap-mb)
                (multiple-value-bind (live waiting) (%act-threads)
                  (let* ((desk (pc :desk)) (threads (pc :threads)) (jit (pc :jit))
                         (sm (list :desk desk :threads threads :jit jit
                                   :busy (min 100 (+ desk threads jit))
                                   :turns (getf s :turns)
                                   :fps (getf s :frames) :max (ms :max)
                                   :input (ms :input) :events (getf s :events)
                                   :tick (ms :tick) :show (ms :show)
                                   :gc (logand (- (modus-int::%gc-epoch) (getf s :gc)) #xFFFF)
                                   :used (or used 0) :size (or size 0)
                                   :heap (if (and used size (plusp size)) (round (* 100 used) size) 0)
                                   :live live :waiting waiting
                                   :actors (or (ignore-errors (length (modus-int::actors-status))) 0))))
                    (setf (svref *act* (mod *act-n* +act-len+)) sm)
                    (setq *act-n* (+ *act-n* 1)))))))
          (%act-start))))))

(defun desk-pass ()
  "One pass of the desk's loop: a turn, translation when it was idle, the other
   threads' turn -- each charged to Activity's second when it counts."
  (when *act-acc* (setq *act-pass-at* (%tb)))
  (let ((idle (desk-turn)))
    (when *act-acc* (incf (getf *act-acc* :turns)))
    (%act-mark (if idle :idle :desk))
    (when idle (desk-idle-jit) (%act-mark :jit)))
  (desk-co-yield)
  (%act-mark :threads)
  (when *act-acc*
    (let ((p (%tb-since *act-pass-at*)))
      (when (> p (getf *act-acc* :max)) (setf (getf *act-acc* :max) p))))
  ;; the wait is idle time, though the other threads may run in it
  (desk-idle-wait)
  (%act-mark :idle)
  (%act-second))

;; A bar is some 4 x 40 pixels: as FB-RECT, a FILL a row, a graph's 120 took a PowerBook 24 ms,
;; and the window's three were the hitch it gave the desk every second.
(defun %act-bar (fb x0 y0 x1 y1 color)
  "The columns X0..X1-1, rows Y0..Y1-1 of FB (an :XRGB one, no clip box) in COLOR."
  (let ((px (glass:fb-pixels fb)) (w (glass:fb-width fb)))
    (declare (type (simple-array (unsigned-byte 32) (*)) px) (fixnum w x0 y0 x1 y1 color)
             (optimize (speed 3) (safety 0)))
    (when (< x0 0) (setq x0 0))
    (when (< y0 0) (setq y0 0))
    (when (> x1 w) (setq x1 w))
    (let ((h (glass:fb-height fb))) (declare (fixnum h)) (when (> y1 h) (setq y1 h)))
    (let ((row (* y0 w)) (y y0))
      (declare (fixnum row y))
      (loop (when (>= y y1) (return))
            (let ((i (+ row x0)) (e (+ row x1)))
              (declare (fixnum i e))
              (loop (when (>= i e) (return))
                    (setf (aref px i) color) (setq i (+ i 1))))
            (setq y (+ y 1) row (+ row w))))
    nil))

(defun %act-graph (fb x y w h keys colors &optional (scale 100))
  "The samples' KEYS stacked, newest at the right, as bars in W x H at X Y; SCALE
   is the full height's value."
  (glass:fb-pane fb x y w h)
  (dotimes (q 4) (glass:fb-hline fb x (+ y (floor (* q h) 4)) w (glass:look :grid)))
  (dotimes (k (min *act-n* +act-len+))
    (let* ((sm (%act-sample k))
           (x1 (+ x (- w (floor (* (1+ k) w) +act-len+))))
           (x2 (+ x (- w (floor (* k w) +act-len+))))
           (base 0))
      (loop for key in keys for color in colors
            do (let ((bh (min (- h base) (round (* h (or (getf sm key) 0)) (max 1 scale)))))
                 (when (plusp bh)
                   (let ((y0 (+ y (- h base bh))))
                     (%act-bar fb x1 y0 (max x2 (+ x1 1)) (+ y0 bh) color))
                   (incf base bh)))))))

(defun %act-windows ()
  "The open windows' titles."
  (ignore-errors (mapcar #'glass.wm::surf-title (glass.wm::wm-surfaces *wm*))))

(defun activity-app (fb)
  "Activity: the processor, the heap, the display and the threads, redrawn as
   each second's sample comes."
  (incf *act-viewers*)
  (unless *act-acc* (%act-start))
  (let ((seen -1) (closed nil))
    (values nil nil
            (lambda ()
              (when (/= seen *act-n*)
                (setq seen *act-n*)
                (let* ((w (glass:fb-width fb)) (h (glass:fb-height fb)) (gw (- w 24))
                       (sm (%act-sample 0)) (fg (glass:look :ink)) (dim (glass:look :dim)))
                  (flet ((right (y text)
                           (glass:fb-text fb (max 12 (- w 12 (glass:text-width text :size 12))) y text
                                          :size 12 :color dim)))
                    (glass:fb-fill fb (glass:look :paper))
                    (if (null sm)
                        (glass:fb-text fb 12 12 "Measuring..." :size 14 :color dim)
                        (let ((up (floor (get-internal-real-time) internal-time-units-per-second)))
                          ;; PROCESSOR
                          (glass:fb-text fb 12 8 "Processor" :size 13 :color dim)
                          (glass:fb-text fb 12 24 (format nil "~D% busy" (getf sm :busy)) :size 22 :color fg)
                          (right 12 (format nil "desk ~D%, threads ~D%, translating ~D%"
                                            (getf sm :desk) (getf sm :threads) (getf sm :jit)))
                          (right 30 (format nil "~D turns/s, slowest ~D ms" (getf sm :turns) (getf sm :max)))
                          (%act-graph fb 12 54 gw 64 '(:desk :threads :jit) '(#x5fd38a #x6ab0ff #xffb454))
                          ;; MEMORY
                          (glass:fb-text fb 12 128 "Memory" :size 13 :color dim)
                          (glass:fb-text fb 12 144 (format nil "~D of ~D MB" (getf sm :used) (getf sm :size))
                                         :size 22 :color fg)
                          (right 148 (format nil "~D collection~:P in the last second" (getf sm :gc)))
                          (%act-graph fb 12 174 gw 48 '(:used) '(#x6ab0ff) (max 1 (getf sm :size)))
                          ;; DISPLAY: frames shown a second -- the desk paints only what
                          ;; changed, so a still desk is 0 fps (Activity's own redraw counts)
                          (let ((y 230) (peak 0))
                            (dotimes (k (min *act-n* +act-len+))
                              (setq peak (max peak (or (getf (%act-sample k) :fps) 0))))
                            (let ((top (* 30 (max 1 (ceiling peak 30)))))
                              (glass:fb-text fb 12 y "Display" :size 13 :color dim)
                              (glass:fb-text fb 12 (+ y 16) (format nil "~D fps" (getf sm :fps)) :size 22 :color fg)
                              (right y (format nil "scale ~D fps" top))
                              (%act-graph fb 12 (+ y 46) gw 40 '(:fps) '(#xffb454) top))
                            (incf y 96)
                            (glass:fb-text fb 12 y
                                           (format nil "Last second: input ~D ms (~D events), windows ~D ms, show ~D ms"
                                                   (getf sm :input) (getf sm :events) (getf sm :tick) (getf sm :show))
                                           :size 12 :color fg)
                            ;; THREADS
                            (glass:fb-text fb 12 (+ y 18)
                                           (format nil "Threads: ~D live, ~D waiting~@[; ~D actor~:P~]"
                                                   (getf sm :live) (getf sm :waiting)
                                                   (and (plusp (getf sm :actors)) (getf sm :actors)))
                                           :size 12 :color fg)
                            (glass:fb-text fb 12 (+ y 36)
                                           (format nil "Up ~D:~2,'0D:~2,'0D~@[, warm at ~D s~]"
                                                   (floor up 3600) (mod (floor up 60) 60) (mod up 60)
                                                   *desk-warm-at*)
                                           :size 12 :color fg)
                            (let ((y (+ y 60)) (ws (%act-windows)))
                              (when ws
                                (glass:fb-text fb 12 y "Windows" :size 13 :color dim)
                                (dolist (title ws)
                                  (incf y 17)
                                  (when (> (+ y 14) h) (return))
                                  (glass:fb-text fb 24 y (or title "(untitled)") :size 12 :color fg)))))))))
                t))
            nil
            (lambda ()
              (unless closed
                (setq closed t
                      *act-viewers* (max 0 (- *act-viewers* 1)))
                (when (zerop *act-viewers*) (setq *act-acc* nil))))
            (lambda (w h) (glass:fb-resize fb w h (glass:look :paper)) (setq seen -1)))))

(defun desk-say (what c)
  "An error the desk goes on after, on the serial line."
  (ignore-errors
   (modus-int::write-string-serial "desk: ") (modus-int::write-string-serial what)
   (modus-int::write-string-serial ": ") (princ c) (modus-int::write-char-serial 10)))

(defvar *desk-errors* 0 "Passes of the desk's loop that ended in an error, one after another.")

(defun desk-pass-guarded ()
  "DESK-PASS; an error in one pass is said, and the loop goes on.  One in a version on trial is its failure, and ten
   in a row are the desk's end.  (One form sent to a PowerBook's desk thread named a function it did not have: the
   loop ended, and the screen stood still until somebody restarted it.)"
  (handler-case (progn (desk-pass) (setq *desk-errors* 0))
    (error (c)
      (when (or (and (boundp '*lvs-trial*) (symbol-value '*lvs-trial*)) (>= (incf *desk-errors*) 10)) (error c))
      (desk-say "pass" c))))

(defun desk (&optional turns)
  "glass.wm on the screen: TURNS turns, or until a byte arrives on the serial
   port (it is left for the REPL to read)."
  (unless *wm*
    (unless (screen-from-boot-info) (error "no screen: the firmware named no framebuffer"))
    (mac-input-init)
    (desk-make))
  (if turns
      (dotimes (i turns) (desk-turn))
      (loop (desk-pass-guarded)
            (when (serial-byte-waiting-p) (return)))))

;; At boot: the desk.  With a serial console (the firmware's was one: boot info
;; +48) it turns once, so the screen shows it, and the REPL follows -- (DESK) runs
;; it from there.  Without one (a PowerBook: its screen was the console) nobody
;; could type at that REPL, so the desk keeps the machine.
(handler-case (progn (desk 1)
                     (modus-int::write-string-serial "glass.wm: up") (modus-int::write-char-serial 10)
                     (when (and (= (mem-ref #x07F80000 :u16) #x5050) (= (mac-boot-info 48) 0))
                       ;; as the T420's desk starts (vessel t420-settings.lisp %T4S-FIRST-WINDOWS): the
                       ;; clock at the left, Activity at the right.  Lisp is on the menu
                       (glass.wm:wm-open *wm* "Station Clock" :at '(16 48))
                       (glass.wm:wm-open *wm* "Activity" :at (list (max 16 (- *screen-w* 460 16)) 48))
                       ;; the graphics engine for window moves, when there is one (checked
                       ;; pixel-exact on a PowerBook6,4's NV34, 2026-12-07)
                       (ignore-errors (desk-accel))
                       (ignore-errors (sound-start))
                       (desk-net-start)
                       (desk)))
  (error (c) (modus-int::write-string-serial "glass.wm: ") (princ c) (modus-int::write-char-serial 10)
    (when (fboundp 'mac-desk-died) (funcall 'mac-desk-died c))))
