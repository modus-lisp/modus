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
  (let ((r (%payload-file "LiberationSans-Regular.ttf"))
        (b (%payload-file "LiberationSans-Bold.ttf")))
    (when r (setf glass::*font-regular* (scribe:open-font r)))
    ;; bold: its own face when the payload has one, else the regular face (the
    ;; network image leaves the 400 KB bold out: TFTP's 32 MB)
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
  (glass.wm:wm-redraw *wm*)
  *wm*)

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

(defun %coalesce-pointer (events)
  "EVENTS less every pointer event the next one supersedes: a pointer event followed
   by another with the same buttons is only a position on the way.  A drag step costs
   the window manager tens of milliseconds on a G4; taken one per queued event, a fast
   drag fell behind the pointer.  Button changes and keys keep their order."
  (loop for (e . rest) on events
        unless (and (eq (first e) :pointer) rest
                    (eq (first (first rest)) :pointer)
                    (eql (second e) (second (first rest))))
          collect e))

(defvar *desk-last-idle* t "What the last DESK-TURN returned: T when nothing happened.")

(defun desk-turn ()
  "One turn: input, the window manager, the screen.  T when nothing happened
   (no event, nothing painted): an idle turn."
  (mac-input-poll)
  (sound-pump)                          ; ppcmac-sound: refill played periods
  (incf *desk-turns*)
  (let ((moved nil) (events nil))
    (loop for e in (%coalesce-pointer (loop for e = (mac-next-event) while e collect e))
          do (setq events t)
             (case (first e)
               (:pointer (glass.wm:wm-pointer *wm* (second e) (third e) (fourth e)) (setq moved t))
               (:key (glass.wm:wm-key *wm* (second e) (third e)))))
    (glass.wm:wm-tick *wm*)
    (let ((painted (desk-present)))
      ;; drawn again when it moved or a paint took it down (PAINTED alone: no)
      (when (or moved (null *under-at*))
        (pointer-hide)
        (pointer-show *mac-mouse-x* *mac-mouse-y*))
      (setq *desk-last-idle* (not (or events painted))))))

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

(defun %jit-pending-names ()
  (let ((todo nil))
    (maphash (lambda (k v) (unless (modus-int::%nppc-done-p (first v)) (push k todo)))
             modus-int::*jit-module-registry*)
    todo))

(defun desk-idle-jit ()
  "Translate pending modules for up to *IDLE-JIT-MS*.  T while any remain."
  (when (eq *jit-todo* :unset)
    (setq *jit-todo* (or (ignore-errors (%jit-pending-names)) nil)))
  (let ((end (+ (get-internal-real-time)
                (* *idle-jit-ms* (floor internal-time-units-per-second 1000)))))
    (loop while (and *jit-todo* (< (get-internal-real-time) end))
          do (ignore-errors (modus-int::%jit-eager-all (pop *jit-todo*)))
             (unless (or *jit-todo* *desk-warm-at*) (desk-warm))))
  (and *jit-todo* t))

(defun desk-warm ()
  "The warm-up is over: note when, and say so -- a short rising chime, and a line
   on the serial port."
  (setq *desk-warm-at* (floor (get-internal-real-time) internal-time-units-per-second))
  (modus-int::write-string-serial "glass.wm: warm") (modus-int::write-char-serial 10)
  (ignore-errors
   (when *snd-codec*
     (let ((left 0) (notes '((660 . 120) (880 . 180))) (table (snd-sine)) (phase 0) (inc 0) (scale 64))
       (setq *sound-source*
             (lambda (a frames)
               (dotimes (k frames)
                 (when (and (<= left 0) notes)
                   (let ((n (pop notes)))
                     (setq inc (round (* (car n) 256 65536) 44100) left (round (* 44100 (cdr n)) 1000))))
                 (let ((s (if (plusp left) (ash (* scale (svref table (ldb (byte 8 16) phase))) -8) 0)))
                   (setf (mem-ref (+ a (* 4 k)) :u16) (logand s #xFFFF)
                         (mem-ref (+ a (* 4 k) 2) :u16) (logand s #xFFFF))
                   (setq phase (logand (+ phase inc) #xFFFFFF))
                   (when (plusp left) (decf left))))
               (or notes (plusp left))))
       (unless *snd-running* (sound-start))))))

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
    (let ((now (get-internal-real-time)))
      (when (or *desk-last-idle*
                (> (- now *desk-yield-at*)
                   (* *desk-busy-yield-ms* (floor internal-time-units-per-second 1000))))
        (setq *desk-yield-at* now)
        (funcall *desk-co-yield*)))))

(defun desk-net-start ()
  ;; (not a variable named YIELD: that name is the scheduler's, MODUS-INT's)
  (let ((pipeline (%kernel-fn "RUN-NET-PIPELINE")) (boot (%kernel-fn "SSH-BOOT"))
        (spawn (%kernel-fn "CO-SPAWN")) (co-yield-fn (%kernel-fn "CO-YIELD")))
    (when (and pipeline boot spawn co-yield-fn)
      (setq *desk-co-yield* co-yield-fn)
      (funcall spawn (lambda () (when (funcall pipeline) (funcall boot)))))))

(defun desk (&optional turns)
  "glass.wm on the screen: TURNS turns, or until a byte arrives on the serial
   port (it is left for the REPL to read)."
  (unless *wm*
    (unless (screen-from-boot-info) (error "no screen: the firmware named no framebuffer"))
    (mac-input-init)
    (desk-make))
  (if turns
      (dotimes (i turns) (desk-turn))
      (loop (when (desk-turn) (desk-idle-jit))
            (desk-co-yield)
            (when (serial-byte-waiting-p) (return)))))

;; At boot: the desk.  With a serial console (the firmware's was one: boot info
;; +48) it turns once, so the screen shows it, and the REPL follows -- (DESK) runs
;; it from there.  Without one (a PowerBook: its screen was the console) nobody
;; could type at that REPL, so the desk keeps the machine.
(handler-case (progn (desk 1)
                     (modus-int::write-string-serial "glass.wm: up") (modus-int::write-char-serial 10)
                     (when (and (= (mem-ref #x07F80000 :u16) #x5050) (= (mac-boot-info 48) 0))
                       ;; the screen is the console: open a listener on it
                       (glass.wm:wm-open *wm* "Lisp")
                       ;; the graphics engine for window moves, when there is one (checked
                       ;; pixel-exact on a PowerBook6,4's NV34, 2026-12-07)
                       (ignore-errors (desk-accel))
                       (desk-net-start)
                       (desk)))
  (error (c) (modus-int::write-string-serial "glass.wm: ") (princ c) (modus-int::write-char-serial 10)))
