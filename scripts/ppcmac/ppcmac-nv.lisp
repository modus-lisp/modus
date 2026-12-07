;;;; ppcmac-nv.lisp -- the 2D engine of a PowerBook's NVIDIA NV34: fills and copies.
;;;;
;;;; A PowerBook6,x (12" / 15" / 17" G4, 2004..5) has an NV34 (GeForce FX
;;;; Go5200); Open Firmware leaves its screen set up as a linear framebuffer,
;;;; which the desk paints by itself.  Its 2D engine fills a rectangle or moves
;;;; one screen-to-screen without the CPU touching the pixels -- across the bus
;;;; a 7447 writes VRAM at ~50 ns a byte.  This is Linux's nvidiafb accel, as
;;;; small as it goes (nv_hw.c NVLoadStateExt's accel part, nv_accel.c):
;;;;
;;;;   - BAR0, the registers, sits outside every BAT the boot stub set up:
;;;;     PPCMAC-PHYS-IN32 / -OUT32 reach it a word at a time (big-endian: PMC
;;;;     #x4 = #x01000001 puts the chip in big-endian mode first);
;;;;   - instance memory (PRAMIN, BAR0 #x700000) holds the hash table (RAMHT at
;;;;     #x10000) and the objects -- surfaces, ROP, pattern, clip, line, blit,
;;;;     GDI rectangle, scaled image -- and two DMA objects: VRAM, and the push
;;;;     buffer;
;;;;   - PFIFO channel 0 in DMA mode fetches the push buffer: 32 KB of VRAM just
;;;;     past the visible screen (inside the framebuffer's BAT window, so the CPU
;;;;     writes it as it writes pixels), method headers (count << 18) |
;;;;     (subchannel << 13) | method and their data; moving DMA_PUT (BAR0
;;;;     #x800040) runs it, DMA_GET (#x800044) shows how far it got.
;;;;
;;;; QEMU's model of the same engine is nv34-2d (-device nv34-2d), over the std
;;;; VGA's VRAM.  The specification, with nvidiafb's file:line for each fact:
;;;; the session notes (nv34-accel-spec.md).

(in-package :cl-user)

(defvar *nv-bar0* nil "The registers' PA, once NV-INIT found the card.")
(defvar *nv-bar1* 0 "VRAM's PA.")
(defvar *nv-vram-size* 0)
(defvar *nv-fb-off* 0 "The screen's offset in VRAM.")
(defvar *nv-push-off* 0 "The push buffer's offset in VRAM.")
(defvar *nv-push-va* 0 "... and its VA, in the framebuffer's window.")
(defvar *nv-cur* 0 "The next push-buffer dword.")
(defvar *nv-put* 0 "The dword DMA_PUT was last moved to.")
(defconstant +nv-skips+ 8)
(defconstant +nv-push-dwords+ 8192)

(defun nv-rd (off) (modus-int::ppcmac-phys-in32 (+ *nv-bar0* off)))
(defun nv-wr (off v) (modus-int::ppcmac-phys-out32 (+ *nv-bar0* off) v))

(defun nv-find ()
  "(BAR0 . BAR1) PAs of the first NVIDIA device in the device tree, or NIL.
   assigned-addresses: five words an entry, the first's low byte the BAR's
   config register (#x10 BAR0, #x14 BAR1), the third the PA."
  (dolist (n (dt-all))
    (when (eql (first (dt-words n "vendor-id")) #x10DE)
      (let ((w (dt-words n "assigned-addresses")) (b0 nil) (b1 nil))
        (loop while (>= (length w) 5)
              do (case (mod (first w) 256)
                   (#x10 (setq b0 (third w)))
                   (#x14 (setq b1 (third w))))
                 (setq w (nthcdr 5 w)))
        (when (and b0 b1) (return (cons b0 b1)))))))

;;; ---- instance memory -------------------------------------------------------

(defun nv-ramin! (off v) (nv-wr (+ #x700000 off) v))

(defun nv-object (inst words)
  "Object INST (its RAMIN offset is INST << 4): WORDS from there."
  (loop for v in words for i from 0 do (nv-ramin! (+ (* inst 16) (* 4 i)) v)))

(defun nv-setup-instance ()
  "nvidiafb's RAMHT (slots k = 0..7: handle #x80000010+k, context
   #x80010000|instance) and objects, with the big-endian flag (#x00080000)
   that a PowerPC's nvidiafb adds to each graphics object's first word."
  (let ((objs '((#x1201 #x01008062) (#x1202 #x01008043) (#x1203 #x01008044)
                (#x1204 #x01008019) (#x1205 #x0100A05C) (#x1206 #x0100809F)
                (#x1207 #x0100804A) (#x1208 #x01018077))))
    (loop for (inst w0) in objs for k from 0
          do (nv-ramin! (+ #x10000 (* 8 k)) (+ #x80000010 k))
             (nv-ramin! (+ #x10000 (* 8 k) 4) (logior #x80010000 inst))
             (nv-object inst (list (logior w0 #x00080000) 0 0 0))))
  (nv-object #x1201 (list (logior #x01008062 #x00080000) 0 #x12001200 0))   ; surfaces: VRAM both ways
  (nv-object #x1203 (list (logior #x01008044 #x00080000) 1 0 0))            ; pattern
  (nv-object #x1206 (list (logior #x0100809F #x00080000) 0 #x12001200 0))   ; blit
  (nv-object #x1207 (list (logior #x0100804A #x00080000) 1 0 0))            ; GDI rectangle
  (nv-object #x1208 (list (logior #x01018077 #x00080000) 0 #x12001200 0))   ; scaled image
  (nv-object #x1200 (list #x00003000 (1- *nv-vram-size*) 2 2))              ; DMA: all VRAM
  (nv-object #x1209 (list #x00003002 #x7FFF (logior *nv-push-off* 2) 2)))   ; DMA: the push buffer

;;; ---- the engine's state (NVLoadStateExt, for arch #x30) ---------------------

(defun nv-setup-pgraph ()
  (nv-wr #x400080 #xFFFFFFFF) (nv-wr #x400080 0)
  (nv-wr #x400140 0) (nv-wr #x400100 #xFFFFFFFF) (nv-wr #x400144 #x10010100)
  (nv-wr #x400714 #xFFFFFFFF) (nv-wr #x400720 1)
  (nv-wr #x400710 (logior (logand (nv-rd #x400710) #x0007FF00) #x00020100))
  (nv-wr #x400084 #x40108700) (nv-wr #x400890 #x00140000) (nv-wr #x40008C #xF00E0431)
  (nv-wr #x400090 #x00008000) (nv-wr #x400610 #xF04B1F36) (nv-wr #x400B80 #x1002D888)
  (nv-wr #x400B88 #x62FF007F)
  (dotimes (i 32)
    (let ((v (nv-rd (+ #x100240 (* 4 i)))))
      (nv-wr (+ #x400900 (* 4 i)) v) (nv-wr (+ #x406900 (* 4 i)) v)))
  (nv-wr #x4009A4 (nv-rd #x100200)) (nv-wr #x4009A8 (nv-rd #x100204))
  (nv-wr #x400750 #x00EA0000) (nv-wr #x400754 (nv-rd #x100200))
  (nv-wr #x400750 #x00EA0004) (nv-wr #x400754 (nv-rd #x100204))
  (nv-wr #x400820 0) (nv-wr #x400824 0)
  (nv-wr #x400864 (1- *nv-vram-size*)) (nv-wr #x400868 (1- *nv-vram-size*))
  (nv-wr #x400B20 0) (nv-wr #x400B04 #xFFFFFFFF)
  (nv-wr #x40053C 0) (nv-wr #x400540 0) (nv-wr #x400544 #x7FFF) (nv-wr #x400548 #x7FFF))

(defun nv-setup-pfifo ()
  (dolist (rv '((#x2500 0) (#x2504 1) (#x3200 0) (#x3250 0) (#x3204 #x100)
                (#x3240 0) (#x3244 0) (#x322C #x1209) (#x3000 0) (#x3050 0)
                (#x2210 #x03000100) (#x2214 #x110) (#x2218 #x112)
                (#x250C #xFFFF) (#x3258 #xFFFF) (#x2140 0) (#x2100 #xFFFFFFFF)
                (#x3054 1) (#x3230 0) (#x3280 0)
                (#x3224 #x800F0078)               ; DMA fetch, big-endian
                (#x3220 1) (#x3200 1) (#x3250 1) (#x3254 1) (#x2500 1)))
    (nv-wr (first rv) (second rv))))

;;; ---- the push buffer ---------------------------------------------------------

(defun nv-push (v)
  (setf (mem-ref (+ *nv-push-va* (* 4 *nv-cur*)) :u32) v)
  (incf *nv-cur*))

(defun nv-start (subch method count)
  "A method header; wraps to the start of the buffer when COUNT data words
   would not fit."
  (when (>= (+ *nv-cur* count 2) +nv-push-dwords+) (nv-wrap))
  (nv-push (logior (ash count 18) (ash subch 13) method)))

(defun nv-kick ()
  "Run what is pushed: DMA_PUT to the current dword."
  (unless (= *nv-cur* *nv-put*)
    (modus-int::ppcmac-sync)
    (nv-wr #x800040 (* 4 *nv-cur*))
    (setq *nv-put* *nv-cur*)))

(defun nv-sync ()
  "Wait for the engine: everything fetched (GET = PUT) and PGRAPH idle.  T, or
   NIL when it did not finish in about 100 ms."
  (nv-kick)
  (let ((end (+ (get-internal-real-time) (max 1 (floor internal-time-units-per-second 10)))))
    (loop (when (and (= (nv-rd #x800044) (* 4 *nv-put*)) (zerop (nv-rd #x400700)))
            (return t))
          (when (> (get-internal-real-time) end) (return nil)))))

(defun nv-wrap ()
  "Back to the start: drain, jump to 0, and run the skipped NOPs to +NV-SKIPS+."
  (nv-sync)
  (nv-push #x20000000)
  (setq *nv-cur* 0)
  (dotimes (i +nv-skips+) (nv-push 0))
  (nv-kick)
  (nv-sync))

;;; ---- set up ------------------------------------------------------------------

(defvar *nv-depth* 8)

(defun nv-init (&key (fb-pa (mac-boot-info 36)) (fb-va (mac-boot-info 4))
                     (pitch (mac-boot-info 16)) (height (mac-boot-info 12))
                     (depth (mac-boot-info 20)) (width (mac-boot-info 8)))
  "Find the NV34, set its 2D engine up over the screen Open Firmware left, and
   run the first commands.  T when it answered."
  (let ((bars (nv-find)))
    (unless (and bars (plusp fb-va)) (return-from nv-init nil))
    (setq *nv-bar0* (car bars) *nv-bar1* (cdr bars) *nv-depth* depth)
    (when (zerop (logand (nv-rd 4) #x01000001)) (nv-wr 4 #x01000001))    ; big-endian
    (setq *nv-vram-size* (logand (nv-rd #x10020C) #xFFF00000)
          *nv-fb-off* (- fb-pa *nv-bar1*))
    ;; a screen outside the card's VRAM BAR is QEMU's: nv34-2d works on the
    ;; std VGA's VRAM, whose screen starts at offset 0
    (unless (< -1 *nv-fb-off* *nv-vram-size*) (setq *nv-fb-off* 0))
    (when (zerop *nv-vram-size*)
      (setq *nv-bar0* nil) (return-from nv-init nil))
    ;; the push buffer: 64 KB-aligned past the screen
    (setq *nv-push-off* (* #x10000 (ceiling (+ *nv-fb-off* (* pitch height)) #x10000))
          *nv-push-va* (+ fb-va (- *nv-push-off* *nv-fb-off*)))
    ;; PMC: PFIFO and PGRAPH reset
    (nv-wr #x000140 0) (nv-wr #x000200 #xFFFF00FF) (nv-wr #x000200 #xFFFFFFFF)
    (dotimes (i 8)
      (nv-wr (+ #x100240 (* 16 i)) 0) (nv-wr (+ #x100244 (* 16 i)) (1- *nv-vram-size*)))
    (nv-setup-instance)
    (nv-setup-pgraph)
    (nv-setup-pfifo)
    ;; NVResetGraphics: NOPs, each subchannel's object, then the 2D state
    (setq *nv-cur* 0 *nv-put* 0)
    (dotimes (i +nv-skips+) (nv-push 0))
    (dotimes (k 8) (nv-push (logior #x00040000 (ash k 13))) (nv-push (+ #x80000010 k)))
    (multiple-value-bind (surf other)
        (case depth (32 (values 6 3)) (16 (values 2 1)) (t (values 1 3)))
      (nv-start 0 #x300 4)
      (nv-push surf) (nv-push (logior (ash pitch 16) pitch))
      (nv-push *nv-fb-off*) (nv-push *nv-fb-off*)
      (nv-start 2 #x300 1) (nv-push other)            ; pattern format
      (nv-start 6 #x300 1) (nv-push other)            ; rectangle format
      (nv-start 4 #x300 1) (nv-push other))           ; line format
    (nv-start 2 #x310 4) (dotimes (i 4) (nv-push #xFFFFFFFF))    ; pattern: solid
    (nv-start 1 #x300 1) (nv-push #xCC)                         ; ROP: copy
    (nv-start 3 #x300 2) (nv-push 0) (nv-push (logior (ash height 16) width))   ; clip
    (or (nv-sync) (progn (setq *nv-bar0* nil) nil))))

;;; ---- the operations ------------------------------------------------------------

(defun nv-fill (x y w h color)
  "Fill a rectangle in COLOR, a pixel of the screen's depth (a CLUT index at 8
   bits).  Queued: NV-SYNC waits for it."
  (when (and *nv-bar0* (plusp w) (plusp h))
    (nv-start 6 #x3FC 1) (nv-push color)
    (nv-start 6 #x400 2) (nv-push (logior (ash x 16) y)) (nv-push (logior (ash w 16) h))
    (nv-kick)
    t))

(defun nv-copy (sx sy dx dy w h)
  "Move a rectangle of the screen; overlapping is fine.  Queued."
  (when (and *nv-bar0* (plusp w) (plusp h))
    (nv-start 5 #x300 3)
    (nv-push (logior (ash sy 16) sx)) (nv-push (logior (ash dy 16) dx)) (nv-push (logior (ash h 16) w))
    (nv-kick)
    t))
