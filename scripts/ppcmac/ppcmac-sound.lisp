;;;; ppcmac-sound.lisp -- sound out of a PowerPC Mac's i2s-a cell, polled.
;;;;
;;;; The KeyLargo/Intrepid Macs play through an I2S cell in mac-io (i2s-a at
;;;; +#x10000) fed by a DBDMA channel (the i2s-a node's second "reg" range:
;;;; +#x8000 on a PowerBook6,4).  This is the output half:
;;;;
;;;;   - KeyLargo's FCR1 (mac-io +#x3C) enables the cell and its clocks;
;;;;   - the cell's serial format names the clock: 44.1 kHz 16-bit stereo is
;;;;     #x41190000 (45.1584 MHz / 4 / 4 / 64), word sizes #x02000200;
;;;;   - the DMA program is a ring of slots, one per period of
;;;;     +SND-PERIOD-FRAMES+ frames, and a NOP that branches back to the start.
;;;;     A slot is OUTPUT_MORE for its period, then STORE_WORD that writes STOP
;;;;     over that OUTPUT_MORE: a period plays once, and a ring nobody refills
;;;;     stops (silence) rather than playing stale periods again.  SOUND-PUMP,
;;;;     called from the desk's turn, refills each played period from
;;;;     *SOUND-SOURCE*, makes its slot OUTPUT_MORE again, and WAKEs a channel
;;;;     that stopped (it re-reads the command it stopped on).  No interrupts.
;;;;
;;;; Samples are 16-bit big-endian (the bus's order: no swapping), left then
;;;; right.  DBDMA command and register words are little-endian.  Linux's
;;;; sound/aoa (i2sbus, tas codec) is the reference.
;;;;
;;;; The codec, a TAS3004 on KeyLargo's I2C (mac-io +#x18000, address #x35), is
;;;; set up as Linux's tas.c does, with its reset and the amplifiers' mutes
;;;; driven through the GPIOs the device tree names (gpio-feature.c's way).  Not
;;;; yet: headphone detection (both outputs are unmuted).  QEMU's model (mac-i2s)
;;;; has the I2C cell and the codec's gain, and writes a WAV file.

(in-package :cl-user)

(defconstant +snd-macio+ #x08000000)                 ; mac-io (PA #x80000000), uncached
(defconstant +snd-i2s+ (+ #x08000000 #x10000))
(defvar *snd-dma* nil)
(defun snd-dma ()
  "The output DBDMA channel: the i2s-a node's second reg range (its first is the
   cell, the third the input channel), else +#x8000 as on a PowerBook6,4.
   (Not +#x8800: that is another channel, which takes a ring and never drains it.)"
  (or *snd-dma*
      (setq *snd-dma*
            (+ +snd-macio+
               (or (let ((n (find "i2s-a" (dt-all) :test #'equal :key (lambda (n) (dt-string n "name")))))
                     (and n (third (dt-words n "reg"))))
                   #x8000)))))
(defconstant +snd-ring+ #x07D20000)                  ; DBDMA commands (identity-mapped)
(defconstant +snd-buf+ #x07D21000)                   ; the periods
;; 2.2 s of them.  A collection stops the desk, which refills them, and everything else: 0.6 s on a
;; PowerBook6,4, and with 8 (0.19 s) a tone clicked at each one (2026-12-24).  What is queued plays
;; before a new source is heard; SOUND-STOP drops it.  To #x07D81000: nothing else is there.
(defconstant +snd-periods+ 96)
(defconstant +snd-period-frames+ 1024)               ; 23 ms at 44.1 kHz
(defconstant +snd-period-bytes+ (* 4 1024))

(defun snd-le (a) (modus-int::ppcmac-in32le a))
(defun snd-le! (a v) (modus-int::ppcmac-out32le a v))

(defvar *sound-source* nil
  "NIL (nothing to play) or a function of (ADDR FRAMES) that writes FRAMES
   stereo frames at ADDR and returns true while it has more to play.")
(defvar *snd-next* 0 "The slot the channel plays next, when it is refilled.")
(defvar *snd-running* nil)
(defvar *snd-underruns* 0)
(defvar *snd-codec* nil "True when the codec answered SOUND-START's setup.")
(defvar *snd-dry* t "True once the source ran out: the channel stopping is then no underrun.")

(defconstant +snd-stop+ #x70000000)                  ; STOP, as a command's first word

(defun snd-period (i) (+ +snd-buf+ (* i +snd-period-bytes+)))
(defun snd-slot (i) (+ +snd-ring+ (* 32 i)))

(defun snd-fill (i)
  "Period I from *SOUND-SOURCE*; NIL when the source had nothing (left as it
   is: its slot stays STOP)."
  (let ((src *sound-source*))
    (when src
      (setq *snd-dry* nil)
      (unless (funcall src (snd-period i) +snd-period-frames+)
        (setq *sound-source* nil *snd-dry* t))
      t)))

(defun snd-write-ring ()
  "Every slot STOP (empty) with its STORE_WORD, then NOP|BR_ALWAYS to the start."
  (dotimes (i +snd-periods+)
    (let ((c (snd-slot i)))
      (snd-le! c +snd-stop+)
      (snd-le! (+ c 4) (snd-period i))
      (snd-le! (+ c 8) 0)
      (snd-le! (+ c 12) 0)
      (snd-le! (+ c 16) #x46000004)                 ; STORE_WORD, KEY_SYSTEM, 4 bytes
      (snd-le! (+ c 20) c)                          ;   to the slot's command word:
      (snd-le! (+ c 24) +snd-stop+)                 ;   STOP
      (snd-le! (+ c 28) 0)))
  (let ((c (snd-slot +snd-periods+)))
    (snd-le! c (* #x600C #x10000))                  ; NOP | BR_ALWAYS
    (snd-le! (+ c 4) 0)
    (snd-le! (+ c 8) +snd-ring+)
    (snd-le! (+ c 12) 0)))

(defun snd-empty-p (i)
  (= (floor (snd-le (snd-slot i)) #x10000) #x7000))

(defun sound-stop ()
  (snd-le! (snd-dma) (* (+ #x8000 #x4000 #x2000 #x1000 #x0800) #x10000))
  (setq *snd-running* nil))

(defun sound-start ()
  "Enable the cell, set 44.1 kHz 16-bit stereo, and run the channel on an empty
   ring: it stops at the first slot until SOUND-PUMP has something to play."
  (sound-stop)
  ;; FCR1: I2S0 cell enable #x400, clock enable #x1000, enable #x2000
  (let ((fcr1 (+ +snd-macio+ #x3C)))
    (snd-le! fcr1 (logior (snd-le fcr1) #x3400)))
  (snd-le! (+ +snd-i2s+ #x10) #x41190000)           ; serial format
  (snd-le! (+ +snd-i2s+ #x60) #x02000200)           ; data word sizes
  (snd-le! (+ +snd-i2s+ #x40) 0)                    ; frame count
  ;; twice: at boot the first transfer on a PowerBook6,4 fails (seen twice; the
  ;; second, after that one's STOP, goes through)
  (setq *snd-codec* (or (tas-init) (tas-init)))
  (snd-write-ring)
  (setq *snd-next* 0)
  (snd-le! (+ (snd-dma) #x0C) +snd-ring+)           ; cmdptr
  (snd-le! (snd-dma) (+ (* #x8000 #x10000) #x8000)) ; RUN
  (setq *snd-running* t))

(defvar *snd-pumping* nil "True while a thread is in SOUND-PUMP.")

(defun sound-pump ()
  "Refill the played (empty) slots while the source has samples; the number
   refilled.  A channel that had stopped is woken, and counted an underrun if
   it stopped with the source still playing.  One thread at a time: SOUND-TONE's
   caller can lose its time slice in here, and the desk's turn then filled the
   same slot again, and a slot was skipped."
  (if (or (not *snd-running*) *snd-pumping*)    ; no safepoint from here to the SETQ
      0
      (let ((n 0) (dry *snd-dry*))
        (setq *snd-pumping* t)
        (unwind-protect
             (progn
               ;; Stopped on an empty slot: the ring is played out, so empty the rest and fill from
               ;; there.  A slot filled out of turn otherwise stays so: the refill waits behind it,
               ;; and on every lap the channel plays it early and stops at the hole after it.
               (when (and *sound-source* (not (logtest (snd-le (+ (snd-dma) 4)) #x0400))
                          (snd-empty-p (snd-stalled-slot)))
                 (setq *snd-next* (snd-stalled-slot))
                 (snd-write-ring))
               (loop while (and (< n +snd-periods+) *sound-source* (snd-empty-p *snd-next*))
                     do (let ((c (snd-slot *snd-next*)))
                          (when (snd-fill *snd-next*)
                            (snd-le! (+ c 12) 0)
                            (snd-le! c +snd-period-bytes+)          ; OUTPUT_MORE
                            (setq *snd-next* (mod (1+ *snd-next*) +snd-periods+))
                            (incf n))))
               ;; stopped on a slot that now has a period: wake it (it fetches that
               ;; slot again)
               (when (and (not (logtest (snd-le (+ (snd-dma) 4)) #x0400))
                          (not (snd-empty-p (snd-stalled-slot))))
                 (unless dry (incf *snd-underruns*))
                 (snd-le! (snd-dma) (+ (* #x1000 #x10000) #x1000))))     ; WAKE
          (setq *snd-pumping* nil))
        n)))

(defun snd-stalled-slot ()
  "The slot the channel's command pointer is on (it stops on a STOP without
   moving past it)."
  (min (1- +snd-periods+) (max 0 (floor (- (snd-le (+ (snd-dma) #x0C)) +snd-ring+) 32))))

(defun sound-frames ()
  "Frames the cell has clocked out since SOUND-START."
  (snd-le (+ +snd-i2s+ #x40)))

;;; ---- the audio GPIOs: the codec's reset, the amplifiers' mutes -------------

;;; Linux's sound/aoa/core/gpio-feature.c: a node named NAME, or a child of
;;; "gpio" whose audio-gpio property is NAME, has the GPIO's register in "reg"
;;; (an offset in mac-io; under #x50 it is one from the GPIO space at #x50) and
;;; the level that means "on" in audio-gpio-active-state (default 0).  The
;;; register byte: #x04 output enable, #x01 the level.

(defun snd-gpio (name &optional alt)
  "(OFFSET . ACTIVE-STATE) of audio GPIO NAME, or NIL."
  (let ((n (or (find name (dt-all) :test #'equal :key (lambda (n) (dt-string n "name")))
               (find-if (lambda (n) (let ((a (dt-string n "audio-gpio")))
                                      (and a (or (string= a name) (and alt (string= a alt))))))
                        (dt-all)))))
    (when n
      (let ((reg (first (dt-words n "reg")))
            (act (first (dt-words n "audio-gpio-active-state"))))
        (when reg
          (cons (if (< reg #x50) (+ reg #x50) reg) (or act 0)))))))

(defun snd-gpio-set (g on)
  "Drive audio GPIO G (from SND-GPIO) to its ON level, or the other."
  (when g
    (let* ((a (+ +snd-macio+ (car g)))
           (level (if (eq on (= (cdr g) 0)) 4 5)))
      (setf (mem-ref a :u8) (logior (logand (mem-ref a :u8) (lognot 5)) level)))))

(defvar *snd-gpios* nil)

(defun snd-gpios ()
  (or *snd-gpios*
      (setq *snd-gpios*
            (list :reset (snd-gpio "hw-reset" "audio-hw-reset")
                  :amp-mute (snd-gpio "amp-mute")
                  :headphone-mute (snd-gpio "headphone-mute")
                  :lineout-mute (snd-gpio "lineout-mute")
                  :headphone-detect (snd-gpio "headphone-detect")))))

(defun snd-mute (on)
  "Mute (ON true) or unmute the speakers' amplifier and the headphones."
  (let ((g (snd-gpios)))
    (snd-gpio-set (getf g :amp-mute) on)
    (snd-gpio-set (getf g :headphone-mute) on)
    (snd-gpio-set (getf g :lineout-mute) on)))

(defun snd-codec-reset ()
  "Linux's tas_reset_init: amps off, reset pulsed (0, 1 for 20 ms, 0)."
  (let ((r (getf (snd-gpios) :reset)))
    (snd-mute t)
    (when r
      (snd-gpio-set r nil) (sleep 0.005)
      (snd-gpio-set r t) (sleep 0.020)
      (snd-gpio-set r nil) (sleep 0.010))))

;;; ---- the codec: a TAS3004 on KeyLargo's I2C ---------------------------------

;;; The I2C cell ("keywest", Linux's low_i2c.c) at mac-io +#x18000: byte
;;; registers 16 apart -- mode, control, status, isr, ier, addr, subaddr, data.
;;; Mode #x08 is "standard + subaddress": the subaddress (the codec's register
;;; number) goes out after the address, then the data.  Polled: wait for an ISR
;;; bit, act, ack it by writing it.

(defconstant +kw+ (+ #x08000000 #x18000))
(defvar *tas-port* 0 "The keywest port the codec is on (the device tree's i2c node says).")
(defconstant +tas-addr+ #x35)

(defun kw (r) (mem-ref (+ +kw+ (* 16 r)) :u8))
(defun kw! (r v) (setf (mem-ref (+ +kw+ (* 16 r)) :u8) v))

(defun kw-wait (bit)
  "Wait for ISR BIT; true, or NIL after about 10 ms of polls."
  (let ((end (+ (get-internal-real-time) (max 1 (floor internal-time-units-per-second 100)))))
    (loop (when (logtest (kw 3) bit) (return t))
          (when (> (get-internal-real-time) end) (return nil)))))

(defun kw-write (addr reg bytes)
  "Write BYTES (a list) to register REG of the I2C device at 7-bit ADDR; T when
   the device acked its address and every byte went out."
  (kw! 0 (logior #x08 (ash *tas-port* 4)))          ; standard + subaddress, 100 kHz
  (kw! 5 (ash addr 1))                              ; write
  (kw! 6 reg)
  (kw! 4 #x0F)                                      ; IER, as Linux sets it (polled: no effect seen)
  (kw! 3 #x0F)                                      ; clear the ISR
  (kw! 1 #x02)                                      ; XADDR: send the address (#x08 does not; seen on a PowerBook6,4)
  (let ((ok (and (kw-wait #x02) (logtest (kw 2) #x02))))   ; ADDR, and LASTAAK
    (when ok
      (kw! 7 (first bytes))
      (kw! 3 #x02)
      (dolist (b (rest bytes))
        (unless (kw-wait #x01) (setq ok nil) (return))
        (kw! 7 b)
        (kw! 3 #x01))
      (when ok (setq ok (kw-wait #x01))))
    (kw! 1 #x04)                                    ; STOP
    (kw! 3 #x01)
    (kw-wait #x04)
    (kw! 3 #x0F)
    ok))

(defun tas! (reg &rest bytes) (kw-write +tas-addr+ reg bytes))

(defun tas-24 (v) (list (ldb (byte 8 16) v) (ldb (byte 8 8) v) (ldb (byte 8 0) v)))

(defvar *sound-volume* -12 "The codec's volume, in dB (-70..+18); NIL mutes.")

(defun tas-volume-word (db)
  "8.16 gain for DB: #x010000 is 0 dB."
  (if db (min #xFFFFFF (round (* #x10000 (expt 10.0 (/ db 20.0))))) 0))

(defun sound-volume (db)
  "Set the codec's volume to DB decibels (NIL: mute)."
  (setq *sound-volume* db)
  (let ((w (tas-24 (tas-volume-word db))))
    (apply #'tas! #x04 (append w w))))

(defun tas-init ()
  "Linux's tas_reset_init, less the reset GPIO: I2S 64 bit clocks a frame,
   analog powered down while the DRC and tone are set, the mixers' I2S input at
   0 dB, the volume, then power up.  T when the codec answered."
  (snd-codec-reset)
  (and (tas! #x01 #x63)                             ; MCS: SCLK64, I2S, 24-bit words
       (tas! #x40 #x01)                             ; ACR: analog power-down
       (tas! #x43 #x00)                             ; MCS2
       (tas! #x02 #x51 #x02 #x77 #xB0 #x60 #xA0)    ; DRC off
       (tas! #x05 114)                              ; treble 0 dB
       (tas! #x06 114)                              ; bass 0 dB
       (apply #'tas! #x07 (append (tas-24 #x100000) (tas-24 0) (tas-24 0)))   ; LMIX: I2S
       (apply #'tas! #x08 (append (tas-24 #x100000) (tas-24 0) (tas-24 0)))   ; RMIX
       (sound-volume *sound-volume*)
       (tas! #x40 #x00)                             ; ACR: power up
       (progn (snd-mute nil) t)))

;;; ---- a tone --------------------------------------------------------------

(defvar *snd-sine* nil)

(defun snd-sine ()
  "256 samples of a sine, amplitude 32767."
  (or *snd-sine*
      (let ((v (make-array 256)))
        (dotimes (i 256 (setq *snd-sine* v))
          (setf (svref v i) (round (* 32767 (sin (/ (* 2 pi i) 256)))))))))

(defun sound-tone (hz ms &key (volume 1/4))
  "Play a sine of HZ for MS milliseconds (on top of nothing: it replaces the
   source).  Starts the output if it is not running.  It swells and fades over 5 ms: a sine cut
   off anywhere but at zero clicks."
  (let* ((table (snd-sine))
         (at 0)
         (inc (round (* hz 256 65536) 44100))       ; 8.16 phase step
         (left (round (* 44100 ms) 1000))
         (scale (round (* volume 256)))
         (phase 0))
    (setq *sound-source*
          (lambda (a frames)
            (dotimes (k frames)
              (let ((s (if (plusp left)
                           (ash (* scale (svref table (ldb (byte 8 16) phase))) -8)
                           0)))
                (when (< (min at left) 220) (setq s (truncate (* s (min at left)) 220)))
                (incf at)
                (setf (mem-ref (+ a (* 4 k)) :u16) (logand s #xFFFF)
                      (mem-ref (+ a (* 4 k) 2) :u16) (logand s #xFFFF))
                (setq phase (logand (+ phase inc) #xFFFFFF))
                (when (plusp left) (decf left))))
            (plusp left)))
    (unless *snd-running* (sound-start))
    (sound-pump)
    t))
