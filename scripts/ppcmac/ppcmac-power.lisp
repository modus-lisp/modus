;;;; ppcmac-power.lisp -- the processor's speed and the machine's temperature, on a PowerBook G4 with a 7447A.
;;;;
;;;; A 7447A runs at its rated clock or at half of it (HID1's DFS bit), and Apple's firmware starts it at HALF, with
;;;; the core's voltage low: a PowerBook6,4's "1333 MHz" was 664 until somebody raised it.  Up is the voltage first (the
;;;; "cpu-vcore-select" GPIO), then the clock; down is the other way round (Linux's pmac32-cpufreq.c,
;;;; dfs_set_cpu_speed).  Only a machine whose device tree says it can ("dynamic-power-step") is touched.
;;;;
;;;; The fan is an ADT7460's, on Uni-N's I2C cell.  The firmware leaves it on automatic -- from 65 C at the processor
;;;; faster and faster, flat out at 80 -- and it is left so.  This file reads its thermometers, and halves the clock while
;;;; the processor is too hot, and while nobody is there and it has next to nothing to do: a PowerBook6,4 is at 65 C with
;;;; the fan turning when it rests at the full clock, at 56 and silent at half of it.  The first key, or work, brings the
;;;; full clock back.  A machine whose thermometers do not answer keeps the speed the firmware gave it.

(in-package :cl-user)

;;; ---- Uni-N's I2C: the "keywest" cell of ppcmac-sound.lisp, behind no BAT --------------------------------
(defun %dt-named (name) (find name (dt-all) :key (lambda (n) (dt-string n "name")) :test #'equal))

(defvar *adt-node* :unknown "The fan chip's node of the device tree, or NIL.")
(defvar *adt-cell* 0 "The physical address of its I2C cell.")
(defun adt-node ()
  (when (eq *adt-node* :unknown)
    (setq *adt-node* (find-if (lambda (n) (and (equal (dt-string n "compatible") "adt7460") (dtn-parent n)
                                               (equal (dt-string (dtn-parent n) "compatible") "keywest-i2c")
                                               (dt-words n "reg")))
                              (dt-all)))
    (when *adt-node* (setq *adt-cell* (first (dt-words (dtn-parent *adt-node*) "reg")))))
  *adt-node*)

(defun ukw (r) (logand 255 (modus-int::ppcmac-phys-in32 (+ *adt-cell* (* 16 r)))))
(defun ukw! (r v) (modus-int::ppcmac-phys-out32 (+ *adt-cell* (* 16 r)) v))
(defun ukw-wait (bit)
  "Wait for ISR BIT; true, or NIL after 10 ms."
  (let ((end (+ (get-internal-real-time) (floor internal-time-units-per-second 100))))
    (loop (when (logtest (ukw 3) bit) (return t))
          (when (> (get-internal-real-time) end) (return nil)))))

(defvar *adt-lock* (sb-thread:make-mutex :name "fan chip") "One transfer at a time: two threads' got each other's answers.")
(defun adt-read (reg)
  "Register REG of the fan chip, or NIL.  The cell ends a read by itself: a STOP written after one leaves it stuck."
  (let ((n (adt-node)))
    (when n (sb-thread:with-mutex (*adt-lock*)
      (let* ((at (first (dt-words n "reg"))) (v nil))     ; bit 8 is the cell's port, the rest the address as it goes out
        (ukw! 0 (logior #x0C (if (logtest at #x100) #x10 0)))  ; a combined transfer
        (ukw! 5 (logior 1 (logand at #xFE)))
        (ukw! 6 reg)
        (ukw! 4 #x0F)
        (ukw! 3 #x0F)
        (ukw! 1 #x02)
        (if (and (ukw-wait #x02) (logtest (ukw 2) #x02))
            (progn (ukw! 1 0)                             ; one byte, and no more
                   (ukw! 3 #x02)
                   (when (ukw-wait #x01) (setq v (ukw 7)) (ukw! 3 #x01)))
            (ukw! 1 #x04))
        (ukw-wait #x04)
        (ukw! 3 #x0F)
        (ukw! 4 0)
        v)))))

(defun %adt-degrees (reg)
  "A thermometer, or NIL: also for what no machine that runs can be at (a bus nobody drives reads #xFF)."
  (let ((v (adt-read reg))) (and v (< 0 v 128) v)))
(defun mac-temperatures ()
  "Degrees Celsius at the processor, the board and the graphics chip, or NIL."
  (let ((cpu (%adt-degrees #x25)))
    (and cpu (list cpu (%adt-degrees #x26) (%adt-degrees #x27)))))

;;; ---- the clock ----------------------------------------------------------------------------------------
(defconstant +hid1-dfs+ #x400000)
(defvar *vcore-gpio* :unknown "The address of the GPIO that sets the core's voltage, or NIL: the clock is fixed.")
(defun vcore-gpio ()
  (when (eq *vcore-gpio* :unknown)
    (setq *vcore-gpio*
          (let* ((cpu (find "cpu" (dt-all) :key (lambda (n) (dt-string n "device_type")) :test #'equal))
                 (version (and cpu (first (dt-words cpu "cpu-version"))))
                 (reg (let ((n (%dt-named "cpu-vcore-select"))) (and n (first (dt-words n "reg"))))))
            (and version reg (= (ash version -16) #x8003) (dt-prop cpu "dynamic-power-step")
                 (+ +snd-macio+ (if (< reg #x50) (+ reg #x50) reg))))))
  *vcore-gpio*)

(defun mac-half-speed-p () (and (vcore-gpio) (logtest +hid1-dfs+ (modus-int::ppcmac-spr 1))))
(defun mac-set-speed (full)
  "The processor at its rated clock (FULL), or at half of it.  True when it is then so."
  (let ((gpio (vcore-gpio)))
    (when gpio
      (let ((hid1 (modus-int::ppcmac-spr 1)))
        (cond (full (setf (mem-ref gpio :u8) 5)
                    (modus-int::%sleep-ms 2)
                    (modus-int::ppcmac-spr 1 (logandc2 hid1 +hid1-dfs+)))
              (t (modus-int::ppcmac-spr 1 (logior hid1 +hid1-dfs+))
                 (modus-int::%sleep-ms 1)
                 (setf (mem-ref gpio :u8) 4))))
      (eq (not full) (mac-half-speed-p)))))

(defun mac-mhz ()
  "The clock, measured: PMC1 counts processor cycles."
  (let ((c (modus-int::%cycle-counter-1)) (a (get-internal-real-time)))
    (loop (when (> (- (get-internal-real-time) a) (floor internal-time-units-per-second 50)) (return)))
    (let ((c2 (modus-int::%cycle-counter-1)) (b (get-internal-real-time)))
      (round (* (mod (- c2 c) #x20000000) (floor internal-time-units-per-second 1000)) (* 1000 (max 1 (- b a)))))))

;;; ---- the two together ---------------------------------------------------------------------------------
(defvar *mac-hot* 88 "Degrees at the processor from which it runs at half speed,")
(defvar *mac-cool* 72 "and those at which it may be fast again.")
(defvar *mac-quiet-s* 15 "Seconds without input or much work until it rests at half speed; NIL: never.")
(defvar *mac-degrees* nil "MAC-TEMPERATURES, as last read.")
(defvar *mac-throttled* nil "True while the heat holds the clock down.")
(defvar *mac-resting* nil "True while there is too little to do for the full clock.")
(defvar *mac-speed-on* nil "True when MAC-SPEED-START raised the clock: it is then watched.")
(defvar *mac-heat-turn* 0)

(defun mac-choose-speed ()
  "The clock as *MAC-THROTTLED* and *MAC-RESTING* have it.  On the gateway's thread, or before there are threads."
  (let ((half (and (or *mac-throttled* *mac-resting*) t)))
    (unless (eq half (mac-half-speed-p)) (mac-set-speed (not half)))))

(defun mac-speed-start ()
  "Full speed, when the machine can and its thermometers answer."
  (setq *mac-degrees* (and (vcore-gpio) (mac-temperatures)))
  (when (and *mac-degrees* (< (first *mac-degrees*) *mac-hot*))
    (setq *mac-speed-on* (mac-set-speed t))))

(defvar *mac-quiet-from* nil "When the quiet began, or NIL.")
(defvar *mac-rested* (list 0 0 0) "The scheduler's rests, the time and the desk's inputs when last looked at.")
(defun mac-idle-percent ()
  "How much of the time since the last call the processor rested, and whether there was input."
  (let* ((rests modus-int::*co-rests*) (now (get-internal-real-time)) (inputs *desk-inputs*) (old *mac-rested*)
         (us (floor (* (- now (second old)) 1000) (floor internal-time-units-per-second 1000))))
    (setq *mac-rested* (list rests now inputs))
    (values (if (> us 0) (min 100 (floor (* 100 modus-int::*co-rest-us* (logand (- rests (first old)) #xFFFFFFF)) us)) 0)
            (/= inputs (third old)))))

(defun mac-wake ()
  "The full clock again (unless it is too hot)."
  (setq *mac-resting* nil *mac-quiet-from* nil *desk-on-input* nil)
  (mac-choose-speed))
(defun mac-rest-watch ()
  "Half speed after *MAC-QUIET-S* seconds of nothing; the next key, or work, ends it.  A PowerBook6,4's desk with a
   clock on it rests 66 to 80 percent of the time at the full clock, 52 to 71 at half."
  (multiple-value-bind (idle input) (mac-idle-percent)
    (cond (*mac-resting* (when (or input (< idle 35) (null *mac-quiet-s*)) (mac-wake)))
          ((or input (null *mac-quiet-s*) (< idle 55)) (setq *mac-quiet-from* nil))
          ((null *mac-quiet-from*) (setq *mac-quiet-from* (get-internal-real-time)))
          ((> (- (get-internal-real-time) *mac-quiet-from*) (* *mac-quiet-s* internal-time-units-per-second))
           (setq *mac-resting* t *desk-on-input* (lambda () (mac-aside 'mac-wake)))
           (mac-choose-speed)))))

(defun mac-heat-watch ()
  "Every other second the thermometers.  Ones that stopped answering count as hot."
  (when (and (zerop (setq *mac-heat-turn* (mod (1+ *mac-heat-turn*) 4))) (adt-node))
    (let* ((all (or (mac-temperatures) (mac-temperatures))) (cpu (first all)))
      (setq *mac-degrees* all)
      (when *mac-speed-on*
        (cond ((and (not *mac-throttled*) (or (null cpu) (>= cpu *mac-hot*)))
               (setq *mac-throttled* t)
               (mac-choose-speed)
               (t4-log "processor at ~A C: half speed" cpu))
              ((and *mac-throttled* cpu (<= cpu *mac-cool*))
               (setq *mac-throttled* nil)
               (mac-choose-speed)
               (t4-log "processor at ~D C: no longer too hot" cpu)))))))

(defun mac-power-watch ()
  "An idle hook, twice a second."
  (mac-heat-watch)
  (when *mac-speed-on* (mac-rest-watch)))
(pushnew 'mac-power-watch *t4-idle-hooks*)

(defun mac-heat-line ()
  "For Settings: the speed it runs at and the temperatures, or NIL."
  (let ((speed (cond ((null (vcore-gpio)) nil)
                     ((not (mac-half-speed-p)) "full speed")
                     (*mac-throttled* "half speed, until it is cooler")
                     (*mac-resting* "half speed, resting")
                     (t "half speed")))
        (heat (and *mac-degrees* (format nil "processor ~D C, board ~D C, graphics ~D C" (first *mac-degrees*)
                                         (second *mac-degrees*) (third *mac-degrees*)))))
    (if (and speed heat) (concatenate 'string speed "; " heat) (or speed heat))))
