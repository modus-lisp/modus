;;;; x64-linux-sound.lisp -- sound for Linux programs, without a daemon (docs/spaces.md).
;;;;
;;;; A program that connects to *SND-PATH* talks to this file, in PulseAudio's protocol, which SDL, Chromium, Wine and
;;;; most others speak: PULSE_SERVER=unix:/run/modus/pulse.  It may play, and nothing else: there is no microphone here, no
;;;; other program's sound and no volume but its own.  Memory is not shared.
;;;;
;;;; Each stream of sound is an SNDS: what the program wrote, mixed to one channel, in a ring.  The host, *SND-HOST*, hears
;;;; of it and takes from it what it plays with SND-TAKE, from a thread of its own; its pace is the program's clock.
;;;; Everything else here runs on the thread of the programs.

(in-package :modus-int)

(defvar *snd-path* "/run/modus/pulse" "Where programs find the server.")
(defvar *snd-host* nil "A function of (what stream): :OPEN, :CLOSE.  NIL: no sound, and nobody can connect.")
(defconstant +snd-rate+ 48000)                                            ; the host's, samples a second
(defvar *snd-delay* 0 "Microseconds from the moment the host takes a sample until it is heard.")
(defvar *snd-news* nil "The host took something, and the programs were not told yet.")
(defvar *snd-clients* nil)
(defvar *snd-count* 0)
(defvar *snd-log* nil "Why connections were ended, the latest first.")
(defconstant +snd-most+ 1048576)                                          ; bytes of a message, and of what one does not read

(defstruct sndc file top (id 0) (name "") (state :auth) (buf (make-array 65600 :element-type '(unsigned-byte 8))) (have 0) (streams nil) (out nil) (dead nil))
(defstruct snds client (id 0) (name "") (kind 3) (channels 2) (map #(1 2)) (rate +snd-rate+) (frame 4)
  (ring nil) (size 1) (r 0) (w 0) (between 0)                             ; frames ever taken, and written; BETWEEN: 1/65536 of a frame on
  (corked nil) (waiting t) (volume '(65536 65536)) (gain 65536) (mute nil)
  (most 0) (want 0) (first 0) (least 0) (asked 0)                         ; bytes: maxlength, tlength, prebuf, minreq, and asked for but not come
  (drains nil) (started nil) (dry nil) (still nil) (played 0) (lock (sb-thread:make-mutex :name "snd")) (host nil))

(defun snd-count () (setq *snd-count* (+ 1 (logand *snd-count* #x3FFFFFFF))))
(defun snd-bad (why) "The program broke a rule: its connection ends." (throw 'snd-over why))
(defun snd-no (code) "This cannot be done: 1 not allowed, 3 nonsense, 5 no such thing, 19 not supported." (throw 'snd-no code))

;;; ---- messages ----
;;; Values have their type before them.  SIG has a letter for each: u number, s string or NIL, b T or NIL, y byte, U and R and r 64
;;; bits (microseconds, plain, signed), a (kind channels rate), m the channels' places, v volumes, V one, p properties, T (seconds . microseconds), x bytes.

(defun snd-text (b at end)
  (let ((bytes (subseq b at end))) (or (and (fboundp 'db-text-of) (funcall 'db-text-of bytes)) (map 'string (lambda (c) (if (< 31 c 127) (code-char c) #\?)) bytes))))
(defun snd-read (b at end sig)
  "The values of B from AT to END that SIG says; what comes after them does not matter."
  (labels ((byte1 () (when (>= at end) (snd-bad "a message that is too short")) (prog1 (aref b at) (setq at (+ at 1))))
           (big (n) (let ((v 0)) (dotimes (i n v) (setq v (logior (ash v 8) (byte1))))))
           (tag (c) (unless (= (byte1) (char-code c)) (snd-bad "a value of another type")))
           (text () (let ((z (position 0 b :start at :end end))) (unless z (snd-bad "a string without an end")) (prog1 (snd-text b at z) (setq at (+ z 1)))))
           (string1 () (case (code-char (byte1)) (#\t (text)) (#\N nil) (t (snd-bad "a value of another type"))))
           (bytes () (tag #\x) (let ((n (big 4))) (when (> n (- end at)) (snd-bad "bytes that are too many")) (prog1 (subseq b at (+ at n)) (setq at (+ at n)))))
           (few () (let ((n (byte1))) (unless (<= 1 n 32) (snd-bad "no such number of channels")) n)))
    (loop for c across sig
          collect (ecase c
                    (#\u (tag #\L) (big 4)) (#\s (string1)) (#\y (tag #\B) (byte1))
                    (#\b (case (code-char (byte1)) (#\1 t) (#\0 nil) (t (snd-bad "a value of another type"))))
                    (#\U (tag #\U) (big 8)) (#\R (tag #\R) (big 8)) (#\r (tag #\r) (big 8)) (#\V (tag #\V) (big 4))
                    (#\a (tag #\a) (list (byte1) (byte1) (big 4)))
                    (#\m (tag #\m) (let* ((n (few)) (v (make-array n))) (dotimes (i n v) (setf (aref v i) (byte1)))))
                    (#\v (tag #\v) (loop repeat (few) collect (big 4)))
                    (#\T (tag #\T) (cons (big 4) (big 4))) (#\x (bytes))
                    (#\p (tag #\P) (loop for k = (string1) while k
                                         collect (cons k (progn (tag #\L) (big 4) (let ((v (bytes))) (snd-text v 0 (let ((n (length v))) (if (and (> n 0) (= 0 (aref v (- n 1)))) (- n 1) n)))))))))))) 
(defun snd-message (command tag sig args)
  "The bytes of a message, its head before them."
  (let ((l nil))
    (labels ((byte1 (x) (push (logand x 255) l)) (big (x n) (loop for i from (- n 1) downto 0 do (byte1 (ash x (* -8 i))))) (tag (c) (byte1 (char-code c)))
             (text (s) (if s (progn (tag #\t) (loop for c across s do (byte1 (let ((k (char-code c))) (if (< 0 k 128) k 63)))) (byte1 0)) (tag #\N))))
      (tag #\L) (big command 4) (tag #\L) (big tag 4)
      (loop for c across sig for x in args
            do (ecase c
                 (#\u (tag #\L) (big x 4)) (#\s (text x)) (#\y (tag #\B) (byte1 x)) (#\b (tag (if x #\1 #\0)))
                 (#\U (tag #\U) (big x 8)) (#\R (tag #\R) (big x 8)) (#\r (tag #\r) (big x 8)) (#\V (tag #\V) (big x 4))
                 (#\a (tag #\a) (byte1 (first x)) (byte1 (second x)) (big (third x) 4))
                 (#\m (tag #\m) (byte1 (length x)) (loop for y across x do (byte1 y)))
                 (#\v (tag #\v) (byte1 (length x)) (dolist (y x) (big y 4)))
                 (#\T (tag #\T) (big (car x) 4) (big (cdr x) 4))
                 (#\p (tag #\P) (dolist (y x) (text (car y)) (tag #\L) (let ((n (+ 1 (length (cdr y))))) (big n 4) (tag #\x) (big n 4)) (loop for c across (cdr y) do (byte1 (logand 127 (char-code c)))) (byte1 0)) (text nil)))))
    (let* ((n (length l)) (v (make-array (+ 20 n) :element-type '(unsigned-byte 8) :initial-element 0)) (i (+ 20 n)))
      (dolist (x l) (setq i (- i 1)) (setf (aref v i) x))
      (dotimes (i 4) (setf (aref v i) (logand 255 (ash n (* -8 (- 3 i)))) (aref v (+ 4 i)) 255))
      v)))
(defun snd-say (c command tag sig &rest args) (push (snd-message command tag sig args) (sndc-out c)))
(defun snd-tell (s command sig &rest args) "An event of the stream S." (apply #'snd-say (snds-client s) command #xFFFFFFFF (concatenate 'string "u" sig) (snds-id s) args))
(defun snd-flush (c)
  (let ((l (nreverse (shiftf (sndc-out c) nil))) (f (sndc-file c)))
    (when (and l (not (sndc-dead c)))
      (if (> (let ((n 0)) (dolist (m (lxf-data f) n) (setq n (+ n (length (lx-said m)))))) +snd-most+) (snd-end c "it does not read")
          (lx-give f (apply #'concatenate '(simple-array (unsigned-byte 8) (*)) l))))))
(defun snd-end (c why)
  "C's connection is over."
  (unless (sndc-dead c)
    (setf (sndc-dead c) t *snd-clients* (remove c *snd-clients*))
    (push why *snd-log*) (when (nthcdr 50 *snd-log*) (setf (cdr (nthcdr 49 *snd-log*)) nil))
    (dolist (s (shiftf (sndc-streams c) nil)) (snd-host :close s))
    (lx-hang-up (sndc-file c))))
(defun snd-host (what s) (when *snd-host* (funcall *snd-host* what s)))

;;; ---- a stream ----

(defun snd-kind-bytes (kind) "Bytes of a sample of this KIND, or NIL: not one we know." (case kind (0 1) ((3 4) 2) ((5 7) 4) (9 3) (11 4)))
(defun snd-float (w)
  "The 32 bits W, a float from -1 to 1, as a sample of 16."
  (declare (type (unsigned-byte 32) w))
  (let* ((e (logand 255 (ash w -23))) (m (logior #x800000 (logand w #x7FFFFF))) (s (- 135 e))      ; m * 2^(e-150) * 2^15
         (v (cond ((<= e 100) 0) ((>= e 127) 32767) (t (ash m (- s))))))
    (declare (type fixnum e m s v))
    (if (logbitp 31 w) (- v) v)))
(defun snd-put (s b at n)
  "N bytes of B from AT are the next frames of S: mixed to one channel, into its ring."
  (declare (type (simple-array (unsigned-byte 8) (*)) b) (type fixnum at n))
  (let* ((ring (snds-ring s)) (size (snds-size s)) (w (snds-w s)) (ch (snds-channels s)) (kind (snds-kind s)) (step (snd-kind-bytes kind)) (frames (floor n (snds-frame s))) (i (mod w size)))
    (declare (type (simple-array (signed-byte 16) (*)) ring) (type fixnum size ch step frames i kind))
    (flet ((one (p)
             (declare (type fixnum p))
             (case kind
               (3 (let ((v (logior (aref b p) (ash (aref b (+ p 1)) 8)))) (if (> v 32767) (- v 65536) v)))
               (5 (snd-float (logior (aref b p) (ash (aref b (+ p 1)) 8) (ash (aref b (+ p 2)) 16) (ash (aref b (+ p 3)) 24))))
               (4 (let ((v (logior (aref b (+ p 1)) (ash (aref b p) 8)))) (if (> v 32767) (- v 65536) v)))
               (0 (ash (- (aref b p) 128) 8))
               (t (let* ((q (+ p (if (= kind 7) 2 1))) (v (logior (aref b q) (ash (aref b (+ q 1)) 8)))) (if (> v 32767) (- v 65536) v))))))      ; the upper 16 bits of 24 or 32
      (declare (inline one))
      (if (= ch 2)
          (dotimes (k frames) (setf (aref ring i) (ash (+ (one at) (one (+ at step))) -1)) (setq at (+ at step step) i (+ i 1)) (when (= i size) (setq i 0)))
          (dotimes (k frames)
            (let ((sum 0)) (declare (type fixnum sum)) (dotimes (j ch) (setq sum (+ sum (one at)) at (+ at step))) (setf (aref ring i) (if (= ch 1) sum (truncate sum ch))))
            (setq i (+ i 1)) (when (= i size) (setq i 0)))))
    (setf (snds-w s) (+ w frames))))
(defun snd-heard (s b at n seek offset)
  "The program wrote: N bytes of B from AT, OFFSET bytes on from where SEEK says."
  (sb-thread:with-mutex ((snds-lock s))
    (let* ((frame (snds-frame s)) (r (snds-r s)) (n (- n (mod n frame))) (o (floor offset frame)) (w (+ o (case seek (0 (snds-w s)) (1 0) (2 r) (t (snds-w s))))))
      (setf (snds-asked s) (- (snds-asked s) n))                          ; below zero: more than we asked for, and the program counts so too
      (when (> (- w r) (snds-size s)) (snd-bad "a place too far on"))
      (when (< w r) (let ((late (min n (* frame (- r w))))) (setq at (+ at late) n (- n late) w (if (= n 0) (snds-w s) r))))      ; that was to be heard already
      (when (> w (snds-w s)) (loop for i from (snds-w s) below w do (setf (aref (snds-ring s) (mod i (snds-size s))) 0)))
      (setf (snds-w s) w)
      (let ((room (* frame (- (snds-size s) (- w r)))))
        (when (> n room) (setq n room) (snd-tell s 62 "")))               ; overflow
      (snd-put s b at n))))
(defun snd-queued (s) "Bytes that wait in S." (* (snds-frame s) (- (snds-w s) (snds-r s))))
(defun snd-take (s out n)
  "For the host, from any thread: the next N samples of S, +SND-RATE+ of them a second, into the vector OUT, silence after the last.  How many there were."
  (declare (type (simple-array (signed-byte 16) (*)) out) (type fixnum n))
  (sb-thread:with-mutex ((snds-lock s))
    (let ((got 0) (queued (snd-queued s)))
      (declare (type fixnum got))
      (when (and (snds-waiting s) (not (snds-corked s)) (> queued 0) (or (>= queued (snds-first s)) (snds-drains s)))
        (setf (snds-waiting s) nil (snds-started s) t (snds-played s) 0 *snd-news* t))
      (unless (or (snds-corked s) (snds-waiting s))
        (let* ((ring (snds-ring s)) (size (snds-size s)) (r (snds-r s)) (w (snds-w s)) (at (snds-between s)) (step (floor (* 65536 (snds-rate s)) +snd-rate+))
               (i (mod r size)) (gain (if (snds-mute s) 0 (snds-gain s))) (left (- w r)))
          (declare (type (simple-array (signed-byte 16) (*)) ring) (type fixnum size at step i gain left))
          (if (= step 65536)
              (loop while (and (< got n) (> left 0))
                    do (setf (aref out got) (max -32768 (min 32767 (ash (* gain (aref ring i)) -16)))) (setq got (+ got 1) left (- left 1) i (+ i 1)) (when (= i size) (setq i 0)))
              ;; another rate: a curve through the four frames around
              (flet ((of (k) (declare (type fixnum k)) (let ((j (+ i (min k (- left 1))))) (declare (type fixnum j)) (aref ring (cond ((< j 0) (+ j size)) ((>= j size) (- j size)) (t j))))))
                (declare (inline of))
                (loop while (and (< got n) (> left 0))
                      do (let* ((a (if (= i r 0) 0 (of -1))) (b (of 0)) (c (of 1)) (d (of 2)) (f (ash at -4))      ; F: 12 bits
                                (c1 (- c a)) (c2 (- (+ a a (* 4 c)) (+ (* 5 b) d))) (c3 (- (+ d (* 3 b)) (+ a (* 3 c))))
                                (v (+ b (ash (* f (+ c1 (ash (* f (+ c2 (ash (* f c3) -12))) -12))) -13))))
                           (declare (type fixnum a b c d f c1 c2 c3 v))
                           (setf (aref out got) (max -32768 (min 32767 (ash (* gain v) -16)))) (setq got (+ got 1) at (+ at step))
                           (let ((on (ash at -16))) (declare (type fixnum on)) (setq at (logand at 65535) left (- left on) i (+ i on)) (when (>= i size) (setq i (- i size))))))))
          (setf (snds-r s) (- w (max 0 left)) (snds-between s) at)
          (setf (snds-played s) (+ (snds-played s) (* (snds-frame s) (- (snds-r s) r))))
          (when (> got 0) (setf (snds-still s) nil))
          (when (< got n) (unless (snds-still s) (setf (snds-dry s) t (snds-still s) t)) (setf (snds-between s) 0) (when (or (> (snds-first s) 0) (snds-drains s)) (setf (snds-waiting s) t)))
          (setq *snd-news* t)))
      (fill out 0 :start got :end n)
      got)))
(defun snd-more (s)
  "On the programs' thread: tell the program of S how it went, and ask for as much as was taken."
  (when (shiftf (snds-started s) nil) (snd-tell s 86 ""))
  (when (= 0 (snd-queued s))
    (dolist (tag (nreverse (shiftf (snds-drains s) nil))) (setf (snds-dry s) nil) (snd-say (snds-client s) 2 tag "")))
  (when (shiftf (snds-dry s) nil) (snd-tell s 63 ""))
  (let ((n (- (snds-want s) (min (snds-want s) (snd-queued s)) (snds-asked s))))
    (setq n (- n (mod n (snds-frame s))))
    (when (and (> n 0) (>= n (snds-least s))) (setf (snds-asked s) (+ n (snds-asked s))) (snd-tell s 61 "u" n))))
(defun snd-news () (setq *snd-news* nil) (dolist (c *snd-clients*) (dolist (s (sndc-streams c)) (snd-more s)) (snd-flush c)))

(defun snd-lengths (s most want first least)
  "Buffers as the program would like them (all ones: as we like), within reason: at most 4 seconds."
  (let* ((frame (snds-frame s)) (second (* frame (snds-rate s))) (any #xFFFFFFFF))
    (flet ((whole (n) (* frame (max 1 (floor n frame)))))
      (let* ((most (whole (min most (* 4 second)))) (want (whole (min most (if (= want any) (* 2 second) want)))) (least (whole (if (= least any) (min (floor want 4) (floor second 50)) (min least (floor want 2)))))
             ;; a round of the host's is 20 ms: with less than three of them waiting it would run dry
             ;; but it starts when there is what the program thinks is full: one that writes in large pieces never writes more
             (top (+ frame (- want least))) (want (min most (max want (+ least (whole (floor (* 3 second) 50)))))))
        (setf (snds-most s) most (snds-want s) want (snds-least s) least (snds-first s) (if (= first 0) 0 (min first top)))))))
(defun snd-volume (s v)
  (setf (snds-volume s) v (snds-gain s) (let ((x (min 98304 (floor (reduce #'+ v) (length v))))) (ash (* x (ash (* x x) -16)) -16))))      ; as loud as it is long: its cube

;;; ---- what programs ask ----

(defvar *snd-ops* (make-hash-table) "Command -> (signature . function of (client tag values...)); what it returns is the answer: (signature values...), or NIL for nothing yet.")
(defun snd-def (commands sig fn) (dolist (k (if (consp commands) commands (list commands))) (setf (gethash k *snd-ops*) (cons sig fn))))
(defun snd-stream (c id) (or (find id (sndc-streams c) :key #'snds-id) (snd-no 5)))
(defun snd-delay () (max 0 *snd-delay*))
(defparameter *snd-spec* (list 3 2 +snd-rate+))
(defun snd-sink ()
  "What is said of the only sink."
  (list "ussamuvbusUsupUVuuuus" 0 "desk" "The desk" *snd-spec* #(1 2) #xFFFFFFFF '(65536 65536) nil #xFFFFFFFF "desk.monitor" (snd-delay) "modus" 0
        '(("device.description" . "The desk") ("device.class" . "sound")) (snd-delay) 65536 0 65537 #xFFFFFFFF 0 nil))
(defun snd-input (s)
  "What is said of the stream S."
  (list "usuuuamvUUssbpbbb" (snds-id s) (snds-name s) #xFFFFFFFF (sndc-id (snds-client s)) 0 (list (snds-kind s) (snds-channels s) (snds-rate s)) (snds-map s) (snds-volume s)
        (floor (* 1000000 (- (snds-w s) (snds-r s))) (snds-rate s)) (snd-delay) "copy" "modus" (snds-mute s) (list (cons "media.name" (snds-name s))) (snds-corked s) t t))
(defun snd-client (c) (list "ususp" (sndc-id c) (sndc-name c) #xFFFFFFFF "modus" (list (cons "application.name" (sndc-name c)))))
(defun snd-all (l) "One answer of the answers L." (cons (apply #'concatenate 'string (mapcar #'car l)) (apply #'append (mapcar (lambda (x) (copy-list (cdr x))) l))))
(defparameter *snd-done* '("") "Done, and nothing to say.")

(snd-def 8 "ux" (lambda (c tag version cookie)                            ; auth: whoever can come here may
  (when (< (logand version #xFFFF) 20) (snd-no 17))
  (setf (sndc-state c) :ready) (list "u" 20)))                            ; the version we speak; without the bits for shared memory
(snd-def 9 "p" (lambda (c tag props) (setf (sndc-name c) (or (cdr (assoc "application.name" props :test #'equal)) "")) (list "u" (sndc-id c))))
(snd-def 7 "" (lambda (c tag) (snd-no 1)))
(snd-def 10 "s" (lambda (c tag name) (list "u" 0)))
(snd-def 11 "s" (lambda (c tag name) (snd-no 5)))
(snd-def 13 "" (lambda (c tag) (list "uuuuu" 0 0 0 0 0)))
;; There is no recording, but programs copy the name of where they would record without a look whether there is one (SDL).
(snd-def 20 "" (lambda (c tag) (list "ssssassum" "pulseaudio" "17.0" "user" "modus" *snd-spec* "desk" "desk.monitor" 1 #(1 2))))
(snd-def 21 "us" (lambda (c tag i name) (if (or (= i 0) (member name '("desk" "@DEFAULT_SINK@" nil) :test #'equal)) (snd-sink) (snd-no 5))))
(snd-def 22 "" (lambda (c tag) (snd-sink)))
(snd-def '(24 26 34 89) "" (lambda (c tag) *snd-done*))                   ; sources, modules, samples, cards: an empty list each
(snd-def '(23 25 31 33 88) "" (lambda (c tag) (snd-no 5)))
(snd-def 32 "" (lambda (c tag) *snd-done*))
(snd-def 27 "u" (lambda (c tag id) (if (= id (sndc-id c)) (snd-client c) (snd-no 5))))      ; of others nothing is said
(snd-def 28 "" (lambda (c tag) (snd-client c)))
(snd-def 29 "u" (lambda (c tag id) (snd-input (snd-stream c id))))
(snd-def 30 "" (lambda (c tag) (snd-all (mapcar #'snd-input (sndc-streams c)))))
(snd-def '(35 36 39 44 45 82 85) "" (lambda (c tag) *snd-done*))          ; the desk's volume is the desk's
(snd-def 5 "" (lambda (c tag) (snd-no 5)))                                ; nothing can be recorded
(snd-def '(15 17 18 19) "" (lambda (c tag) (snd-no 19)))
(snd-def 87 "" (lambda (c tag) (snd-no 21)))
(snd-def 3 "amusubuuuuvbbbbbbbbbpbbbbbbb" (lambda (c tag spec map sink-i sink most corked want first least sync volume no-remap no-remix fix-kind fix-rate fix-channels stay any-rate muted adjust props with-volume early mute-given inhibit suspend relative through)
  (destructuring-bind (kind channels rate) spec
    (let ((bytes (snd-kind-bytes kind)))
      (when (or (null bytes) through) (snd-no 19))
      (unless (and (<= 1 channels 32) (= channels (length map) (length volume)) (<= 1000 rate 384000)) (snd-no 3))
      (when (nthcdr 31 (sndc-streams c)) (snd-no 18))
      (let ((s (make-snds :client c :id (snd-count) :kind kind :channels channels :map map :rate rate :frame (* bytes channels) :corked corked :mute muted
                          :name (or (cdr (assoc "media.name" props :test #'equal)) ""))))
        (snd-volume s volume) (snd-lengths s most want first least)
        (setf (snds-size s) (floor (snds-most s) (snds-frame s)) (snds-ring s) (make-array (snds-size s) :element-type '(signed-byte 16) :initial-element 0) (snds-asked s) (snds-want s))
        (push s (sndc-streams c))
        (snd-host :open s)
        (list "uuuuuuuamusbU" (snds-id s) (snds-id s) (snds-want s) (snds-most s) (snds-want s) (snds-first s) (snds-least s) spec map 0 "desk" nil (snd-delay)))))))
(snd-def 4 "u" (lambda (c tag id) (let ((s (snd-stream c id))) (setf (sndc-streams c) (remove s (sndc-streams c))) (snd-host :close s) *snd-done*)))
(snd-def 12 "u" (lambda (c tag id) (let ((s (snd-stream c id))) (if (= 0 (snd-queued s)) *snd-done* (progn (push tag (snds-drains s)) nil)))))
(snd-def 14 "uT" (lambda (c tag id then)
  (let ((s (snd-stream c id)) (lx (sndc-top c)) (frame 0))
    (setq frame (snds-frame s))
    (multiple-value-bind (sec ns) (floor (lx-ns lx) 1000000000)
      (let ((on (not (or (snds-corked s) (snds-waiting s)))))
        (list "UUbTTrrRR" (snd-delay) 0 on then (cons (+ sec (lx-start lx)) (floor ns 1000)) (* frame (snds-w s)) (* frame (snds-r s)) (if on 0 1) (if on (snds-played s) 0)))))))
(snd-def 41 "ub" (lambda (c tag id corked) (let ((s (snd-stream c id))) (setf (snds-corked s) corked) (unless corked (setf (snds-waiting s) (> (snds-first s) 0))) (snd-more s) *snd-done*)))
(snd-def 42 "u" (lambda (c tag id)
  (let ((s (snd-stream c id))) (sb-thread:with-mutex ((snds-lock s)) (setf (snds-w s) (snds-r s) (snds-waiting s) (> (snds-first s) 0))) (snd-more s) *snd-done*)))
(snd-def 43 "u" (lambda (c tag id) (setf (snds-waiting (snd-stream c id)) nil) *snd-done*))
(snd-def 60 "u" (lambda (c tag id) (setf (snds-waiting (snd-stream c id)) t) *snd-done*))
(snd-def 46 "us" (lambda (c tag id name) (setf (snds-name (snd-stream c id)) (or name "")) *snd-done*))
(snd-def 37 "uv" (lambda (c tag id v) (snd-volume (snd-stream c id) v) *snd-done*))
(snd-def 69 "ub" (lambda (c tag id on) (setf (snds-mute (snd-stream c id)) on) *snd-done*))
(snd-def 72 "uuuuubb" (lambda (c tag id most want first least adjust early)
  (let ((s (snd-stream c id)))
    (snd-lengths s (min most (snds-most s)) want first least) (snd-more s)
    (list "uuuuU" (snds-most s) (snds-want s) (snds-first s) (snds-least s) (snd-delay)))))
(snd-def 74 "uu" (lambda (c tag id rate) (let ((s (snd-stream c id))) (unless (<= 1000 rate 384000) (snd-no 3)) (setf (snds-rate s) rate) *snd-done*)))
(snd-def 81 "uup" (lambda (c tag id mode props) (let ((n (assoc "media.name" props :test #'equal))) (when n (setf (snds-name (snd-stream c id)) (cdr n)))) *snd-done*))
(snd-def 84 "u" (lambda (c tag id) (snd-stream c id) *snd-done*))
(snd-def 67 "u" (lambda (c tag id) (snd-stream c id) *snd-done*))         ; to another sink: there is one

(defun snd-asked (c b n)
  "The message of N bytes at 20 in B."
  (destructuring-bind (command tag) (snd-read b 20 (+ 20 n) "uu")
    (when (and (eq (sndc-state c) :auth) (/= command 8)) (snd-bad "it did not say who it is"))
    (let* ((answer nil) (code (catch 'snd-no (let ((op (or (gethash command *snd-ops*) (snd-no 2)))) (setq answer (apply (cdr op) c tag (snd-read b 30 (+ 20 n) (car op))))) nil)))
      (cond (code (snd-say c 0 tag "u" code)) (answer (apply #'snd-say c 2 tag answer))))))
(defun snd-came (c m)
  "The bytes M came from C's program: messages, and sound."
  (let ((at 0) (end (length m)))
    (loop
      (let* ((b (sndc-buf c)) (have (sndc-have c)) (size (if (< have 20) 20 (+ 20 (snd-word b 0)))))
        (when (> size (length b)) (let ((new (make-array size :element-type '(unsigned-byte 8)))) (replace new b :end2 have) (setf (sndc-buf c) new b new)))
        (let ((n (min (- size have) (- end at)))) (replace b m :start1 have :start2 at :end2 (+ at n)) (setq at (+ at n) have (+ have n)) (setf (sndc-have c) have))
        (when (and (>= have 20) (> (snd-word b 0) +snd-most+)) (snd-bad "a message that is too long"))
        (when (< have size) (return))
        (when (or (> size 20) (= 0 (snd-word b 0)))
          (setf (sndc-have c) 0)
          (let ((channel (snd-word b 4)) (flags (snd-word b 16)) (n (- size 20)))
            (when (or (= n 0) (> flags 3)) (snd-bad "no such message"))   ; shared memory was not offered
            (if (= channel #xFFFFFFFF) (snd-asked c b n)
                ;; sound for a stream that is gone is no mistake: both sides spoke at once
                (let ((s (find channel (sndc-streams c) :key #'snds-id))) (when s (snd-heard s b 20 n flags (let ((hi (snd-word b 8))) (+ (ash (if (> hi #x7FFFFFFF) (- hi #x100000000) hi) 32) (snd-word b 12))))))))))
        (when (>= at end) (return)))))
(defun snd-word (b i) (logior (ash (aref b i) 24) (ash (aref b (+ i 1)) 16) (ash (aref b (+ i 2)) 8) (aref b (+ i 3))))

(defun snd-minding (c fn)
  "Do FN; a Lisp error in it, a mistake of ours, ends C's connection and nothing else."
  (let ((why (catch 'snd-over (handler-case (progn (funcall fn) nil) (error (e) (list :bug (handler-case (princ-to-string e) (error () "?"))))))))
    (when why (snd-end c why))))
(defun snd-door (lx x)
  "X, a socket of LX's program, connects to the server: what its other end is."
  (when (and *snd-host* (= 1 (lxf-type x)) (< (length *snd-clients*) 32))
    (let ((c (make-sndc :file x :top (lx-top lx) :id (snd-count))))
      (push c *snd-clients*)
      (lambda (f what m)
        (case what
          (:send (if (sndc-dead c) -32
                     (progn
                       (when (consp m) (lx-release (lx-top lx) (first m)))
                       (snd-minding c (lambda () (snd-came c (lx-said m))))
                       (snd-flush c)
                       (length (lx-said m)))))
          (:poll (when *snd-news* (snd-news)) (not (sndc-dead c)))
          (:close (snd-end c "closed")))))))
(setq *lx-doors* (cons (cons *snd-path* 'snd-door) (remove *snd-path* *lx-doors* :key #'car :test #'equal)))
