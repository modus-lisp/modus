;;;; ppcmac-net.lisp -- the PowerPC Mac's network on the T420's stack.
;;;;
;;;; net/ip.lisp's TCP is ONE connection in the NIC state block, with no retransmission and no
;;;; flow control: a reply is blasted out a segment at a time and anything lost is lost.  The
;;;; T420 and the Zero run vessel's kernel/net/tcp-conns.lisp instead -- many connections over
;;;; one receive pump, a 32 KB send window, retransmission with a doubling timeout, loopback --
;;;; and the payload loads it before this file.  Here the Mac gives it what it asks of a board:
;;;;
;;;;   - a millisecond clock in fixnums (*NET-MS-FN*): GET-INTERNAL-REAL-TIME's microseconds
;;;;     pass ppc32's fixnums 537 s after boot, and the pump reads the clock all the time;
;;;;   - a way to wait (%BT-SLOT-P / %SLEEP-MS, which %NET-IDLE asks for): park the network
;;;;     thread until the GMAC writes the next receive descriptor, or the time is up, so the
;;;;     desk runs meanwhile -- not IO-DELAY in a loop;
;;;;
;;;; and serves SSH over it: net/ssh.lisp's protocol is unchanged, its two transport seams
;;;; (SSH-TRANSPORT-SEND, SSH-WAIT-DATA) are bound to a TCP-CONN, as net/hosted-ssh.lisp binds
;;;; them to a socket.  MAC-NET-SERVE is the network thread's body (the desk spawns it): DHCP by the
;;;; old pipeline, the host key as SSH-BOOT made it, then accept on port 22 for good.

(in-package :modus-int)

;;; ---- the receive window ------------------------------------------------------------------
;;; The GMAC has 32 receive buffers (net/sungem.lisp GEM-RING-SIZE), and a peer may send a whole
;;; window at once: 64 KB is 45 frames, so a long read overran the ring.  32 KB is 23.
(setq *tcp-rcv-buf* 32768)

;;; ---- the clock: milliseconds from the timebase, fixnums ----------------------------------
(defvar *mac-ms* 0)
(defvar *mac-ms-tb* 0)
(defvar *mac-ms-rem* 0)
(defun %mac-ticks-per-ms ()
  ;; the boot info keeps the timebase rate >> 16, tagged
  (max 1 (floor (* (ash (mem-ref #x07F80118 :u32) -1) 65536) 1000)))
(defun %mac-ms ()
  "Milliseconds since the first call.  The timebase's low 29 bits wrap every ~29 s on a
   PowerBook (18.4 MHz): anything that waits calls this far more often than that."
  (let* ((now (logand (%timebase-raw) #x1FFFFFFF))
         (d (logand (- now *mac-ms-tb*) #x1FFFFFFF))
         (tpm (%mac-ticks-per-ms))
         (r (+ *mac-ms-rem* d)))
    (setq *mac-ms-tb* now
          *mac-ms* (+ *mac-ms* (floor r tpm))
          *mac-ms-rem* (mod r tpm))
    *mac-ms*))

;;; ---- waiting for the network ------------------------------------------------------------
;;; (Not %SLEEP-MS, which SLEEP and every other wait on this machine are: as that it ended each of them at the
;;; next frame, whoever it was for.)
(defun %bt-slot-p () (= (mem-ref #x07240FF0 :u32) 1))   ; the cooperative threads are on
(defun %net-wait-ms (ms)
  "Park this thread until the next received frame or MS milliseconds, the others running."
  (if (eq (fdefinition 'modus.net:nic-receive) (function modus.net.sungem:gem-receive))
      (let ((a (modus.net.sungem::gem-rx-wait-addr)))
        (%co-wait :word a (mem-ref a :u32) (%co-deadline (max 1 ms))))
      (co-sleep-ms (max 1 ms))))
(defun %net-idle (&optional (ms 0))
  "tcp-conns': nothing arrived.  A thread waits MS for a frame."
  (if (and (plusp ms) (%bt-slot-p)) (%net-wait-ms ms) (io-delay)))

;;; ---- SSH over a TCP-CONN -----------------------------------------------------------------
(defvar *mac-ssh-conns* (make-array 4 :initial-element nil)
  "The TCP-CONN each SSH connection slot is served on, or NIL.")

(defun %mac-ssh-slot (cb) (ash (- cb (ssh-conn-base)) -14))

(defun %mac-ssh-send (cb data len)
  (let ((c (svref *mac-ssh-conns* (%mac-ssh-slot cb))))
    (if c
        (progn (when (> len 0) (tcpc-write c data :end len)) 0)
        (tcp-send-conn cb data len))))

(defun %mac-ssh-wait-data (ssh)
  "Append what the connection received to this SSH connection's buffer (ssh+0x6D8, length at
   ssh+0x6D4), waiting up to a second for some; 0 once the peer is gone."
  (let* ((cb (- ssh #x20))
         (c (svref *mac-ssh-conns* (%mac-ssh-slot cb)))
         (blen (mem-ref (+ ssh #x6D4) :u32))
         (room (- 4096 blen)))
    (cond ((null c) 0)
          ((<= room 0) 1)
          (t (let ((v (tcpc-read c :max room :timeout-ms 1000)))
               (cond ((eq v :eof) 0)
                     ((not (member (tc-state c) '(:established :close-wait :fin-wait :fin-wait-2)))
                      (if (plusp (length v)) (progn (%mac-ssh-append ssh blen v) 1) 0))
                     (t (when (plusp (length v)) (%mac-ssh-append ssh blen v)) 1)))))))

(defun %mac-ssh-append (ssh blen v)
  (let ((n (length v)))
    (dotimes (i n) (setf (mem-ref (+ ssh #x6D8 blen i) :u8) (aref v i)))
    (setf (mem-ref (+ ssh #x6D4) :u32) (+ blen n))))

(defun %mac-zero (addr bytes)
  "Zero BYTES (a multiple of 4) at ADDR.  Not with :U64 stores: one is a single 32-bit store
   on ppc32, so an 8-byte stride clears half of each word -- a second SSH session then found
   the first one's encrypted flag (ssh+0x0C) still set."
  (loop for a from addr below (+ addr bytes) by 4 do (setf (mem-ref a :u32) 0)))

(defun %mac-ssh-keys ()
  "SSH-BOOT's set-up without its server loop: the same all-zero host key (a client's
   known_hosts stays right), strings, the signing material."
  (%mac-zero (+ (e1000-state-base) #x600) (* 96 8))
  (%mac-zero (ssh-ipc-base) (* 76800 8))
  (%mac-zero (ssh-conn-base) (* 8192 8))
  (setf (mem-ref (+ (ssh-ipc-base) #x60438) :u32) 22)
  (modus.ssh:ssh-seed-random)
  (modus.ssh:ssh-init-strings)
  (modus.ssh:ssh-use-default-key)
  (modus.ssh:pre-compute-host-sign))

(defun %mac-ssh-serve-one (c)
  "Serve connection C on slot 0, start to finish, then close it."
  (let* ((cb (conn-base 0)) (ssh (+ cb #x20)))
    (%mac-zero cb (* 2048 8))
    (setf (svref *mac-ssh-conns* 0) c)
    (setf (mem-ref cb :u32) 2)                                ; established
    (ssh-copy-host-key 0)
    (setf (mem-ref (+ ssh #x2C) :u32) (arch-seed-random))
    (setf (mem-ref (+ (ssh-ipc-base) #x60500) :u32) 0)
    (setf (mem-ref (+ (ssh-ipc-base) #x60448) :u32) 0)
    (modus.ssh:pre-compute-server-eph ssh)
    (handler-case (modus.ssh:ssh-handle-connection ssh)
      (error (e) (write-string-serial "ssh: ") (ignore-errors (princ e)) (write-char-serial 10)))
    (ignore-errors (tcpc-close c))
    (setf (svref *mac-ssh-conns* 0) nil)
    (setf (mem-ref cb :u32) 0)))

;;; ---- the desk over RFB (VNC) -----------------------------------------------------------
;;; vessel's zero-rfbs, as the T420 runs it beside its gateway: a client ATTACHED to a sink (here
;;; the tcp-conns connection's write) rather than a socket of its own, fed what the viewer sends,
;;; and ticked by whoever drives it -- here a co-thread per viewer, one at a time.  The desk keeps
;;; the T420's row stamps (ppcmac-desk DESK-STAMP), so an update copies only the band painted.
;;; Pixels: the viewer's rows are B,G,R,X in memory; *FB* holds #xRRGGBB.

(defvar cl-user::*fb* nil)                 ; the desk's (ppcmac-desk.lisp DESK-SETUP, loaded after this)

(defun %mac-vnc-geometry ()
  (values nil nil (glass::fb-width cl-user::*fb*) (glass::fb-height cl-user::*fb*)))

(defun %mac-vnc-fill-row (y row)
  "*FB*'s row Y into the byte vector ROW as B,G,R,X pixels.  Into the vector, never
   its address: a thread's slice can end in this loop and another's allocation then
   move ROW, and the rest of a copy to where it had been was lost -- black to the
   row's end on the viewer."
  (declare (type (simple-array (unsigned-byte 8) (*)) row) (fixnum y)
           (optimize (speed 3) (safety 0)))
  (let* ((fb cl-user::*fb*) (px (glass::fb-pixels fb)) (w (glass::fb-width fb))
         (n (min w (floor (length row) 4))) (k (* y w)) (o 0))
    (declare (type (simple-array (unsigned-byte 32) (*)) px) (fixnum w n k o))
    (dotimes (i n)
      (let ((p (aref px k)))
        (setf (aref row o) (logand p 255)
              (aref row (+ o 1)) (logand (ash p -8) 255)
              (aref row (+ o 2)) (logand (ash p -16) 255)
              (aref row (+ o 3)) 0))
      (setq k (+ k 1) o (+ o 4)))))

(defun %mac-vnc-events ()
  "What the viewer sent, onto the desk's queue: a click or drag is button 1; a key is a press
   and its release (zero-rfbs passes presses only, so a modifier's keysym is dropped -- the
   viewer sends the keysym already shifted)."
  (dolist (e (kiln-zero-rfbs::%take-events))
    (multiple-value-bind (type rest) (floor e 1099511627776)
      (if (= type 4)
          (unless (<= #xFFE1 rest #xFFEE)
            (setq cl-user::*mac-events*
                  (append cl-user::*mac-events* (list (list :key t rest) (list :key nil rest)))))
          (multiple-value-bind (y x) (floor rest 1048576)
            (setq cl-user::*mac-mouse-x* x cl-user::*mac-mouse-y* y)
            (setq cl-user::*mac-events*
                  (append cl-user::*mac-events*
                          (list (list :pointer (if (member type '(1 2)) 1 0) x y)))))))))

(defun mac-rfb-screen ()
  "zero-rfbs *SCREEN* for the desk's *FB* (ppcmac-gateway sets it too)."
  (list :geometry #'%mac-vnc-geometry :fill-row #'%mac-vnc-fill-row))

(defun %mac-vnc-session (c)
  "Serve viewer C until it goes.  Its updates are this loop's, not RFBS-TICK's: the client's
   timer slot is marked, which RFBS-TICK skips -- the gateway's thread ticks the viewers
   attached through it, and two threads must not update one client."
  (let ((rc (kiln-zero-rfbs:rfbs-attach (lambda (bytes) (tcpc-write c bytes)))))
    (setf (kiln-zero-rfbs::cl-timer rc) :vnc-thread)
    (unwind-protect
         (loop
           (let ((v (tcpc-read c :max 4096 :timeout-ms 20)))
             (when (eq v :eof) (return))
             (when (plusp (length v)) (kiln-zero-rfbs:rfbs-input rc v))
             (unless (kiln-zero-rfbs::cl-open rc) (return))
             (%mac-vnc-events)
             (when (eq (kiln-zero-rfbs::cl-phase rc) :normal)
               (kiln-zero-rfbs::%guarded rc #'kiln-zero-rfbs::%sender-tick))))
      (kiln-zero-rfbs:rfbs-detach rc)
      (ignore-errors (tcpc-close c)))))

(defvar *mac-vnc-port* 5900)

(defun mac-vnc-serve ()
  "The desk over RFB on *MAC-VNC-PORT*, one viewer at a time.  It asks nobody who they are, so where there are
   settings it listens only if they say so (:vnc :yes, or CONFIG.TXT's vnc = yes)."
  (loop until cl-user::*fb* do (%sleep-ms 500))
  (setq kiln-zero-rfbs:*screen* (mac-rfb-screen)
        ;; TRLE first: deflate costs a G4 more than the link does
        kiln-zero-rfbs:*encodings* '(15 16 0))
  (unless (and (fboundp 'cl-user::t4-data-mount) (not (cl-user::%t4h-yes-p :vnc "vnc")))
    (%mac-vnc-listen)))

(defun %mac-vnc-listen ()
  (let ((l (tcpc-listen *mac-vnc-port*)))
    (write-string-serial "vnc: tcp-conns on 5900") (write-char-serial 10)
    (loop
      (let ((c (ignore-errors (tcpc-accept l :timeout-ms 60000))))
        (when c
          (handler-case (%mac-vnc-session c)
            (error (e) (write-string-serial "vnc: ") (ignore-errors (princ e)) (write-char-serial 10))))))))

(defvar *mac-net-up* nil "T once MAC-NET-SERVE listens.")

(defun mac-net-serve ()
  "The network thread: DHCP, then what listens."
  (let ((pipeline (intern "RUN-NET-PIPELINE" "MODUS-INT")))
    (when (and (fboundp pipeline) (funcall pipeline))
      (setq *net-ms-fn* #'%mac-ms)
      (funcall (intern "CO-SPAWN" "MODUS-INT") (lambda () (mac-vnc-serve)))
      (setq *mac-net-up* t)
      (unless (fboundp 'cl-user::t4-ssh-tick) (%mac-ssh-serve)))))

(defun %mac-ssh-serve ()
  "The kernel's own SSH, which lets anybody in: only an image without the desk's (vessel desk-sshd.lisp) has it."
  (%mac-ssh-keys)
  ;; net/ssh.lisp's transport seams (a runtime SETF FDEFINITION of TCP-SEND-CONN would
  ;; not reach its baked callers)
  (setq modus.ssh::*ssh-transport-send* #'%mac-ssh-send)
  (setq modus.ssh::*ssh-wait-data* #'%mac-ssh-wait-data)
  (let ((l (tcpc-listen 22)))
    (write-string-serial "ssh: tcp-conns on 22") (write-char-serial 10)
    (loop
      (let ((c (ignore-errors (tcpc-accept l :timeout-ms 60000))))
        (when c (%mac-ssh-serve-one c))))))
