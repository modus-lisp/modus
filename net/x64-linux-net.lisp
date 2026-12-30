;;;; x64-linux-net.lisp -- the machine's own network, clock, randomness and console for LINUX-RUN
;;;; (docs/spaces.md).
;;;;
;;;; (linux-outside '("api.anthropic.com")) is a :NET that reaches those hosts, port 443, and nobody
;;;; else: names are looked up here and not by the program, which is told of no other name, and a
;;;; connection to an address that is not one of theirs is refused.
;;;;
;;;; A TCP client of its own on net/ip.lisp's frames (TCP-CONNECT there has one connection, and does
;;;; not send again what was lost).  Any number of connections; all of it runs when polled.

(in-package :modus-int)

(defstruct (lxconn (:conc-name lxc-))
  (file nil) (ip 0) (port 0) (local 0) (state :syn)          ; :SYN :OPEN :CLOSED
  (una 0) (nxt 0) (rcv 0) (window 0) (told 0)      ; as RFC 9293 has them; TOLD: the window we last announced
  (sent nil) (unsent nil)                          ; ((seq flags . bytes) ...) not acknowledged; (bytes ...), :FIN last
  (early nil) (at 0) (tries 0) (closing nil))      ; ((seq . bytes) ...) past a gap; when the first of SENT went out
(defvar *lx-conns* nil)
(defvar *lx-port* 0)
(defstruct (lxnet (:conc-name lxw-))
  "Whom one program and its children may reach."
  (hosts nil)                                      ; ((name . (ip ...)) ...)
  (more nil)                                       ; called with a name that is not among them: its addresses, if it may be reached too
  (log nil))                                       ; what was asked for: (:name n), (:connect ip port), newest first

(defun lxn-32 (x) (logand x #xFFFFFFFF))
(defun lxn-after (a b) "How far A is past B, going round at 2^32." (let ((d (lxn-32 (- a b)))) (if (>= d #x80000000) (- d #x100000000) d)))
(defun lxn-ms () (floor (* 1000 (get-internal-real-time)) internal-time-units-per-second))
(defun lxn-room (c)
  (if (lxc-file c) (max 0 (- 60000 (reduce #'+ (mapcar #'length (lxf-data (lxc-file c)))))) 60000))

(defun lxn-segment (c seq flags bytes)
  "FLAGS: 1 FIN, 2 SYN, 4 RST, 8 PSH, 16 ACK."
  (let* ((n (length bytes)) (hl (if (logtest flags 2) 24 20)) (len (+ hl n)) (p (ip-make-frame len)) (w (lxn-room c)) (sum 0) (st (e1000-state-base)))
    (setf (lxc-told c) w)
    (buf-write-u16 p 34 (lxc-local c)) (buf-write-u16 p 36 (lxc-port c))
    (dotimes (i 4) (setf (aref p (+ 38 i)) (logand 255 (ash seq (* -8 (- 3 i)))) (aref p (+ 42 i)) (if (logtest flags 16) (logand 255 (ash (lxc-rcv c) (* -8 (- 3 i)))) 0)))
    (setf (aref p 46) (ash hl 2) (aref p 47) flags)
    (buf-write-u16 p 48 w)
    (when (= hl 24) (setf (aref p 54) 2 (aref p 55) 4) (buf-write-u16 p 56 1400))      ; MSS
    (replace p bytes :start1 (+ 34 hl))
    (dotimes (i 4) (setq sum (+ sum (ash (mem-ref (+ st #x18 i) :u8) (if (evenp i) 8 0)) (ash (logand 255 (ash (lxc-ip c) (* -8 (- 3 i)))) (if (evenp i) 8 0)))))
    (setq sum (+ sum 6 len))
    (dotimes (i len) (setq sum (+ sum (if (evenp i) (ash (aref p (+ 34 i)) 8) (aref p (+ 34 i))))))
    (loop while (> sum 65535) do (setq sum (+ (logand sum 65535) (ash sum -16))))
    (buf-write-u16 p 50 (logxor sum 65535))
    (ip-send-frame (lxc-ip c) 6 p len)))
(defun lxn-send-new (c flags bytes)
  (when (null (lxc-sent c)) (setf (lxc-at c) (lxn-ms) (lxc-tries c) 0))
  (setf (lxc-sent c) (append (lxc-sent c) (list (list* (lxc-nxt c) flags bytes))))
  (lxn-segment c (lxc-nxt c) flags bytes)
  (setf (lxc-nxt c) (lxn-32 (+ (lxc-nxt c) (length bytes) (if (logtest flags 3) 1 0)))))
(defun lxn-push (c)
  "Send what the other end has room for."
  (loop
    (let ((b (car (lxc-unsent c))))
      (when (or (null b) (not (eq (lxc-state c) :open))) (return))
      (cond ((eq b :fin) (pop (lxc-unsent c)) (lxn-send-new c 17 (vector)))
            ((and (lxc-sent c) (> (+ (lxn-32 (- (lxc-nxt c) (lxc-una c))) (length b)) (min 40000 (lxc-window c)))) (return))
            (t (pop (lxc-unsent c)) (lxn-send-new c 24 b))))))
(defun lxn-over (c)
  "C is gone."
  (setf (lxc-state c) :closed *lx-conns* (remove c *lx-conns*))
  (let ((f (lxc-file c))) (when f (when (lxf-busy f) (setf (lxf-err f) 111 (lxf-busy f) nil)) (lx-hang-up f))))

(defun lxn-take (c seq bytes fin)
  "Bytes from the other end, in order or not."
  (let ((d (lxn-after (lxc-rcv c) seq)))                 ; so many of them we have
    (cond ((< d 0) (when (< (length (lxc-early c)) 64) (pushnew (list* seq fin bytes) (lxc-early c) :key #'car)))
          (t (when (< d (length bytes))
               (let ((new (if (zerop d) bytes (subseq bytes d))))
                 (when (lxc-file c) (lx-give (lxc-file c) new))
                 (setf (lxc-rcv c) (lxn-32 (+ (lxc-rcv c) (length new))))))
             (when (and fin (= (lxc-rcv c) (lxn-32 (+ seq (length bytes)))))
               (setf (lxc-rcv c) (lxn-32 (+ 1 (lxc-rcv c))))
               (when (lxc-file c) (lx-hang-up (lxc-file c))))
             (let ((e (find-if (lambda (e) (>= (lxn-after (lxc-rcv c) (car e)) 0)) (lxc-early c))))
               (when e (setf (lxc-early c) (remove e (lxc-early c))) (lxn-take c (first e) (cddr e) (second e))))))))
(defun lxn-acked (c ack)
  (when (and (> (lxn-after ack (lxc-una c)) 0) (>= (lxn-after (lxc-nxt c) ack) 0))
    (setf (lxc-una c) ack (lxc-at c) (lxn-ms) (lxc-tries c) 0)
    (loop while (and (lxc-sent c)
                     (let ((s (car (lxc-sent c)))) (>= (lxn-after ack (+ (car s) (length (cddr s)) (if (logtest (second s) 3) 1 0))) 0)))
          do (pop (lxc-sent c)))))
(defun lxn-frame (buf)
  "A TCP segment for one of the connections."
  (let* ((ihl (* 4 (logand 15 (mem-ref (+ buf 14) :u8)))) (tcp (+ buf 14 ihl)) (ip (buf-read-u32-mem buf 26)) (port (buf-read-u16-mem tcp 0)) (local (buf-read-u16-mem tcp 2))
         (c (find-if (lambda (c) (and (= local (lxc-local c)) (= port (lxc-port c)) (= ip (lxc-ip c)))) *lx-conns*)))
    (when c
      (let* ((seq (buf-read-u32-mem tcp 4)) (ack (buf-read-u32-mem tcp 8)) (off (* 4 (ash (mem-ref (+ tcp 12) :u8) -4))) (flags (mem-ref (+ tcp 13) :u8))
             (n (max 0 (- (buf-read-u16-mem buf 16) ihl off))) (bytes (make-array n :element-type '(unsigned-byte 8))))
        (dotimes (i n) (setf (aref bytes i) (mem-ref (+ tcp off i) :u8)))
        (cond ((logtest flags 4) (when (or (and (eq (lxc-state c) :syn) (= ack (lxc-nxt c))) (= seq (lxc-rcv c))) (lxn-over c)))
              ((eq (lxc-state c) :syn)
               (when (and (= 18 (logand flags 18)) (= ack (lxc-nxt c)))
                 (setf (lxc-rcv c) (lxn-32 (+ seq 1)) (lxc-state c) :open (lxc-window c) (buf-read-u16-mem tcp 14))
                 (lxn-acked c ack) (lxn-segment c (lxc-nxt c) 16 (vector))
                 (let ((f (lxc-file c))) (when f (setf (lxf-busy f) nil (lxf-gen f) (lx-stamp))))
                 (lxn-push c)))
              ((logtest flags 16)
               (setf (lxc-window c) (buf-read-u16-mem tcp 14))
               (lxn-acked c ack)
               (when (or (> n 0) (logtest flags 1)) (lxn-take c seq bytes (logtest flags 1)) (lxn-segment c (lxc-nxt c) 16 (vector)))
               (lxn-push c)
               (when (and (lxc-closing c) (null (lxc-sent c)) (null (lxc-unsent c))) (lxn-over c))))))))
(defun lxn-pump ()
  "Read the frames that came, and send again what was lost."
  (dotimes (i 64)
    (let ((n (modus.net:nic-receive)))
      (when (zerop n) (return))
      (let ((buf (modus.net:nic-rx-buf)))
        (arp-answer buf)
        (when (and (= #x08 (mem-ref (+ buf 12) :u8)) (= 0 (mem-ref (+ buf 13) :u8)) (= 6 (mem-ref (+ buf 23) :u8))) (lxn-frame buf)))))
  (dolist (c *lx-conns*)
    (when (and (lxc-sent c) (> (- (lxn-ms) (lxc-at c)) (min 8000 (ash 400 (lxc-tries c)))))
      (setf (lxc-tries c) (+ 1 (lxc-tries c)) (lxc-at c) (lxn-ms))
      (if (> (lxc-tries c) 7) (lxn-over c)
          (let ((s (car (lxc-sent c)))) (lxn-segment c (first s) (second s) (cddr s)))))
    (when (and (eq (lxc-state c) :open) (< (lxc-told c) 3000) (> (lxn-room c) 30000)) (lxn-segment c (lxc-nxt c) 16 (vector)))))

(defun lxn-bits () "32 bits of the machine's own randomness." (let ((v (sp-entropy 4))) (logior (aref v 0) (ash (aref v 1) 8) (ash (aref v 2) 16) (ash (aref v 3) 24))))
(defun lxn-connect (f ip port)
  (let ((c (make-lxconn :file f :ip ip :port port :nxt (lxn-bits))))
    (when (zerop *lx-port*) (setq *lx-port* (logand (lxn-bits) #x3FFF)))
    (setq *lx-port* (logand (+ 1 *lx-port*) #x3FFF))
    (setf (lxc-local c) (+ 49152 *lx-port*) (lxc-una c) (lxc-nxt c) (lxf-busy f) t)
    (push c *lx-conns*)
    (lxn-send-new c 2 (vector))
    (lambda (f what bytes)
      (case what
        (:poll (lxn-pump) (not (eq (lxc-state c) :closed)))
        (:send (cond ((eq (lxc-state c) :closed) -32) ((> (length (lxc-unsent c)) 100) -11)
                     (t (let ((i 0) (n (length bytes)))
                          (loop while (< i n) do (let ((k (min n (+ i 1400)))) (setf (lxc-unsent c) (append (lxc-unsent c) (list (subseq bytes i k)))) (setq i k)))
                          (lxn-push c) n))))
        (:room (< (length (lxc-unsent c)) 100))
        (:close (unless (lxc-closing c) (setf (lxc-closing c) t (lxc-file c) nil (lxc-unsent c) (append (lxc-unsent c) '(:fin))) (lxn-push c)) nil)))))

;;; ---- names ----

(defun lxn-skip-name (b i) (loop (let ((n (aref b i))) (cond ((zerop n) (return (+ i 1))) ((>= n 192) (return (+ i 2))) (t (setq i (+ i n 1)))))))
(defun lxn-u16 (b i) (logior (ash (aref b i) 8) (aref b (+ i 1))))
(defun lxn-addresses (b)
  "The IPv4 addresses in the answer B."
  (let ((i (lxn-skip-name b 12)) (l nil))
    (setq i (+ i 4))
    (dotimes (k (lxn-u16 b 6) (nreverse l))
      (setq i (lxn-skip-name b i))
      (let ((n (lxn-u16 b (+ i 8))))
        (when (and (= 1 (lxn-u16 b i)) (= n 4)) (push (logior (ash (lxn-u16 b (+ i 10)) 16) (lxn-u16 b (+ i 12))) l))
        (setq i (+ i 10 n))))))
(defun lxn-resolve (name)
  "NAME's addresses, asked of the name server DHCP gave."
  (let* ((q (make-array 512 :initial-element 0)) (id (logand 65535 (lxn-bits))) (port (+ 20000 (logand 8191 (lxn-bits)))) (n (dns-build-query (lx-ascii name) (length name) q)) (st (e1000-state-base)))
    (setf (aref q 0) (ash id -8) (aref q 1) (logand id 255))
    (dotimes (try 4 (error "linux: no address for ~A" name))
      (udp-send (let ((ip (mem-ref (+ st #x58) :u32))) (if (zerop ip) #x0A000203 ip)) 53 port q n)
      (let ((k (udp-receive 2000)))
        (when (> k 12)
          (let ((b (make-array k)) (at (mem-ref (+ st #x7C) :u32)))
            (dotimes (i k) (setf (aref b i) (mem-ref (+ at i) :u8)))
            (when (and (= id (lxn-u16 b 0)) (lxn-addresses b)) (return (lxn-addresses b)))))))))
(defun lxn-asked (b)
  "The name in the question B, and its type."
  (let ((i 12) (l nil))
    (loop (let ((n (aref b i))) (when (zerop n) (return)) (when l (push #\. l)) (dotimes (k n) (push (char-downcase (code-char (aref b (+ i 1 k)))) l)) (setq i (+ i n 1))))
    (values (coerce (nreverse l) 'string) (lxn-u16 b (+ i 1)) (+ i 5))))
(defun lxn-name-server (net)
  "The name server the program sees: it knows NET's hosts."
  (lambda (f what b)
    (when (eq what :send)
      (multiple-value-bind (name type end) (lxn-asked b)
        (push (list :name name type) (lxw-log net))
        (let* ((ips (cdr (or (assoc name (lxw-hosts net) :test #'string=)
                             (let ((ips (and (lxw-more net) (funcall (lxw-more net) name)))) (and ips (car (push (cons name ips) (lxw-hosts net)))))))) (answers (if (= type 1) ips nil)))
          (lx-give f (concatenate 'vector (subseq b 0 2) (vector #x81 (if ips #x80 #x83) 0 1 0 (length answers) 0 0 0 0) (subseq b 12 end)
                                  (loop for ip in answers append (append '(192 12 0 1 0 1 0 0 1 0 0 4) (loop for s in '(-24 -16 -8 0) collect (logand 255 (ash ip s)))))))))
      (length b))))
(defun linux-outside (hosts &key resolve (connect 'lxn-connect))
  "A :NET that reaches HOSTS, by HTTPS, and nobody else.  On a machine with a network of its own, RESOLVE
   gives a name's addresses, and CONNECT is called as LXN-CONNECT is.  The second value is its LXNET."
  (unless (sp-entropy 4) (error "linux: this machine has no hardware randomness, so no secrets go out from it"))
  (when (and (null resolve) (zerop (mem-ref (+ (e1000-state-base) #x18) :u32))) (net-init-dhcp))
  (let ((net (make-lxnet :hosts (mapcar (lambda (h) (cons h (funcall (or resolve 'lxn-resolve) h))) hosts))))
    (values
      (lambda (f ip port)
        (let ((ip (reduce (lambda (a b) (logior (ash a 8) b)) ip)))
          (cond ((and (lxf-dgram f) (= port 53)) (lxn-name-server net))
                ((and (not (lxf-dgram f)) (= port 443) (some (lambda (h) (member ip (cdr h))) (lxw-hosts net))) (push (list :connect ip port) (lxw-log net)) (funcall connect f ip port))
                (t (push (list :refused ip port) (lxw-log net)) nil))))
      net)))

;;; ---- the clock ----

(defun lxn-cmos (r) (sp-port-out #x70 r) (sp-port-in #x71))
(defun linux-set-clock ()
  "Take the time from the machine's CMOS clock, which is in UTC: SET-UNIVERSAL-TIME."
  (sp-init)
  (loop
    (loop while (logtest #x80 (lxn-cmos 10)))
    (flet ((all () (mapcar #'lxn-cmos '(0 2 4 7 8 9))))
      (let ((a (all)) (b (all)) (mode (lxn-cmos 11)))
        (when (equal a b)
          (destructuring-bind (s m h d mo y) (if (logtest 4 mode) a (mapcar (lambda (x) (+ (* 10 (logand 7 (ash x -4))) (logand x 15) (if (> x 127) 80 0))) a))
            (return (set-universal-time (encode-universal-time s m h d mo (+ 2000 y) 0)))))))))

;;; ---- the serial console as a terminal ----

(defun linux-console (cols rows)
  "A :TTY that is the first serial port.  The byte 255, which no text has, begins a new size: columns
   and rows, two bytes each, low first."
  (let ((size nil))                                                     ; the bytes of one that is coming, reversed
    (list cols rows
        (lambda ()
          (let ((l nil))
            (loop while (and (logtest 1 (sp-port-in #x3FD)) (< (length l) 256))
                  do (let ((b (sp-port-in #x3F8)))
                       (cond (size (push b size)
                                   (when (= (length size) 5)
                                     (destructuring-bind (rh rl ch cl x) size
                                       (setq size nil) (linux-resize (lx-top *linux*) (+ cl (ash ch 8)) (+ rl (ash rh 8))))))
                             ((= b 255) (setq size (list b)))
                             (t (push b l)))))
            (if l (coerce (nreverse l) 'vector) nil)))
        (lambda (b) (dotimes (i (length b)) (loop until (logtest #x20 (sp-port-in #x3FD))) (sp-port-out #x3F8 (aref b i)))))))
