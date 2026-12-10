;;;; ip.lisp - ARP, IP, UDP, TCP, ICMP, DHCP, DNS (shared, arch-independent)
;;;;
;;;; Requires: nic.lisp (MODUS.NET:NIC-SEND, NIC-RECEIVE, NIC-RX-BUF) and a driver bound to it
;;;; Requires arch adapter: io-delay, e1000-state-base

;; Network state layout (relative to e1000-state-base):
;;   +0x00: MMIO base (u64)   +0x08: MAC (6 bytes)
;;   +0x10: RX cursor (u32)   +0x14: TX cursor (u32)
;;   +0x18: Our IP (4 bytes)  +0x1C: Gateway IP (u32)
;;   +0x28: Gateway MAC (6b)  +0x30: TCP state (u32)
;;   +0x34: TCP local port    +0x36: TCP remote port
;;   +0x38: TCP remote IP     +0x3C: TCP local seq
;;   +0x40: TCP ack seq       +0x58: DNS server (u32)
;;   +0x5C: Subnet mask       +0x60: DHCP state
;;   +0x64: DHCP xid          +0x68: DHCP offered IP
;;   +0x6C: DHCP server IP    +0x70: ICMP seq counter
;;   +0x74: UDP src port       +0x76: UDP src IP
;;   +0x7C: UDP data addr      +0x80: UDP data len

;; ================================================================
;; Byte order helpers
;; ================================================================

(defun htons (v)
  (logior (ash (logand v #xFF) 8)
          (logand (ash v -8) #xFF)))

(defun htonl (v)
  (let ((b0 (logand v #xFF)))
    (let ((b1 (logand (ash v -8) #xFF)))
      (let ((b2 (logand (ash v -16) #xFF)))
        (let ((b3 (logand (ash v -24) #xFF)))
          (let ((hi (ash b0 24)))
            (let ((mid (ash b1 16)))
              (let ((lo (ash b2 8)))
                (let ((hm (logior hi mid)))
                  (let ((hml (logior hm lo)))
                    (logior hml b3)))))))))))

(defun buf-write-u16 (buf off val)
  (aset buf off (logand (ash val -8) #xFF))
  (aset buf (+ off 1) (logand val #xFF)))

(defun buf-write-u32 (buf off val)
  (aset buf off (logand (ash val -24) #xFF))
  (aset buf (+ off 1) (logand (ash val -16) #xFF))
  (aset buf (+ off 2) (logand (ash val -8) #xFF))
  (aset buf (+ off 3) (logand val #xFF)))

(defun buf-read-u16 (buf off)
  (logior (ash (aref buf off) 8)
          (aref buf (+ off 1))))

(defun buf-read-u32 (buf off)
  (let ((b0 (aref buf off)))
    (let ((b1 (aref buf (+ off 1))))
      (let ((b2 (aref buf (+ off 2))))
        (let ((b3 (aref buf (+ off 3))))
          (let ((hi (ash b0 24)))
            (let ((mid (ash b1 16)))
              (let ((lo (ash b2 8)))
                (let ((hm (logior hi mid)))
                  (let ((hml (logior hm lo)))
                    (logior hml b3)))))))))))

(defun buf-copy-mac (buf dest-off src-addr)
  (dotimes (i 6)
    (aset buf (+ dest-off i) (mem-ref (+ src-addr i) :u8))))

(defun buf-read-u16-mem (addr off)
  (logior (ash (mem-ref (+ addr off) :u8) 8)
          (mem-ref (+ addr off 1) :u8)))

(defun buf-read-u32-mem (addr off)
  (let ((b0 (mem-ref (+ addr off) :u8)))
    (let ((b1 (mem-ref (+ addr (+ off 1)) :u8)))
      (let ((b2 (mem-ref (+ addr (+ off 2)) :u8)))
        (let ((b3 (mem-ref (+ addr (+ off 3)) :u8)))
          (let ((hi (ash b0 24)))
            (let ((mid (ash b1 16)))
              (let ((lo (ash b2 8)))
                (let ((hm (logior hi mid)))
                  (let ((hml (logior hm lo)))
                    (logior hml b3)))))))))))

;; ================================================================
;; Ethernet / ARP
;; ================================================================

(defun eth-set-header (buf dst-mac-addr ethertype)
  (let ((state (e1000-state-base)))
    (dotimes (i 6)
      (aset buf i (mem-ref (+ dst-mac-addr i) :u8)))
    (dotimes (i 6)
      (aset buf (+ 6 i) (mem-ref (+ state #x08 i) :u8)))
    (buf-write-u16 buf 12 ethertype)))

(defun arp-request (target-ip)
  (let ((state (e1000-state-base))
        (pkt (make-array 42)))
    ;; Ethernet: broadcast destination
    (dotimes (i 6) (aset pkt i #xFF))
    ;; Source MAC
    (dotimes (i 6) (aset pkt (+ 6 i) (mem-ref (+ state #x08 i) :u8)))
    ;; Ethertype: ARP = 0x0806
    (aset pkt 12 #x08) (aset pkt 13 #x06)
    ;; ARP header
    (aset pkt 14 0) (aset pkt 15 1)     ; HW type: Ethernet
    (aset pkt 16 #x08) (aset pkt 17 0)  ; Proto: IPv4
    (aset pkt 18 6) (aset pkt 19 4)     ; HW/Proto addr lengths
    (aset pkt 20 0) (aset pkt 21 1)     ; Opcode: request
    ;; Sender MAC
    (dotimes (i 6) (aset pkt (+ 22 i) (mem-ref (+ state #x08 i) :u8)))
    ;; Sender IP
    ;; (+0x18 holds the address's four bytes in wire order, as ARP-REPLY sends
    ;; them: a u32 read of it is little-endian only on a little-endian CPU --
    ;; on the PowerPC Mac 10.0.0.19 went out as 19.0.0.10)
    (dotimes (i 4) (aset pkt (+ 28 i) (mem-ref (+ state #x18 i) :u8)))
    ;; Target MAC: zeros
    (dotimes (i 6) (aset pkt (+ 32 i) 0))
    ;; Target IP
    (let ((tip (htonl target-ip)))
      (aset pkt 38 (logand tip #xFF))
      (aset pkt 39 (logand (ash tip -8) #xFF))
      (aset pkt 40 (logand (ash tip -16) #xFF))
      (aset pkt 41 (logand (ash tip -24) #xFF)))
    (modus.net:nic-send pkt 42)))

(defun arp-resolve ()
  (let ((state (e1000-state-base)))
    ;; #275: ARP the CONFIGURED gateway (state+0x1C, little-endian bytes as
    ;; stored by DHCP/static config; htonl converts to arp-request's host-
    ;; order convention).  This was hardcoded to QEMU slirp's 10.0.2.2,
    ;; which can never resolve on a real network.
    (arp-request (htonl (mem-ref (+ state #x1C) :u32)))
    (let ((found 0))
      (dotimes (round 200)
        (when (zerop found)
          (io-delay)
          (let ((pkt-len (modus.net:nic-receive)))
            (when (not (zerop pkt-len))
              (let ((buf (modus.net:nic-rx-buf)))
                (when (eq (mem-ref (+ buf 12) :u8) #x08)
                  (when (eq (mem-ref (+ buf 13) :u8) #x06)
                    (when (eq (mem-ref (+ buf 21) :u8) 2)
                      (dotimes (i 6)
                        (setf (mem-ref (+ state #x28 i) :u8)
                              (mem-ref (+ buf 22 i) :u8)))
                      (setq found 1)))))))))
      (when (not (zerop found))
        (%serial-byte 65) (%serial-byte 82) (%serial-byte 80) (%serial-byte 58)
        (%serial-byte 79) (%serial-byte 75) (%serial-byte 10))
      found)))

(defun arp-for-us-p (req-buf)
  "Does the ARP request in REQ-BUF ask for our address (+0x18, wire order)?"
  (let ((state (e1000-state-base)) (ok 1))
    (dotimes (i 4)
      (unless (eq (mem-ref (+ req-buf 38 i) :u8) (mem-ref (+ state #x18 i) :u8))
        (setq ok 0)))
    (eq ok 1)))

(defun arp-reply (req-buf)
  ;; Only a request for OUR address: the receive loops call this for every
  ;; request, and answering all of them claimed every address on the segment
  ;; (a PowerBook beside a T420 answered the T420's who-has for others) and
  ;; took each asker's MAC as the gateway's, so our traffic went to the T420.
  (when (arp-for-us-p req-buf)
    (%arp-reply req-buf)))

(defun arp-answer (buf)
  "If the frame in BUF is an ARP request for our address, answer it.  For the
   loops that wait on one connection (TCP-CONNECT, TCP-RECEIVE): while they
   poll, nothing else reads the NIC, and the other end's ARP for us during a
   handshake went unanswered (a T420's outbound SSH stalled at TCP:F)."
  (when (and (eq (mem-ref (+ buf 12) :u8) #x08) (eq (mem-ref (+ buf 13) :u8) #x06)
             (eq (buf-read-u16-mem buf 20) 1))
    (arp-reply buf)))

(defun %arp-reply (req-buf)
  (let ((state (e1000-state-base))
        (pkt (make-array 42)))
    ;; The gateway's MAC (every frame goes to it: ip-send has no netmask) --
    ;; learnt only from the gateway itself, else any host ARPing for us would
    ;; take our traffic.  +0x1C is wire-order bytes on some paths and a
    ;; host-order number on others (see build-cl-repl-common), so either order.
    (let ((fwd 1) (rev 1))
      (dotimes (i 4)
        (let ((b (mem-ref (+ req-buf 28 i) :u8)))
          (unless (eq b (mem-ref (+ state #x1C i) :u8)) (setq fwd 0))
          (unless (eq b (mem-ref (+ state #x1C (- 3 i)) :u8)) (setq rev 0))))
      (when (or (eq fwd 1) (eq rev 1))
        (dotimes (i 6)
          (setf (mem-ref (+ state #x28 i) :u8) (mem-ref (+ req-buf 22 i) :u8)))))
    (dotimes (i 6) (aset pkt i (mem-ref (+ req-buf 22 i) :u8)))
    (dotimes (i 6) (aset pkt (+ 6 i) (mem-ref (+ state #x08 i) :u8)))
    (aset pkt 12 #x08) (aset pkt 13 #x06)
    (aset pkt 14 0) (aset pkt 15 1)
    (aset pkt 16 #x08) (aset pkt 17 0)
    (aset pkt 18 6) (aset pkt 19 4)
    (aset pkt 20 0) (aset pkt 21 2)     ; reply
    (dotimes (i 6) (aset pkt (+ 22 i) (mem-ref (+ state #x08 i) :u8)))
    (dotimes (i 4) (aset pkt (+ 28 i) (mem-ref (+ state #x18 i) :u8)))
    (dotimes (i 6) (aset pkt (+ 32 i) (mem-ref (+ req-buf 22 i) :u8)))
    (dotimes (i 4) (aset pkt (+ 38 i) (mem-ref (+ req-buf 28 i) :u8)))
    (modus.net:nic-send pkt 42)))

;; ================================================================
;; IP
;; ================================================================

(defun ip-checksum (buf start len)
  (let ((sum 0)
        (i 0))
    (dotimes (j (truncate len 2))
      (let ((hi (aref buf (+ start i)))
            (lo (aref buf (+ start i 1))))
        (let ((word (logior (ash hi 8) lo)))
          (setq sum (+ sum word))
          (setq i (+ i 2)))))
    (let ((folded (+ (logand sum #xFFFF) (ash sum -16))))
      (logand (logxor folded #xFFFF) #xFFFF))))

(defun ip-send-frame (dst-ip proto pkt payload-len)
  "Send PKT, a frame whose IP payload (PAYLOAD-LEN bytes) already sits at
   offset 34: fill in the Ethernet and IP headers in place and hand it to the
   NIC.  A builder that puts its header and data there directly copies the
   packet once -- into the NIC's buffer."
  (let ((state (e1000-state-base))
        (total-len (+ 20 payload-len)))
    ;; Ethernet header: gateway MAC as destination
    (dotimes (i 6) (aset pkt i (mem-ref (+ state #x28 i) :u8)))
    (dotimes (i 6) (aset pkt (+ 6 i) (mem-ref (+ state #x08 i) :u8)))
    (aset pkt 12 #x08) (aset pkt 13 0)
    ;; IP header
    (aset pkt 14 #x45) (aset pkt 15 0)
    (buf-write-u16 pkt 16 total-len)
    (buf-write-u16 pkt 18 0)
    (aset pkt 20 #x40) (aset pkt 21 0)
    (aset pkt 22 64) (aset pkt 23 proto)
    (aset pkt 24 0) (aset pkt 25 0)
    ;; Source IP
    (aset pkt 26 (mem-ref (+ state #x18) :u8))
    (aset pkt 27 (mem-ref (+ state #x19) :u8))
    (aset pkt 28 (mem-ref (+ state #x1A) :u8))
    (aset pkt 29 (mem-ref (+ state #x1B) :u8))
    ;; Destination IP
    (let ((nip (htonl dst-ip)))
      (aset pkt 30 (logand nip #xFF))
      (aset pkt 31 (logand (ash nip -8) #xFF))
      (aset pkt 32 (logand (ash nip -16) #xFF))
      (aset pkt 33 (logand (ash nip -24) #xFF)))
    ;; IP checksum
    (let ((csum (ip-checksum pkt 14 20)))
      (aset pkt 24 (logand (ash csum -8) #xFF))
      (aset pkt 25 (logand csum #xFF)))
    (modus.net:nic-send pkt (+ 14 total-len))))

(defun ip-make-frame (payload-len)
  "A frame for IP-SEND-FRAME, payload at 34, in octets: an untyped vector is
   8 bytes a slot, 10 KB of garbage for every full-size packet."
  (make-array (+ 34 payload-len) :element-type '(unsigned-byte 8) :initial-element 0))

(defun ip-send (dst-ip proto payload-buf payload-len)
  (let ((pkt (ip-make-frame payload-len)))
    (dotimes (i payload-len)
      (aset pkt (+ 34 i) (aref payload-buf i)))
    (ip-send-frame dst-ip proto pkt payload-len)))

;; ================================================================
;; UDP
;; ================================================================

(defun udp-send (dst-ip dst-port src-port data len)
  (let* ((udp-len (+ 8 len))
         (pkt (ip-make-frame udp-len)))
    (buf-write-u16 pkt 34 src-port)
    (buf-write-u16 pkt 36 dst-port)
    (buf-write-u16 pkt 38 udp-len)
    (buf-write-u16 pkt 40 0)
    (dotimes (i len)
      (aset pkt (+ 42 i) (aref data i)))
    (ip-send-frame dst-ip 17 pkt udp-len)))

(defun udp-handle (buf ip-offset)
  (let ((state (e1000-state-base))
        (udp-offset (+ buf ip-offset 20)))
    (setf (mem-ref (+ state #x74) :u16)
          (logior (ash (mem-ref udp-offset :u8) 8)
                  (mem-ref (+ udp-offset 1) :u8)))
    (let ((b0 (mem-ref (+ buf (+ ip-offset 12)) :u8)))
      (let ((b1 (mem-ref (+ buf (+ ip-offset 13)) :u8)))
        (let ((b2 (mem-ref (+ buf (+ ip-offset 14)) :u8)))
          (let ((b3 (mem-ref (+ buf (+ ip-offset 15)) :u8)))
            (let ((hi (ash b0 24)))
              (let ((mid (ash b1 16)))
                (let ((lo (ash b2 8)))
                  (let ((hm (logior hi mid)))
                    (let ((hml (logior hm lo)))
                      (setf (mem-ref (+ state #x76) :u32)
                            (logior hml b3)))))))))))
    (let ((udp-len (logior (ash (mem-ref (+ udp-offset 4) :u8) 8)
                           (mem-ref (+ udp-offset 5) :u8))))
      (let ((data-len (- udp-len 8)))
        (setf (mem-ref (+ state #x7C) :u32) (+ udp-offset 8))
        (setf (mem-ref (+ state #x80) :u32) data-len)
        data-len))))

(defun udp-receive (timeout)
  (let ((state (e1000-state-base)))
    (setf (mem-ref (+ state #x80) :u32) 0)
    (let ((received 0))
      (dotimes (try timeout)
        (when (zerop received)
          (io-delay)
          (let ((pkt-len (modus.net:nic-receive)))
            (when (not (zerop pkt-len))
              (let ((buf (modus.net:nic-rx-buf)))
                (when (eq (mem-ref (+ buf 12) :u8) #x08)
                  (when (eq (mem-ref (+ buf 13) :u8) 0)
                    (when (eq (mem-ref (+ buf 23) :u8) 17)
                      (udp-handle buf 14)
                      (setq received (mem-ref (+ state #x80) :u32))))))))))
      received)))

(defun udp-rx-data-ref (index)
  (let ((data-addr (mem-ref (+ (e1000-state-base) #x7C) :u32)))
    (mem-ref (+ data-addr index) :u8)))

;; ================================================================
;; TCP Client
;; ================================================================

(defun tcp-checksum (tcp-buf tcp-len)
  (let ((state (e1000-state-base))
        (sum 0))
    ;; Pseudo-header: src IP
    (setq sum (+ sum (logior (ash (mem-ref (+ state #x18) :u8) 8)
                             (mem-ref (+ state #x19) :u8))))
    (setq sum (+ sum (logior (ash (mem-ref (+ state #x1A) :u8) 8)
                             (mem-ref (+ state #x1B) :u8))))
    ;; Pseudo-header: dst IP
    (let ((dip (mem-ref (+ state #x38) :u32)))
      (setq sum (+ sum (logand (ash dip -16) #xFFFF)))
      (setq sum (+ sum (logand dip #xFFFF))))
    ;; Pseudo-header: zero, proto=6, TCP length
    (setq sum (+ sum 6))
    (setq sum (+ sum tcp-len))
    ;; TCP segment
    (let ((i 0))
      (dotimes (j (truncate tcp-len 2))
        (let ((hi (aref tcp-buf i))
              (lo (aref tcp-buf (+ i 1))))
          (setq sum (+ sum (logior (ash hi 8) lo))))
        (setq i (+ i 2)))
      (when (not (zerop (mod tcp-len 2)))
        (let ((last-byte (aref tcp-buf i)))
          (setq sum (+ sum (ash last-byte 8))))))
    ;; Fold carry
    (let ((folded (+ (logand sum #xFFFF) (ash sum -16))))
      (let ((folded2 (+ (logand folded #xFFFF) (ash folded -16))))
        (logand (logxor folded2 #xFFFF) #xFFFF)))))

;; Seams a board may override (net/r8152-post.lisp): a bare ACK built without
;; the general path's allocations (NIL = not available here), and the
;; advertised receive window.
(declaim (overridable tcp-send-ack-fast))
(defun tcp-send-ack-fast () nil)
(declaim (overridable tcp-rx-window))
(defun tcp-rx-window () 8192)

(defun tcp-send-segment (flags data data-len)
  (if (and (eql flags 16) (zerop data-len) (tcp-send-ack-fast))
      (setf (mem-ref (+ (e1000-state-base) #x4C) :u32) 0)
      (tcp-send-segment-1 flags data data-len)))

(defun tcp-send-segment-1 (flags data data-len)
  ;; A SYN carries an MSS option (kind 2, length 4, 1460).  Without one the
  ;; peer must assume RFC 9293's default of 536 bytes, and did: every segment
  ;; of an HTTP fetch was 536 bytes, ~2.7x the packets (and per-packet costs)
  ;; of a 1460-byte MSS.  Only SYNs carry it; the header is then 24 bytes.
  (let* ((state (e1000-state-base))
         (syn (not (zerop (logand flags 2))))
         (hdr (if syn 24 20))
         (tcp-len (+ hdr data-len))
         (seg (make-array tcp-len)))
    (buf-write-u16 seg 0 (mem-ref (+ state #x34) :u16))
    (buf-write-u16 seg 2 (mem-ref (+ state #x36) :u16))
    (buf-write-u32 seg 4 (mem-ref (+ state #x3C) :u32))
    (buf-write-u32 seg 8 (mem-ref (+ state #x40) :u32))
    (aset seg 12 (if syn #x60 #x50)) (aset seg 13 flags)
    (buf-write-u16 seg 14 (tcp-rx-window))
    (aset seg 16 0) (aset seg 17 0)
    (aset seg 18 0) (aset seg 19 0)
    (when syn
      (aset seg 20 2) (aset seg 21 4) (aset seg 22 #x05) (aset seg 23 #xB4))
    (when (not (zerop data-len))
      (dotimes (i data-len)
        (aset seg (+ hdr i) (aref data i))))
    (let ((csum (tcp-checksum seg tcp-len)))
      (aset seg 16 (logand (ash csum -8) #xFF))
      (aset seg 17 (logand csum #xFF)))
    (if (zerop data-len)
        (when (not (zerop (logand flags 3)))
          (setf (mem-ref (+ state #x3C) :u32)
                (+ (mem-ref (+ state #x3C) :u32) 1)))
        (setf (mem-ref (+ state #x3C) :u32)
              (+ (mem-ref (+ state #x3C) :u32) data-len)))
    (setf (mem-ref (+ state #x4C) :u32) 0)
    (let ((dst-ip (mem-ref (+ state #x38) :u32)))
      (ip-send dst-ip 6 seg tcp-len))))

(defun tcp-segment-ours-p (buf)
  "Whether the TCP segment in frame BUF (IPv4, 20-byte header) is from our peer's port to ours."
  (let ((state (e1000-state-base)))
    (and (eql (buf-read-u16-mem buf 34) (mem-ref (+ state #x36) :u16))
         (eql (buf-read-u16-mem buf 36) (mem-ref (+ state #x34) :u16)))))

(defun tcp-payload-len (buf)
  "The data bytes in the TCP segment in frame BUF: IP total length less both headers."
  (- (buf-read-u16-mem buf 16) 20 (* 4 (ash (mem-ref (+ buf 46) :u8) -4))))

;; A wait of MS milliseconds begun at START (GET-INTERNAL-REAL-TIME), POLLS polls ago: over
;; by the clock, or -- where the clock has not moved since START (an image without one) --
;; after FALLBACK-POLLS polls, the fixed counts these waits always had.  A poll's length
;; differs a hundredfold between machines (QEMU's ~1.5 ms, the T420's USB NIC ~20 us).
(defun tcp-wait-over-p (polls start ms fallback-polls)
  (let ((e (- (get-internal-real-time) start)))
    (if (zerop e)
        (>= polls fallback-polls)
        (>= (* e 1000) (* ms internal-time-units-per-second)))))

(defun tcp-connect (dst-ip dst-port)
  (let ((state (e1000-state-base)))
    ;; Local port and ISN must VARY per connection.  They used to be the
    ;; constants 49152 and 1000, so every outbound connection reused one 4-tuple
    ;; and one sequence space: the first fetch of a boot succeeded and closed,
    ;; the peer held that tuple in TIME_WAIT, and the next SYN — carrying an ISN
    ;; below the sequence numbers the peer had already seen — was dropped as an
    ;; old duplicate.  Symptom: fetch #1 perfect (TCP:OK, full byte count),
    ;; fetch #2 `TCP:F`.  This is invisible to a single-fetch demo, which is all
    ;; the net images shipped with; it appears the moment a driver fetches
    ;; twice.
    ;;
    ;; The counter lives at the free state slot 0x50.  It is MASKED because
    ;; bare-metal DRAM is not zeroed, so it can start as garbage — only the
    ;; SEQUENCE of values matters, never the starting value.
    ;;
    ;; A board that ZEROES the state block (the T420's %T4-NET-UP) started the count at 1 every
    ;; boot, so its first connects reused the last boot's ports -- which the peer may still hold
    ;; open (a session the reset cut off), and its answer to our SYN is then a bare ACK, not a
    ;; SYN-ACK.  A zero counter starts from the clock's low bits instead.
    (let ((n (logand (+ (let ((c (mem-ref (+ state #x50) :u32)))
                          (if (zerop c) (get-internal-real-time) c))
                        1)
                     #x3FFF)))
      (setf (mem-ref (+ state #x50) :u32) n)
      (setf (mem-ref (+ state #x30) :u32) 1)
      (setf (mem-ref (+ state #x34) :u16) (+ 49152 n))
      (setf (mem-ref (+ state #x3C) :u32) (logand (+ 1000 (* n 65536))
                                                  #xFFFFFFFF)))
    (setf (mem-ref (+ state #x36) :u16) dst-port)
    (setf (mem-ref (+ state #x38) :u32) dst-ip)
    (setf (mem-ref (+ state #x40) :u32) 0)
    ;; THE WAIT IS BY THE CLOCK, and the SYN is sent again (same ISN) each second with no
    ;; SYN-ACK, three in all.  It was ONE SYN and 500 polls: ~10 ms on the T420, whose polls
    ;; take ~20 us, so a SYN-ACK a little late failed the connect (and a lost SYN always did).
    ;; An image whose clock does not run waits 500 polls a SYN, as before.  And only a SYN-ACK
    ;; for THIS connection's ports is taken.
    (let ((isn (mem-ref (+ state #x3C) :u32))
          (connected 0)
          (syns 1) (syn-try 0) (syn-at (get-internal-real-time)) (try 0))
      (tcp-send-segment 2 (make-array 0) 0)
      (loop
        (when (not (zerop connected)) (return))
        (when (tcp-wait-over-p (- try syn-try) syn-at 1000 500)
          (when (>= syns 3) (return))
          (setf (mem-ref (+ state #x3C) :u32) isn)
          (tcp-send-segment 2 (make-array 0) 0)
          (setq syns (+ syns 1) syn-try try syn-at (get-internal-real-time)))
        (setq try (+ try 1))
        (progn
          (io-delay)
          (let ((pkt-len (modus.net:nic-receive)))
            (when (not (zerop pkt-len))
              (let ((buf (modus.net:nic-rx-buf)))
                (arp-answer buf)
                (when (eq (mem-ref (+ buf 12) :u8) #x08)
                  (when (eq (mem-ref (+ buf 13) :u8) 0)
                    (when (eq (mem-ref (+ buf 23) :u8) 6)
                      (let ((tcp-flags (mem-ref (+ buf 47) :u8)))
                        ;; AN ACK WITHOUT SYN on our ports: the peer still holds an old
                        ;; connection on this tuple.  RFC 9293 3.10.7.3 (SYN-SENT): reset it
                        ;; (RST, seq = its ACK number), then the SYN again.
                        (when (and (eq (logand tcp-flags #x16) #x10) (tcp-segment-ours-p buf))
                          (setf (mem-ref (+ state #x3C) :u32) (buf-read-u32-mem buf 42))
                          (tcp-send-segment 4 (make-array 0) 0)
                          (setf (mem-ref (+ state #x3C) :u32) isn)
                          (tcp-send-segment 2 (make-array 0) 0))
                        (when (and (eq (logand tcp-flags #x12) #x12) (tcp-segment-ours-p buf))
                          (let ((their-seq (buf-read-u32-mem buf 38)))
                            (setf (mem-ref (+ state #x40) :u32) (+ their-seq 1))
                            (tcp-send-segment 16 (make-array 0) 0)
                            (setf (mem-ref (+ state #x30) :u32) 2)
                            (setq connected 1))))))))))))
      (if (not (zerop connected))
          (progn
            (%serial-byte 84) (%serial-byte 67) (%serial-byte 80) (%serial-byte 58)
            (%serial-byte 79) (%serial-byte 75) (%serial-byte 10)
            1)
          (progn
            (%serial-byte 84) (%serial-byte 67) (%serial-byte 80) (%serial-byte 58)
            (%serial-byte 70) (%serial-byte 10)
            0)))))

(defun tcp-send (data len)
  (tcp-send-segment 24 data len))

(defun tcp-flush-ack ()
  "Send the ACK a delayed in-order segment is owed (state+0x4C = 1)."
  (when (not (zerop (mem-ref (+ (e1000-state-base) #x4C) :u32)))
    (tcp-send-segment 16 (make-array 0) 0)))

;; One unit of waiting after an EMPTY receive poll: at most an IO-DELAY.  A
;; board whose NIC can say "a frame is ready" without consuming it overrides
;; this to return as soon as one is, so timeouts keep their length (TIMEOUT
;; units) while a busy stream is never made to sit out a whole delay.
;; Returns true when it knows a frame is ready; NIL when it timed out (or,
;; here, cannot tell).
(declaim (overridable net-rx-idle))
(defun net-rx-idle () (io-delay) nil)

(defun tcp-receive (timeout)
  (let ((state (e1000-state-base))
        (received 0))
    ;; Poll FIRST and wait only after an EMPTY poll.  It used to IO-DELAY
    ;; before every poll, so a queue of segments drained at one per delay:
    ;; 1.5 ms each on the Pi, 3.4 ms per segment end to end (tcpdump), which
    ;; capped an HTTP fetch at ~115 KB/s however fast the peer sent.
    (dotimes (try timeout)
      (when (zerop received)
        (let ((pkt-len (modus.net:nic-receive)))
          ;; Flush a delayed ACK only when the wait ends with NOTHING ready:
          ;; with one frame per USB transfer the poll right after a frame is
          ;; always empty, so flushing there ACKed every segment again.
          (when (zerop pkt-len)
            (when (not (net-rx-idle)) (tcp-flush-ack)))
          (when (not (zerop pkt-len))
            (let ((buf (modus.net:nic-rx-buf)))
              (arp-answer buf)
              (when (eq (mem-ref (+ buf 12) :u8) #x08)
                (when (eq (mem-ref (+ buf 13) :u8) 0)
                  (when (eq (mem-ref (+ buf 23) :u8) 6)
                    (let ((tcp-flags (mem-ref (+ buf 47) :u8))
                          (ip-total (buf-read-u16-mem buf 16))
                          (tcp-data-off (ash (logand (mem-ref (+ buf 46) :u8) #xF0) -2)))
                      (let ((data-len (- ip-total (+ 20 tcp-data-off))))
                        (when (> data-len 0)
                          ;; In-order only: accept a segment ONLY when its seq
                          ;; matches the next byte we expect (state+0x40, the
                          ;; ack we advertise).  A retransmitted/out-of-order
                          ;; segment must NOT be delivered — the HTTP client
                          ;; used to append a duplicate segment mid-stream,
                          ;; corrupting a fetched tarball (alexandria install:
                          ;; FETCHED 276588 vs served 276480, +108 dup bytes).
                          ;; Same fix as net-deliver-data on the server path:
                          ;; re-ACK the expected seq and wait for the right
                          ;; bytes.
                          (let ((their-seq (buf-read-u32-mem buf 38))
                                (expected (mem-ref (+ state #x40) :u32)))
                            (if (eql their-seq expected)   ; EQL: a 32-bit seq is a BIGNUM on i386 (>= 2^29), EQ is false
                                (progn
                                  (setf (mem-ref (+ state #x40) :u32) (+ their-seq data-len))
                                  ;; DELAYED ACK (RFC 9293 3.8.6.3): every
                                  ;; second in-order segment, or as soon as a
                                  ;; poll finds nothing queued (TCP-FLUSH-ACK
                                  ;; below).  An ACK costs ~80 us here.
                                  (if (>= (mem-ref (+ state #x4C) :u32) 1)
                                      (tcp-send-segment 16 (make-array 0) 0)
                                      (setf (mem-ref (+ state #x4C) :u32) 1))
                                  (setq received data-len))
                                (tcp-send-segment 16 (make-array 0) 0))))
                        ;; FIN.  A FIN consumes ONE sequence number, and it
                        ;; consumes it AFTER this segment's own payload — so the
                        ;; next byte we expect is their-seq + data-len + 1, not
                        ;; their-seq + 1.  The old code stored their-seq + 1
                        ;; unconditionally, REWINDING the ack past payload this
                        ;; very segment carried.
                        ;;
                        ;; It also closed unconditionally.  The data path above
                        ;; is strictly in-order: a segment arriving after a drop
                        ;; is refused and re-ACKed so the sender retransmits.
                        ;; Accepting the FIN while that hole is outstanding
                        ;; threw the recovery away — we marked the socket CLOSED
                        ;; with bytes still missing, which is how a 348 KB fetch
                        ;; came back truncated (`RXEND why=1`, the peer-closed
                        ;; arm, at 161k/226k/298k run to run).
                        ;;
                        ;; Measured: baseline 3 of 9 large fetches complete,
                        ;; with this fix 9 of 9, arms alternated over 3 rounds.
                        ;;
                        ;; Both sides are masked to 32 bits because the stored
                        ;; ack truncates on the :u32 store and a 348 KB body
                        ;; whose random ISN starts near 2^32 wraps mid-transfer.
                        (when (not (zerop (logand tcp-flags 1)))
                          (let ((their-seq (buf-read-u32-mem buf 38))
                                (expected (mem-ref (+ state #x40) :u32)))
                            ;; EQL, as the data path above: on i386 a 32-bit seq
                            ;; at or past 2^30 is a BIGNUM, and CL promises
                            ;; nothing of EQ on two of them.  (Never seen to
                            ;; refuse a FIN: 918 fetches all ended on one.)
                            (if (eql expected
                                     (logand (+ their-seq data-len) #xFFFFFFFF))
                                (progn
                                  (setf (mem-ref (+ state #x40) :u32)
                                        (logand (+ expected 1) #xFFFFFFFF))
                                  (tcp-send-segment 16 (make-array 0) 0)
                                  (setf (mem-ref (+ state #x30) :u32) 0))
                                (tcp-send-segment 16 (make-array 0) 0))))))))))))))
    received))

(defun tcp-close ()
  ;; FIN, then a short wait for the peer's FIN, which is ACKed.  It never was: the peer held
  ;; every connection we closed in LAST-ACK, retransmitting its FIN until it gave up (the
  ;; T420's sshd host: 11 such sockets after 10 connects).  Bounded, and best effort.
  ;; A PEER THAT CLOSED FIRST (an HTTP/1.0 server: TCP-RECEIVE took its FIN and ACKed it, state 0)
  ;; sends no FIN again -- only the ACK of ours, which ends the wait.  It used to wait for a FIN
  ;; there too, the whole second: every HTTP fetch took >= 1 s (kiln t420's 671 pieces, 11 min).
  (let* ((state (e1000-state-base))
         (peer-closed (zerop (mem-ref (+ state #x30) :u32))))
    (tcp-send-segment 17 (make-array 0) 0)
    ;; up to a second by the clock (the Pi's sshd: its FIN 10 ms after ours), or 200 polls
    (do ((try 0 (+ try 1)) (start (get-internal-real-time)))
        ((tcp-wait-over-p try start 1000 200))
      (let ((pkt-len (modus.net:nic-receive)))
        (if (zerop pkt-len)
            (io-delay)
            (let ((buf (modus.net:nic-rx-buf)))
              (arp-answer buf)
              (when (and (eq (mem-ref (+ buf 12) :u8) #x08) (eq (mem-ref (+ buf 13) :u8) 0)
                         (eq (mem-ref (+ buf 23) :u8) 6) (tcp-segment-ours-p buf))
                (let ((flags (mem-ref (+ buf 47) :u8)))
                  (cond ((not (zerop (logand flags 1)))
                         (setf (mem-ref (+ state #x40) :u32)
                               (logand (+ (buf-read-u32-mem buf 38) (tcp-payload-len buf) 1) #xFFFFFFFF))
                         (tcp-send-segment 16 (make-array 0) 0)
                         (return))
                        ((and peer-closed (not (zerop (logand flags #x10))))
                         (return)))))))))
    (setf (mem-ref (+ state #x30) :u32) 0)))

;; ================================================================
;; TCP Server (listen/accept)
;; ================================================================

(defun tcp-listen (port)
  (let ((state (e1000-state-base)))
    (setf (mem-ref (+ state #x30) :u32) 3)
    (setf (mem-ref (+ state #x34) :u16) port)
    (setf (mem-ref (+ state #x36) :u16) 0)
    (setf (mem-ref (+ state #x38) :u32) 0)
    1))

(defun tcp-accept (timeout)
  (let ((state (e1000-state-base))
        (accepted 0))
    (dotimes (try timeout)
      (when (zerop accepted)
        (io-delay)
        (let ((pkt-len (modus.net:nic-receive)))
          (when (not (zerop pkt-len))
            (let ((buf (modus.net:nic-rx-buf)))
              (when (eq (mem-ref (+ buf 12) :u8) #x08)
                (when (eq (mem-ref (+ buf 13) :u8) 0)
                  (when (eq (mem-ref (+ buf 23) :u8) 6)
                    (let ((tcp-flags (mem-ref (+ buf 47) :u8)))
                      (when (eq (logand tcp-flags #x02) #x02)
                        (let ((their-seq (buf-read-u32-mem buf 38))
                              (their-ip (buf-read-u32-mem buf 26))
                              (their-port (buf-read-u16-mem buf 34)))
                          (setf (mem-ref (+ state #x38) :u32) their-ip)
                          (setf (mem-ref (+ state #x36) :u16) their-port)
                          (setf (mem-ref (+ state #x3C) :u32) 1000)
                          (setf (mem-ref (+ state #x40) :u32) (+ their-seq 1))
                          (tcp-send-segment 18 (make-array 0) 0)
                          ;; Wait for ACK
                          (let ((ack-done 0))
                            (dotimes (d2 500)
                              (when (zerop ack-done)
                                (io-delay)
                                (let ((pkt-len2 (modus.net:nic-receive)))
                                  (when (not (zerop pkt-len2))
                                    (let ((b2 (modus.net:nic-rx-buf)))
                                      (when (eq (mem-ref (+ b2 12) :u8) #x08)
                                        (when (eq (mem-ref (+ b2 13) :u8) 0)
                                          (when (eq (mem-ref (+ b2 23) :u8) 6)
                                            (let ((f2 (mem-ref (+ b2 47) :u8)))
                                              (when (eq (logand f2 #x10) #x10)
                                                (setf (mem-ref (+ state #x30) :u32) 2)
                                                (setq ack-done 1)
                                                (setq accepted 1)))))))))))))))))))))))
    (if (not (zerop accepted))
        (progn
          (%serial-byte 76) (%serial-byte 79) (%serial-byte 75) (%serial-byte 10)
          1)
        (progn
          (%serial-byte 76) (%serial-byte 70) (%serial-byte 10)
          0))))

;; ================================================================
;; Multi-Connection TCP (for SSH server)
;; ================================================================

(defun conn-base (conn)
  (+ (ssh-conn-base) (ash conn 14)))

(defun conn-ssh (conn)
  (+ (conn-base conn) #x20))

(defun conn-alloc ()
  (let ((i 0) (found 0))
    (loop
      (when (>= i 4) (return (- 0 1)))
      (when (zerop found)
        (when (zerop (mem-ref (conn-base i) :u32))
          (setq found 1)
          (return i)))
      (setq i (+ i 1)))))

(defun conn-free (conn)
  (setf (mem-ref (conn-base conn) :u32) 0))

(defun conn-init (conn local-port remote-port remote-ip)
  (let ((cb (conn-base conn)))
    (setf (mem-ref cb :u32) 2)
    (setf (mem-ref (+ cb #x004) :u32) local-port)
    (setf (mem-ref (+ cb #x008) :u32) remote-port)
    (setf (mem-ref (+ cb #x00C) :u32) remote-ip)
    (setf (mem-ref (+ cb #x010) :u32) 1000)
    (setf (mem-ref (+ cb #x014) :u32) 0)
    (setf (mem-ref (+ cb #x018) :u32) 0)))

(defun tcp-checksum-conn (cb tcp-buf tcp-len)
  (let ((state (e1000-state-base))
        (sum 0))
    (setq sum (+ sum (logior (ash (mem-ref (+ state #x18) :u8) 8)
                             (mem-ref (+ state #x19) :u8))))
    (setq sum (+ sum (logior (ash (mem-ref (+ state #x1A) :u8) 8)
                             (mem-ref (+ state #x1B) :u8))))
    (let ((dip (mem-ref (+ cb #x00C) :u32)))
      (setq sum (+ sum (logand (ash dip -16) #xFFFF)))
      (setq sum (+ sum (logand dip #xFFFF))))
    (setq sum (+ sum 6))
    (setq sum (+ sum tcp-len))
    (let ((i 0))
      (dotimes (j (truncate tcp-len 2))
        (let ((hi (aref tcp-buf i))
              (lo (aref tcp-buf (+ i 1))))
          (setq sum (+ sum (logior (ash hi 8) lo))))
        (setq i (+ i 2)))
      (when (not (zerop (mod tcp-len 2)))
        (let ((last-byte (aref tcp-buf i)))
          (setq sum (+ sum (ash last-byte 8))))))
    (let ((folded (+ (logand sum #xFFFF) (ash sum -16))))
      (let ((folded2 (+ (logand folded #xFFFF) (ash folded -16))))
        (logand (logxor folded2 #xFFFF) #xFFFF)))))

(defun tcp-send-segment-conn (cb flags data data-len)
  (let ((tcp-len (+ 20 data-len))
        (seg (make-array 1480)))
    (buf-write-u16 seg 0 (mem-ref (+ cb #x004) :u32))
    (buf-write-u16 seg 2 (mem-ref (+ cb #x008) :u32))
    (buf-write-u32 seg 4 (mem-ref (+ cb #x010) :u32))
    (buf-write-u32 seg 8 (mem-ref (+ cb #x014) :u32))
    (aset seg 12 #x50) (aset seg 13 flags)
    (buf-write-u16 seg 14 8192)
    (aset seg 16 0) (aset seg 17 0)
    (aset seg 18 0) (aset seg 19 0)
    (when (not (zerop data-len))
      (dotimes (i data-len)
        (aset seg (+ 20 i) (aref data i))))
    (let ((csum (tcp-checksum-conn cb seg tcp-len)))
      (aset seg 16 (logand (ash csum -8) #xFF))
      (aset seg 17 (logand csum #xFF)))
    (if (zerop data-len)
        (when (not (zerop (logand flags 3)))
          (setf (mem-ref (+ cb #x010) :u32)
                (+ (mem-ref (+ cb #x010) :u32) 1)))
        (setf (mem-ref (+ cb #x010) :u32)
              (+ (mem-ref (+ cb #x010) :u32) data-len)))
    (let ((dst-ip (mem-ref (+ cb #x00C) :u32)))
      (spin-lock (+ (ssh-ipc-base) #x60430))
      (ip-send dst-ip 6 seg tcp-len)
      (spin-unlock (+ (ssh-ipc-base) #x60430)))))

;; A segment must fit one Ethernet frame: TCP-SEND-SEGMENT-CONN builds it in a
;; 1480-byte array and hands it to the NIC whole, so a longer payload overran
;; both (an SSH reply over ~1400 bytes never arrived).  Split at 1360 bytes,
;; which also stays under the MSS of tunnelled paths.
(declaim (overridable tcp-send-conn))
(defun tcp-send-conn (cb data len)
  (if (<= len 1360)
      (tcp-send-segment-conn cb 24 data len)
      (let ((off 0))
        (loop
          (when (>= off len) (return ()))
          (let ((n (- len off)))
            (when (> n 1360) (setq n 1360))
            (let ((chunk (make-array n)))
              (dotimes (i n) (aset chunk i (aref data (+ off i))))
              (tcp-send-segment-conn cb 24 chunk n))
            (setq off (+ off n)))))))

(defun tcp-ack-conn (cb)
  (tcp-send-segment-conn cb 16 (make-array 0) 0))

(defun tcp-close-conn (cb)
  (tcp-send-segment-conn cb 17 (make-array 0) 0)
  (setf (mem-ref cb :u32) 0))

(defun net-find-connection (src-ip src-port dst-port)
  (let ((i 0)
        (found (- 0 1)))
    (loop
      (when (>= i 4) (return found))
      (let ((cb (conn-base i)))
        (when (not (zerop (mem-ref cb :u32)))
          (when (eq (mem-ref (+ cb #x00C) :u32) src-ip)
            (when (eq (mem-ref (+ cb #x008) :u32) src-port)
              (when (eq (mem-ref (+ cb #x004) :u32) dst-port)
                (setq found i)
                (return found))))))
      (setq i (+ i 1)))))

(declaim (overridable net-deliver-data))
(defun net-deliver-data (conn buf pkt-len tcp-flags)
  ;; RST or FIN from the client of the connection being served: it is gone (or
  ;; sends nothing more), so the SSH waits stop waiting (SSH-PEER-CLOSED-P).
  ;; Without this a dead client held the single-threaded server for a whole
  ;; wait timeout, and SYNs that queued while it booted each became one.
  (when (and (not (zerop (logand tcp-flags 5)))
             (eq conn (mem-ref (+ (ssh-ipc-base) #x60448) :u32)))
    (setf (mem-ref (+ (ssh-ipc-base) #x60458) :u32) 1))
  (let ((cb (conn-base conn))
        (ssh (conn-ssh conn)))
    (let ((ip-total (buf-read-u16-mem buf 16))
          (tcp-data-off (ash (logand (mem-ref (+ buf 46) :u8) #xF0) -2)))
      (let ((data-len (- ip-total (+ 20 tcp-data-off))))
        (when (> data-len 0)
          ;; TCP reassembly: only APPEND an IN-ORDER segment (their-seq matches
          ;; the next byte we expect, tracked at cb+0x014).  A duplicate
          ;; (their-seq < expected, e.g. a retransmit provoked by our SYN-ACK
          ;; retransmit) or an out-of-order segment must NOT be appended — else
          ;; the recv buffer gets a duplicate version/KEXINIT and the reader
          ;; mis-parses.  In both non-matching cases just re-ACK the expected
          ;; seq so the client resends the right bytes.
          (let ((their-seq (buf-read-u32-mem buf 38))
                (expected (mem-ref (+ cb #x014) :u32)))
            (if (eql their-seq expected)   ; EQL: a 32-bit seq is a BIGNUM on i386 (>= 2^29), EQ is false
                ;; Copy data BEFORE sending ACK — the ACK triggers DWC2 MMIO
                ;; which can complete a pending bulk-IN on another channel,
                ;; overwriting the receive buffer while we still read it.
                (let ((buf-len (mem-ref (+ ssh #x6D4) :u32))
                      (data-start (+ (+ (+ buf 14) 20) tcp-data-off)))
                  (let ((i 0))
                    (loop
                      (when (>= i data-len) (return 0))
                      (setf (mem-ref (+ (+ (+ ssh #x6D8) buf-len) i) :u8)
                            (mem-ref (+ data-start i) :u8))
                      (setq i (+ i 1))))
                  (setf (mem-ref (+ ssh #x6D4) :u32) (+ buf-len data-len))
                  (setf (mem-ref (+ cb #x014) :u32) (+ their-seq data-len))
                  (tcp-ack-conn cb))
                ;; Duplicate / out-of-order: re-ACK, do NOT append.
                (tcp-ack-conn cb))))))))

;; Override net-wait-ack: also deliver piggybacked data from ACK packets
;; The original discards TCP data, losing the client's SSH version string
;; when it arrives in the same packet as the ACK.
(defun net-wait-ack (conn)
  (let ((cb (conn-base conn))
        ;; Server ISN: net-accept-connection already sent SYN-ACK once, bumping
        ;; cb+0x010 to ISN+1.  Save ISN so retransmits reuse the SAME seq.
        (isn (- (mem-ref (+ (conn-base conn) #x010) :u32) 1))
        (acked 0)
        (tries 0))
    (loop
      (when (not (zerop acked)) (return 1))
      (when (> tries 800) (return 0))
      ;; Retransmit the SYN-ACK (identical seq) if it was lost — the single-
      ;; threaded server no longer depends on the client's reconnect (which the
      ;; re-entrancy guard now blocks) to retry the handshake.
      (when (and (> tries 0) (eq (mod tries 40) 0))
        (setf (mem-ref (+ cb #x010) :u32) isn)
        (tcp-send-segment-conn cb 18 (make-array 0) 0))
      (io-delay)
      (let ((pkt-len (modus.net:nic-receive)))
        (when (not (zerop pkt-len))
          (let ((b2 (modus.net:nic-rx-buf)))
            (when (eq (mem-ref (+ b2 12) :u8) #x08)
              (when (eq (mem-ref (+ b2 13) :u8) 0)
                (when (eq (mem-ref (+ b2 23) :u8) 6)
                  (let ((f2 (mem-ref (+ b2 47) :u8))
                        (mine (eq (buf-read-u16-mem b2 34) (mem-ref (+ cb #x008) :u32))))
                    ;; An RST from THIS client: it gave up (its SYN was stale).
                    ;; Stop now; the SSH waits see the flag and return at once.
                    (when (and mine (not (zerop (logand f2 #x04))))
                      (setf (mem-ref (+ (ssh-ipc-base) #x60458) :u32) 1)
                      (setq tries 100000))
                    ;; Accept ONLY a real ACK (ACK set, SYN clear) from THIS
                    ;; client -- a SYN retransmit, or another connection's
                    ;; segment, must not be mistaken for the handshake ACK.
                    (when (and mine
                               (eq (logand f2 #x10) #x10)
                               (zerop (logand f2 #x06)))
                      (setf (mem-ref cb :u32) 2)
                      (setq acked 1)
                      ;; Deliver any piggybacked data
                      (net-deliver-data conn b2 pkt-len f2)))))))))
      (setq tries (+ tries 1)))))

(defun ssh-copy-host-key (conn)
  (let ((state (e1000-state-base))
        (ssh (conn-ssh conn)))
    ;; Copy private key (32 bytes) from global state+0x710 to ssh+0x110
    (let ((i 0))
      (loop
        (when (>= i 32) (return 0))
        (setf (mem-ref (+ ssh #x110 i) :u8) (mem-ref (+ state #x710 i) :u8))
        (setq i (+ i 1))))
    ;; Copy public key (32 bytes) from global state+0x730 to ssh+0x130
    (let ((i 0))
      (loop
        (when (>= i 32) (return 0))
        (setf (mem-ref (+ ssh #x130 i) :u8) (mem-ref (+ state #x730 i) :u8))
        (setq i (+ i 1))))
    (setf (mem-ref (+ ssh #x24) :u32) 1)))

;; Override net-accept-connection for single-threaded operation
;; Calls ssh-connection-handler directly instead of actor-spawn
(defun net-accept-connection (src-ip src-port dst-port buf)
  (let ((conn (conn-alloc)))
    (setf (mem-ref (+ (ssh-ipc-base) #x60458) :u32) 0)   ; peer-closed flag
    (when (not (= conn (- 0 1)))
      (conn-init conn dst-port src-port src-ip)
      ;; Clear protocol type (uninitialized RAM on real hardware)
      (setf (mem-ref (+ (conn-base conn) #x1C) :u32) 0)
      ;; Set protocol type: port 80 → HTTP (1), else SSH (0)
      (when (eq dst-port 80)
        (setf (mem-ref (+ (conn-base conn) #x1C) :u32) 1))
      (let ((their-seq (buf-read-u32-mem buf 38)))
        (setf (mem-ref (+ (conn-base conn) #x014) :u32) (+ their-seq 1)))
      ;; Init recv buffer BEFORE net-wait-ack so piggybacked data works
      (let ((ssh (conn-ssh conn)))
        (setf (mem-ref (+ ssh #x6D4) :u32) 0))
      (tcp-send-segment-conn (conn-base conn) 18 (make-array 0) 0)
      (net-wait-ack conn)
      (when (eq (mem-ref (conn-base conn) :u32) 2)
        (if (eq (mem-ref (+ (conn-base conn) #x1C) :u32) 1)
            ;; HTTP: handle directly (no SSH state needed)
            (http-connection-handler conn)
            ;; SSH: init state and handle
            (progn
              (ssh-copy-host-key conn)
              (let ((ssh (conn-ssh conn)))
                (setf (mem-ref ssh :u32) 0)
                (setf (mem-ref (+ ssh #x04) :u32) 0)
                (setf (mem-ref (+ ssh #x08) :u32) 0)
                (setf (mem-ref (+ ssh #x0C) :u32) 0)
                (setf (mem-ref (+ ssh #x10) :u32) 0)
                (setf (mem-ref (+ ssh #x28) :u32) 0)
                (setf (mem-ref (+ ssh #x150) :u32) 0)
                (setf (mem-ref (+ ssh #x154) :u32) 0)
                (setf (mem-ref (+ ssh #x2C) :u32)
                      (+ src-port (* src-ip 7))))
              (setf (mem-ref (+ (ssh-ipc-base) #x60448) :u32) conn)
              (ssh-connection-handler conn)
              ;; The server's X25519 key is pre-computed (slow boards); never
              ;; let a second connection reuse it.
              (modus.ssh:ssh-refresh-ephemeral)))))))

(defun conn-handler-fn (conn)
  (if (eq conn 0) (hash-of "ssh-handler-0")
      (if (eq conn 1) (hash-of "ssh-handler-1")
          (if (eq conn 2) (hash-of "ssh-handler-2")
              (hash-of "ssh-handler-3")))))

;; Override ssh-connection-handler for single-threaded operation
(declaim (overridable ssh-connection-handler))
(defun ssh-connection-handler (conn)
  (let ((ssh (conn-ssh conn))
        (cb (conn-base conn)))
    (modus.ssh:ssh-handle-connection ssh)
    ;; Regenerate server ephemeral X25519 key pair for next connection
    (modus.ssh:pre-compute-server-eph ssh)
    (tcp-close-conn cb)
    (conn-free conn)))

(defun ssh-handler-0 () (ssh-connection-handler 0))
(defun ssh-handler-1 () (ssh-connection-handler 1))
(defun ssh-handler-2 () (ssh-connection-handler 2))
(defun ssh-handler-3 () (ssh-connection-handler 3))

(declaim (overridable net-handle-tcp))
(defun net-handle-tcp (buf pkt-len)
  (let ((src-ip (buf-read-u32-mem buf 26))
        (src-port (buf-read-u16-mem buf 34))
        (dst-port (buf-read-u16-mem buf 36))
        (tcp-flags (mem-ref (+ buf 47) :u8)))
    (if (eq (logand tcp-flags #x12) #x02)
        ;; SYN: accept on SSH port or HTTP port (80)
        (if (eq dst-port (mem-ref (+ (ssh-ipc-base) #x60438) :u32))
            (net-accept-connection src-ip src-port dst-port buf)
            (when (eq dst-port 80)
              (net-accept-connection src-ip src-port dst-port buf)))
        (let ((conn (net-find-connection src-ip src-port dst-port)))
          (when (not (= conn (- 0 1)))
            (net-deliver-data conn buf pkt-len tcp-flags))))))

;; Hot-plug hook: no-op by default so every net image compiles and runs
;; unchanged.  net/usb-netdev.lisp overrides it (loaded later, last-defun-wins)
;; to re-bind the USB NIC driver on a connect/disconnect edge.
(declaim (overridable usb-netdev-hotplug-poll))
(defun usb-netdev-hotplug-poll () nil)

(defun net-actor-main ()
  (loop
    (io-delay)
    (usb-netdev-hotplug-poll)
    (let ((pkt-len (modus.net:nic-receive)))
      (if (zerop pkt-len)
          (yield)
          (let ((buf (modus.net:nic-rx-buf)))
            (let ((et-hi (mem-ref (+ buf 12) :u8))
                  (et-lo (mem-ref (+ buf 13) :u8)))
              (if (eq et-hi #x08)
                  (if (eq et-lo #x06)
                      (let ((arp-op (buf-read-u16-mem buf 20)))
                        (when (eq arp-op 1)
                          (arp-reply buf)))
                      (when (eq et-lo 0)
                        ;; Learn source MAC as gateway MAC (fixes broadcast dst on real hardware)
                        (let ((st (e1000-state-base)))
                          (dotimes (m 6)
                            (setf (mem-ref (+ st (+ #x28 m)) :u8)
                                  (mem-ref (+ buf (+ 6 m)) :u8))))
                        (let ((proto (mem-ref (+ buf 23) :u8)))
                          (if (eq proto 1)
                              (icmp-handle buf 14)
                              (if (eq proto 17)
                                  (udp-handle buf 14)
                                  (when (eq proto 6)
                                    (net-handle-tcp buf pkt-len)))))))
                  ())))))))

;; ================================================================
;; High-level networking
;; ================================================================

(defun net-init ()
  (modus.net:nic-probe)
  (arp-resolve))

(defun net-state ()
  (let ((state (e1000-state-base)))
    (%serial-byte 73) (%serial-byte 80) (%serial-byte 58)
    (print-dec (mem-ref (+ state #x18) :u8))
    (%serial-byte 46)
    (print-dec (mem-ref (+ state #x19) :u8))
    (%serial-byte 46)
    (print-dec (mem-ref (+ state #x1A) :u8))
    (%serial-byte 46)
    (print-dec (mem-ref (+ state #x1B) :u8))
    (%serial-byte 10)
    (%serial-byte 71) (%serial-byte 87) (%serial-byte 58)
    (print-hex-byte (mem-ref (+ state #x28) :u8))
    (dotimes (i 5)
      (%serial-byte 58)
      (print-hex-byte (mem-ref (+ state #x29 i) :u8)))
    (%serial-byte 10)
    (%serial-byte 77) (%serial-byte 77) (%serial-byte 58)
    (dotimes (i 8)
      (print-hex-byte (mem-ref (+ state i) :u8)))
    (%serial-byte 10)
    (%serial-byte 84) (%serial-byte 67) (%serial-byte 58)
    (print-dec (modus.net:nic-read-reg #x400))
    (%serial-byte 10)
    (%serial-byte 83) (%serial-byte 84) (%serial-byte 58)
    (print-dec (modus.net:nic-read-reg 8))
    (%serial-byte 10)
    (%serial-byte 82) (%serial-byte 72) (%serial-byte 58)
    (print-dec (modus.net:nic-read-reg #x2810))
    (%serial-byte 10)
    (%serial-byte 82) (%serial-byte 84) (%serial-byte 58)
    (print-dec (modus.net:nic-read-reg #x2818))
    (%serial-byte 10)
    (%serial-byte 82) (%serial-byte 67) (%serial-byte 58)
    (print-dec (modus.net:nic-read-reg #x100))
    (%serial-byte 10)))

(defun tcp-test-send ()
  (let ((buf (make-array 4)))
    (aset buf 0 72) (aset buf 1 105) (aset buf 2 33) (aset buf 3 10)
    (tcp-send buf 4)))

(defun http-test (dst-ip dst-port)
  (tcp-connect dst-ip dst-port)
  (let ((req (make-array 18)))
    (aset req 0 71) (aset req 1 69) (aset req 2 84) (aset req 3 32)
    (aset req 4 47) (aset req 5 32) (aset req 6 72) (aset req 7 84)
    (aset req 8 84) (aset req 9 80) (aset req 10 47) (aset req 11 49)
    (aset req 12 46) (aset req 13 48) (aset req 14 13) (aset req 15 10)
    (aset req 16 13) (aset req 17 10)
    (tcp-send req 18)
    (let ((n (tcp-receive 500)))
      (if (> n 0)
          (progn
            (%serial-byte 82) (%serial-byte 88) (%serial-byte 58) (print-dec n) (%serial-byte 10)
            (tcp-close)
            n)
          (progn
            (%serial-byte 82) (%serial-byte 88) (%serial-byte 58)
            (%serial-byte 78) (%serial-byte 79) (%serial-byte 10)
            0)))))

(defun tcp-echo-test ()
  (tcp-listen 7)
  (tcp-accept 5000)
  (let ((data-len (tcp-receive 3000)))
    (when (> data-len 0)
      (let ((buf (make-array data-len))
            (rx (modus.net:nic-rx-buf)))
        (dotimes (i data-len)
          (aset buf i (mem-ref (+ rx 54 i) :u8)))
        (tcp-send buf data-len)))
    (tcp-close)))

;; ================================================================
;; ICMP
;; ================================================================

(defun icmp-checksum (buf start len)
  (let ((sum 0) (i 0))
    (dotimes (j (truncate len 2))
      (let ((hi (aref buf (+ start i)))
            (lo (aref buf (+ start i 1))))
        (let ((word (logior (ash hi 8) lo)))
          (setq sum (+ sum word))
          (setq i (+ i 2)))))
    (when (not (zerop (mod len 2)))
      (let ((last-byte (aref buf (+ start i))))
        (setq sum (+ sum (ash last-byte 8)))))
    (let ((folded (+ (logand sum #xFFFF) (ash sum -16))))
      (let ((folded2 (+ (logand folded #xFFFF) (ash folded -16))))
        (logand (logxor folded2 #xFFFF) #xFFFF)))))

(defun icmp-handle (buf ip-offset)
  (let ((state (e1000-state-base))
        (icmp-offset (+ buf ip-offset 20)))
    (let ((icmp-type (mem-ref icmp-offset :u8)))
      (if (eq icmp-type 8)
          (let ((ip-total (buf-read-u16-mem buf (+ ip-offset 2)))
                (pkt (make-array 1514)))
            (dotimes (i 6) (aset pkt i (mem-ref (+ buf 6 i) :u8)))
            (dotimes (i 6) (aset pkt (+ 6 i) (mem-ref (+ state #x08 i) :u8)))
            (aset pkt 12 #x08) (aset pkt 13 0)
            (dotimes (i 20)
              (aset pkt (+ 14 i) (mem-ref (+ buf ip-offset i) :u8)))
            (dotimes (i 4)
              (let ((tmp (aref pkt (+ 26 i))))
                (aset pkt (+ 26 i) (aref pkt (+ 30 i)))
                (aset pkt (+ 30 i) tmp)))
            (aset pkt 24 0) (aset pkt 25 0)
            (let ((ipcsum (ip-checksum pkt 14 20)))
              (aset pkt 24 (logand (ash ipcsum -8) #xFF))
              (aset pkt 25 (logand ipcsum #xFF)))
            (let ((icmp-len (- ip-total 20)))
              (dotimes (i icmp-len)
                (aset pkt (+ 34 i) (mem-ref (+ icmp-offset i) :u8)))
              (aset pkt 34 0)
              (aset pkt 36 0) (aset pkt 37 0)
              (let ((icsum (icmp-checksum pkt 34 icmp-len)))
                (aset pkt 36 (logand (ash icsum -8) #xFF))
                (aset pkt 37 (logand icsum #xFF)))
              (modus.net:nic-send pkt (+ 14 ip-total))))
          (when (eq icmp-type 0)
            (%serial-byte 80) (%serial-byte 111) (%serial-byte 110)
            (%serial-byte 103) (%serial-byte 58)
            (print-dec (mem-ref (+ buf ip-offset 12) :u8))
            (%serial-byte 46)
            (print-dec (mem-ref (+ buf ip-offset 13) :u8))
            (%serial-byte 46)
            (print-dec (mem-ref (+ buf ip-offset 14) :u8))
            (%serial-byte 46)
            (print-dec (mem-ref (+ buf ip-offset 15) :u8))
            (%serial-byte 10))))))

(defun ping (dst-ip)
  (let ((state (e1000-state-base))
        (icmp-buf (make-array 64)))
    (aset icmp-buf 0 8) (aset icmp-buf 1 0)
    (aset icmp-buf 2 0) (aset icmp-buf 3 0)
    (aset icmp-buf 4 0) (aset icmp-buf 5 1)
    (let ((seq (mem-ref (+ state #x70) :u16)))
      (aset icmp-buf 6 (logand (ash seq -8) #xFF))
      (aset icmp-buf 7 (logand seq #xFF))
      (setf (mem-ref (+ state #x70) :u16) (+ seq 1)))
    (dotimes (i 56)
      (aset icmp-buf (+ 8 i) (logand i #xFF)))
    (let ((csum (icmp-checksum icmp-buf 0 64)))
      (aset icmp-buf 2 (logand (ash csum -8) #xFF))
      (aset icmp-buf 3 (logand csum #xFF)))
    (ip-send dst-ip 1 icmp-buf 64))
  (let ((got-reply 0))
    (dotimes (try 300)
      (when (zerop got-reply)
        (io-delay)
        (let ((pkt-len (modus.net:nic-receive)))
          (when (not (zerop pkt-len))
            (let ((buf (modus.net:nic-rx-buf)))
              (when (eq (mem-ref (+ buf 12) :u8) #x08)
                (when (eq (mem-ref (+ buf 13) :u8) 0)
                  (when (eq (mem-ref (+ buf 23) :u8) 1)
                    (when (eq (mem-ref (+ buf 34) :u8) 0)
                      (%serial-byte 80) (%serial-byte 111) (%serial-byte 110)
                      (%serial-byte 103) (%serial-byte 58)
                      (print-dec (mem-ref (+ buf 26) :u8))
                      (%serial-byte 46)
                      (print-dec (mem-ref (+ buf 27) :u8))
                      (%serial-byte 46)
                      (print-dec (mem-ref (+ buf 28) :u8))
                      (%serial-byte 46)
                      (print-dec (mem-ref (+ buf 29) :u8))
                      (%serial-byte 10)
                      (setq got-reply 1))))))))))
    got-reply))

(defun ping-test ()
  (ping 167772674))

;; ================================================================
;; IP fragment reassembly
;; ================================================================
;;
;; State at e1000-state-base + 0xA00 (28 bytes):
;;   +0x00: active (u32) — 1 if reassembly in progress
;;   +0x04: ident (u32) — IP identification field
;;   +0x08: src-ip (u32)
;;   +0x0C: proto (u32) — IP protocol number
;;   +0x10: have-first (u32) — 1 if first fragment (offset=0) received
;;   +0x14: expected-total (u32) — total payload len (set when last frag arrives)
;;   +0x18: received-bytes (u32) — total data bytes received so far
;;
;; Reassembled packet at e1000-state-base + 0xA20:
;;   First 34 bytes: ethernet + IP header (copied from first fragment)
;;   Byte 34+: reassembled IP payload (up to 8KB)
;;
;; Supports out-of-order reassembly: fragments can arrive in any order.
;; Complete when have-first=1 AND expected-total>0 AND received>=expected.

(defun ip-frag-base () (+ (e1000-state-base) #xA00))
(defun ip-frag-pkt () (+ (e1000-state-base) #xA20))

;; Save first fragment (offset=0, MF=1): copy headers + data, record metadata
(defun ip-frag-start (buf)
  (let ((b buf))
    (let ((fb (ip-frag-base)))
      (let ((ident (buf-read-u16-mem b 18)))
        (let ((proto (mem-ref (+ b 23) :u8)))
          (let ((src-ip (buf-read-u32-mem b 26)))
            (setf (mem-ref fb :u32) 1)
            (setf (mem-ref (+ fb 4) :u32) ident)
            (setf (mem-ref (+ fb 8) :u32) src-ip)
            (setf (mem-ref (+ fb #xC) :u32) proto)
            (setf (mem-ref (+ fb #x10) :u32) 0)
            (setf (mem-ref (+ fb #x14) :u32) 0)
            (setf (mem-ref (+ fb #x18) :u32) 0)))))))

;; Copy headers from first fragment (offset=0) into reassembly buffer
(defun ip-frag-save-headers (buf)
  (let ((b buf))
    (let ((fp (ip-frag-pkt)))
      (let ((fb (ip-frag-base)))
        (setf (mem-ref (+ fb #x10) :u32) 1)
        (dotimes (i 34)
          (setf (mem-ref (+ fp i) :u8) (mem-ref (+ b i) :u8)))))))

;; Copy fragment data into reassembly buffer at correct offset
(defun ip-frag-copy-data (buf frag-off data-len)
  (let ((b buf))
    (let ((off frag-off))
      (let ((dlen data-len))
        (let ((fp (ip-frag-pkt)))
          (let ((buf-off (* off 8)))
            (dotimes (i dlen)
              (setf (mem-ref (+ fp (+ 34 (+ buf-off i))) :u8)
                    (mem-ref (+ b (+ 34 i)) :u8)))))))))

;; Process one fragment: copy data, update state, check completion
(defun ip-frag-handle (buf)
  (let ((b buf))
    (let ((fb (ip-frag-base)))
      (let ((frag-word (buf-read-u16-mem b 20)))
        (let ((frag-off (logand frag-word #x1FFF)))
          (let ((mf (logand frag-word #x2000)))
            (let ((ip-total (buf-read-u16-mem b 16)))
              (let ((data-len (- ip-total 20)))
                (ip-frag-copy-data b frag-off data-len)
                (ip-frag-handle2 b fb frag-off mf data-len)))))))))

(defun ip-frag-handle2 (buf fb frag-off mf data-len)
  (let ((b buf))
    (let ((f fb))
      ;; First fragment? Save headers
      (when (zerop frag-off)
        (ip-frag-save-headers b))
      ;; Last fragment? Record expected total
      (when (zerop mf)
        (setf (mem-ref (+ f #x14) :u32) (+ (* frag-off 8) data-len)))
      ;; Track received bytes
      (setf (mem-ref (+ f #x18) :u32)
            (+ (mem-ref (+ f #x18) :u32) data-len))
      ;; Check completion
      (ip-frag-check-complete f))))

;; Returns total payload length if reassembly complete, 0 otherwise
(defun ip-frag-check-complete (fb)
  (let ((f fb))
    (let ((have-first (mem-ref (+ f #x10) :u32)))
      (let ((expected (mem-ref (+ f #x14) :u32)))
        (let ((received (mem-ref (+ f #x18) :u32)))
          (if (zerop have-first) 0
              (if (zerop expected) 0
                  (if (>= received expected)
                      (progn (setf (mem-ref f :u32) 0) expected)
                      0))))))))

;; (old ip-frag-save-first and ip-frag-continue removed — replaced by
;;  ip-frag-start, ip-frag-handle, ip-frag-handle2, ip-frag-check-complete)

;; Dispatch a reassembled packet from the fragment buffer
(defun ip-frag-dispatch (total-len)
  (let ((fp (ip-frag-pkt)))
    (let ((proto (mem-ref (+ fp 23) :u8)))
      ;; Update IP total length in the reassembled header
      (let ((new-total (+ 20 total-len)))
        (setf (mem-ref (+ fp 16) :u8) (logand (ash new-total -8) #xFF))
        (setf (mem-ref (+ fp 17) :u8) (logand new-total #xFF)))
      ;; Clear fragment flags in reassembled header
      (setf (mem-ref (+ fp 20) :u8) 0)
      (setf (mem-ref (+ fp 21) :u8) 0)
      (if (eq proto 1)
          (progn (icmp-handle fp 14) 0)
          (if (eq proto 17)
              (progn (udp-handle fp 14) 0)
              total-len)))))

;; Check fragment flags and handle. Returns:
;;   0 if fragment queued (more expected) or dropped
;;   positive value if reassembly complete (dispatched)
;;   -1 if not fragmented (caller should process normally)
(defun ip-check-frag (buf)
  (let ((b buf))
    (let ((frag-word (buf-read-u16-mem b 20)))
      ;; Check if fragmented: MF set or offset > 0
      (if (zerop (logand frag-word #x3FFF))
          -1  ; not fragmented
          (ip-check-frag2 b)))))

(defun ip-check-frag2 (buf)
  (let ((b buf))
    (let ((fb (ip-frag-base)))
      (let ((ident (buf-read-u16-mem b 18)))
        ;; New session or matching session?
        (when (not (eq (mem-ref fb :u32) 1))
          (ip-frag-start b))
        (when (not (eq (mem-ref (+ fb 4) :u32) ident))
          ;; Different ident — restart with new packet
          (ip-frag-start b))
        (let ((total (ip-frag-handle b)))
          (if (zerop total) 0
              (ip-frag-dispatch total)))))))

;; ================================================================
;; Net receive (single dispatch)
;; ================================================================

(defun net-receive ()
  (let ((state (e1000-state-base))
        (pkt-len (modus.net:nic-receive)))
    (if (zerop pkt-len)
        0
        (let ((buf (modus.net:nic-rx-buf)))
          (let ((et-hi (mem-ref (+ buf 12) :u8))
                (et-lo (mem-ref (+ buf 13) :u8)))
            (if (eq et-hi #x08)
                (if (eq et-lo #x06)
                    (progn
                      (when (eq (mem-ref (+ buf 21) :u8) 2)
                        (dotimes (i 6)
                          (setf (mem-ref (+ state #x28 i) :u8)
                                (mem-ref (+ buf 22 i) :u8))))
                      (when (eq (mem-ref (+ buf 21) :u8) 1)
                        (let ((match 1))
                          (dotimes (i 4)
                            (unless (eq (mem-ref (+ buf 38 i) :u8)
                                        (mem-ref (+ state #x18 i) :u8))
                              (setq match 0)))
                          (when (not (zerop match))
                            (arp-reply buf))))
                      0)
                    (if (zerop et-lo)
                        ;; IPv4: check for fragments first
                        (let ((frag-result (ip-check-frag buf)))
                          (if (not (eq frag-result -1))
                              ;; Fragmented — queued, dropped, or dispatched
                              (if (> frag-result 0) frag-result 0)
                              ;; Not fragmented — normal dispatch
                              (let ((ip-proto (mem-ref (+ buf 23) :u8))
                                    (ip-total (buf-read-u16-mem buf 16)))
                                (if (eq ip-proto 1)
                                    (progn (icmp-handle buf 14) 0)
                                    (if (eq ip-proto 17)
                                        (progn (udp-handle buf 14) 0)
                                        (- ip-total 20))))))
                        0))
                0))))))

;; ================================================================
;; DHCP Client
;; ================================================================

(defun ip-send-broadcast (proto payload-buf payload-len)
  (let ((state (e1000-state-base))
        (total-len (+ 20 payload-len))
        (pkt (make-array 1514)))
    (dotimes (i 6) (aset pkt i #xFF))
    (dotimes (i 6) (aset pkt (+ 6 i) (mem-ref (+ state #x08 i) :u8)))
    (aset pkt 12 #x08) (aset pkt 13 0)
    (aset pkt 14 #x45) (aset pkt 15 0)
    (buf-write-u16 pkt 16 total-len)
    (buf-write-u16 pkt 18 0)
    (aset pkt 20 0) (aset pkt 21 0)
    (aset pkt 22 64) (aset pkt 23 proto)
    (aset pkt 24 0) (aset pkt 25 0)
    (aset pkt 26 0) (aset pkt 27 0) (aset pkt 28 0) (aset pkt 29 0)
    (aset pkt 30 255) (aset pkt 31 255) (aset pkt 32 255) (aset pkt 33 255)
    (let ((csum (ip-checksum pkt 14 20)))
      (aset pkt 24 (logand (ash csum -8) #xFF))
      (aset pkt 25 (logand csum #xFF)))
    (dotimes (i payload-len)
      (aset pkt (+ 34 i) (aref payload-buf i)))
    (modus.net:nic-send pkt (+ 14 total-len))))

(defun udp-send-broadcast (dst-port src-port data len)
  (let ((udp-len (+ 8 len))
        (buf (make-array 1480)))
    (buf-write-u16 buf 0 src-port)
    (buf-write-u16 buf 2 dst-port)
    (buf-write-u16 buf 4 udp-len)
    (buf-write-u16 buf 6 0)
    (dotimes (i len) (aset buf (+ 8 i) (aref data i)))
    (ip-send-broadcast 17 buf udp-len)))

(defun dhcp-discover ()
  (let ((state (e1000-state-base))
        (pkt (make-array 300)))
    (aset pkt 0 1) (aset pkt 1 1) (aset pkt 2 6) (aset pkt 3 0)
    (aset pkt 4 #x12) (aset pkt 5 #x34) (aset pkt 6 #x56) (aset pkt 7 #x78)
    (setf (mem-ref (+ state #x64) :u32) #x12345678)
    (aset pkt 8 0) (aset pkt 9 0)
    (aset pkt 10 #x80) (aset pkt 11 0)
    (dotimes (i 4) (aset pkt (+ 12 i) 0))
    (dotimes (i 4) (aset pkt (+ 16 i) 0))
    (dotimes (i 4) (aset pkt (+ 20 i) 0))
    (dotimes (i 4) (aset pkt (+ 24 i) 0))
    (dotimes (i 6) (aset pkt (+ 28 i) (mem-ref (+ state #x08 i) :u8)))
    (dotimes (i 10) (aset pkt (+ 34 i) 0))
    (dotimes (i 64) (aset pkt (+ 44 i) 0))
    (dotimes (i 128) (aset pkt (+ 108 i) 0))
    (aset pkt 236 99) (aset pkt 237 130) (aset pkt 238 83) (aset pkt 239 99)
    (aset pkt 240 53) (aset pkt 241 1) (aset pkt 242 1)
    (aset pkt 243 55) (aset pkt 244 3)
    (aset pkt 245 1) (aset pkt 246 3) (aset pkt 247 6)
    (aset pkt 248 255)
    (setf (mem-ref (+ state #x60) :u32) 1)
    (udp-send-broadcast 67 68 pkt 249)))

(defun dhcp-request (offered-ip server-ip)
  (let ((state (e1000-state-base))
        (pkt (make-array 300)))
    (aset pkt 0 1) (aset pkt 1 1) (aset pkt 2 6) (aset pkt 3 0)
    (aset pkt 4 #x12) (aset pkt 5 #x34) (aset pkt 6 #x56) (aset pkt 7 #x78)
    (aset pkt 8 0) (aset pkt 9 0) (aset pkt 10 #x80) (aset pkt 11 0)
    (dotimes (i 16) (aset pkt (+ 12 i) 0))
    (dotimes (i 6) (aset pkt (+ 28 i) (mem-ref (+ state #x08 i) :u8)))
    (dotimes (i 10) (aset pkt (+ 34 i) 0))
    (dotimes (i 192) (aset pkt (+ 44 i) 0))
    (aset pkt 236 99) (aset pkt 237 130) (aset pkt 238 83) (aset pkt 239 99)
    (aset pkt 240 53) (aset pkt 241 1) (aset pkt 242 3)
    (aset pkt 243 50) (aset pkt 244 4)
    (aset pkt 245 (logand (ash offered-ip -24) #xFF))
    (aset pkt 246 (logand (ash offered-ip -16) #xFF))
    (aset pkt 247 (logand (ash offered-ip -8) #xFF))
    (aset pkt 248 (logand offered-ip #xFF))
    (aset pkt 249 54) (aset pkt 250 4)
    (aset pkt 251 (logand (ash server-ip -24) #xFF))
    (aset pkt 252 (logand (ash server-ip -16) #xFF))
    (aset pkt 253 (logand (ash server-ip -8) #xFF))
    (aset pkt 254 (logand server-ip #xFF))
    (aset pkt 255 255)
    (setf (mem-ref (+ state #x60) :u32) 2)
    (udp-send-broadcast 67 68 pkt 256)))

(defun dhcp-parse-offer ()
  (let ((state (e1000-state-base))
        (data-addr (mem-ref (+ (e1000-state-base) #x7C) :u32))
        (data-len (mem-ref (+ (e1000-state-base) #x80) :u32)))
    (let ((yiaddr (buf-read-u32-mem data-addr 16)))
      (setf (mem-ref (+ state #x68) :u32) yiaddr)
      (let ((opt-offset 240) (done 0))
        (dotimes (iter 50)
          (when (zerop done)
            (when (< opt-offset data-len)
              (let ((opt-type (mem-ref (+ data-addr opt-offset) :u8)))
                (if (eq opt-type 255)
                    (setq done 1)
                    (if (eq opt-type 0)
                        (setq opt-offset (+ opt-offset 1))
                        (let ((opt-len (mem-ref (+ data-addr opt-offset 1) :u8)))
                          (when (eq opt-type 1)
                            (setf (mem-ref (+ state #x5C) :u32)
                                  (buf-read-u32-mem data-addr (+ opt-offset 2))))
                          (when (eq opt-type 3)
                            (setf (mem-ref (+ state #x1C) :u32)
                                  (buf-read-u32-mem data-addr (+ opt-offset 2))))
                          (when (eq opt-type 6)
                            (setf (mem-ref (+ state #x58) :u32)
                                  (buf-read-u32-mem data-addr (+ opt-offset 2))))
                          (when (eq opt-type 54)
                            (setf (mem-ref (+ state #x6C) :u32)
                                  (buf-read-u32-mem data-addr (+ opt-offset 2))))
                          (setq opt-offset (+ opt-offset 2 opt-len))))))))))
      yiaddr)))

;; A reply is OURS when it carries our MAC in CHADDR (every Modus client sends
;; the same XID, so the MAC is what tells two of them apart on one segment: a
;; PowerBook beside a T420 on one switch took the T420's OFFER, asked for its
;; address and was NAKed).  Its DHCP message type is option 53 (2 OFFER,
;; 5 ACK, 6 NAK); 0 when there is none.
(defun dhcp-for-us-p (data-addr)
  (let ((state (e1000-state-base)) (ok 1))
    (dotimes (i 6)
      (unless (eq (mem-ref (+ data-addr 28 i) :u8) (mem-ref (+ state #x08 i) :u8))
        (setq ok 0)))
    (eq ok 1)))

(defun dhcp-msg-type (data-addr)
  (let ((data-len (mem-ref (+ (e1000-state-base) #x80) :u32))
        (off 240) (type 0) (done 0))
    (dotimes (iter 50)
      (when (and (zerop done) (< off data-len))
        (let ((opt (mem-ref (+ data-addr off) :u8)))
          (cond ((eq opt 255) (setq done 1))
                ((eq opt 0) (setq off (+ off 1)))
                (t (when (eq opt 53) (setq type (mem-ref (+ data-addr off 2) :u8)))
                   (setq off (+ off 2 (mem-ref (+ data-addr off 1) :u8))))))))
    type))

(declaim (overridable dhcp-wait-tries))
(defun dhcp-wait-tries ()
  "Polls per DHCP wait (OFFER, then ACK).  2500 is the historic value, sized by
   the aarch64 boards' io-delay; the x86 CL adapter's io-delay is far shorter
   and 2500 of them expire before QEMU's slirp has answered (measured: the
   OFFERs were in the RX ring afterwards).  The QEMU builds override this."
  2500)

(defun dhcp-client ()
  (let ((state (e1000-state-base)))
    (dhcp-discover)
    (%serial-byte 68) (%serial-byte 72) (%serial-byte 67) (%serial-byte 80) (%serial-byte 58)
    (%serial-byte 68) (%serial-byte 10)
    (let ((got-offer 0))
      ;; Wide window.  On QEMU's e1000 model the first reply after a NIC reset
      ;; lands far out (a fixed post-reset settle; STATUS.LU is already up) —
      ;; measured ~1840 polls on the faster x64 loop, past the old 500-poll
      ;; window.  A larger cap keeps the window open; aarch64 exits early on the
      ;; first offer so this is a no-op there.  Do NOT re-send DISCOVER inside
      ;; the loop: slirp defers its pending OFFER on each new DISCOVER, so a
      ;; retransmit keeps pushing the reply out and the window never catches it.
      (dotimes (try (dhcp-wait-tries))
        (when (zerop got-offer)
          (io-delay)
          (let ((pkt-len (modus.net:nic-receive)))
            (when (not (zerop pkt-len))
              (let ((buf (modus.net:nic-rx-buf)))
                (when (eq (mem-ref (+ buf 12) :u8) #x08)
                  (when (eq (mem-ref (+ buf 13) :u8) 0)
                    (when (eq (mem-ref (+ buf 23) :u8) 17)
                      (let ((src-port (logior (ash (mem-ref (+ buf 34) :u8) 8)
                                              (mem-ref (+ buf 35) :u8))))
                        (when (eq src-port 67)
                          (udp-handle buf 14)
                          (let ((data-addr (mem-ref (+ state #x7C) :u32)))
                            (when (eq (mem-ref data-addr :u8) 2)
                              (when (and (eq (mem-ref (+ data-addr 236) :u8) 99)
                                         (dhcp-for-us-p data-addr)
                                         (eq (dhcp-msg-type data-addr) 2))
                                (let ((offered (dhcp-parse-offer)))
                                  (when (not (zerop offered))
                                    (setq got-offer 1))))))))))))))))
      (if (zerop got-offer)
          (progn
            (%serial-byte 68) (%serial-byte 72) (%serial-byte 67) (%serial-byte 80) (%serial-byte 58)
            (%serial-byte 70) (%serial-byte 10)
            0)
          (let ((offered-ip (mem-ref (+ state #x68) :u32))
                (server-ip (mem-ref (+ state #x6C) :u32)))
            (dhcp-request offered-ip server-ip)
            (%serial-byte 68) (%serial-byte 72) (%serial-byte 67) (%serial-byte 80) (%serial-byte 58)
            (%serial-byte 82) (%serial-byte 10)
            (let ((got-ack 0))
              (dotimes (try (dhcp-wait-tries))
                (when (zerop got-ack)
                  (io-delay)
                  (let ((pkt-len (modus.net:nic-receive)))
                    (when (not (zerop pkt-len))
                      (let ((buf (modus.net:nic-rx-buf)))
                        (when (eq (mem-ref (+ buf 12) :u8) #x08)
                          (when (eq (mem-ref (+ buf 13) :u8) 0)
                            (when (eq (mem-ref (+ buf 23) :u8) 17)
                              (let ((src-port (logior (ash (mem-ref (+ buf 34) :u8) 8)
                                                      (mem-ref (+ buf 35) :u8))))
                                (when (eq src-port 67)
                                  (udp-handle buf 14)
                                  (let ((data-addr (mem-ref (+ state #x7C) :u32)))
                                    (when (eq (mem-ref data-addr :u8) 2)
                                      (when (and (eq (mem-ref (+ data-addr 236) :u8) 99)
                                                 (dhcp-for-us-p data-addr))
                                        ;; an ACK: ours.  A NAK ends the wait (got-ack
                                        ;; stays 0: no address), anything else waits on
                                        (let ((type (dhcp-msg-type data-addr)))
                                          (cond ((eq type 5) (dhcp-parse-offer) (setq got-ack 1))
                                                ((eq type 6) (setq got-ack 2)))))))))))))))))
              (if (not (eq got-ack 1))
                  (progn
                    (%serial-byte 68) (%serial-byte 72) (%serial-byte 67) (%serial-byte 80) (%serial-byte 58)
                    (%serial-byte 70) (%serial-byte 10)
                    0)
                  (progn
                    (let ((ip (mem-ref (+ state #x68) :u32)))
                      (setf (mem-ref (+ state #x18) :u8) (logand (ash ip -24) #xFF))
                      (setf (mem-ref (+ state #x19) :u8) (logand (ash ip -16) #xFF))
                      (setf (mem-ref (+ state #x1A) :u8) (logand (ash ip -8) #xFF))
                      (setf (mem-ref (+ state #x1B) :u8) (logand ip #xFF)))
                    (setf (mem-ref (+ state #x60) :u32) 3)
                    (%serial-byte 68) (%serial-byte 72) (%serial-byte 67) (%serial-byte 80)
                    (%serial-byte 58) (%serial-byte 73) (%serial-byte 80) (%serial-byte 61)
                    (print-dec (mem-ref (+ state #x18) :u8))
                    (%serial-byte 46)
                    (print-dec (mem-ref (+ state #x19) :u8))
                    (%serial-byte 46)
                    (print-dec (mem-ref (+ state #x1A) :u8))
                    (%serial-byte 46)
                    (print-dec (mem-ref (+ state #x1B) :u8))
                    (%serial-byte 10)
                    (let ((gw-ip (mem-ref (+ state #x1C) :u32)))
                      (arp-request gw-ip)
                      (let ((arp-done 0))
                        (dotimes (try 200)
                          (when (zerop arp-done)
                            (io-delay)
                            (let ((pkt-len (modus.net:nic-receive)))
                              (when (not (zerop pkt-len))
                                (let ((buf (modus.net:nic-rx-buf)))
                                  (when (eq (mem-ref (+ buf 12) :u8) #x08)
                                    (when (eq (mem-ref (+ buf 13) :u8) #x06)
                                      (when (eq (mem-ref (+ buf 21) :u8) 2)
                                        (dotimes (i 6)
                                          (setf (mem-ref (+ state #x28 i) :u8)
                                                (mem-ref (+ buf 22 i) :u8)))
                                        (setq arp-done 1)))))))))
                        arp-done))))))))))

(defun net-init-dhcp ()
  (modus.net:nic-probe)
  (dhcp-client))

;; ================================================================
;; DNS Resolver
;; ================================================================

(defun dns-encode-name (name-array name-len buf offset)
  (let ((write-pos (+ offset 1))
        (label-start offset)
        (label-len 0))
    (dotimes (i name-len)
      (let ((ch (aref name-array i)))
        (if (eq ch 46)
            (progn
              (aset buf label-start label-len)
              (setq label-start write-pos)
              (setq write-pos (+ write-pos 1))
              (setq label-len 0))
            (progn
              (aset buf write-pos ch)
              (setq write-pos (+ write-pos 1))
              (setq label-len (+ label-len 1))))))
    (aset buf label-start label-len)
    (aset buf write-pos 0)
    (+ (- write-pos offset) 1)))

(defun dns-build-query (name-array name-len buf)
  (aset buf 0 0) (aset buf 1 1)
  (aset buf 2 1) (aset buf 3 0)
  (aset buf 4 0) (aset buf 5 1)
  (aset buf 6 0) (aset buf 7 0)
  (aset buf 8 0) (aset buf 9 0)
  (aset buf 10 0) (aset buf 11 0)
  (let ((name-bytes (dns-encode-name name-array name-len buf 12)))
    (let ((qtype-offset (+ 12 name-bytes)))
      (aset buf qtype-offset 0) (aset buf (+ qtype-offset 1) 1)
      (aset buf (+ qtype-offset 2) 0) (aset buf (+ qtype-offset 3) 1)
      (+ qtype-offset 4))))

(defun dns-parse-response ()
  (let ((state (e1000-state-base)))
    (let ((data-addr (mem-ref (+ state #x7C) :u32))
          (data-len (mem-ref (+ state #x80) :u32)))
      (let ((ancount (logior (ash (mem-ref (+ data-addr 6) :u8) 8)
                             (mem-ref (+ data-addr 7) :u8))))
        (if (zerop ancount)
            0
            (let ((pos 12) (done 0))
              (dotimes (iter 64)
                (when (zerop done)
                  (let ((b (mem-ref (+ data-addr pos) :u8)))
                    (if (zerop b)
                        (progn (setq pos (+ pos 1)) (setq done 1))
                        (if (>= b 192)
                            (progn (setq pos (+ pos 2)) (setq done 1))
                            (setq pos (+ pos 1 b)))))))
              (setq pos (+ pos 4))
              (let ((done2 0))
                (dotimes (iter2 64)
                  (when (zerop done2)
                    (let ((b (mem-ref (+ data-addr pos) :u8)))
                      (if (zerop b)
                          (progn (setq pos (+ pos 1)) (setq done2 1))
                          (if (>= b 192)
                              (progn (setq pos (+ pos 2)) (setq done2 1))
                              (setq pos (+ pos 1 b))))))))
              (let ((rtype (logior (ash (mem-ref (+ data-addr pos) :u8) 8)
                                   (mem-ref (+ data-addr pos 1) :u8))))
                (setq pos (+ pos 10))
                (if (eq rtype 1)
                    (buf-read-u32-mem data-addr pos)
                    0))))))))

(defun dns-resolve (name-array name-len)
  (let ((state (e1000-state-base))
        (query-buf (make-array 512)))
    (let ((query-len (dns-build-query name-array name-len query-buf)))
      (let ((dns-ip (mem-ref (+ state #x58) :u32)))
        (when (zerop dns-ip)
          (setq dns-ip #x0A000203))
        (udp-send dns-ip 53 12345 query-buf query-len)
        (let ((resp-len (udp-receive 500)))
          (if (zerop resp-len)
              (progn
                (%serial-byte 68) (%serial-byte 78) (%serial-byte 83) (%serial-byte 58)
                (%serial-byte 70) (%serial-byte 10)
                0)
              (let ((ip (dns-parse-response)))
                (%serial-byte 68) (%serial-byte 78) (%serial-byte 83) (%serial-byte 58)
                (if (zerop ip)
                    (progn (%serial-byte 70) (%serial-byte 10))
                    (progn
                      (print-dec (logand (ash ip -24) #xFF))
                      (%serial-byte 46)
                      (print-dec (logand (ash ip -16) #xFF))
                      (%serial-byte 46)
                      (print-dec (logand (ash ip -8) #xFF))
                      (%serial-byte 46)
                      (print-dec (logand ip #xFF))
                      (%serial-byte 10)))
                ip)))))))

(defun dns-test ()
  (let ((name (make-array 11)))
    (aset name 0 101) (aset name 1 120) (aset name 2 97)
    (aset name 3 109) (aset name 4 112) (aset name 5 108)
    (aset name 6 101) (aset name 7 46) (aset name 8 99)
    (aset name 9 111) (aset name 10 109)
    (dns-resolve name 11)))
