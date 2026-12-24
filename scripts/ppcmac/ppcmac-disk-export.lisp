;;;; ppcmac-disk-export.lisp -- a disk served as a block device over one TCP connection this
;;;; machine opens itself (nothing listens here).
;;;;
;;;; A request is 16 octets, big-endian: OP LBA COUNT LBA2.  Requests are answered in order:
;;;;   1 read     COUNT (1-128) sectors at LBA           -> the sectors
;;;;   2 write    COUNT (1-128) sectors, which follow    -> OP
;;;;   3 copy     COUNT sectors at LBA to LBA2           -> OP
;;;;   4 flush                                           -> OP
;;;; A write or a copy is read back and compared before it is answered.  Any error ends the
;;;; connection, so an answer always means done.  Writes obey ATA-ALLOW-WRITES: a disk is read
;;;; only until its window is opened by hand.

(in-package :cl-user)

(defvar *dkx-state* nil ":CONNECTING, :SERVING, or why it stopped.")
(defvar *dkx-count* (list 0 0 0 0) "Requests answered, by op.")

(defun dkx-u32 (v i) (+ (* 16777216 (aref v i)) (* 65536 (aref v (+ i 1))) (* 256 (aref v (+ i 2))) (aref v (+ i 3))))

(defun dkx-read (c v n)
  "The next N octets from connection C, into V."
  (let ((got 0))
    (loop while (< got n)
          do (let ((r (modus-int::tcpc-read c :max (- n got) :timeout-ms 1000)))
               (when (eq r :eof) (error "the other end closed"))
               (replace v r :start1 got)
               (incf got (length r))))
    v))

(defun dkx-send (c v n)
  (unless (modus-int::tcpc-write c v :end n) (error "the connection failed")))

(defun dkx-same (a b n)
  (declare (type (simple-array (unsigned-byte 8) (*)) a b) (type fixnum n))
  (let ((i 0))
    (declare (type fixnum i))
    (loop while (and (< i n) (= (aref a i) (aref b i))) do (incf i))
    (= i n)))

(defun dkx-put (a lba n v back)
  "N sectors of V at LBA, read back into BACK."
  (ata-write-sectors a lba n v)
  (ata-read-sectors a lba n back)
  (unless (dkx-same v back (* 512 n)) (error "sectors ~D+~D do not read back as written" lba n)))

(defun dkx-loop (a c)
  (let ((q (make-array 16 :element-type '(unsigned-byte 8))) (ok (make-array 4 :element-type '(unsigned-byte 8) :initial-element 0))
        (v (make-array 65536 :element-type '(unsigned-byte 8))) (back (make-array 65536 :element-type '(unsigned-byte 8))))
    (loop
      (dkx-read c q 16)
      (let ((op (dkx-u32 q 0)) (lba (dkx-u32 q 4)) (n (dkx-u32 q 8)) (to (dkx-u32 q 12)))
        (unless (and (<= 1 op 4) (or (>= op 3) (<= 1 n 128))) (error "a bad request"))
        (case op
          (1 (ata-read-sectors a lba n v) (dkx-send c v (* 512 n)))
          (2 (%ata-check-window a lba n) (dkx-read c v (* 512 n)) (dkx-put a lba n v back))
          (3 (%ata-check-window a to n)
             (loop while (plusp n)
                   do (let ((k (min n 128)))
                        (ata-read-sectors a lba k v) (dkx-put a to k v back)
                        (incf lba k) (incf to k) (decf n k))))
          (4 (ata-flush a)))
        (unless (= op 1) (setf (aref ok 3) op) (dkx-send c ok 4))
        (incf (nth (- op 1) *dkx-count*))))))

(defun dkx-run (a ip port)
  (setq *dkx-state* :connecting)
  (let ((c (modus-int::tcpc-open ip port)))
    (if (null c) (setq *dkx-state* "no connection")
        (handler-case (progn (setq *dkx-state* :serving) (dkx-loop a c))
          (error (e) (setq *dkx-state* (princ-to-string e)) (ignore-errors (modus-int::tcpc-close c)))))))

(defun disk-export (a ip port)
  "Disk A served to IP (32 bits):PORT, on its own thread; *DKX-STATE* says how it goes."
  (sb-thread:make-thread (lambda () (dkx-run a ip port)) :name "disk export")
  :started)
