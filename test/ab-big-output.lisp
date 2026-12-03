;;;; test/ab-big-output.lisp -- a build script for the attested builder image that "builds"
;;;; one big deterministic file, so the image's HTTP server can be tested on a large download
;;;; without a real build (test/run-ab-lossy-fetch.sh).  MODUS_AB_BIG_OUT names the output,
;;;; MODUS_AB_BIG_BYTES its size (default 40 MB).  The file is a 65521-byte block (a prime
;;;; length, so no TCP segment boundary lines up with it) of a 16-bit LCG's high bytes,
;;;; repeated: test/run-ab-lossy-fetch.sh writes the same bytes to compare against.
(let* ((out (or (sb-ext:posix-getenv "MODUS_AB_BIG_OUT") "/out/big.bin"))
       (n (parse-integer (or (sb-ext:posix-getenv "MODUS_AB_BIG_BYTES") "41943040")))
       (blk (make-array 65521 :element-type '(unsigned-byte 8)))
       (v (make-array n :element-type '(unsigned-byte 8)))
       (x 1))
  (dotimes (i 65521)
    (setq x (logand (+ (* x 25173) 13849) #xFFFF))
    (setf (aref blk i) (ash x -8)))
  (do ((i 0 (+ i 65521))) ((>= i n))
    (replace v blk :start1 i))
  (with-open-file (s out :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence v s))
  (format t "ab-big-output: ~D bytes to ~A~%" n out))
