;;;; jitter-ppcmac.lisp -- the bare PowerPC Mac's entropy: memory-access timing
;;;; jitter, health-tested and conditioned with SHA-512, as net/ssh.lisp's
;;;; ARCH-HW-RANDOM-FILL and as natrium's *OS-ENTROPY* (%MODUS-HARDWARE-ENTROPY).
;;;; Baked in the Mac SSH builds; %BIND-BOARD-SSH-SEAMS binds it at boot.  These
;;;; Macs have no hardware RNG.
;;;;
;;;; One sample: the processor cycles (PMC1, %CYCLE-COUNTER) that 32 reads of RAM
;;;; take, at addresses from an LCG over a 2 MB window (past the 7447A's 512 KB
;;;; L2, so some reads miss to DRAM).  A loop inside L1 is no use: on the
;;;; PowerBook6,4 a 16-iteration one took 486 cycles almost every time.
;;;;
;;;; Measured on the PowerBook6,4 (7447A, 2026-11-27): 100k samples of this
;;;; function, ~6800-13700 cycles, sd ~630.  95% of the variance follows the
;;;; position in the (fixed) address sequence -- predictable to anyone who knows
;;;; the walk -- and the rest, sd ~140 cycles, is the noise.  NIST's ea_non_iid
;;;; (and natrium's ESTIMATE-MIN-ENTROPY, which agreed with it to every digit on
;;;; an earlier 100k of the same kind) on the residual after taking out each
;;;; position's mean: 3.14 bits/sample for bits 3..10 alone, 4.29 for bits 2..9
;;;; (the low bits come out higher, but the subtraction flatters them).  CREDITED
;;;; HERE: 1 bit per sample, 1024 samples for each 512-bit SHA-512 output.  One
;;;; output takes ~0.8 s, nearly all of it this image's SHA-512; the 1024
;;;; samples take ~7 ms.
;;;;
;;;; Health tests (SP 800-90B 4.4) on each sample's low byte, at H = 1: the
;;;; Repetition Count Test (a run of 21 equal values fails) and the Adaptive
;;;; Proportion Test (311 or more of a 512-sample window equal to its first value
;;;; fails).  natrium's pool (natrium/src/pool.lisp) is the canonical
;;;; implementation and computes the same cutoffs; this AOT copy exists because
;;;; the SSH server runs before any library is loaded.  A counter that does not
;;;; count (an emulator's PMC1 reads 0) fails the RCT, and SSH then keeps its
;;;; announced weak key (SSH:WEAK-RNG), as before.
;;;;
;;;; 30-bit fixnums: every value here stays below 2^29.

(in-package :modus.board)

(defvar *jitter-calls* 0)

(defun %jitter-collect (buf n)
  "N samples into BUF (a vector of at least 2N+8), two bytes each.  1 if every
   health test passed, 0 if one failed."
  (let ((x 12345) (acc 0) (prev -1) (run 0) (first 0) (count 0) (ok 1))
    (setq *jitter-calls* (logand (+ *jitter-calls* 1) #xFFFFFF))
    (dotimes (i n)
      (let ((t0 (%cycle-counter)))
        (dotimes (j 32)
          (setq x (logand (+ (* x 5) 40961) #x1FFFFF))
          (setq acc (logxor acc (mem-ref (+ #x07100000 x) :u8))))
        (let* ((d (logand (- (%cycle-counter) t0) #x1FFFFFFF))
               (s (logand d 255)))
          (setf (aref buf (* 2 i)) s)
          (setf (aref buf (+ 1 (* 2 i))) (logand (ash d -8) 255))
          ;; the Repetition Count Test
          (if (= s prev)
              (progn (setq run (+ run 1)) (when (>= run 21) (setq ok 0)))
              (progn (setq prev s) (setq run 1)))
          ;; the Adaptive Proportion Test, W = 512
          (if (zerop (logand i 511))
              (progn (setq first s) (setq count 1))
              (when (= s first)
                (setq count (+ count 1))
                (when (>= count 311) (setq ok 0)))))))
    ;; the call count and the reads' XOR: no credit, but in the hash
    (setf (aref buf (* 2 n)) acc)
    (setf (aref buf (+ 1 (* 2 n))) (logand *jitter-calls* 255))
    (setf (aref buf (+ 2 (* 2 n))) (logand (ash *jitter-calls* -8) 255))
    (setf (aref buf (+ 3 (* 2 n))) (logand (ash *jitter-calls* -16) 255))
    ok))

(defun %jitter-block ()
  "64 conditioned bytes (SHA-512 of 1024 health-tested samples), or NIL if three
   collections in a row failed a health test."
  (let ((buf (make-array 2056)) (tries 0) (h nil))
    (loop
      (when (or h (>= tries 3)) (return h))
      (setq tries (+ tries 1))
      (when (= (%jitter-collect buf 1024) 1)
        (setq h (modus.crypto:sha512 buf))))))

(defun %board-arch-hw-random-fill (addr n)
  (let ((i 0) (ok 1))
    (loop
      (when (or (>= i n) (zerop ok)) (return ok))
      (let ((h (%jitter-block)))
        (if (null h)
            (setq ok 0)
            (dotimes (k 64)
              (when (< (+ i k) n)
                (setf (mem-ref (+ addr i k) :u8) (aref h k))))))
      (setq i (+ i 64)))))

;;; natrium's *OS-ENTROPY* seam: N full-entropy bytes as a fresh octet vector.
;;; Fails CLOSED: a source that fails its health tests is an error, never a short
;;; or zeroed buffer.
(defun %modus-hardware-entropy (n)
  (let ((out (make-array n :element-type '(unsigned-byte 8) :initial-element 0))
        (i 0))
    (loop
      (when (>= i n) (return out))
      (let ((h (%jitter-block)))
        (when (null h)
          (error "modus: the jitter entropy source failed its health tests"))
        (dotimes (k 64)
          (when (< (+ i k) n)
            (setf (aref out (+ i k)) (aref h k)))))
      (setq i (+ i 64)))))

(defun %bind-board-ssh-seams ()
  "Bind the SSH interface functions this file implements (modus.ssh's seams;
   MODUS.SSH::%BIND-SSH-SEAMS runs first)."
  (setf (fdefinition 'modus.ssh:arch-hw-random-fill) (function %board-arch-hw-random-fill)))
