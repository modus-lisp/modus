;;;; ppcmac-features.lisp -- the payload's first file: the *FEATURES* its libraries' .asd files set.
;;;;
;;;; The payload is source files in ASDF's order, with no .asd among them, so what a system
;;;; definition pushes has to be pushed here.  natrium.asd sets :MODUS-LIMB26 where a fixnum is 31
;;;; bits, for its SHA-2, ChaCha20, Poly1305 and X25519 (and seal's P-256 and GHASH) in limbs a
;;;; fixnum holds; without it SHA-512 ran on 32-bit halves, a bignum for nearly every step.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (when (< most-positive-fixnum (expt 2 40)) (pushnew :modus-limb26 *features*)))
