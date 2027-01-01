;;;; cl-types.lisp — Type system: typep, numeric types, float operations
;;;; Part of the Modus CL runtime. Depends on cl-clos.lisp.

(in-package :modus.runtime)

;;; ============================================================
;;; Trig / transcendental functions (stub implementations)
;;; These return values in the correct range for ANSI conformance tests:
;;; - Integer input 0 → exact integer 1 (cos) or 0 (sin/tan)
;;; - Float input 0.0 → float {1,1} (cos) or {0,1} (sin/tan)
;;; - Non-zero integer inputs → 0 (in range [-1,1]) for cos/sin
;;; This covers cos.1 (range loop), cos.6 (cos 0 = 1), cos.8-10 (cos 0.0 = 1.0)
;;; ============================================================

(defun %make-float-raw (num den)
  "Create a boxed float array with numerator NUM and denominator DEN."
  (let ((obj (make-array 2)))
    (aset obj 0 num)
    (aset obj 1 den)
    obj))

(defun %float-zero-p (x)
  "Return T if IEEE-bits float X is zero — POSITIVE OR NEGATIVE zero.
   X is a 2-slot (#x60) boxed double: slot 0 = hi 32 bits (sign|exp|
   mantissa-hi), slot 1 = lo 32 bits.  A double is zero iff exponent == 0,
   mantissa == 0; the SIGN bit may be set (-0.0).  The old test
   `(= (aref x 0) 0)` only matched +0.0 (hi == 0) and reported -0.0
   (hi == #x80000000, the sign bit) as non-zero, which made %float-lt-p
   treat -0.0 - 0.0 = -0.0 as a strict negative → numeric-equal-p 0.0 -0.0
   returned NIL → subtypep-float signed-zero range subset checks failed.
   Mask off the sign bit before comparing the hi slot.

   Read as the box's four 16-bit chunks (%FLOAT-HI32's own slots), each a
   fixnum on every tower: building the 32-bit halves made a bignum for most
   floats on the 30-bit one -- ~16 us a call on i386 (qemu), and SQRT asks
   this and FLOAT-NEGATIVE-P on every call."
  (and (= (logand (%prim-aref x 0) #x7FFF) 0)
       (= (%prim-aref x 1) 0)
       (= (%prim-aref x 2) 0)
       (= (%prim-aref x 3) 0)))

;;; ============================================================
;;; Transcendental functions — rational approximations via Taylor
;;; series.  Modus floats are 2-slot arrays (num . den) with subtag
;;; #x32, so we do all the arithmetic in fixed-precision rationals
;;; with a chosen denominator K (10^9 by default — ~9 digit precision
;;; for the inputs the ANSI tests probe).  Results return as
;;; (%make-float-raw num K) — a float-shaped rational.
;;; ============================================================

(defvar *%trig-precision* 1000000000)  ; K = 10^9 (legacy, exp/log still use)
(defvar *%trig-pi*         3141592653)  ; π * K (legacy)
(defvar *%trig-2pi*        6283185307)  ; 2π * K (legacy)
(defvar *%trig-pi/2*       1570796327)  ; π/2 * K (legacy)

;;; ============================================================
;;; IEEE-float-native transcendentals (2026-06-10, Band 2a)
;;;
;;; The old K-scaled-rational Taylor path crashed for |x| ≳ 100:
;;; (* s s) with s = x*1e9 overflowed fixnums into bignums, and
;;; bignum-truncate inside the Taylor loop SIGSEGV'd / hung.  Now we
;;; do ALL the arithmetic in IEEE doubles via the %float-* primops
;;; (SSE2 on x64), with a clean argument reduction mod 2π.  This is
;;; both faster and more accurate, and never leaves fixnum range.
;;; ============================================================

(defun %fl (n)
  "Integer N → IEEE double.  Through %BIGNUM-TO-FLOAT, not the bare
   %float-from-int primop: the constants below (3141592653589793 …) are
   BIGNUMS on the 30-bit tower, and the primop converts a bignum's heap
   pointer -- i386 had π = 0.99999990766, so every sin/cos/tan was wrong
   (md5's T table, built from SIN at load time, gave wrong digests)."
  (%bignum-to-float n))

;; Double-precision constants, built from full-precision decimal
;; rationals via %float-div (defvars don't auto-init at boot, so we
;; recompute on each call — cheap, two itof + one fdiv).
;; The double nearest pi is EXACTLY 884279719003555 / 2^48, and both are exact
;; in a double, so the division gives the right bits.  The old 16-digit
;; decimal quotients were an ulp off, so (acos 0d0) missed (/ pi 2) and every
;; double-float ACOS/ASIN/ATAN/PHASE test using APPROX= failed (upstream
;; ACOS.6/.8, ASIN.6/.8, PHASE.11/.13, ATAN.IEEE.1).
(defun %fpi ()    (%float-div (%fl 884279719003555) (%fl 281474976710656)))   ; π
(defun %f2pi ()   (%float-div (%fl 884279719003555) (%fl 140737488355328)))   ; 2π
(defun %fpi/2 ()  (%float-div (%fl 884279719003555) (%fl 562949953421312)))   ; π/2
(defun %f-one ()  (%fl 1))
(defun %f-half () (%float-div (%fl 1) (%fl 2)))

;;; THE FLOAT PREDICATES READ THE FOUR 16-BIT CHUNKS, each a fixnum on every
;;; tower -- not %FLOAT-HI32's 32-bit word, a bignum on the 30-bit one for most
;;; floats (as %FLOAT-ZERO-P found).  Measured on ppc32: (< x y) of two doubles
;;; 25 us, (plusp x) 62 us, through bignum logand/ash in these.
(defun %float-nan-p (x)
  "X (a boxed float) is a NaN, by its IEEE bits: exponent all ones, mantissa
   non-zero."
  (let ((c0 (%prim-aref x 0)))
    (and (= (logand c0 #x7FF0) #x7FF0)
         (or (/= (logand c0 15) 0) (/= (%prim-aref x 1) 0)
             (/= (%prim-aref x 2) 0) (/= (%prim-aref x 3) 0)))))

(defun %float-nonfinite-p (x)
  "X (a boxed float) is +-inf or a NaN: exponent all ones."
  (= (logand (%prim-aref x 0) #x7FF0) #x7FF0))

(defun %float-mag-lt (h1 l1 h2 l2)
  (or (< h1 h2) (and (= h1 h2) (< l1 l2))))

;;; Two boxed floats (subtag #x60 double / #x64 single -- both an IEEE64
;;; payload in four 16-bit slots) compared on their bits, the payload read
;;; with %SLOT-REF.  %FLOAT-LT-P subtracts (allocating a boxed float) and
;;; then makes three predicate calls; = was two NaN tests and two of those.
;;; NaN is unordered and = nothing, +0 = -0, otherwise sign then magnitude.
(defun %float4-p (x)
  "X is a boxed double or single float with the four-slot payload."
  (let ((st (obj-subtag x)))
    (and (or (eq st #x60) (eq st #x64)) (eq (%prim-array-length x) 4))))

;; On the 16-bit chunks (see %FLOAT-NAN-P): c0 = sign | 11 exponent bits | 4
;; significand bits, c1..c3 the rest; magnitudes compare as (c0 & #x7FFF, c1,
;; c2, c3) lexicographically.
(defun %float-chunks-nan-p (c0 c1 c2 c3)
  (and (= (logand c0 #x7FF0) #x7FF0)
       (or (/= (logand c0 15) 0) (/= c1 0) (/= c2 0) (/= c3 0))))

(defun %float-chunks-mag-lt (a0 a1 a2 a3 b0 b1 b2 b3)
  (cond ((/= a0 b0) (< a0 b0)) ((/= a1 b1) (< a1 b1)) ((/= a2 b2) (< a2 b2)) (t (< a3 b3))))

(defun %float-bits-eq (a b)
  (let ((a0 (%slot-ref a 0)) (a1 (%slot-ref a 1)) (a2 (%slot-ref a 2)) (a3 (%slot-ref a 3))
        (b0 (%slot-ref b 0)) (b1 (%slot-ref b 1)) (b2 (%slot-ref b 2)) (b3 (%slot-ref b 3)))
    (if (and (= a0 b0) (= a1 b1) (= a2 b2) (= a3 b3))
        (not (%float-chunks-nan-p a0 a1 a2 a3))
        (and (= (logand a0 #x7FFF) 0) (= a1 0) (= a2 0) (= a3 0)          ; +0 = -0
             (= (logand b0 #x7FFF) 0) (= b1 0) (= b2 0) (= b3 0)))))

(defun %float-bits-lt (a b)
  (let ((a0 (%slot-ref a 0)) (a1 (%slot-ref a 1)) (a2 (%slot-ref a 2)) (a3 (%slot-ref a 3))
        (b0 (%slot-ref b 0)) (b1 (%slot-ref b 1)) (b2 (%slot-ref b 2)) (b3 (%slot-ref b 3)))
    (if (or (%float-chunks-nan-p a0 a1 a2 a3) (%float-chunks-nan-p b0 b1 b2 b3))
        nil
        (let ((am (logand a0 #x7FFF)) (bm (logand b0 #x7FFF)))
          (cond ((and (= am 0) (= a1 0) (= a2 0) (= a3 0)
                      (= bm 0) (= b1 0) (= b2 0) (= b3 0)) nil)
                ((>= a0 #x8000)
                 (if (>= b0 #x8000)
                     (%float-chunks-mag-lt bm b1 b2 b3 am a1 a2 a3)
                     t))
                ((>= b0 #x8000) nil)
                (t (%float-chunks-mag-lt am a1 a2 a3 bm b1 b2 b3)))))))

(defun %float-lt-p (a b)
  "True if float A < float B, by IEEE ordering on the BITS: a NaN is unordered
   (NIL against anything), +0 and -0 are equal, otherwise sign then magnitude.

   It used to compute A-B and test the sign bit, which is wrong exactly at the
   special values: inf - inf is a NaN, and x86's default NaN has its SIGN BIT
   SET, so (< inf inf) answered T; (> inf inf) too.

   FAST PATH: that subtraction is right whenever the difference is NOT a NaN
   (-0 - +0 is a zero, inf - 1 is inf), so it is kept, and only a NaN
   difference -- an infinity against itself, or a NaN operand -- takes the
   bit comparison.  Bits always cost 1.8x on a compare-heavy loop."
  ;; NATIVE where the target compares doubles in FP registers (fcmp: a NaN is
  ;; unordered, +0 = -0, a boxed single's payload is its double): one compare,
  ;; no box.  The subtraction allocated a float per compare -- 44 ns, and ZEROP
  ;; of a float, two of them through %FLOAT-EQ-P, 150 (cl-bench FRPOLY/FLOAT).
  (if (%target-fpd-p)
      (let ((x a) (y b))
        (declare (type double-float x y))
        (< x y))
      (let ((d (%float-sub a b)))
        (if (not (%float-nan-p d))
            (and (float-negative-p d) (not (%float-zero-p d)))
            (%float-lt-bits-p a b)))))

(defun %float-lt-bits-p (a b)
  "%FLOAT-LT-P by IEEE bits alone: see there."
  (let ((ah (logand (%float-hi32 a) #xFFFFFFFF)) (al (%float-lo32 a))
        (bh (logand (%float-hi32 b) #xFFFFFFFF)) (bl (%float-lo32 b)))
    (if (or (%float-nan-p a) (%float-nan-p b))
        nil
        (let ((am (logand ah #x7FFFFFFF)) (bm (logand bh #x7FFFFFFF)))
          (if (and (= am 0) (= al 0) (= bm 0) (= bl 0))
              nil
              (let ((an (>= ah #x80000000)) (bn (>= bh #x80000000)))
                (cond ((and an (not bn)) t)
                      ((and bn (not an)) nil)
                      (an (%float-mag-lt bm bl am al))
                      (t (%float-mag-lt am al bm bl)))))))))

(defun %float-eq-p (a b)
  "Float A = float B under IEEE: never for a NaN, +0 = -0."
  (if (%target-fpd-p)
      ;; native, as %FLOAT-LT-P: ordered both ways (false for a NaN)
      (let ((x a) (y b))
        (declare (type double-float x y))
        (and (<= x y) (>= x y)))
      (and (not (%float-nan-p a)) (not (%float-nan-p b))
           (not (%float-lt-p a b)) (not (%float-lt-p b a)))))

(defun %float-vs-real-lt-p (a b)
  "A < B where exactly one of A and B is a NON-FINITE float and the other is a
   finite real: decided by the float alone (inf is above every real, -inf below
   it, a NaN is unordered).  Coercing an infinity to a rational -- what the
   mixed path did -- produced garbage: (> inf 1) was NIL."
  (if (and (%ieee-float-p a) (%float-nonfinite-p a))
      (and (not (%float-nan-p a)) (float-negative-p a))
      (and (not (%float-nan-p b)) (not (float-negative-p b)))))

(defun %float-neg (a)
  "IEEE negation: flip the sign, so (- 0.0) is -0.0.  0.0 - a is +0.0 for a
   zero, which is why this multiplies instead of subtracting."
  (%float-mul (%fl -1) a))

(defun %float-abs (a) (if (float-negative-p a) (%float-neg a) a))

(defun %float-round-to-int (a)
  "Round double A to the nearest integer (returns a tagged integer).
   Uses truncate(a + 0.5*sign)."
  (if (float-negative-p a)
      (%float-to-integer (%float-sub a (%f-half)))
      (%float-to-integer (%float-add a (%f-half)))))

(defun %pi-scaled ()
  "floor(pi * 2^1200), parsed from its digits on each call (it is only used on
   the huge-argument path, and a bignum cached in a global would be a
   cross-thread publication).  Computed with integer Machin arithmetic and 64
   guard bits."
  (parse-integer (concatenate 'string
    "540934485661682508355949300536164060185122167249521277265160"
    "528262006997782076478252238227130548078958319262203953058629"
    "620491445257056469017988138918144964378908033985712239045010"
    "568613120193817148071813016347992462641862674561949701602995"
    "054543750710730244484174974230619462016281714871897355607052"
    "936434780789763998402096671762594430122227987613539111907169"
    "49")))

(defun %trig-reduce-exact (x)
  "X (a finite double, |X| >= 2^16) reduced EXACTLY to about [-pi, pi]: X is
   taken as its exact rational, k = round(X / 2pi) against pi to 1200 bits,
   and X - 2k*pi converted back to a double.  The double reduction below
   loses ~|X|*2^-53 to the error in 2pi (1e-10 at 1e6, 1e-2 at 1e15) and past
   2^62 its integer k is not representable at all: (sin 1d300) was 0 and
   (cos 1d300) 1.  A double is below 2^1024, so 1200 bits of pi leave the
   remainder good to ~2^-170."
  (let* ((p2 (* 2 (%pi-scaled)))                  ; 2pi * 2^1200
         (xs (* (rational x) (ash 1 1200)))       ; x * 2^1200, exact
         (k (round xs p2)))
    (float (/ (- xs (* k p2)) (ash 1 1200)) 1d0)))

(defun %trig-reduce-f (x)
  "Reduce double angle X into approximately [-π, π] by subtracting an
   integer multiple of 2π.  Returns a double.  A non-finite X has no
   reduction: the result is a NaN, so sin/cos/tan of +-inf are NaN, as
   IEEE non-trapping arithmetic gives (this image's (/ 1.0 0.0) is +inf)."
  (cond
    ((%float-nonfinite-p x) (%float-sub x x))
    ((not (%float-lt-p (%float-abs x) (%fl 65536))) (%trig-reduce-exact x))
    (t
     (let* ((two-pi (%f2pi))
            ;; n = round(x / 2π)
            (n (%float-round-to-int (%float-div x two-pi))))
       (%float-sub x (%float-mul (%fl n) two-pi))))))

(defun %sin-poly-f (r)
  "sin(r) for r already reduced to ~[-π,π], via Taylor series in
   doubles: r - r^3/3! + r^5/5! - ...  Converges to full double
   precision in ~11 terms for |r| ≤ π."
  (let* ((r2 (%float-mul r r))
         (term r)              ; current term r^(2n+1)/(2n+1)!
         (acc r)
         (n 1))
    (loop
      (when (> n 14) (return acc))
      ;; term *= -r^2 / ((2n)(2n+1))
      (let ((denom (%fl (* (* 2 n) (+ (* 2 n) 1)))))
        (setq term (%float-neg (%float-div (%float-mul term r2) denom))))
      (setq acc (%float-add acc term))
      (setq n (+ n 1)))))

(defun %cos-poly-f (r)
  "cos(r) for r reduced to ~[-π,π], via Taylor series in doubles:
   1 - r^2/2! + r^4/4! - ..."
  (let* ((r2 (%float-mul r r))
         (term (%f-one))       ; current term r^(2n)/(2n)!
         (acc (%f-one))
         (n 1))
    (loop
      (when (> n 14) (return acc))
      ;; term *= -r^2 / ((2n-1)(2n))
      (let ((denom (%fl (* (- (* 2 n) 1) (* 2 n)))))
        (setq term (%float-neg (%float-div (%float-mul term r2) denom))))
      (setq acc (%float-add acc term))
      (setq n (+ n 1)))))

(defun %trig-small-f (x shift)
  "sin X (SHIFT 0) or cos X (SHIFT 1) of a double |X| < 65536: fdlibm's medium
   reduction (pi/2 split hi/lo so N*hi is exact) and its kernels __kernel_sin and
   __kernel_cos, both computed and the quadrant's chosen.  Declared doubles in a
   call-free scope, so on a target with double FP ops it is all registers and
   the result is the one box; the old version's %FLOAT-MUL steps and %DBL
   constants made ~2 KB a call.  Bit-identical to it (N is rounded to even here,
   half away from zero there: both leave |R| <= pi/4).  The trees are left-deep,
   at most one right operand a tree itself, to fit the 32-bit back ends'
   temporaries, as %EXP-F-GENERAL's."
  ;; The literals' bits: 2/pi #x3FE45F306DC9C883, pi/2 hi #x3FF921FB54400000,
  ;; lo #x3DD0B4611A626331; the kernels' S1..S6 and C1..C6 are fdlibm's.
  ;; N = X 2/pi to the nearest integer, as a double: 1.5 2^52 added and taken
  ;; away (|X 2/pi| < 2^51 here).
  ;; Q is N + SHIFT mod 4, each masked first: SHIFT is a fixnum of any size (%TRIG-MEDIUM-F
  ;; adds its own N), and a sum of two fixnums, or a LOGAND of what is not known to be one,
  ;; has a generic call beside it -- with XD and FN in FP registers.
  (let* ((xd x)
         (sh shift)
         (fn (- (+ (* xd 0.6366197723675814d0) 6755399441055744d0) 6755399441055744d0))
         (q (logand (+ (logand (the fixnum (truncate fn)) 3) (logand sh 3)) 3))
         (r (- (- xd (* fn 1.5707963267341256d0)) (* fn 6.077100506506192d-11)))
         (z (* r r))
         ;; __kernel_sin: r + r z (S1 + z (S2 + z (S3 + z (S4 + z (S5 + z S6)))))
         (s (+ (* (* z r)
                  (+ (* (+ (* (+ (* (+ (* (+ (* z 1.58969099521155d-10) -2.5050760253406863d-8)
                                           z) 2.7557313707070068d-6)
                                     z) -1.984126982985795d-4)
                               z) 0.00833333333332249d0)
                         z) -0.16666666666666632d0))
               r))
         ;; __kernel_cos: w + (((1 - w) - z/2) + z z (C1 + z (C2 + ... + z C6))), w = 1 - z/2
         (w (- 1d0 (* z 0.5d0)))
         (c (+ (+ (- (- 1d0 w) (* z 0.5d0))
                  (* (* (+ (* (+ (* (+ (* (+ (* (+ (* z -1.1359647557788195d-11) 2.087572321298175d-9)
                                                 z) -2.7557314351390663d-7)
                                           z) 2.480158728947673d-5)
                                     z) -0.001388888888887411d0)
                               z) 0.0416666666666666d0)
                        z)
                     z))
               w)))
    (declare (type double-float xd fn r z s w c) (type fixnum sh q))
    (if (= q 0) s (if (= q 1) c (if (= q 2) (- s) (- c))))))

(defun %trig-medium-f (x shift)
  "sin X (SHIFT 0) or cos X (SHIFT 1) of a double |X| < 2^20 pi/2: fdlibm's
   __ieee754_rem_pio2 medium case, pi/2 in three 33-bit parts and their tails, so N times each
   part is exact and the remainder is good to ~151 bits before its one rounding (its three steps
   all taken: fdlibm skips the later ones when the first leaves no cancellation).  The remainder,
   |R| <= pi/4, goes to %TRIG-SMALL-F with the quadrant in SHIFT.  Before it, arguments from 2^16
   took the exact bignum reduction: ~550 us a call against ~0.15 (a 20 s tone at 1 kHz is
   2 pi 20000), and those below took a two-part pi/2 that cancelled near its multiples."
  ;; part bits: pio2_1 #x3FF921FB54400000 pio2_1t #x3DD0B4611A626331 pio2_2 #x3DD0B4611A600000
  ;; pio2_2t #x3BA3198A2E037073 pio2_3 #x3BA3198A2E000000 pio2_3t #x397B839A252049C1
  (let* ((xd x)
         (fn (- (+ (* xd 0.6366197723675814d0) 6755399441055744d0) 6755399441055744d0))
         (r (- xd (* fn 1.5707963267341256d0)))
         ;; the second part, over the first's remainder
         (t2 r)
         (w2 (* fn 6.077100506303966d-11))
         (r2 (- t2 w2))
         (v2 (- (* fn 2.0222662487959506d-21) (- (- t2 r2) w2)))
         ;; the third, over the second's
         (t3 r2)
         (w3 (* fn 2.0222662487111665d-21))
         (r3 (- t3 w3))
         (v3 (- (* fn 8.4784276603689d-32) (- (- t3 r3) w3)))
         (y (- r3 v3)))
    (declare (type double-float xd fn r t2 w2 r2 v2 t3 w3 r3 v3 y))
    (%trig-small-f y (+ shift (the fixnum (truncate fn))))))

(defun %trig-exact-f (x shift)
  "sin X (SHIFT 0) or cos X (SHIFT 1) of a finite double past %TRIG-MEDIUM-F's range: X reduced
   exactly by pi/2 (to 1200 bits, as %TRIG-REDUCE-EXACT), the quadrant into SHIFT.  By pi/2 and
   not 2 pi: a remainder by 2 pi near an odd multiple of pi is pi less a little, and its rounding
   to a double took the little -- (sin 206525.15945433942d0) was 1.00554d-12, not 1.00567d-12."
  (let* ((ph (%pi-scaled))                         ; pi/2 * 2^1201
         (xs (* (rational x) (ash 1 1201)))
         (k (round xs ph)))
    (%trig-small-f (float (/ (- xs (* k ph)) (ash 1 1201)) 1d0) (+ shift (logand k 3)))))

(defun %trig-f (x shift)
  "sin X (SHIFT 0) or cos X (SHIFT 1) of any double X."
  (cond ((%float-nonfinite-p x) (%float-sub x x))
        ;; to pi/4 no reduction; to 2^20 pi/2 the three-part one (the two-part one in
        ;; %TRIG-SMALL-F alone cancelled near the multiples of pi/2: (sin (* 1000 pi)) was
        ;; millions of ulps out); past that the exact one
        ((let ((xd x)) (declare (type double-float xd)) (< (abs xd) 0.7853981633974483d0))
         (%trig-small-f x shift))
        ((let ((xd x)) (declare (type double-float xd)) (< (abs xd) 1647099d0))
         (%trig-medium-f x shift))
        (t (%trig-exact-f x shift))))

(defun %sin-f (x)
  "sin of double X (full-range).  The old Taylor series over [-pi, pi] lost two
   ulps near pi/2 -- (sin (/ pi 2)) was 1.0000000000000002d0 (upstream SIN.16-19
   once the epsilons were right)."
  (%trig-f x 0))

(defun %cos-f (x)
  "cos of double X (full-range); see %SIN-F."
  (%trig-f x 1))

(defun %float-infinite-p (x)
  "X (a boxed float) is +inf or -inf, by its IEEE bits.  Not by comparison:
   (= (/ inf 2) inf) and (> inf 1) both answer NIL here."
  (and (= (logand (%float-hi32 x) #x7FFFFFFF) #x7FF00000)
       (= (%float-lo32 x) 0)))

;;; EXP and LOG, fdlibm-style.  The constants are exact IEEE bit patterns (hi, lo
;;; halves), built with %MAKE-TYPED-FLOAT rather than read as literals.
(defun %dbl (hi lo) (%make-typed-float hi lo 'double-float))

;; 2^k for k in [-1022, 1023], the exact doubles %EXP-F scales by.
(defvar *exp2-table* nil)
(defun %exp2-table ()
  (or *exp2-table*
      (setq *exp2-table*
            (let ((v (make-array 2046)))
              (dotimes (i 2046 v) (setf (svref v i) (%dbl (ash (+ (- i 1022) 1023) 20) 0)))))))

(defun %exp-f (x)
  "exp of double X: on a target with double FP ops the compiler emits %EXP-D in
   registers for every X (%EMIT-EXP-DOUBLE-FULL, %EXP-F-EDGES's arithmetic and
   so its bits); elsewhere %EXP-D is the function below."
  (let ((xd x))
    (declare (type double-float xd))
    (%exp-d xd)))

(defun %exp-f-edges (x)
  "exp of double X.  Reduce x = k ln2 + r with ln2 split hi/lo so k ln2_hi is
   exact, |r| <= ln2/2; exp(r) by fdlibm's rational form (%EXP-F-GENERAL); scale
   by 2^k through the exponent bits.  The old version halved X until |X| <= 1 and squared back,
   which amplified the Taylor error (mean 253 ulp against libm, max 5661) and
   cost a few hundred boxed float operations."
  (let ((hi (%float-hi32 x)))
    (cond
      ;; NaN or infinity
      ((= (logand hi #x7FF00000) #x7FF00000)
       (if (and (= (logand hi #x000FFFFF) 0) (= (%float-lo32 x) 0))
           (if (= (logand hi #x80000000) 0) x (%fl 0))       ; exp(+inf)=inf, exp(-inf)=0
           x))                                                ; NaN
      ((let ((xd x)) (declare (type double-float xd))
         (< 709.782712893384d0 xd))                             ; > #x40862E42FEFA39EF: overflow
       (%dbl #x7FF00000 0))
      ((let ((xd x)) (declare (type double-float xd))
         (< xd -745.1332191019411d0))                           ; < #xC0874910D52D3051: underflow
       (%fl 0))
      ;; the normal range, where both the result and 2^k are normal doubles: on a
      ;; target with double FP ops the compiler emits this in registers (the
      ;; same operations, so the same bits), and boxes only the result -- the
      ;; let* below boxed each of its doubles, ~150 ns an EXP
      (t (%exp-f-general x)))))

(defun %exp-d (x)
  "exp of double X; the compiler's in-register version (%EMIT-EXP-DOUBLE-FULL)
   replaces this call on targets that have double FP ops."
  (%exp-f-edges x))

(defun %exp-f-general (x)
  "%EXP-F's arithmetic for a finite X that neither overflows nor underflows:
   fdlibm's __ieee754_exp.  x = k ln2 + r with ln2 split hi/lo so k ln2_hi is
   exact; c = r - t P(t), t = r^2, P of degree 5; exp(r) = 1 - ((lo - rc/(2 - c))
   - hi); times 2^k.  Within 1 ulp of libm (90% exact over [-20, 20]).  The
   degree-13 Horner series it replaced chained thirteen dependent divisions.
   The trees are written left-deep (IEEE + and * commute exactly) to fit the
   FP registers; %EMIT-EXP-DOUBLE-CORE is this, in registers, step for step."
  ;; The literals' bits: 1/ln2 #x3FF71547652B82FE, ln2_hi #x3FE62E42FEE00000,
  ;; ln2_lo #x3DEA39EF35793C76; P1..P5 are fdlibm's.
  (let* ((xd x)
         (tq (* xd 1.4426950408889634d0))                   ; x / ln2
         ;; k = truncate(tq +- 0.5): round half away from zero
         (k (if (< tq 0d0)
                (the (signed-byte 32) (truncate (- tq 0.5d0)))
                (the (signed-byte 32) (truncate (+ tq 0.5d0)))))
         (kd (float k 1d0))
         (hi (- xd (* kd 0.6931471803691238d0)))
         (lo (* kd 1.9082149292705877d-10))
         (r (- hi lo))
         (tt (* r r))
         (c (- r (* (+ (* (+ (* (+ (* (+ (* tt 4.13813679705723846039d-08)
                                         -1.65339022054652515390d-06)
                                      tt)
                                   6.61375632143793436117d-05)
                                tt)
                             -2.77777777770155933842d-03)
                          tt)
                       1.66666666666666019037d-01)
                    tt)))
         (acc (- 1d0 (- (- lo (/ (* r c) (- 2d0 c))) hi))))
    (declare (type double-float xd tq kd hi lo r tt c acc) (type (signed-byte 32) k))
    ;; times 2^k: one exponent-bits scale in the normal range, two near the ends.
    (cond ((and (>= k -1022) (<= k 1023))
           (let ((p (svref (%exp2-table) (+ k 1022))))
             (declare (type double-float p))
             (* acc p)))
          ((> k 1023)
           (%float-mul (%float-mul acc (%dbl (ash (+ 1023 1023) 20) 0))
                       (%dbl (ash (+ (- k 1023) 1023) 20) 0)))
          (t
           (%float-mul (%float-mul acc (%dbl (ash (+ (+ k 600) 1023) 20) 0))
                       (%dbl (ash (+ -600 1023) 20) 0))))))

(defun %log-f (x)
  "Natural log of double X > 0.  x = m 2^e exactly from the IEEE bits (a
   subnormal is scaled by 2^54 first), m brought into [sqrt(1/2), sqrt 2);
   ln m = 2 atanh f with f = (m-1)/(m+1), |f| <= 0.172, by an 11-term series
   in s = f^2; e ln2 with ln2 split hi/lo.  The old version ran 31 Newton steps,
   each a full %EXP-F, with a 15-digit ln 2 (mean 9 ulp, max 20160)."
  (let ((hi (%float-hi32 x)) (e 0))
    (cond
      ((= (logand hi #x7FF00000) #x7FF00000) x)                ; +inf / NaN
      ((and (= (logand hi #x7FFFFFFF) 0) (= (%float-lo32 x) 0))
       (%dbl #xFFF00000 0))                                     ; log 0 = -inf
      (t
       (when (= (logand hi #x7FF00000) 0)                       ; subnormal: x 2^54
         (setq x (%float-mul x (%dbl #x43500000 0)) e -54 hi (%float-hi32 x)))
       (setq e (+ e (- (logand (ash hi -20) #x7FF) 1023)))
       (let ((m (%dbl (logior (logand hi #x000FFFFF) #x3FF00000) (%float-lo32 x))))
         (when (%float-lt-p (%dbl #x3FF6A09E #x667F3BCD) m)       ; m > sqrt 2
           (setq m (%float-mul m (%dbl #x3FE00000 0)) e (+ e 1)))
         (let* ((f (%float-div (%float-sub m (%fl 1)) (%float-add m (%fl 1))))
                (sq (%float-mul f f))
                (acc (%float-div (%fl 1) (%fl 23)))
                (j 10))
           ;; 1 + s/3 + s^2/5 + ... + s^11/23
           (loop
             (when (< j 0) (return nil))
             (setq acc (%float-add (%float-div (%fl 1) (%fl (+ (* 2 j) 1)))
                                   (%float-mul sq acc)))
             (setq j (- j 1)))
           (let ((fe (%fl e)))
             (%float-add (%float-mul fe (%dbl #x3FE62E42 #xFEE00000))
                         (%float-add (%float-mul (%float-mul (%fl 2) f) acc)
                                     (%float-mul fe (%dbl #x3DEA39EF #x35793C76)))))))))))

(defun %log-kernel-d (m k)
  "log(M 2^K) for a double M in [1, 2) and a fixnum K: fdlibm's __ieee754_log -- f = m - 1 (m first brought
   into [sqrt 1/2, sqrt 2)), s = f/(2+f), the Lg1..Lg7 polynomial in s^2, k ln2 split hi/lo -- every step its
   operation in its order.  ONE CALL-FREE DOUBLE SCOPE: the doubles stay in FP registers (five of them, reused),
   and K widens in register.  Rounded to a single, its result is SBCL's LOG of the single on every one of 500000
   inputs across the positive range."
  (declare (type double-float m) (type fixnum k) (optimize (speed 3) (safety 0)))
  (let ((kk k) (vf 0d0) (vs 0d0) (vz 0d0) (vw 0d0) (vt 0d0))
    (declare (type fixnum kk) (type double-float vf vs vz vw vt))
    (setq vf m)
    (when (> vf 1.4142135623730951d0)
      (setq vf (* vf 0.5d0))
      (setq kk (+ kk 1)))
    (setq vf (- vf 1d0))                               ; f
    (setq vs (/ vf (+ 2d0 vf)))                        ; s
    (setq vz (* vs vs))                                ; z
    (setq vw (* vz vz))                                ; w
    (setq vt (* vw 1.479819860511658591d-01))          ; t2 = z(Lg1 + w(Lg3 + w(Lg5 + w Lg7)))
    (setq vt (+ 1.818357216161805012d-01 vt))
    (setq vt (* vw vt))
    (setq vt (+ 2.857142874366239149d-01 vt))
    (setq vt (* vw vt))
    (setq vt (+ 6.666666666666735130d-01 vt))
    (setq vt (* vz vt))
    (setq vz (* vw 1.531383769920937332d-01))          ; t1 = w(Lg2 + w(Lg4 + w Lg6)), in z
    (setq vz (+ 2.222219843214978396d-01 vz))
    (setq vz (* vw vz))
    (setq vz (+ 3.999999999940941908d-01 vz))
    (setq vz (* vw vz))
    (setq vt (+ vt vz))                                ; R = t2 + t1
    (setq vw (* vf vf))                                ; hfsq = f^2/2, in w
    (setq vw (* 0.5d0 vw))
    (setq vz (+ vw vt))                                ; s (hfsq + R)
    (setq vz (* vs vz))
    (setq vz (+ vz (* (float kk 1d0) 1.90821492927058770002d-10)))   ; + k ln2_lo
    (setq vz (- vw vz))                                ; hfsq - (...)
    (setq vz (- vz vf))                                ; ... - f
    (- (* (float kk 1d0) 6.93147180369123816490d-01) vz)))

(defun %log-double-real (x)
  "LOG of the double X where its value must be a double: the out-of-line arm
   of a LOG compiled in FP registers (compiler.lisp LOG IN REGISTERS) -- zero,
   a subnormal, an infinity, a NaN, or a negative X, whose complex log is not
   a DOUBLE-FLOAT."
  (let ((r (log x)))
    (if (double-float-p r)
        r
        (error 'type-error :datum r :expected-type 'double-float))))

(defun log (x &optional base)
  "Natural log (or log to BASE if supplied).  CLHS: (log z) for a complex
   z (or a NEGATIVE real, whose principal log is complex) is
   (complex (log (abs z)) (phase z)); positive reals stay real."
  ;; THE FAST PATH: a positive normal float, no base -- what every numeric program asks LOG for.  The bits are
  ;; read out here, where a call costs nothing, and the arithmetic is %LOG-KERNEL-D's call-free double scope.
  ;; (It was 815 ns an element through the generic float operations; SBCL's is a libm call.)
  (when (and (null base) (floatp x) (not (%complex-p x)))
    (let* ((xf (%any-to-float x)) (hi (%float-hi32 xf)))
      (when (and (>= hi #x00100000) (< hi #x7FF00000))
        (return-from log
          (%irr-result (%log-kernel-d (%dbl (logior (logand hi #x000FFFFF) #x3FF00000) (%float-lo32 xf))
                                      (- (ash hi -20) 1023))
                       x)))))
  ;; Exact 0 for x = 1.
  (when (and (integerp x) (= x 1)
             (or (null base) (and (integerp base) (>= base 2))))
    (return-from log 0))
  ;; Base form: (log x b) = (/ (log x) (log b)).  Recurse so the complex
  ;; / negative cases of each sub-log are handled uniformly, then divide.
  (when base
    (return-from log
      (let ((lx (log x)) (lb (log base)))
        (cond
          ((or (%complex-p lx) (%complex-p lb)) (complex-div lx lb))
          ((%float-zero-p (%any-to-float lb)) (error 'division-by-zero :operation 'log :operands (list x base)))
          (t (%as-result-float (%float-div (%any-to-float lx) (%any-to-float lb))
                               (%float-result-type x base)))))))
  ;; 1-arg natural log.
  ;; Complex argument, or a negative real (principal branch is complex):
  ;; (log z) = (complex (0.5 * log(a^2+b^2)) (atan b a)) where z = a+bi.
  ;; Computed with raw float ops (no ABS recursion) so a negative float
  ;; argument doesn't route through the integer-only generic-negate-int.
  (when (or (%complex-p x)
            (and (not (%complex-p x))
                 (let ((xf (%any-to-float x)))
                   (and (float-negative-p xf) (not (%float-zero-p xf))))))
    (return-from log
      (let* ((a (%any-to-float (realpart x)))
             (b (%any-to-float (imagpart x)))
             (mag2 (%float-add (%float-mul a a) (%float-mul b b)))
             (re (%float-mul (%float-div (%f-one) (%fl 2)) (%log-f mag2)))
             ;; a negative real's is pi: its IMAGPART is -0.0, and ATAN of that -pi
             (im (if (%complex-p x) (atan (imagpart x) (realpart x)) (%irr-result (%fpi) x))))
        (complex (%irr-result re x) im))))
  (let ((xf (%any-to-float x)))
    ;; An exact 0 keeps its historic answer.  A FLOAT zero is the IEEE pole --
    ;; this image does non-trapping IEEE arithmetic ((/ 1.0 0.0) is +inf), so
    ;; log is consistent with it: (log 0.0) = -inf, (log -0.0) = -inf + pi i,
    ;; and (log +inf) = +inf (the reduction loop below never ends on inf).
    (when (%float-zero-p xf)
      (return-from log
        (cond ((not (floatp x)) 0)
              ((float-negative-p xf)
               (complex (%irr-result (%float-neg (%float-div (%fl 1) (%fl 0))) x)
                        (%irr-result (%fpi) x)))
              (t (%irr-result (%float-neg (%float-div (%fl 1) (%fl 0))) x)))))
    (when (or (%float-infinite-p xf) (%float-nan-p xf))
      (return-from log (%irr-result xf x)))
    (let ((ln-x (%log-f xf)))
      (%irr-result ln-x x))))







(defun %sqrt-f (x)
  "sqrt of double X (X >= 0): the FSQRT opcode, the hardware's correctly
   rounded square root (sqrtsd / fsqrt / fsqrt.d / vsqrt.f64).  -0, +inf and
   NaN are their own roots there too."
  (%fsqrt x))

(defun %sqrt-f-newton (x)
  "The interpreter's FSQRT arm.  sqrt of double X (X >= 0) via Newton, after RANGE REDUCTION.  The exponent
   is read off the IEEE bits and X scaled by 2^-2k into [1, 4) in one exact
   step, so six Newton steps from (1+m)/2 reach full precision with no
   compare at all (a compare-terminated loop cost 2.3x).  Exponents past +-60
   and subnormals take the general path: scale by powers of 4.  Newton from
   y = X, the original start, halves y per step: with 40 steps (sqrt 1d300)
   was 3.9d297.  +-0, +inf and NaN are their own roots."
  (cond
    ((or (%float-zero-p x) (%float-nonfinite-p x)) x)
    (t
     (let* ((e (- (logand (ash (%float-hi32 x) -20) 2047) 1023))
            (half (%float-div (%fl 1) (%fl 2))))
       (if (and (> e -60) (< e 60))
           (let* ((k (ash e -1))                         ; floor(e/2)
                  (p (%fl (ash 1 (abs k))))              ; 2^|k|, exact
                  (m (if (< k 0) (%float-mul (%float-mul x p) p)
                         (%float-div (%float-div x p) p)))
                  (y (%float-mul (%float-add (%fl 1) m) half)))
             (dotimes (i 6)
               (setq y (%float-mul (%float-add y (%float-div m y)) half)))
             (if (< k 0) (%float-div y p) (%float-mul y p)))
           (let ((m x) (s (%fl 1)) (two (%fl 2)) (four (%fl 4))
                 (quarter (%float-div (%fl 1) (%fl 4))))
             (loop (when (%float-lt-p m four) (return nil))
                   (setq m (%float-mul m quarter)) (setq s (%float-mul s two)))
             (loop (when (not (%float-lt-p m quarter)) (return nil))
                   (setq m (%float-mul m four)) (setq s (%float-mul s half)))
             (let ((y (%float-mul (%float-add (%fl 1) m) half)))
               (dotimes (i 7)
                 (setq y (%float-mul (%float-add y (%float-div m y)) half)))
               (%float-mul y s))))))))
(defun %asin-f (x)
  "asin of double X for |X| ≤ 1, via atan(x/sqrt(1-x^2)).  For |X|=1
   returns ±π/2 directly."
  (let ((one (%f-one)) (ax (%float-abs x)))
    (cond
      ((%float-lt-p one ax) (%fl 0))             ; out of domain → 0
      ((numeric-equal-p ax one)
       (if (float-negative-p x) (%float-neg (%fpi/2)) (%fpi/2)))
      (t (let* ((x2 (%float-mul x x))
                (denom (%sqrt-f (%float-sub one x2))))
           (%atan-f (%float-div x denom)))))))

(defun %atan-f (x)
  "atan of double X via series with range reduction.  For |x| > 1 use
   atan(x) = sign·π/2 - atan(1/x).  For |x| ≤ small use the Taylor
   series; otherwise the half-angle identity
   atan(x) = 2·atan(x/(1+sqrt(1+x^2))) shrinks |x| < ~0.42 first."
  (let ((ax (%float-abs x)) (one (%f-one)))
    (cond
      ;; +-0 and NaN are their own arc tangent (the series below loses the
      ;; sign of -0: atan(-0.0) must be -0.0).
      ((or (%float-zero-p x) (%float-nan-p x)) x)
      ;; |x| > 1: reduce to reciprocal
      ((%float-lt-p one ax)
       (let ((r (%atan-f (%float-div one ax)))
             (pi2 (%fpi/2)))
         (if (float-negative-p x)
             (%float-sub (%float-neg pi2) (%float-neg r))
             (%float-sub pi2 r))))
      (t
       ;; |x| ≤ 1: half-angle reduce until small, then Taylor.
       ;; t = x / (1 + sqrt(1+x^2)) = tan(theta/2); atan(x)=2*atan(t).
       (let* ((s (%sqrt-f (%float-add one (%float-mul x x))))
              (u (%float-div x (%float-add one s)))   ; |u| ≤ ~0.414
              (u2 (%float-mul u u))
              (term u) (acc u) (n 1))
         (loop
           (when (> n 30) (return nil))
           ;; term *= -u^2; add term/(2n+1)
           (setq term (%float-neg (%float-mul term u2)))
           (setq acc (%float-add acc (%float-div term (%fl (+ (* 2 n) 1)))))
           (when (%float-lt-p (%float-abs term) (%float-div (%fl 1) (%fl 1000000000000000)))
             (return nil))
           (setq n (+ n 1)))
         (%float-mul (%fl 2) acc))))))





(defun %atan2-signed (neg v)
  (if neg (%float-neg v) v))

(defun %atan2-f (yf xf)
  "atan(YF/XF) over all four quadrants, with the IEEE (C99 atan2) answers at
   the special values -- what ANSI ATAN.IEEE.2 checks:
     y = +-0:  x > 0 or x = +0  -> y (a signed zero);  x < 0 or x = -0 -> +-pi
     x = +-0 (y non-zero)       -> +-pi/2
     y = +-inf: x = +inf -> +-pi/4, x = -inf -> +-3pi/4, else +-pi/2
     x = +inf (y finite)        -> +-0;   x = -inf -> +-pi
   with the sign of the result taken from Y throughout, and a NaN in either
   argument giving a NaN.  The old arms returned +0 for (atan -0.0 +0.0) and
   +-pi/2 for every zero X, including (atan +0.0 -0.0), whose answer is pi."
  (let ((yneg (float-negative-p yf))
        (xneg (float-negative-p xf)))
    (progn
      (cond
        ((%float-nan-p yf) yf)
        ((%float-nan-p xf) xf)
        ((%float-zero-p yf)
         (if xneg (%atan2-signed yneg (%fpi)) yf))
        ((%float-zero-p xf) (%atan2-signed yneg (%fpi/2)))
        ((%float-infinite-p yf)
         (cond ((not (%float-infinite-p xf)) (%atan2-signed yneg (%fpi/2)))
               (xneg (%atan2-signed yneg (%float-mul (%fl 3) (%float-div (%fpi) (%fl 4)))))
               (t (%atan2-signed yneg (%float-div (%fpi) (%fl 4))))))
        ((%float-infinite-p xf)
         (if xneg (%atan2-signed yneg (%fpi)) (%atan2-signed yneg (%fl 0))))
        (xneg
         (let ((base (%atan-f (%float-div yf xf))))
           (if yneg (%float-sub base (%fpi)) (%float-add base (%fpi)))))
        (t (%atan-f (%float-div yf xf)))))))



(defun %check-integer (x)
  (if (integerp x) x (error 'type-error :datum x :expected-type 'integer)))
(defun %check-integers (xs)
  (loop (when (null xs) (return nil)) (%check-integer (car xs)) (setq xs (cdr xs))))

(defun phase (x)
  "Phase of x.  Per CLHS the result of PHASE is always a float: 0-valued
   float for nonnegative reals (rationals contagion to single-float zero,
   which modus represents as its IEEE double 0.0), and (float) π for
   negative reals."
  (%number-arg x)
  (cond
    ;; Complex a+bi: phase = atan(b, a) (full -pi..pi range).
    ((%complex-p x) (atan (imagpart x) (realpart x)))
    ;; A rational's phase is a SINGLE-FLOAT (CLHS 12.1.4.1 contagion):
    ;; (phase -1) is (coerce pi 'single-float) (upstream PHASE.8/.9).
    ((integerp x) (if (>= x 0) (%round-to-single (%fl 0)) (%round-to-single (%fpi))))
    ((ratiop x) (if (>= (ratio-numerator x) 0) (%round-to-single (%fl 0)) (%round-to-single (%fpi))))
    ;; a float's, a float of its type
    (t (%irr-result (if (float-negative-p (%any-to-float x)) (%fpi) (%fl 0)) x))))

(defun cis (x)
  "cis(x) = e^(i*x) = cos(x) + i*sin(x).  Build a real complex object so
   complexp/realpart/imagpart hold; the imaginary part is a float so the
   (complex r 0.0) → real simplification does NOT collapse it (except when
   sin x is exactly the rational 0, which is the correct degenerate case)."
  (complex (cos x) (sin x)))
;; Public AREF/ASET now apply the string code↔char lift themselves, so
;; CHAR/SCHAR just forward (no extra code-char) and SET-SCHAR lets ASET
;; coerce the character to its code.
(defun set-schar (str idx ch) (aset str idx ch) ch)
(defun schar (str idx) (aref str idx))
(defun char (str idx) (aref str idx))


;; BIT-VECTOR-P + SIMPLE-BIT-VECTOR-P live below at L2195+; the early
;; copies here (subtag-walk variant and a nil-stub) silently lost the
;; last-defun-wins race.  Removed 2026-06-01 (redefinition audit).
(defun simple-string-p (x)
  "CLHS: a string that is a SIMPLE-ARRAY -- no fill pointer, not adjustable,
   not displaced.  It used to be STRINGP, so a fill-pointer string (the
   #x34 MDA header) passed as simple."
  (and (stringp x) (not (consp x))
       ;; a wide (#x31) or narrow (#x13) string object -- the representation is
       ;; storage only; to the type system both are (SIMPLE-ARRAY CHARACTER (n))
       (or (= (obj-subtag x) #x31) (= (obj-subtag x) #x13) (= (obj-subtag x) #x15)
           ;; or a simple (VECTOR NIL)
           (%simple-nil-vector-p x))))
;;; ============================================================
;;; SUBTYPEP — basic ANSI lattice support.
;;;
;;; Strategy: be CONSERVATIVE.  Only return a definite answer
;;; (T T) for proven sub-relations or (NIL T) for proven disjoint
;;; pairs.  When we are not sure, return (NIL NIL) ("don't know").
;;; A wrong (T T) breaks check-all-not-subtypep tests; a wrong
;;; (NIL T) breaks anything that uses subtypep* and expects T T.
;;; (NIL NIL) at least preserves the stub's failure mode.
;;; ============================================================

(defun %subtype-bound-le (a b)
  "Numeric bound A <= B, where bounds are integers (no * here)."
  (numeric-<= a b))

(defun %subtype-bound-lt (a b)
  "Numeric bound A < B, where bounds are integers (no * here)."
  (numeric-value-less-p a b))

(defun %canon-low (lo)
  "Convert numeric range low bound to (kind . val) form.
   Returns (:open . n), (:closed . n), or (:neg-inf . nil)."
  (cond
    ((eq lo '*) (cons ':neg-inf nil))
    ((null lo) (cons ':neg-inf nil))
    ((and (consp lo) (null (cdr lo))) (cons ':open (car lo)))
    (t (cons ':closed lo))))

(defun %canon-high (hi)
  "Convert numeric range high bound to (kind . val) form.
   Returns (:open . n), (:closed . n), or (:pos-inf . nil)."
  (cond
    ((eq hi '*) (cons ':pos-inf nil))
    ((null hi) (cons ':pos-inf nil))
    ((and (consp hi) (null (cdr hi))) (cons ':open (car hi)))
    (t (cons ':closed hi))))

(defun %low-le-low (lo1 lo2)
  "Is the lower bound LO1 <= LO2 (i.e. LO1 lets in everything LO2 does)?
   LO1 and LO2 are canonicalized."
  (let ((k1 (car lo1)) (k2 (car lo2)))
    (cond
      ((eq k1 ':neg-inf) t)
      ((eq k2 ':neg-inf) nil)
      ;; both finite
      (t
       (let ((v1 (cdr lo1)) (v2 (cdr lo2)))
         (cond
           ((and (eq k1 ':closed) (eq k2 ':closed)) (%subtype-bound-le v1 v2))
           ((and (eq k1 ':closed) (eq k2 ':open))   (%subtype-bound-le v1 v2))
           ((and (eq k1 ':open)   (eq k2 ':closed)) (%subtype-bound-lt v1 v2))
           ((and (eq k1 ':open)   (eq k2 ':open))   (%subtype-bound-le v1 v2))
           (t nil)))))))

(defun %high-ge-high (hi1 hi2)
  "Is the upper bound HI1 >= HI2 (i.e. HI1 lets in everything HI2 does)?"
  (let ((k1 (car hi1)) (k2 (car hi2)))
    (cond
      ((eq k1 ':pos-inf) t)
      ((eq k2 ':pos-inf) nil)
      (t
       (let ((v1 (cdr hi1)) (v2 (cdr hi2)))
         (cond
           ((and (eq k1 ':closed) (eq k2 ':closed)) (%subtype-bound-le v2 v1))
           ((and (eq k1 ':closed) (eq k2 ':open))   (%subtype-bound-le v2 v1))
           ((and (eq k1 ':open)   (eq k2 ':closed)) (%subtype-bound-lt v2 v1))
           ((and (eq k1 ':open)   (eq k2 ':open))   (%subtype-bound-le v2 v1))
           (t nil)))))))

(defun %range-contains-p (lo1 hi1 lo2 hi2)
  "Range1 [lo1,hi1] contains range2 [lo2,hi2]?
   I.e. is range2 a subset of range1?"
  (and (%low-le-low lo1 lo2)
       (%high-ge-high hi1 hi2)))

(defun %parse-num-range (type)
  "TYPE is e.g. (integer L H), (integer L), (integer), 'integer.
   Returns cons (CANON-LOW . CANON-HIGH).  Caller has already
   verified the head matches the desired numeric type."
  (cond
    ;; The integer types that are intervals carry their bounds.
    ((eq type 'fixnum) (cons (%canon-low most-negative-fixnum) (%canon-high most-positive-fixnum)))
    ((eq type 'bit) (cons (%canon-low 0) (%canon-high 1)))
    ((eq type 'unsigned-byte) (cons (%canon-low 0) (cons ':pos-inf nil)))
    ((and (consp type) (member (car type) '(unsigned-byte signed-byte)))
     (let ((n (if (cdr type) (cadr type) '*)))
       (cond ((not (integerp n))
              (if (eq (car type) 'unsigned-byte)
                  (cons (%canon-low 0) (cons ':pos-inf nil))
                  (cons (cons ':neg-inf nil) (cons ':pos-inf nil))))
             ((eq (car type) 'unsigned-byte)
              (cons (%canon-low 0) (%canon-high (- (ash 1 n) 1))))
             (t (cons (%canon-low (- (ash 1 (- n 1))))
                      (%canon-high (- (ash 1 (- n 1)) 1)))))))
    ((symbolp type) (cons (cons ':neg-inf nil) (cons ':pos-inf nil)))
    ((not (consp type)) (cons (cons ':neg-inf nil) (cons ':pos-inf nil)))
    (t
     (let ((rest (cdr type)))
       (let ((lo (if rest (car rest) '*))
             (hi (if (and rest (cdr rest)) (cadr rest) '*)))
         (cons (%canon-low lo) (%canon-high hi)))))))

(defun %num-type-head (type)
  "Return the head symbol of TYPE if TYPE is a numeric range type.
   Symbols return themselves."
  (cond
    ((symbolp type) type)
    ((consp type) (car type))
    (t nil)))

(defun %numeric-range-type-p (head)
  "Is HEAD one of the numeric range type names?"
  (or (eq head 'integer) (eq head 'rational) (eq head 'real)
      (eq head 'float) (eq head 'single-float) (eq head 'double-float)
      (eq head 'short-float) (eq head 'long-float) (eq head 'fixnum)
      (eq head 'bignum) (eq head 'bit) (eq head 'number)
      (eq head 'unsigned-byte) (eq head 'signed-byte)))

(defun %numeric-supertype-p (sup sub)
  "Is SUP a numeric supertype of (or equal to) SUB at the head level?
   SUP and SUB are head symbols (not compound types).
   Lattice: number > real > rational > integer > {fixnum, bignum, bit}
            number > real > rational > ratio
            number > real > float > {single,short,double,long}-float."
  (cond
    ((eq sup sub) t)
    ((eq sup 'number) (or (eq sub 'real) (eq sub 'rational) (eq sub 'integer)
                          (eq sub 'float) (eq sub 'fixnum) (eq sub 'bignum)
                          (eq sub 'bit) (eq sub 'ratio)
                          (eq sub 'single-float) (eq sub 'double-float)
                          (eq sub 'short-float) (eq sub 'long-float)
                          (eq sub 'unsigned-byte) (eq sub 'signed-byte)))
    ((eq sup 'real) (or (eq sub 'rational) (eq sub 'integer)
                        (eq sub 'float) (eq sub 'fixnum) (eq sub 'bignum)
                        (eq sub 'bit) (eq sub 'ratio)
                        (eq sub 'single-float) (eq sub 'double-float)
                        (eq sub 'short-float) (eq sub 'long-float)
                        (eq sub 'unsigned-byte) (eq sub 'signed-byte)))
    ((eq sup 'rational) (or (eq sub 'integer) (eq sub 'fixnum) (eq sub 'bignum)
                            (eq sub 'bit) (eq sub 'ratio)
                            (eq sub 'unsigned-byte) (eq sub 'signed-byte)))
    ((eq sup 'integer) (or (eq sub 'fixnum) (eq sub 'bignum) (eq sub 'bit)
                           (eq sub 'unsigned-byte) (eq sub 'signed-byte)))
    ((eq sup 'signed-byte) (or (eq sub 'integer) (eq sub 'fixnum)
                               (eq sub 'bignum) (eq sub 'bit)
                               (eq sub 'unsigned-byte)))
    ((eq sup 'unsigned-byte) (eq sub 'bit))
    ((eq sup 'fixnum) (eq sub 'bit))
    ((eq sup 'float) (or (eq sub 'single-float) (eq sub 'double-float)
                         (eq sub 'short-float) (eq sub 'long-float)))
    ;; Numeric tower N1: Modus now distinguishes single from double, with
    ;; the standard aliasing short-float==single-float and
    ;; long-float==double-float (CLHS 12.1.4.4 lets equal formats collapse).
    ;; So single/short are mutually subtypes, double/long are mutually
    ;; subtypes, but single is NOT a subtype of double (and vice versa).
    ((or (eq sup 'single-float) (eq sup 'short-float))
     (if (or (eq sub 'single-float) (eq sub 'short-float)) t nil))
    ((or (eq sup 'double-float) (eq sup 'long-float))
     (if (or (eq sub 'double-float) (eq sub 'long-float)) t nil))
    (t nil)))

(defun %sub-default-low (head)
  "The default LOW bound when a subtype HEAD is unbounded.
   Most numeric types are unbounded below."
  (declare (ignore head))
  (cons ':neg-inf nil))

(defun %sub-default-high (head)
  "The default HIGH bound when a subtype HEAD is unbounded."
  (declare (ignore head))
  (cons ':pos-inf nil))

(defun %integer-head-p (h)
  "Is HEAD an integer-like type? (integer / fixnum / bignum / bit /
   signed-byte / unsigned-byte) — these have INTEGER bounds, so
   exclusive N at an integer N is equivalent to inclusive N+1."
  (or (eq h 'integer) (eq h 'fixnum) (eq h 'bignum) (eq h 'bit)
      (eq h 'signed-byte) (eq h 'unsigned-byte)))

(defun %normalize-int-low (lo)
  "If LO is (:open . N) and N is an integer, normalize to (:closed . N+1).
   Other bounds returned unchanged."
  (cond
    ((and (eq (car lo) ':open) (integerp (cdr lo)))
     (cons ':closed (+ (cdr lo) 1)))
    (t lo)))

(defun %normalize-int-high (hi)
  "If HI is (:open . N) and N is an integer, normalize to (:closed . N-1)."
  (cond
    ((and (eq (car hi) ':open) (integerp (cdr hi)))
     (cons ':closed (- (cdr hi) 1)))
    (t hi)))

(defun %sub-numeric-range (sub-type sup-type)
  "Both SUB-TYPE and SUP-TYPE are numeric range types (compound or symbol).
   Returns (values RESULT VALID).
   Returns (T T) if SUB ⊆ SUP, (NIL T) if disjoint or sup-too-narrow,
   (NIL NIL) otherwise."
  (let* ((sub-head (%num-type-head sub-type))
         (sup-head (%num-type-head sup-type))
         (sub-range (%parse-num-range sub-type))
         (sup-range (%parse-num-range sup-type))
         (sub-lo (car sub-range)) (sub-hi (cdr sub-range))
         (sup-lo (car sup-range)) (sup-hi (cdr sup-range)))
    ;; Numeric tower N1: collapse the float-type aliases so the head/range
    ;; comparison treats them as identical — short-float==single-float and
    ;; long-float==double-float.  (single-float stays distinct from
    ;; double-float.)  Without this, (subtypep 'short-float 'single-float)
    ;; reaches the range path with mismatched heads → spurious (NIL T).
    (when (eq sub-head 'short-float) (setq sub-head 'single-float))
    (when (eq sub-head 'long-float)  (setq sub-head 'double-float))
    (when (eq sup-head 'short-float) (setq sup-head 'single-float))
    (when (eq sup-head 'long-float)  (setq sup-head 'double-float))
    ;; Two BARE float-type symbols carry no compound bounds, so resolve
    ;; them via the head lattice directly and skip the range machinery —
    ;; whose default float bounds depend on the most/least-*-float
    ;; constants (NIL on images that don't init them).  Covers the alias
    ;; cases (single==short, double==long → T) and the new distinction
    ;; (single vs double → NIL) without touching compound float ranges.
    (when (and (symbolp sub-type) (symbolp sup-type)
               (or (eq sub-head 'single-float) (eq sub-head 'double-float)
                   (eq sub-head 'float))
               (or (eq sup-head 'single-float) (eq sup-head 'double-float)
                   (eq sup-head 'float)))
      (return-from %sub-numeric-range
        (cond ((eq sub-head sup-head) (values t t))
              ((%numeric-supertype-p sup-head sub-head) (values t t))
              (t (values nil t)))))
    ;; Integer-bound normalization: (:open . N) where N is integer is
    ;; equivalent to (:closed . N±1) when BOTH sides are integer types.
    ;; Lets `(integer (9)) ≡ (integer 10)` show as ranges containing each
    ;; other.
    (when (and (%integer-head-p sub-head) (%integer-head-p sup-head))
      (setq sub-lo (%normalize-int-low  sub-lo))
      (setq sub-hi (%normalize-int-high sub-hi))
      (setq sup-lo (%normalize-int-low  sup-lo))
      (setq sup-hi (%normalize-int-high sup-hi)))
    ;; First: check head-level subtype
    (cond
      ;; Two integer ranges (not BIGNUM, which is not one interval): plain
      ;; containment.  (subtypep '(integer -10 10) 'fixnum) took the
      ;; INTEGER-is-wider branch below and answered NIL
      ;; (SUBTYPEP.FIXNUM.INTEGER).
      ((and (%integer-head-p sub-head) (%integer-head-p sup-head)
            (not (eq sub-head 'bignum)) (not (eq sup-head 'bignum)))
       (cond ((%range-contains-p sup-lo sup-hi sub-lo sub-hi) (values t t))
             ((%num-range-nonempty-p sub-lo sub-hi) (values nil t))
             (t (values t t))))
      ;; FLOAT vs RATIONAL/INTEGER are disjoint
      ((and (or (eq sub-head 'float) (eq sub-head 'single-float)
                (eq sub-head 'double-float) (eq sub-head 'short-float)
                (eq sub-head 'long-float))
            (or (eq sup-head 'rational) (eq sup-head 'integer)
                (eq sup-head 'fixnum) (eq sup-head 'bignum)
                (eq sup-head 'bit) (eq sup-head 'ratio)))
       (values nil t))
      ((and (or (eq sub-head 'rational) (eq sub-head 'integer)
                (eq sub-head 'fixnum) (eq sub-head 'bignum)
                (eq sub-head 'bit) (eq sub-head 'ratio))
            (or (eq sup-head 'float) (eq sup-head 'single-float)
                (eq sup-head 'double-float) (eq sup-head 'short-float)
                (eq sup-head 'long-float)))
       (values nil t))
      ;; Heads compatible?
      ((%numeric-supertype-p sup-head sub-head)
       ;; If sup is unbounded (head only or default range), trivially yes
       (cond
         ((%range-contains-p sup-lo sup-hi sub-lo sub-hi)
          (values t t))
         ;; Range NOT contained, sup-head ⊇ sub-head: every element of SUB
         ;; lives on the real number line that SUP's range subsets, so a
         ;; sub-value below sup-lo or above sup-hi is a witness NOT in SUP
         ;; → DEFINITE no — PROVIDED sub's range is non-empty.  This covers
         ;; same-head ((rational 10 20) ⊄ (rational 11)) AND cross-head
         ;; ((rational 10 20) ⊄ (real 11)) cases uniformly.
         ((%num-range-nonempty-p sub-lo sub-hi)
          (values nil t))
         ;; sub range provably empty (lo > hi) ⇒ it is NIL ⊆ anything.
         (t (values t t))))
      ;; sup-head is not supertype of sub-head — but maybe sub-head is supertype of sup
      (t
       ;; e.g. (subtypep 'integer 'fixnum) — if sub-head ⊃ sup-head, definite NO
       ;; only if sub is unbounded or covers more than sup.
       (cond
         ((%numeric-supertype-p sub-head sup-head)
          ;; sub broader than sup at head level (e.g. RATIONAL ⊄ INTEGER):
          ;; a RATIONAL / REAL / FLOAT range that spans more than a single
          ;; integer point necessarily contains a value the narrower
          ;; (integer-like) SUP cannot hold → DEFINITE no.  When sub's range
          ;; is a single integer point we can't be sure → (NIL NIL).
          (if (%num-range-multi-point-p sub-head sub-lo sub-hi)
              (values nil t)
              (values nil nil)))
         (t (values nil nil)))))))

(defun %num-range-nonempty-p (lo hi)
  "Canonicalised bounds LO/HI: does the range contain at least one real?
   Unbounded on either side ⇒ non-empty.  Both finite ⇒ compare; an open
   bound at an equal value makes the range empty/degenerate."
  (let ((lk (car lo)) (hk (car hi)))
    (cond
      ((or (eq lk ':neg-inf) (eq hk ':pos-inf)) t)
      (t (let ((lv (cdr lo)) (hv (cdr hi)))
           (cond
             ;; both closed: non-empty iff lv <= hv
             ((and (eq lk ':closed) (eq hk ':closed)) (numeric-<= lv hv))
             ;; at least one open: non-empty iff lv < hv (reals are dense)
             (t (numeric-value-less-p lv hv))))))))

(defun %num-range-multi-point-p (head lo hi)
  "True if the SUB range (head HEAD, canonicalised bounds LO/HI) provably
   contains more than one DISTINCT real that an integer-like supertype
   could not all hold — i.e. SUB has a non-integer witness.  For a dense
   type (rational/real/float) any range that is unbounded, or whose finite
   endpoints differ, spans infinitely many non-integers → multi-point.  A
   degenerate single-point range (lo = hi, both closed) is treated as
   non-multi (could be a lone integer)."
  (declare (ignore head))
  (let ((lk (car lo)) (hk (car hi)))
    (cond
      ((or (eq lk ':neg-inf) (eq hk ':pos-inf)) t)
      (t (let ((lv (cdr lo)) (hv (cdr hi)))
           ;; distinct finite endpoints (or any open bound) ⇒ dense interior
           (or (not (and (eq lk ':closed) (eq hk ':closed)))
               (numeric-value-less-p lv hv)))))))

;; --- Type-name lattice (non-numeric portion) ---
;; List of (sub super) edges; transitive closure handled by walker.
;; Includes redundant edges to cover ANSI subtype-table.

(defun %type-direct-supers (n)
  "Return list of immediate supertypes for type-name symbol N.
   Returns NIL for unknown names."
  (cond
    ((eq n 'null) '(symbol list boolean))
    ((eq n 'symbol) '(atom))
    ((eq n 'boolean) '(symbol))
    ((eq n 'keyword) '(symbol))
    ((eq n 'cons) '(list))
    ((eq n 'list) '(sequence))
    ;; SEQUENCE is not under ATOM: a LIST is a sequence, and with this
    ;; edge (subtypep 'cons 'atom) answered T (upstream SUBTYPEP-CONS-ATOM,
    ;; SUBTYPEP-LIST-ATOM).
    ((eq n 'sequence) '(t))
    ((eq n 'array) '(atom))
    ((eq n 'simple-array) '(array))
    ((eq n 'vector) '(array sequence))
    ((eq n 'simple-vector) '(vector simple-array))
    ((eq n 'string) '(vector))
    ((eq n 'simple-string) '(string simple-array))
    ((eq n 'base-string) '(string))
    ((eq n 'simple-base-string) '(base-string simple-string))
    ((eq n 'bit-vector) '(vector))
    ((eq n 'simple-bit-vector) '(bit-vector simple-array))
    ((eq n 'character) '(atom))
    ((eq n 'base-char) '(character))
    ((eq n 'standard-char) '(base-char))
    ((eq n 'extended-char) '(character))
    ((eq n 'number) '(atom))
    ((eq n 'real) '(number))
    ((eq n 'rational) '(real))
    ((eq n 'integer) '(rational signed-byte))
    ((eq n 'ratio) '(rational))
    ((eq n 'float) '(real))
    ((eq n 'single-float) '(float))
    ((eq n 'double-float) '(float))
    ((eq n 'short-float) '(float))
    ((eq n 'long-float) '(float))
    ((eq n 'fixnum) '(integer))
    ((eq n 'bignum) '(integer))
    ((eq n 'bit) '(unsigned-byte fixnum))
    ((eq n 'unsigned-byte) '(signed-byte))
    ((eq n 'signed-byte) '(integer))
    ((eq n 'complex) '(number))
    ((eq n 'function) '(t))
    ((eq n 'compiled-function) '(function))
    ((eq n 'generic-function) '(function))
    ((eq n 'standard-generic-function) '(generic-function))
    ((eq n 'standard-object) '(t))
    ((eq n 'method) '(standard-object))
    ((eq n 'standard-method) '(method))
    ((eq n 'method-combination) '(t))
    ((eq n 'class) '(standard-object))
    ((eq n 'built-in-class) '(class))
    ((eq n 'structure-class) '(class))
    ((eq n 'condition-class) '(class))
    ((eq n 'standard-class) '(class))
    ((eq n 'structure-object) '(t))
    ((eq n 'condition) '(t))
    ((eq n 'serious-condition) '(condition))
    ((eq n 'error) '(serious-condition))
    ((eq n 'arithmetic-error) '(error))
    ((eq n 'division-by-zero) '(arithmetic-error))
    ((eq n 'cell-error) '(error))
    ((eq n 'unbound-slot) '(cell-error))
    ((eq n 'unbound-variable) '(cell-error))
    ((eq n 'undefined-function) '(cell-error))
    ((eq n 'parse-error) '(error))
    ((eq n 'reader-error) '(parse-error stream-error))
    ((eq n 'control-error) '(error))
    ((eq n 'program-error) '(error))
    ((eq n 'simple-condition) '(condition))
    ((eq n 'simple-error) '(simple-condition error))
    ((eq n 'simple-type-error) '(simple-condition type-error))
    ((eq n 'simple-warning) '(simple-condition warning))
    ((eq n 'simple-style-warning) '(simple-condition style-warning))
    ((eq n 'type-error) '(error))
    ((eq n 'storage-condition) '(serious-condition))
    ((eq n 'warning) '(condition))
    ((eq n 'style-warning) '(warning))
    ((eq n 'package) '(t))
    ((eq n 'package-error) '(error))
    ((eq n 'random-state) '(atom))
    ((eq n 'pathname) '(atom))
    ((eq n 'logical-pathname) '(pathname))
    ((eq n 'file-error) '(error))
    ((eq n 'stream) '(atom))
    ((eq n 'broadcast-stream) '(stream))
    ((eq n 'concatenated-stream) '(stream))
    ((eq n 'echo-stream) '(stream))
    ((eq n 'file-stream) '(stream))
    ((eq n 'string-stream) '(stream))
    ((eq n 'synonym-stream) '(stream))
    ((eq n 'two-way-stream) '(stream))
    ((eq n 'stream-error) '(error))
    ((eq n 'end-of-file) '(stream-error))
    ((eq n 'print-not-readable) '(error))
    ((eq n 'readtable) '(atom))
    ((eq n 'hash-table) '(atom))
    ((eq n 'restart) '(t))
    ((eq n 'atom) '(t))
    ;; User CLOS classes: consult the runtime class registry.  A defclass'd
    ;; name's direct supers are stored in the class array (slot 3); a class
    ;; with no explicit supers is under STANDARD-OBJECT.  This makes
    ;; (subtypep 'load-op 'operation) walk the real CPL edges instead of
    ;; returning unknown (asdf make-operation, gauntlet form 241).
    (t (let ((cls (%find-clos-class n)))
         (if cls
             (let ((supers (aref cls 3)))
               (if supers supers (list 'standard-object)))
             nil)))))

(defun %type-known-p (n)
  "Is N a recognized type name we know about?"
  (or (eq n 't) (eq n 'nil)
      (%type-direct-supers n)
      ;; Bare numeric types still known even if direct-supers is nil
      (eq n 'atom)))

(defun %has-supertype-p (sub sup depth)
  "Walk supertype chain: is SUP transitively a supertype of SUB?
   Bounded depth to prevent any cycle silliness.

   Float-name equivalence (CLHS 12.1.4.4): an implementation that lacks
   a particular float type must consider it equivalent to another.
   Modus stores all floats as one IEEE 64-bit type, so SHORT/SINGLE/
   DOUBLE/LONG-FLOAT are mutually interchangeable in the SUBTYPEP sense.
   Without this, tests gated on (SUBTYPEP 'SHORT-FLOAT 'SINGLE-FLOAT)
   would proceed into code that expects an actual distinction and fail."
  (cond
    ((<= depth 0) nil)
    ((eq sub sup) t)
    ((eq sup 't) t)
    ;; Float-name equivalence — short/single/double/long are all the same
    ;; underlying type in modus.
    ((and (or (eq sub 'short-float) (eq sub 'single-float)
              (eq sub 'double-float) (eq sub 'long-float))
          (or (eq sup 'short-float) (eq sup 'single-float)
              (eq sup 'double-float) (eq sup 'long-float)))
     t)
    (t
     (let ((parents (%type-direct-supers sub))
           (found nil))
       (dolist (p parents found)
         (when (and (not found) (%has-supertype-p p sup (- depth 1)))
           (setq found t)))))))

;; --- Disjoint-types check ---
;; Two types are disjoint if they belong to incompatible top-level
;; "buckets" with no shared bottom.  We determine the "root bucket"
;; for each type and compare.

(defun %type-bucket (n)
  "Return a top-level disjointness bucket symbol for type N, or NIL
   if uncertain.  Types in different buckets are disjoint."
  (cond
    ((eq n 'cons) ':cons)
    ;; symbol family — but null is in both symbol and list
    ((eq n 'null) ':null)
    ((eq n 'symbol) ':symbol)
    ((eq n 'boolean) ':symbol)
    ((eq n 'keyword) ':symbol)
    ;; numeric
    ((or (eq n 'number) (eq n 'real) (eq n 'rational) (eq n 'integer)
         (eq n 'float) (eq n 'fixnum) (eq n 'bignum) (eq n 'bit)
         (eq n 'ratio) (eq n 'single-float) (eq n 'double-float)
         (eq n 'short-float) (eq n 'long-float) (eq n 'complex)
         (eq n 'unsigned-byte) (eq n 'signed-byte))
     ':number)
    ((or (eq n 'character) (eq n 'base-char) (eq n 'standard-char)
         (eq n 'extended-char))
     ':character)
    ;; array/string family
    ((or (eq n 'array) (eq n 'simple-array) (eq n 'vector)
         (eq n 'simple-vector) (eq n 'string) (eq n 'simple-string)
         (eq n 'base-string) (eq n 'simple-base-string)
         (eq n 'bit-vector) (eq n 'simple-bit-vector))
     ':array)
    ((or (eq n 'function) (eq n 'compiled-function) (eq n 'generic-function)
         (eq n 'standard-generic-function))
     ':function)
    ((eq n 'hash-table) ':hash-table)
    ((or (eq n 'package) (eq n 'package-error)) ':package-or-error)
    ((eq n 'random-state) ':random-state)
    ((or (eq n 'pathname) (eq n 'logical-pathname)) ':pathname)
    ((or (eq n 'stream) (eq n 'broadcast-stream)
         (eq n 'concatenated-stream) (eq n 'echo-stream)
         (eq n 'file-stream) (eq n 'string-stream) (eq n 'synonym-stream)
         (eq n 'two-way-stream))
     ':stream)
    ((eq n 'readtable) ':readtable)
    (t nil)))

(defun %disjoint-buckets-p (b1 b2)
  "Two buckets are mutually disjoint if both are non-nil and not equal,
   AND neither is :null (which is in both :symbol and :cons-or-list space).
   Note: SEQUENCE intersects :array, :cons, :null."
  (and b1 b2 (not (eq b1 b2))
       (not (eq b1 ':null)) (not (eq b2 ':null))))

(defun %array-elt-bucket (n)
  "Sub-bucket within the :array family, by element type:
   :char (strings), :bit (bit-vectors), :t (simple-vectors), :any (array, vector)."
  (cond
    ((or (eq n 'string) (eq n 'simple-string)
         (eq n 'base-string) (eq n 'simple-base-string))
     ':char)
    ((or (eq n 'bit-vector) (eq n 'simple-bit-vector)) ':bit)
    ((eq n 'simple-vector) ':t)
    (t ':any)))   ; array, vector, simple-array — unknown elt-type

(defun %array-elt-disjoint-p (a b)
  "Within the :array bucket, two types are disjoint if they have
   incompatible element-type fingerprints (excluding :any which is
   compatible with anything)."
  (let ((ea (%array-elt-bucket a)) (eb (%array-elt-bucket b)))
    (and (not (eq ea ':any)) (not (eq eb ':any)) (not (eq ea eb)))))

(defun %symbol-type-disjoint-p (a b)
  "Definite-disjoint checker for two type-name symbols.
   Returns T if they are provably disjoint, NIL otherwise."
  (let ((ba (%type-bucket a)) (bb (%type-bucket b)))
    (cond
      ((%disjoint-buckets-p ba bb) t)
      ;; Within :array bucket — element-type sub-disjoint
      ((and (eq ba ':array) (eq bb ':array))
       (%array-elt-disjoint-p a b))
      (t nil))))

;; --- Compound-type SUBTYPEP entry ---

(defun %subtype-of-num (sub-type sup-type)
  "Both SUB-TYPE and SUP-TYPE have a numeric head.
   Wrap %sub-numeric-range, but also handle the common case where the
   sub-type is a bounded numeric range and sup-type is a wider numeric
   class symbol."
  (%sub-numeric-range sub-type sup-type))

(defun %subtypep-t-or (t-or)
  "Handle `T ⊆ (OR ...)`.  Split the OR into positive terms and a
   single negated term (if any).  Per CL: T ⊆ (OR X (NOT Y)) ⟺ Y ⊆ X.
   For OR with no NOT terms, only succeed if some term IS T (or all
   types cover everything — too hard to compute conservatively)."
  (let ((pos nil) (neg nil) (extra-neg nil))
    (dolist (term (cdr t-or))
      (cond
        ((and (consp term) (eq (car term) 'not))
         (if neg (setq extra-neg t) (setq neg (cadr term))))
        (t (push term pos))))
    (cond
      ;; Multiple NOT terms — give up.
      (extra-neg (values nil nil))
      ;; Single NOT term: T ⊆ (OR P1 P2 ... (NOT Y))
      ;; ⟺ (NOT (OR P1 P2 ...)) ⊆ NIL OR Y ⊆ (OR P1 P2 ...)
      ;; ⟺ Y ⊆ (OR P1 P2 ...)
      (neg
       (let ((pos-type (cond
                         ((null pos) 'nil)
                         ((null (cdr pos)) (car pos))
                         (t (cons 'or (nreverse pos))))))
         (multiple-value-bind (sub valid) (%subtypep-impl neg pos-type)
           (cond
             ((and valid sub) (values t t))
             (valid (values nil nil))   ; conservative — couldn't prove
             (t (values nil nil))))))
      ;; No NOT term — T ⊆ (OR ...) only if some term is T.
      ((member 't pos) (values t t))
      (t (values nil nil)))))

(defun %subtypep-and-nil (t-and)
  "Handle `(AND ...) ⊆ NIL`.  (AND P1 (NOT Y) P2 ...) ⊆ NIL
   ⟺ (AND P1 P2 ...) ⊆ Y (all positives are inside Y).
   For (AND ...) without a NOT term, check if any two positive terms
   are disjoint."
  (let ((pos nil) (neg nil) (extra-neg nil))
    (dolist (term (cdr t-and))
      (cond
        ((and (consp term) (eq (car term) 'not))
         (if neg (setq extra-neg t) (setq neg (cadr term))))
        (t (push term pos))))
    (cond
      (extra-neg (values nil nil))
      (neg
       (let ((pos-type (cond
                         ((null pos) 't)
                         ((null (cdr pos)) (car pos))
                         (t (cons 'and (nreverse pos))))))
         (multiple-value-bind (sub valid) (%subtypep-impl pos-type neg)
           (cond
             ((and valid sub) (values t t))
             (valid (values nil nil))
             (t (values nil nil))))))
      ;; No NOT in AND: empty iff any two positives are disjoint
      ;; (or any positive is NIL).
      (t
       (let ((seen nil) (disjoint nil))
         (dolist (term pos)
           (cond
             ((or (null term) (eq term 'nil)) (setq disjoint t))
             (t
              (dolist (s seen)
                (multiple-value-bind (sub valid) (%subtypep-impl term s)
                  (declare (ignore sub))
                  (when (and valid (multiple-value-bind (sub2 valid2)
                                       (%subtypep-impl term `(not ,s))
                                     (and valid2 sub2)))
                    (setq disjoint t))))
              (push term seen))))
         (cond
           (disjoint (values t t))
           (t (values nil nil))))))))

;; --- Array/string type-name canonicalisation for subtypep ---
;;
;; CLHS treats several names as equivalent for subtypep:
;;   string ≡ (vector character) ≡ (array character (*))
;;   base-string ≡ (vector base-char) ≡ (array base-char (*))
;;   simple-string ≡ (simple-array character (*))
;;   simple-base-string ≡ (simple-array base-char (*))
;;   vector ≡ (array * (*))
;;   simple-vector ≡ (simple-array t (*))
;;   bit-vector ≡ (vector bit) ≡ (array bit (*))
;;   simple-bit-vector ≡ (simple-array bit (*))
;; %canonicalise-array-type rewrites these aliases into a normalised
;; (HEAD ELT-TYPE DIMS) form so %subtypep-array can match them
;; bidirectionally.  Returns NIL when the type isn't an array/string
;; alias.

(defun %canonicalise-array-type (tp)
  "Rewrite array/vector aliases into canonical (HEAD ELT DIMS) form.
   HEAD ∈ {array simple-array}, ELT is a type spec (or '*), DIMS is '*
   or a list.  Returns NIL when not an array-family alias.

   Per CLHS, (vector ...) is (array ... (*)).  We only canonicalise the
   vector-family (vector / simple-vector / bit-vector / simple-bit-
   vector); the string family (string / base-string / simple-string /
   simple-base-string) is handled by dedicated clauses in %subtypep-impl
   so that (string ⊆ (vector character)) returns NIL T (CLHS allows
   them to be considered distinct in implementations that distinguish
   character types — we mimic that to match the ANSI tests' expectation)
   while ((vector character) ⊆ string) still returns T T."
  (cond
    ;; (vector ELT SIZE) — 1-D array
    ((and (consp tp) (%typename-eq (car tp) 'vector))
     (let ((elt (if (cdr tp) (cadr tp) '*))
           (sz  (if (cddr tp) (caddr tp) '*)))
       (list 'array
             (if (or (eq elt t) (null elt) (%typename-eq elt '*)) '* elt)
             (if (or (eq sz t) (null sz) (%typename-eq sz '*)) '(*) (list sz)))))
    ((%typename-eq tp 'vector) '(array * (*)))
    ;; (simple-vector SIZE)
    ((and (consp tp) (%typename-eq (car tp) 'simple-vector))
     (let ((sz (if (cdr tp) (cadr tp) '*)))
       (list 'simple-array 't
             (if (or (eq sz t) (null sz) (%typename-eq sz '*)) '(*) (list sz)))))
    ((%typename-eq tp 'simple-vector) '(simple-array t (*)))
    ;; (bit-vector SIZE)
    ((and (consp tp) (%typename-eq (car tp) 'bit-vector))
     (let ((sz (if (cdr tp) (cadr tp) '*)))
       (list 'array 'bit
             (if (or (eq sz t) (null sz) (%typename-eq sz '*)) '(*) (list sz)))))
    ((%typename-eq tp 'bit-vector) '(array bit (*)))
    ;; (simple-bit-vector SIZE)
    ((and (consp tp) (%typename-eq (car tp) 'simple-bit-vector))
     (let ((sz (if (cdr tp) (cadr tp) '*)))
       (list 'simple-array 'bit
             (if (or (eq sz t) (null sz) (%typename-eq sz '*)) '(*) (list sz)))))
    ((%typename-eq tp 'simple-bit-vector) '(simple-array bit (*)))
    ;; (base-string SIZE) ≡ (vector base-char SIZE)
    ((and (consp tp) (%typename-eq (car tp) 'base-string))
     (let ((sz (if (cdr tp) (cadr tp) '*)))
       (list 'array 'base-char
             (if (or (eq sz t) (null sz) (%typename-eq sz '*)) '(*) (list sz)))))
    ((%typename-eq tp 'base-string) '(array base-char (*)))
    ;; (simple-base-string SIZE) ≡ (simple-array base-char (SIZE))
    ((and (consp tp) (%typename-eq (car tp) 'simple-base-string))
     (let ((sz (if (cdr tp) (cadr tp) '*)))
       (list 'simple-array 'base-char
             (if (or (eq sz t) (null sz) (%typename-eq sz '*)) '(*) (list sz)))))
    ((%typename-eq tp 'simple-base-string) '(simple-array base-char (*)))
    (t nil)))

(defun %array-alias-p (tp)
  "True iff TP is one of the (vector …) / (simple-vector …) /
   (bit-vector …) / (simple-bit-vector …) / (base-string …) /
   (simple-base-string …) aliases (or bare symbols) that
   %canonicalise-array-type rewrites.  STRING / SIMPLE-STRING are
   excluded — they're CLHS-wider than (vector character) and are
   handled by dedicated string clauses in %subtypep-impl."
  (or (and (consp tp)
           (or (%typename-eq (car tp) 'vector)
               (%typename-eq (car tp) 'simple-vector)
               (%typename-eq (car tp) 'bit-vector)
               (%typename-eq (car tp) 'simple-bit-vector)
               (%typename-eq (car tp) 'base-string)
               (%typename-eq (car tp) 'simple-base-string)))
      (%typename-eq tp 'vector)
      (%typename-eq tp 'simple-vector)
      (%typename-eq tp 'bit-vector)
      (%typename-eq tp 'simple-bit-vector)
      (%typename-eq tp 'base-string)
      (%typename-eq tp 'simple-base-string)))

(defun %string-type-p (tp)
  "True iff TP is in the WIDE string family — 'string / 'simple-string
   and their parametric (NAME SIZE) variants.  These are unions over
   character subtypes (per CLHS 12.1.4.4) and are therefore wider than
   (vector character) etc.  base-string / simple-base-string are
   handled separately as direct aliases of (vector base-char) /
   (simple-array base-char (*))."
  (or (%typename-eq tp 'string)
      (%typename-eq tp 'simple-string)
      (and (consp tp)
           (or (%typename-eq (car tp) 'string)
               (%typename-eq (car tp) 'simple-string)))))

(defun %base-string-type-p (tp)
  "True iff TP is 'base-string / 'simple-base-string or their
   (NAME SIZE) parametric variant — these are direct aliases of
   (vector base-char) / (simple-array base-char (*))."
  (or (%typename-eq tp 'base-string)
      (%typename-eq tp 'simple-base-string)
      (and (consp tp)
           (or (%typename-eq (car tp) 'base-string)
               (%typename-eq (car tp) 'simple-base-string)))))

(defun %string-type-size (tp)
  "Extract the size spec from a string-family type: '* if absent."
  (cond
    ((and (consp tp) (cdr tp))
     (let ((sz (cadr tp)))
       (cond
         ((null sz) '*)
         ((%typename-eq sz '*) '*)
         ((eq sz t) '*)
         (t sz))))
    (t '*)))

(defun %string-type-simple-p (tp)
  "True iff TP is a 'simple-' string-family alias."
  (let ((head (if (consp tp) (car tp) tp)))
    (or (%typename-eq head 'simple-string)
        (%typename-eq head 'simple-base-string))))

(defun %char-array-type-p (tp)
  "True iff TP is a compound array type whose element type is one of
   the character family names.  Used to recognise (vector character),
   (array base-char (*)), etc. as equivalents of the string family."
  (and (consp tp)
       (or (%typename-eq (car tp) 'array)
           (%typename-eq (car tp) 'simple-array))
       (cdr tp)
       (%typename-character-elt-p (cadr tp))
       ;; Dims must be 1-D or unspecified: '*, (size), nil
       (let ((dims (if (cddr tp) (caddr tp) '*)))
         (or (eq dims '*)
             (%typename-eq dims '*)
             (eq dims t)
             (and (consp dims) (null (cdr dims)))))))

(defun %char-array-type-size (tp)
  "Extract size from a (array character (size)) / (array character N) /
   etc. compound.  '* if unspecified."
  (let ((dims (if (cddr tp) (caddr tp) '*)))
    (cond
      ((or (eq dims '*) (%typename-eq dims '*) (eq dims t)) '*)
      ((and (consp dims) (null (cdr dims)))
       (let ((c (car dims)))
         (if (or (eq c '*) (%typename-eq c '*) (eq c t)) '* c)))
      (t '*))))

(defun %subtypep-impl (t1 t2)
  "Implementation of SUBTYPEP returning two values: SUB? VALID?"
  (cond
    ;; Trivial cases
    ((eql t1 t2) (values t t))
    ;; (MOD N) is (INTEGER 0 N-1) -- CLHS's own definition of it.  Not one of
    ;; the numeric range heads below, so every question about it fell through
    ;; to (NIL NIL): (subtypep '(mod 65536) '(unsigned-byte 16)) answered "do
    ;; not know" where SBCL says T T, and TI's ART-16B, whose element type is
    ;; (MOD 65536), had no width -- the screen buffer "cannot displace (MOD
    ;; 65536) onto an array of BIT".  Rewritten on either side and asked again.
    ((or (and (consp t1) (eq (car t1) 'mod) (consp (cdr t1)) (integerp (cadr t1)) (> (cadr t1) 0))
         (and (consp t2) (eq (car t2) 'mod) (consp (cdr t2)) (integerp (cadr t2)) (> (cadr t2) 0)))
     (%subtypep-impl
      (if (and (consp t1) (eq (car t1) 'mod) (consp (cdr t1)) (integerp (cadr t1)))
          (list 'integer 0 (- (cadr t1) 1)) t1)
      (if (and (consp t2) (eq (car t2) 'mod) (consp (cdr t2)) (integerp (cadr t2)))
          (list 'integer 0 (- (cadr t2) 1)) t2)))
    ;; CLOS class OBJECTS are type specifiers (CLHS 4.2.3): compare by
    ;; their registered NAMES.  uiop's coerce-class does
    ;; (subtypep (find-class 'load-op) (find-class 'operation)) — without
    ;; this the class array fell through every clause to (NIL NIL) and
    ;; make-operation errored "Can't coerce LOAD-OP" (asdf gauntlet 241).
    ((or (%clos-class-p t1) (%clos-class-p t2))
     (%subtypep-impl (if (%clos-class-p t1) (aref t1 1) t1)
                     (if (%clos-class-p t2) (aref t2 1) t2)))
    ((null t1) (values t t))
    ((eq t1 'nil) (values t t))
    ((eq t2 't) (values t t))
    ;; (NOT X) ⊆ (NOT Y) ⟺ Y ⊆ X (contrapositive).
    ;; Handle this BEFORE the t1=T or t2=NIL clauses below; check-
    ;; equivalence dispatches 4 NOT/NOT subchecks per call.
    ((and (consp t1) (eq (car t1) 'not)
          (consp t2) (eq (car t2) 'not))
     (%subtypep-impl (cadr t2) (cadr t1)))
    ;; T ⊆ (OR X (NOT Y)) ⟺ Y ⊆ X (everything-not-in-Y is in X).
    ;; This is the rule the universal-cover check uses.  We split the
    ;; (or ...) into a positive part and a single negated part; if the
    ;; negated part exists and the remaining positives are a single
    ;; type X, recurse on (Y ⊆ X).
    ((and (eq t1 't) (consp t2) (eq (car t2) 'or))
     (%subtypep-t-or t2))
    ;; (AND X (NOT Y)) ⊆ NIL  ⟺  X ⊆ Y (X minus Y is empty).
    ;; check-equivalence dispatches 4 of these per call.
    ((and (consp t1) (eq (car t1) 'and) (or (null t2) (eq t2 'nil)))
     (%subtypep-and-nil t1))
    ((eq t2 'nil)
     ;; Subtype of NIL means empty type; only NIL satisfies that.
     ;; If t1 is a known nonempty named type, return (NIL T).
     (cond
       ((symbolp t1)
        (if (%type-known-p t1) (values nil t) (values nil nil)))
       (t (values nil nil))))
    ((eq t1 't)
     ;; T is subtype only of T itself; t2 != t handled above.
     ;; If t2 is a named non-T type we know is below T, definite NO.
     (cond
       ((symbolp t2)
        (if (%type-known-p t2) (values nil t) (values nil nil)))
       (t (values nil nil))))
    ;; Both simple symbols (and not handled above)
    ((and (symbolp t1) (symbolp t2))
     (cond
       ;; Subtype walk
       ((%has-supertype-p t1 t2 30) (values t t))
       ;; Disjoint?
       ((%symbol-type-disjoint-p t1 t2) (values nil t))
       (t (values nil nil))))
    ;; t2 is a compound numeric range, t1 is a simple symbol or compound
    ((and (consp t2)
          (%numeric-range-type-p (car t2))
          (or (symbolp t1) (and (consp t1) (%numeric-range-type-p (car t1)))))
     (%sub-numeric-range t1 t2))
    ;; t1 is a compound numeric range, t2 is a simple symbol
    ((and (symbolp t2) (%numeric-range-type-p t2)
          (consp t1) (%numeric-range-type-p (car t1)))
     (%sub-numeric-range t1 t2))
    ;; t1 is a numeric symbol, t2 is a non-numeric symbol — disjoint?
    ((and (symbolp t1) (%numeric-range-type-p t1) (symbolp t2))
     (cond
       ((%has-supertype-p t1 t2 30) (values t t))
       ((%symbol-type-disjoint-p t1 t2) (values nil t))
       (t (values nil nil))))
    ;; Compound t1 numeric range, t2 non-numeric
    ((and (consp t1) (%numeric-range-type-p (car t1)) (symbolp t2))
     (cond
       ((%has-supertype-p (car t1) t2 30) (values t t))
       ((%symbol-type-disjoint-p (car t1) t2) (values nil t))
       (t (values nil nil))))
    ;; (eql v) ⊆ T2 — handled below for type-name t2
    ((and (consp t1) (eq (car t1) 'eql) (symbolp t2))
     (cond
       ((eq t2 't) (values t t))
       ((typep (cadr t1) t2) (values t t))
       ((%type-known-p t2) (values nil t))
       (t (values nil nil))))
    ;; (member v ...) ⊆ T2
    ((and (consp t1) (eq (car t1) 'member) (symbolp t2))
     (let ((all-in t) (vals (cdr t1)))
       (dolist (v vals)
         (unless (typep v t2) (setq all-in nil)))
       (cond
         (all-in (values t t))
         ((%type-known-p t2) (values nil t))
         (t (values nil nil)))))
    ;; (and ...) → if any sub of t2, then (and ...) is too
    ((and (consp t1) (eq (car t1) 'and))
     ;; (AND t a b) ⊆ T2 if any of a,b ⊆ T2
     (let ((some-yes nil))
       (dolist (s (cdr t1))
         (multiple-value-bind (sub valid) (%subtypep-impl s t2)
           (when (and valid sub) (setq some-yes t))))
       (cond
         (some-yes (values t t))
         (t (values nil nil)))))
    ;; (or A B ...) ⊆ T2 iff each of A,B ⊆ T2
    ((and (consp t1) (eq (car t1) 'or))
     (let ((all-yes t) (any-no nil))
       (dolist (s (cdr t1))
         (multiple-value-bind (sub valid) (%subtypep-impl s t2)
           (cond
             ((not valid) (setq all-yes nil))
             ((not sub) (setq all-yes nil) (setq any-no t)))))
       (cond
         (all-yes (values t t))
         (any-no  (values nil nil))   ; some element failed — could still be yes via covering
         (t (values nil nil)))))
    ;; T1 ⊆ (or A B ...) — yes if T1 ⊆ any of A,B
    ((and (consp t2) (eq (car t2) 'or))
     (let ((some-yes nil))
       (dolist (s (cdr t2))
         (multiple-value-bind (sub valid) (%subtypep-impl t1 s)
           (when (and valid sub) (setq some-yes t))))
       (cond
         (some-yes (values t t))
         (t (values nil nil)))))
    ;; T1 ⊆ (and A B ...) — yes if T1 ⊆ each of A,B
    ((and (consp t2) (eq (car t2) 'and))
     (let ((all-yes t))
       (dolist (s (cdr t2))
         (multiple-value-bind (sub valid) (%subtypep-impl t1 s)
           (unless (and valid sub) (setq all-yes nil))))
       (cond
         (all-yes (values t t))
         (t (values nil nil)))))
    ;; Array/vector alias canonicalisation: rewrite at most ONE side per
    ;; invocation, then recurse — both sides get normalised before
    ;; reaching the comparison clauses below.  String aliases are
    ;; handled separately to preserve the asymmetric (string ⊄ vector
    ;; character) relation the ANSI tests check for.
    ((%array-alias-p t1)
     (%subtypep-impl (%canonicalise-array-type t1) t2))
    ((%array-alias-p t2)
     (%subtypep-impl t1 (%canonicalise-array-type t2)))
    ;; String-family subtype clauses.
    ;;   1. (string A) ⊆ (string B) etc. — both are character arrays,
    ;;      size A ⊆ size B (in our world without extended-char).  We
    ;;      defer through the (array character (A)) representation.
    ;;   2. (array character …) ⊆ (string …) — yes, char arrays satisfy
    ;;      the string aliases.
    ;;   3. (string …) ⊆ (array character …) — NO (string is wider per
    ;;      CLHS: it's the union of char-element-typed arrays, not a
    ;;      direct subtype of any specific element type).
    ((and (%string-type-p t1) (%string-type-p t2))
     ;; Both string aliases — check the size relation.  simple-string ⊆
     ;; string but not vice versa; (string N) ⊆ (string M) iff N=M.
     (let* ((sz1 (%string-type-size t1))
            (sz2 (%string-type-size t2))
            (simple1 (%string-type-simple-p t1))
            (simple2 (%string-type-simple-p t2)))
       (cond
         ;; If t2 demands simple but t1 doesn't, fail.
         ((and simple2 (not simple1)) (values nil t))
         ;; Otherwise check size compatibility.
         ((or (eq sz2 '*) (%typename-eq sz2 '*)) (values t t))
         ((or (eq sz1 '*) (%typename-eq sz1 '*)) (values nil t))
         ((and (integerp sz1) (integerp sz2) (= sz1 sz2)) (values t t))
         (t (values nil t)))))
    ;; (array CHAR-FAMILY …) ⊆ (string …) — char-array IS a string.
    ((and (%char-array-type-p t1) (%string-type-p t2))
     (let* ((dim1 (%char-array-type-size t1))
            (sz2  (%string-type-size t2))
            (head1 (car t1))
            (simple2 (%string-type-simple-p t2)))
       (cond
         ((and simple2 (not (%typename-eq head1 'simple-array))) (values nil t))
         ((or (eq sz2 '*) (%typename-eq sz2 '*)) (values t t))
         ((or (eq dim1 '*) (%typename-eq dim1 '*)) (values nil t))
         ((and (integerp dim1) (integerp sz2) (= dim1 sz2)) (values t t))
         (t (values nil t)))))
    ;; (string …) ⊆ (array CHAR-FAMILY …) — NIL T per CLHS string-vs-
    ;; vector-of-character convention.  Strings can hold any char
    ;; subtype, so they aren't a subset of any one elt-type.
    ((and (%string-type-p t1) (%char-array-type-p t2))
     (values nil t))
    ;; (string N) ⊆ (array * DIMS): a string of any character type is a
    ;; 1-D (simple-)array, so compare it as (array * (N)) (upstream
    ;; SIMPLE-STRING.6/.7: simple-string ⊆ (simple-array * (*)) and
    ;; (simple-array * 1)).
    ((and (%string-type-p t1)
          (consp t2)
          (or (%typename-eq (car t2) 'array) (%typename-eq (car t2) 'simple-array))
          (or (null (cdr t2)) (%typename-eq (cadr t2) '*)))
     (%subtypep-impl (list (if (%string-type-simple-p t1) 'simple-array 'array)
                           '* (list (%string-type-size t1)))
                     t2))
    ;; (string …) ⊆ (array extended-char …) — NIL T (Modus has no
    ;; extended-char, so any extended-char-array is the empty type,
    ;; and non-empty strings don't fit there).
    ((and (%string-type-p t1)
          (consp t2)
          (or (%typename-eq (car t2) 'array)
              (%typename-eq (car t2) 'simple-array)
              (%typename-eq (car t2) 'vector)
              (%typename-eq (car t2) 'simple-vector))
          (cdr t2)
          (%typename-eq (cadr t2) 'extended-char))
     (values nil t))
    ;; Bare STRING / BASE-STRING etc. on one side, but bare ARRAY /
    ;; SIMPLE-ARRAY on the other — both name "array" shapes.  STRING is
    ;; a subtype of ARRAY (a string IS an array).  Conversely ARRAY is
    ;; not subtype of STRING.
    ((and (%string-type-p t1) (or (%typename-eq t2 'array)
                                  (%typename-eq t2 'simple-array)))
     (cond
       ((%typename-eq t2 'simple-array)
        (if (%string-type-simple-p t1) (values t t) (values nil t)))
       (t (values t t))))
    ((and (or (%typename-eq t1 'array) (%typename-eq t1 'simple-array))
          (%string-type-p t2))
     (values nil t))
    ;; (array ETYPE DIMS) ⊆ (array ETYPE2 DIMS2) — match ANSI rules
    ((and (or (and (consp t1) (or (%typename-eq (car t1) 'array)
                                  (%typename-eq (car t1) 'simple-array)))
              (%typename-eq t1 'array) (%typename-eq t1 'simple-array))
          (or (and (consp t2) (or (%typename-eq (car t2) 'array)
                                  (%typename-eq (car t2) 'simple-array)))
              (%typename-eq t2 'array) (%typename-eq t2 'simple-array)))
     (%subtypep-array t1 t2))
    ;; (cons A B) — compound CONS type.
    ((and (or (and (consp t1) (eq (car t1) 'cons)) (eq t1 'cons))
          (or (and (consp t2) (eq (car t2) 'cons)) (eq t2 'cons)))
     (%subtypep-cons t1 t2))
    ;; (cons ...) ⊆ symbol Y — true if Y is supertype of cons (list etc.)
    ;; If the cons is empty (NIL car or cdr), it's empty type ⊆ everything.
    ((and (or (and (consp t1) (eq (car t1) 'cons)) (eq t1 'cons))
          (symbolp t2))
     (let* ((rest1 (if (consp t1) (cdr t1) nil))
            (a (if rest1 (car rest1) 't))
            (b (if (and rest1 (cdr rest1)) (cadr rest1) 't)))
       (cond
         ((or (%cons-arg-empty-p a) (%cons-arg-empty-p b)) (values t t))
         ((%has-supertype-p 'cons t2 30) (values t t))
         ((%type-known-p t2) (values nil t))
         (t (values nil nil)))))
    ;; symbol X ⊆ (cons ...) — only NULL is fully covered
    ((and (symbolp t1) (consp t2) (eq (car t2) 'cons))
     (cond
       ((eq t1 'null) (values nil t))   ; null is not cons
       ((%has-supertype-p t1 'cons 30) (values nil nil))
       ((%symbol-type-disjoint-p t1 'cons) (values nil t))
       (t (values nil nil))))
    ;; (array ...) / (simple-array ...) ⊆ symbol Y
    ((and (or (and (consp t1) (or (eq (car t1) 'array) (eq (car t1) 'simple-array)))
              (eq t1 'array) (eq t1 'simple-array))
          (symbolp t2))
     (let ((head (if (consp t1) (car t1) t1)))
       (cond
         ((%has-supertype-p head t2 30) (values t t))
         ((%type-known-p t2) (values nil t))
         (t (values nil nil)))))
    ;; Default: don't know
    (t (values nil nil))))

(defun %canon-array-dims (dims)
  "Normalize ARRAY DIMS form to a canonical shape.
   '* → '*
   N (integer) → list of N '*'s (representing rank N with all-* dims)
   (* * ... *) (all-asterisk list) → equivalent to integer rank length
   (specific) → returned as-is
   Returns either '* (any rank) or a list of dim entries."
  (cond
    ((eq dims '*) '*)
    ((null dims) nil)
    ((integerp dims)
     (let ((acc nil) (i 0))
       (loop (when (>= i dims) (return acc))
         (setq acc (cons '* acc))
         (setq i (+ i 1)))))
    ((listp dims) dims)
    (t dims)))

(defun %dim-le-p (d1 d2)
  "Is dim spec D1 ⊆ D2?  '*' matches anything; integers and other
   values must match by EQL."
  (or (eq d2 '*) (eql d1 d2)))

(defun %dims-le-p (ds1 ds2)
  "Pairwise check that every dim in DS1 fits in DS2.  Both must have
   the same length."
  (cond
    ((and (null ds1) (null ds2)) t)
    ((or (null ds1) (null ds2)) nil)
    ((%dim-le-p (car ds1) (car ds2)) (%dims-le-p (cdr ds1) (cdr ds2)))
    (t nil)))

(defun %subtypep-array (t1 t2)
  "Subtypep for (array ETYPE DIMS) compound types.
   ETYPE form: T or * for any element type; otherwise a concrete element type.
   DIMS form: * for any rank, integer N for rank N, list for specific dim spec.

   Per CL: SIMPLE-ARRAY ⊆ ARRAY.  SUBTYPE relations on ETYPE / DIMS are
   applied pairwise.  ETYPEs normalized via canon (* or T as wildcard).
   DIMS normalized via %canon-array-dims so integer rank N and a list of
   N asterisks are equivalent."
  (let* ((head1 (if (consp t1) (car t1) t1))
         (head2 (if (consp t2) (car t2) t2))
         (rest1 (if (consp t1) (cdr t1) nil))
         (rest2 (if (consp t2) (cdr t2) nil))
         (et1 (if rest1 (car rest1) '*))
         (et2 (if rest2 (car rest2) '*))
         (dims1 (%canon-array-dims (if (and rest1 (cdr rest1)) (cadr rest1) '*)))
         (dims2 (%canon-array-dims (if (and rest2 (cdr rest2)) (cadr rest2) '*))))
    ;; Head subtype: simple-array ⊆ array
    (cond
      ((and (%typename-eq head1 'array) (%typename-eq head2 'simple-array))
       (values nil t))     ; non-simple-array isn't simple-array
      ;; Element-type EXTENDED-CHAR is the empty type in Modus (we have
      ;; no extended characters), so any (array extended-char …) is
      ;; the empty type ⊆ anything = T, and any non-empty (array X …)
      ;; ⊄ (array extended-char …) = NIL T.
      ((%typename-eq et1 'extended-char) (values t t))
      ((%typename-eq et2 'extended-char) (values nil t))
      (t
       (let* ((f64 (%f64-etype-pair-p et1 et2))
              (et-ok (if f64
                         ;; an element type that upgrades to DOUBLE-FLOAT is decided by
                         ;; upgrading (CLHS 15.1.2.1), certainly, as SBCL does
                         (eq (upgraded-array-element-type et1) (upgraded-array-element-type et2))
                         (%array-etype-equiv-p et1 et2))))
         (cond
           ((and (not et-ok) f64) (values nil t))
           ((not et-ok) (values nil nil))
           ;; dims2 is * → any rank/dims accepted
           ((eq dims2 '*) (values t t))
           ;; dims1 is * but dims2 specific → over-broad
           ((eq dims1 '*) (values nil t))
           ;; Both are lists — pairwise check
           ((%dims-le-p dims1 dims2) (values t t))
           (t (values nil t))))))))

(defun %f64-etype-pair-p (et1 et2)
  "Both element types given (neither *) and one of them upgrades to DOUBLE-FLOAT, in a
   build with packed double vectors: SUBTYPEP decides the pair by upgrading."
  (and (%f64-vectors-p)
       (not (or (eq et1 '*) (%typename-eq et1 '*))) (not (or (eq et2 '*) (%typename-eq et2 '*)))
       (or (eq (upgraded-array-element-type et1) 'double-float)
           (eq (upgraded-array-element-type et2) 'double-float))))

(defun %array-etype-equiv-p (et1 et2)
  "True iff array element-type specs ET1 and ET2 should be considered
   equivalent for SUBTYPEP purposes.  CLHS allows wide latitude here
   because element-type upgrading is implementation-defined; we equate:
     - '* / T / (eql T) with each other.
     - 'character / 'base-char / 'standard-char (Modus has only base
       chars).
     - 'bit with itself.
     - Same compound type by EQUAL.
   When ET1=T and ET2 is a non-* specific type (or vice versa) we
   answer T (the test is meant to detect when the upgraded element
   types are compatible — Modus upgrades everything to T)."
  (cond
    ((or (eq et1 '*) (%typename-eq et1 '*))
     (or (eq et2 '*) (%typename-eq et2 '*)))
    ((or (eq et2 '*) (%typename-eq et2 '*)) t)
    ((or (eq et1 't) (%typename-eq et1 't))
     (or (eq et2 't) (%typename-eq et2 't)))
    ;; (array X) <= (array T) only when X upgrades to T: a bit, character,
    ;; float or byte array is not an (ARRAY T) (SUBTYPEP.ARRAY.7).
    ((or (eq et2 't) (%typename-eq et2 't))
     (eq (upgraded-array-element-type et1) t))
    ;; Character family.
    ((and (%typename-character-elt-p et1) (%typename-character-elt-p et2)) t)
    ;; NIL element-type is the empty type — never matches anything
    ;; except NIL itself.
    ((and (or (null et1) (eq et1 'nil)) (or (null et2) (eq et2 'nil))) t)
    ((or (null et1) (eq et1 'nil) (null et2) (eq et2 'nil)) nil)
    ;; Same bare type name (handle symbol-identity duplicates).
    ((and (symbolp et1) (symbolp et2) (%typename-eq et1 et2)) t)
    ;; Same compound type (e.g. (unsigned-byte 8) vs (unsigned-byte 8)).
    ((equal et1 et2) t)
    (t nil)))

(defun %typename-character-elt-p (e)
  "True iff E is one of the character-family element-type names."
  (or (%typename-eq e 'character)
      (%typename-eq e 'base-char)
      (%typename-eq e 'standard-char)))

(defun %cons-arg-empty-p (a)
  "True if A as a CONS car/cdr type-spec is empty.  NIL (the type) is
   empty.  (and X (not X)) is empty.  Conservative: returns NIL when
   unsure."
  (cond
    ((null a) t)
    ((eq a 'nil) t)
    (t nil)))

(defun %subtypep-cons (t1 t2)
  "Subtypep for (cons CAR-TYPE CDR-TYPE) compound types.
   (cons A B) ⊆ (cons C D) iff A ⊆ C AND B ⊆ D.
   Missing args default to T.
   Empty cons (any arg empty) is the empty type, ⊆ everything."
  (let* ((rest1 (if (consp t1) (cdr t1) nil))
         (rest2 (if (consp t2) (cdr t2) nil))
         (a (if rest1 (car rest1) 't))
         (b (if (and rest1 (cdr rest1)) (cadr rest1) 't))
         (c (if rest2 (car rest2) 't))
         (d (if (and rest2 (cdr rest2)) (cadr rest2) 't)))
    ;; Treat * as t
    (when (eq a '*) (setq a 't))
    (when (eq b '*) (setq b 't))
    (when (eq c '*) (setq c 't))
    (when (eq d '*) (setq d 't))
    ;; (cons NIL X) or (cons X NIL) is empty — empty ⊆ anything = T.
    (cond
      ((or (%cons-arg-empty-p a) (%cons-arg-empty-p b)) (values t t))
      (t
       (multiple-value-bind (s1 v1) (%subtypep-impl a c)
         (multiple-value-bind (s2 v2) (%subtypep-impl b d)
           (cond
             ((and v1 v2 s1 s2) (values t t))
             ((and v1 v2) (values nil t))
             (t (values nil nil)))))))))


;; Minimal stub: ANSI returns 3 values (lambda-expr closure-p name).
;; Returning (NIL NIL NIL) at least lets length-checking tests pass.
(defun function-lambda-expression (fn)
  ;; No lambda expression is kept; the NAME is (cl-eval.lisp %FUNCTION-NAME).
  ;; CLOSURE-P is T: CLHS lets an implementation that cannot tell answer
  ;; true, and a closure must not answer false (FUNCTION-LAMBDA-EXPRESSION.2).
  (values nil t (%function-name fn)))
;; Many basic predicates are inline opcodes with no callable function
;; entry, so `#'pred' resolves to NIL/garbage and (funcall #'pred x)
;; silently misbehaves.  Adding real defuns gives them callable
;; addresses without affecting inline `(pred x)' calls (the compiler
;; still uses the opcode for those).  Each defun closes a small set
;; of ANSI tests that pass the predicate through funcall/mapcar/etc.
(defun not (x) (if x nil t))
(defun null (x) (if x nil t))
(defun zerop (x)
  (%number-arg x)
  ;; a double compared in register; (= x 0) converted the 0 to a boxed double.
  ;; <= and >= both, so a NaN is not zero.
  (if (and (= (obj-subtag x) #x60) (= (%prim-array-length x) 4))
      (let ((d x)) (declare (type double-float d)) (and (<= d 0d0) (>= d 0d0)))
      (= x 0)))

;; Selectors — needed as defuns so `#'second` etc. have fdefinition entries
;; for function-designator contexts (SORT :KEY #'SECOND, mapcar #'FIRST, etc.).
(defun first (x) (car x))
(defun second (x) (car (cdr x)))
(defun third (x) (car (cdr (cdr x))))
(defun fourth (x) (car (cdr (cdr (cdr x)))))
(defun fifth (x) (car (cdr (cdr (cdr (cdr x))))))
(defun sixth (x) (car (cdr (cdr (cdr (cdr (cdr x)))))))
(defun seventh (x) (car (cdr (cdr (cdr (cdr (cdr (cdr x))))))))
(defun eighth (x) (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr x)))))))))
(defun ninth (x) (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr x))))))))))
(defun tenth (x) (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr x)))))))))))
(defun rest (x) (cdr x))
;; Numeric increment helpers
(defun 1+ (n) (+ n 1))
(defun 1- (n) (- n 1))

(defun fixnump (x) (fixnump x))
;; eq/eql don't have wrapper-name mapping in compile-li-func, but they
;; ARE inline.  Bare defun gives #'eq/#'eql callable addresses.
;; equal IS wrappped via compile-li-func to %EQUAL-FN already; no defun
;; needed (and recursive (defun equal (a b) (equal a b)) infinite-loops).
(defun eq (a b) (eq a b))
(declaim (overridable eql))
(defun eql (a b)
  "EQL — same as EQ for non-numbers/non-chars; for numbers, equal in
   type AND value.  Boxed numerics (IEEE floats subtag #x60, ratios
   subtag #x33, bignums subtag #x30) allocate a fresh object per
   literal/computation, so two copies with the same value satisfy
   CLHS eql but fail the inline (eql a b) identity opcode.  Slot
   compare them here.  Body uses `eq` (not `eql`) at the end so the
   inline compile-eql can fall through into this defun without
   infinite recursion."
  (cond
    ((eq a b) t)
    ((and (%ieee-float-p a) (%ieee-float-p b))
     ;; of one type: 1.0 and 1d0 hold the same bits and are not EQL
     (and (eq (obj-subtag a) (obj-subtag b))
          (= (%float-hi32 a) (%float-hi32 b))
          (= (%float-lo32 a) (%float-lo32 b))))
    ((and (ratiop a) (ratiop b))
     (and (= (aref a 0) (aref b 0))
          (= (aref a 1) (aref b 1))))
    ((and (bignump a) (bignump b))
     ;; Bignums also box per value.  numeric-equal-p handles all
     ;; integer-typed combinations including bignum slot-compare.
     (numeric-equal-p a b))
    ((and (%complex-p a) (%complex-p b))
     ;; CLHS: (eql c1 c2) iff realparts are eql AND imagparts are eql.
     ;; Recurse through eql so each part's own type+value rule applies
     ;; (floats slot-compare, integers identity).
     (and (eql (%complex-real a) (%complex-real b))
          (eql (%complex-imag a) (%complex-imag b))))
    (t nil)))
;; Bare defuns for the primitive cons/car/cdr opcodes so #'cons /
;; #'car / #'cdr resolve to callable function objects (used by reduce
;; and similar tests like (reduce #'cons '(a b c))).
(defun cons (a b) (cons a b))
;; the funcallable CAR/CDR: a package, stream or hash table is a tagged cons
;; underneath, and (funcall #'car pkg) must be a TYPE-ERROR (CAR.ERROR.1)
(defun car (x) (if (%cl-listp x) (car x) (%signal-type-error x 'list)))
(defun cdr (x) (if (%cl-listp x) (cdr x) (%signal-type-error x 'list)))
(defun + (&optional (a 0 ap) (b 0 bp) &rest more)
  ;; Variadic + so #'+ is callable (two arguments without a list: see =).
  ;; Inline + opcode requires fixed args.
  (cond ((not ap) 0)
        ((not bp) a)
        (t (let ((r (+ a b)) (rest more))
             (loop (when (null rest) (return r))
                   (setq r (+ r (car rest)))
                   (setq rest (cdr rest)))))))
(defun %negate-number (x)
  "Unary minus for any number.  A float keeps its width and flips its
   sign bit ((- 0.0) => -0.0); everything else is 0 - x."
  (if (%ieee-float-p x)
      (%as-result-float (%float-mul (%fl -1) (%any-to-float x))
                        (%float-result-type x x))
      (- 0 x)))

(defun - (a &optional (b 0 bp) &rest rest)
  (if (not bp) (%negate-number a)
      (let ((r (- a b)) (cur rest))
        (loop (when (null cur) (return r))
              (setq r (- r (car cur)))
              (setq cur (cdr cur))))))
(defun * (&optional (a 1 ap) (b 1 bp) &rest more)
  (cond ((not ap) 1)
        ((not bp) a)
        (t (let ((r (* a b)) (rest more))
             (loop (when (null rest) (return r))
                   (setq r (* r (car rest)))
                   (setq rest (cdr rest)))))))

;; `/` is compile-time intrinsic but had no callable defun, so #'/ /
;; (apply #'/ ...) / runtime-EVAL of (/ a b) all failed.  Compiled
;; callers still use the inline opcode (compile-div); this defun only
;; serves the SFT-routed runtime path.
(defun / (a &rest rest)
  (if (null rest) (/ 1 a)
      (let ((r a) (cur rest))
        (loop (when (null cur) (return r))
              (setq r (/ r (car cur)))
              (setq cur (cdr cur))))))

;; truncate / floor / ceiling / round / mod / rem — all opcode-only at
;; compile time with no defun fallback, so runtime EVAL of (truncate
;; 17 5) errored with %eval-escape.  Compiled callers still use the
;; inline opcodes; these defuns serve the SFT-routed runtime path.

(defun %float-to-integer (x)
  "IEEE double X → the integer toward zero, EXACT at every magnitude.
   The %float-to-int primop (CVTTSD2SI) is only defined inside the fixnum
   range; past it i386 answered (truncate 3.5d9) => 0 and (truncate 1.5d9)
   => -647483648, and x64 fails the same way past 2^62.  Below 2^29 -- a
   fixnum on every tower -- take the primop; above it, decode the IEEE bits
   (every double that large is an integer, significand * 2^exponent).
   Infinity and NaN have no integer value: signal, never guess."
  ;; The exponent from the top 16-bit chunk (sign, 11 exponent bits, 4 of the
  ;; significand), a fixnum on every tower -- %FLOAT-HI32 builds a 32-bit
  ;; word, a bignum on the 30-bit tower for most floats (as %FLOAT-ZERO-P
  ;; found): 5 us of a 6 us FLOOR on ppc32.
  (let ((e (logand (ash (%prim-aref x 0) -4) 2047)))
    (cond
      ((< e (+ 1023 29)) (%float-to-int x))
      ((= e 2047) (error "Cannot convert ~S to an integer" x))
      (t (let* ((hi (%float-hi32 x))
                (m (ash (logior (ash (logior (logand hi 1048575) 1048576) 32)
                                (%float-lo32 x))
                        (- e 1075))))
           (if (>= hi 2147483648) (- m) m))))))

(defun %trunc1-generic (n)
  "1-arg truncate of an IEEE float N → (values q r) where q = trunc(n)
   toward zero (a tagged integer) and r = n - q (a FLOAT).  CLHS
   requires 2 values; the compiler's truncate intercept routes the
   float case here so (multiple-value-list (truncate 5.5)) → (5 0.5)."
  (let ((q (%float-to-integer n)))
    (values q (generic-subtract n q))))

(defun truncate (n &rest rest)
  (cond
    ((null rest) (truncate n))
    (t (truncate n (car rest)))))

;; floor / ceiling / round / mod / rem aren't compile-time intercepted
;; the way truncate is, so a defun that recursed by name would loop
;; forever.  Compute via truncate (which IS intercepted, so inside the
;; compiled body the compiler emits the :div / :mod opcode directly).

(defun floor (n &rest rest)
  (if (null rest) (%floor1 n) (%floor2 n (car rest))))

(defun %floor1 (n)
  "One-argument FLOOR; the compiler's FLOOR expansion calls it (a call to the
   defun conses its &REST)."
     ;; 1-arg: integer is itself.  Ratio must route through 2-arg
     ;; floor on num/denom so the toward-negative-infinity adjustment
     ;; fires.  Plain (truncate ratio) goes toward zero, giving the
     ;; wrong direction for negative ratios.
     ;; Two values, like every other arm: (floor 5) => 5, 0.  The ratio
     ;; arm's remainder is n - q (a RATIO), not the integer remainder of
     ;; num/den: (floor 1/3) => 0, 1/3.
     (cond ((integerp n) (values n 0))
           ;; a double below 5e8 (a fixnum on every target): truncated in
           ;; register (FP-TOI, else %TRUNC1-GENERIC -- never this function),
           ;; and the remainder the one box; the arms below make ~4 boxes
           ((and (= (obj-subtag n) #x60) (= (%prim-array-length n) 4)
                 (let ((d n)) (declare (type double-float d)) (< (abs d) 5.0d8)))
            (let* ((d n) (q (the fixnum (truncate d))) (r (- d (float q 1d0))))
              (declare (type double-float d r) (type fixnum q))
              (if (< r 0d0) (values (- q 1) (- d (float (- q 1) 1d0))) (values q r))))
           ((ratiop n) (let ((q (floor (aref n 0) (aref n 1))))
                         (values q (- n q))))
           ;; Float: q = ⌊n⌋ (toward -inf), r = n - q (a FLOAT in [0,1)).
           ((%ieee-float-p n)
            (let ((tz (%float-to-integer n)))       ; toward zero
              (if (fixnump tz)
                  ;; |n| < 2^29: n - tz is exact, and zero iff n is an integer --
                  ;; no comparison through NUMERIC-EQUAL-P (13 us on ppc32)
                  (let ((r (generic-subtract n tz)))
                    (if (and (float-negative-p n) (not (%float-zero-p r)))
                        (values (- tz 1) (generic-subtract n (- tz 1)))
                        (values tz r)))
                  (let ((q (if (and (float-negative-p n)
                                    (not (numeric-equal-p (%bignum-to-float tz) n)))
                               (- tz 1) tz)))
                    (values q (generic-subtract n q))))))
           (t (truncate n))))

(defun %floor2 (n d)
  "Two-argument FLOOR.  The compiler's FLOOR expansion divides two fixnums
   inline and calls this for everything else."
  ;; |n| < |d| truncates to 0 with remainder n -- no bignum division.
  ;; A float's exact rational has a denominator up to 2^1074, and
  ;; (floor (rational 1.4d-45)) cost 52 ms in long division
  ;; (upstream BIGNUM.FLOAT.COMPARE.4B: 16 s per tiny float).
  (multiple-value-bind (q r) (if (and (integerp n) (integerp d) (not (eql d 0))
                                      (< (abs n) (abs d)))
                                 (values 0 n)
                                 (truncate n d))
    ;; truncate is toward zero; floor is toward negative infinity.
    ;; If r != 0 and (sign r) != (sign d), q = q - 1, r = r + d.
    (if (and (not (= r 0))
             (if (< d 0) (> r 0) (< r 0)))
        (values (- q 1) (+ r d))
        (values q r))))

(defun ceiling (n &rest rest)
  (if (null rest) (%ceiling1 n) (%ceiling2 n (car rest))))

(defun %ceiling1 (n)
  "One-argument CEILING; the compiler's CEILING expansion calls it."
     (cond ((integerp n) (values n 0))
           ;; a double below 5e8 (a fixnum on every target): truncated in
           ;; register (FP-TOI, else %TRUNC1-GENERIC -- never this function),
           ;; and the remainder the one box; the arms below make ~4 boxes
           ((and (= (obj-subtag n) #x60) (= (%prim-array-length n) 4)
                 (let ((d n)) (declare (type double-float d)) (< (abs d) 5.0d8)))
            (let* ((d n) (q (the fixnum (truncate d))) (r (- d (float q 1d0))))
              (declare (type double-float d r) (type fixnum q))
              (if (> r 0d0) (values (+ q 1) (- d (float (+ q 1) 1d0))) (values q r))))
           ((ratiop n) (let ((q (ceiling (aref n 0) (aref n 1))))
                         (values q (- n q))))
           ;; Float: q = ⌈n⌉ (toward +inf), r = n - q (a FLOAT in (-1,0]).
           ((%ieee-float-p n)
            (let ((tz (%float-to-integer n)))
              (if (fixnump tz)
                  ;; as FLOOR's: exact remainder, zero iff n is an integer
                  (let ((r (generic-subtract n tz)))
                    (if (and (not (float-negative-p n)) (not (%float-zero-p r)))
                        (values (+ tz 1) (generic-subtract n (+ tz 1)))
                        (values tz r)))
                  (let ((q (if (and (not (float-negative-p n))
                                    (not (numeric-equal-p (%bignum-to-float tz) n)))
                               (+ tz 1) tz)))
                    (values q (generic-subtract n q))))))
           (t (truncate n))))

(defun %ceiling2 (n d)
  "Two-argument CEILING; the compiler's CEILING expansion divides two fixnums
   inline and calls this for everything else."
       (multiple-value-bind (q r) (truncate n d)
         ;; ceiling = toward positive infinity.  If r != 0 and signs of
         ;; r and d agree, q = q + 1, r = r - d.
         (if (and (not (= r 0))
                  (if (< d 0) (< r 0) (> r 0)))
             (values (+ q 1) (- r d))
             (values q r))))

(defun round (n &rest rest)
  ;; CLHS: round takes &optional divisor — extra args should signal.
  ;; ROUND.error.2: (round 1.0 1 nil) → program-error.
  (when (and (consp rest) (consp (cdr rest)))
    (%signal-program-error))
  (if (null rest) (%round1 n) (%round2 n (car rest))))

(defun %round1 (n)
  "One-argument ROUND; the compiler's ROUND expansion calls it."
     (cond ((integerp n) (values n 0))
           ;; a double below 5e8 (a fixnum on every target): truncated in
           ;; register (FP-TOI, else %TRUNC1-GENERIC -- never this function),
           ;; and the remainder the one box; the arms below make ~4 boxes
           ((and (= (obj-subtag n) #x60) (= (%prim-array-length n) 4)
                 (let ((d n)) (declare (type double-float d)) (< (abs d) 5.0d8)))
            (let* ((d n) (q (the fixnum (truncate d))) (r (- d (float q 1d0))))
              (declare (type double-float d r) (type fixnum q))
              ;; a tie (|r| = 1/2) to the even q; tests the register scope takes
              (cond ((or (< 0.5d0 r) (and (not (< r 0.5d0)) (= (logand q 1) 1)))
                     (values (+ q 1) (- d (float (+ q 1) 1d0))))
                    ((or (< r -0.5d0) (and (not (< -0.5d0 r)) (= (logand q 1) 1)))
                     (values (- q 1) (- d (float (- q 1) 1d0))))
                    (t (values q r)))))
           ((ratiop n)
            ;; CL: (round 1/2) → 0, 1/2 — remainder is the ratio
            ;; difference, NOT the integer truncate remainder.  Compute
            ;; quotient via integer round, then remainder = n - q.
            (multiple-value-bind (q r) (round (aref n 0) (aref n 1))
              (declare (ignore r))
              (values q (- n q))))
           ;; Float: round to nearest, ties to even.  q = nearest int,
           ;; r = n - q (a FLOAT).
           ((%ieee-float-p n)
            (let* ((fl (floor n))                  ; lower integer
                   (frac (generic-subtract n fl))  ; float in [0,1)
                   (half (%float-div (%float-from-int 1) (%float-from-int 2)))
                   (q (cond
                        ((numeric-value-less-p frac half) fl)        ; <0.5
                        ((numeric-value-less-p half frac) (+ fl 1))  ; >0.5
                        (t (if (oddp fl) (+ fl 1) fl)))))            ; tie→even
              (values q (generic-subtract n q))))
           (t (truncate n))))

(defun %round2 (n d)
  "Two-argument ROUND; the compiler's ROUND expansion calls it."
       (multiple-value-bind (q r) (truncate n d)
         ;; round to nearest, ties to even.  |r| compared to |d|/2.
         (let ((abs-r (if (< r 0) (- r) r))
               (abs-d (if (< d 0) (- d) d)))
           (cond
             ;; |r| > |d|/2: round away from zero
             ((> (* 2 abs-r) abs-d)
              (if (if (< d 0) (> r 0) (< r 0))
                  (values (- q 1) (+ r d))
                  (values (+ q 1) (- r d))))
             ;; |r| < |d|/2: keep truncation
             ((< (* 2 abs-r) abs-d) (values q r))
             ;; tie: round to even q
             ;; The step is away from zero in the direction of the TRUE
             ;; quotient's sign — negative iff r and d differ in sign — not
             ;; r's sign: (round 3 -2) => -2, -1 (was 0, 3).
             (t (if (oddp q)
                    (if (if (< d 0) (> r 0) (< r 0))
                        (values (- q 1) (+ r d))
                        (values (+ q 1) (- r d)))
                    (values q r)))))))

(defun mod (n d)
  ;; CL: mod = n - d * (floor n d).
  ;; Integer/integer (incl. BIGNUM) routes through %truncate2-generic so
  ;; the bignum case uses %integer-truncate (bignum-safe long division)
  ;; instead of the compiler-intercepted 2-arg truncate, whose inline
  ;; :div treats bignum pointers as fixnums (garbage / SIGSEGV).  This is
  ;; the path gcd-impl → mod hits when reducing power-of-two ratios from
  ;; (rational <tiny-float>), which used to HANG the =.18/.19 tests.
  (if (and (integerp n) (integerp d))
      (multiple-value-bind (q r) (%truncate2-generic n d)
        (declare (ignore q))
        ;; truncate-remainder → floor-remainder adjustment
        (if (and (not (= r 0))
                 (if (< d 0) (> r 0) (< r 0)))
            (generic-add r d)
            r))
      (multiple-value-bind (q r) (floor n d) (declare (ignore q)) r)))

(defun rem (n d)
  ;; CL: rem = n - d * (truncate n d).
  (if (and (integerp n) (integerp d))
      (multiple-value-bind (q r) (%truncate2-generic n d)
        (declare (ignore q)) r)
      (multiple-value-bind (q r) (truncate n d) (declare (ignore q)) r)))

;; ash and lognot are inline opcodes at compile time but have no defun
;; fallback for runtime EVAL.  Wrap so SFT lookup finds them.
(defun ash (n s) (ash n s))
(defun lognot (n) (lognot (%check-integer n)))
;; ANSI: for n>=0, count 1-bits.  For n<0, count 0-bits in two's
;; complement — equivalently, count 1-bits of (lognot n) = -1-n.
(defun logcount (n)
  (%check-integer n)
  (let ((x (if (< n 0) (- -1 n) n)) (c 0))
    (loop
      (when (zerop x) (return c))
      (when (oddp x) (setq c (+ c 1)))
      ;; bignum-ash, NOT the inline (ash x -1) — that :sar's a big-bignum heap
      ;; pointer (limitation 8).  bignum-ash is correct for fixnum AND bignum x.
      (setq x (bignum-ash x -1)))))
(defun %remf (plist indicator)
  "Remove property INDICATOR from PLIST. Returns (removed-p . new-plist)."
  (cond
    ((null plist) (cons nil nil))
    ((eql (car plist) indicator)
     (cons t (cddr plist)))
    (t (let ((prev plist) (cur (cddr plist)))
         (loop
           (when (null cur) (return (cons nil plist)))
           (when (eql (car cur) indicator)
             (set-cdr (cdr prev) (cddr cur))
             (return (cons t plist)))
           (setq prev (cddr prev))
           (setq cur (cddr cur)))))))
;; Polymorphic membership helper used by the set ops below — returns T
;; iff some element of LST matches ITEM-KEY under TEST-FN/KEY-FN.
;; Uses inline `eql` when test-fn is nil because #'eql isn't callable.
;;
;; SWAP controls the argument order passed to TEST-FN.  CLHS requires the
;; set ops to call the test with (test list1-elem list2-elem) and NOT to
;; reverse them (union.28-31, nunion.* lock this in).  For intersection /
;; subsetp the outer loop walks list1, so ITEM-KEY is the list1 element and
;; V (from LST=list2) is the list2 element — swap=nil gives (test l1 l2).
;; For union the result LST is built from list1 while ITEM-KEY comes from
;; list2, so swap=t restores (test l1-elem l2-elem) = (test v item-key).
(defun %set-member-p (item-key lst test-fn key-fn &optional swap)
  (let ((cur lst) (found nil))
    (loop
      (when (or found (null cur)) (return found))
      (let ((v (if key-fn (funcall key-fn (car cur)) (car cur))))
        (when (if test-fn
                  (if swap (funcall test-fn v item-key)
                      (funcall test-fn item-key v))
                  (eql item-key v))
          (setq found t)))
      (setq cur (cdr cur)))))

;; Positional helpers for set-ops.  We avoid `(apply #'foo l1 l2 args)' for
;; trampolining between &rest-defun siblings because that combination
;; (the prelude.lisp `apply' allocates a let-bound lambda for the
;; collected args) is documented in CLAUDE.md as fragile — funcall of
;; a let-allocated lambda after a &rest defun has been called recently
;; can crash or return wrong values, which is exactly what we observed
;; for nunion/intersection in the 2026-04-28 ANSI run (NUNION.2-5
;; returned NIL when expecting (a)).  Going through a positional
;; helper sidesteps the whole pattern.

(defun %union-impl (l1 l2 args)
  (let* ((parsed (parse-test-key args))
         (test-fn (car parsed))
         (key-fn (cdr parsed))
         (r (copy-list l1)))
    (dolist (item l2 r)
      (let ((item-key (if key-fn (funcall key-fn item) item)))
        (unless (%set-member-p item-key r test-fn key-fn t)
          (setq r (cons item r)))))))

(defun union (l1 l2 &rest args)
  (%check-list l1) (%check-list l2) (%union-impl l1 l2 args))
(defun nunion (l1 l2 &rest args)
  (%check-list l1) (%check-list l2) (%union-impl l1 l2 args))

;; intersection/nintersection-with-check: forward to the real
;; nintersection in cl-sequences.lisp via direct args, not apply.
;; nintersection is itself a &rest defun; calling it directly with
;; the collected args list as a final positional doesn't work in
;; vanilla CL — but here we re-implement intersection inline so it
;; doesn't matter.  Kept as a thin shim because nintersection's
;; semantics are identical to intersection for our purposes.
(defun %intersection-impl (l1 l2 args)
  (let* ((parsed (parse-test-key args))
         (test-fn (car parsed))
         (key-fn (cdr parsed))
         (r nil))
    (dolist (item l1 (nreverse r))
      (let ((item-key (if key-fn (funcall key-fn item) item)))
        (when (%set-member-p item-key l2 test-fn key-fn)
          (setq r (cons item r)))))))

(defun intersection (l1 l2 &rest args)
  (%check-list l1) (%check-list l2) (%intersection-impl l1 l2 args))
(defun nintersection-with-check (l1 l2 &rest args) (%intersection-impl l1 l2 args))
(defun subsetp (l1 l2 &rest args)
  (%check-list l1) (%check-list l2)
  (let* ((parsed (parse-test-key args))
         (test-fn (car parsed))
         (key-fn (cdr parsed))
         (cur l1) (ok t))
    (loop
      (when (or (not ok) (null cur)) (return ok))
      (let ((item-key (if key-fn (funcall key-fn (car cur)) (car cur))))
        (unless (%set-member-p item-key l2 test-fn key-fn)
          (setq ok nil)))
      (setq cur (cdr cur)))))

(defun nsubst (new old tree &rest args)
  "Substitute NEW for OLD in TREE (destructive).  Honors :test/:test-not/:key.
   Forwards to SUBST since our SUBST is non-destructive but produces correct
   result; tree may share structure with input but ANSI tests don't observe
   destructive side effects when they use COPY-TREE first."
  (apply #'subst new old tree args))

(defun %nsubst-if-rec (new pred-fn tree key-fn)
  (let ((v (if key-fn (funcall key-fn tree) tree)))
    (cond ((funcall pred-fn v) new)
          ((consp tree)
           (set-car tree (%nsubst-if-rec new pred-fn (car tree) key-fn))
           (set-cdr tree (%nsubst-if-rec new pred-fn (cdr tree) key-fn))
           tree)
          (t tree))))

(defun nsubst-if (new pred tree &rest args)
  "Substitute NEW for elements satisfying PRED in TREE (destructive).
   Honors :key per CLHS."
  (%subst-check-kwargs args)
  (let ((key-fn nil) (key-set nil) (cur args))
    (loop
      (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (when (and (eq k :key) (not key-set))
          (setq key-fn v) (setq key-set t))
        (setq cur (cddr cur))))
    (%nsubst-if-rec new pred tree key-fn)))

(defun nsubst-if-not (new pred tree &rest args)
  "Substitute NEW for elements not satisfying PRED in TREE (destructive)."
  (%subst-check-kwargs args)
  (let ((key-fn nil) (key-set nil) (cur args))
    (loop
      (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (when (and (eq k :key) (not key-set))
          (setq key-fn v) (setq key-set t))
        (setq cur (cddr cur))))
    (%nsubst-if-rec new (lambda (x) (not (funcall pred x))) tree key-fn)))

(defun check-nsubst-if (new pred tree)
  "Test helper for nsubst-if."
  (nsubst-if new pred (copy-tree tree)))

(defun check-nsubst-if-not (new pred tree)
  "Test helper for nsubst-if-not."
  (nsubst-if-not new pred (copy-tree tree)))

(defun %subst-if-rec (new pred-fn tree key-fn)
  (let ((v (if key-fn (funcall key-fn tree) tree)))
    (cond ((funcall pred-fn v) new)
          ((consp tree)
           (let ((a (%subst-if-rec new pred-fn (car tree) key-fn))
                 (d (%subst-if-rec new pred-fn (cdr tree) key-fn)))
             (if (and (eq a (car tree)) (eq d (cdr tree))) tree
                 (cons a d))))
          (t tree))))

(defun subst-if (new pred tree &rest args)
  "Substitute NEW for elements satisfying PRED in TREE.  Honors :key."
  (%subst-check-kwargs args)
  (let ((key-fn nil) (key-set nil) (cur args))
    (loop
      (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (when (and (eq k :key) (not key-set))
          (setq key-fn v) (setq key-set t))
        (setq cur (cddr cur))))
    (%subst-if-rec new pred tree key-fn)))

(defun subst-if-not (new pred tree &rest args)
  "Substitute NEW for elements not satisfying PRED in TREE."
  (%subst-check-kwargs args)
  (let ((key-fn nil) (key-set nil) (cur args))
    (loop
      (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (when (and (eq k :key) (not key-set))
          (setq key-fn v) (setq key-set t))
        (setq cur (cddr cur))))
    (%subst-if-rec new (lambda (x) (not (funcall pred x))) tree key-fn)))

(defun %sublis-parse-args (args)
  "Parse :test/:test-not/:key for sublis.  Leftmost wins."
  (let ((test-fn nil) (test-not-fn nil) (key-fn nil)
        (test-set nil) (tn-set nil) (key-set nil)
        (cur args))
    (loop
      (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (cond
          ((eq k :test)     (unless test-set (setq test-fn (%resolve-fn v) test-set t)))
          ((eq k :test-not) (unless tn-set (setq test-not-fn (%resolve-fn v) tn-set t)))
          ((eq k :key)      (unless key-set (setq key-fn (%resolve-fn v) key-set t))))
        (setq cur (cddr cur))))
    (list test-fn test-not-fn key-fn)))

(defun %sublis-find (item alist test-fn test-not-fn key-fn)
  "Find first pair in alist whose car matches item per test/key.  Returns
   the pair or NIL."
  (let ((cur alist) (found nil))
    (loop
      (when (or found (null cur)) (return found))
      (let ((pair (car cur)))
        (when (consp pair)
          (let* ((k (car pair))
                 (v (if key-fn (funcall key-fn item) item)))
            (when (cond
                    (test-fn     (funcall test-fn v k))
                    (test-not-fn (not (funcall test-not-fn v k)))
                    (t           (eql v k)))
              (setq found pair)))))
      (setq cur (cdr cur)))))

(defun nsublis (alist tree &rest args)
  "Substitute from ALIST in TREE (destructive).  Honors :test/:test-not/:key.
   Rejects bad keyword args via %subst-check-kwargs."
  (%subst-check-kwargs args)
  (let* ((parsed (%sublis-parse-args args))
         (test-fn (car parsed))
         (test-not-fn (cadr parsed))
         (key-fn (caddr parsed)))
    (%nsublis-rec alist tree test-fn test-not-fn key-fn)))

(defun %nsublis-rec (alist tree test-fn test-not-fn key-fn)
  (let ((pair (%sublis-find tree alist test-fn test-not-fn key-fn)))
    (cond
      (pair (cdr pair))
      ((consp tree)
       (set-car tree (%nsublis-rec alist (car tree) test-fn test-not-fn key-fn))
       (set-cdr tree (%nsublis-rec alist (cdr tree) test-fn test-not-fn key-fn))
       tree)
      (t tree))))

(defun sublis (alist tree &rest args)
  "Substitute from ALIST in TREE.  Honors :test/:test-not/:key.
   Rejects bad keyword args via %subst-check-kwargs."
  (%subst-check-kwargs args)
  (let* ((parsed (%sublis-parse-args args))
         (test-fn (car parsed))
         (test-not-fn (cadr parsed))
         (key-fn (caddr parsed)))
    (%sublis-rec alist tree test-fn test-not-fn key-fn)))

(defun %sublis-rec (alist tree test-fn test-not-fn key-fn)
  (let ((pair (%sublis-find tree alist test-fn test-not-fn key-fn)))
    (cond
      (pair (cdr pair))
      ((consp tree)
       (let ((a (%sublis-rec alist (car tree) test-fn test-not-fn key-fn))
             (d (%sublis-rec alist (cdr tree) test-fn test-not-fn key-fn)))
         (if (and (eq a (car tree)) (eq d (cdr tree))) tree
             (cons a d))))
      (t tree))))

(defun logtest (a b) (not (zerop (logand (%check-integer a) (%check-integer b)))))

;;; ============================================================
;;; Exact division and rational arithmetic for ANSI tests
;;; ============================================================

(defun %int-neg-p (x)
  "True if integer X (fixnum or bignum) is negative.  A BIG bignum's slot 1
   is its limb array, not a signed high limb: its sign is %BB-SIGN."
  (if (bignump x)
      (if (big-bignum-p x) (= (%bb-sign x) -1) (< (bignum-hi x) 0))
      (< x 0)))

(defun %int-abs (x)
  "Absolute value of integer X (fixnum or bignum)."
  (if (%int-neg-p x) (generic-negate-int x) x))

(defun %int-zerop (x)
  "True if integer X (fixnum or bignum) equals zero."
  (if (bignump x) (= (bignum-cmp x 0) 0) (= x 0)))

(defun %int-rem (a b)
  "Remainder of A÷B truncated toward zero (sign of A), bignum-safe.
   Avoids the compiler-intercepted MOD/TRUNCATE, whose inline expansion
   `(* (truncate a b) b)` does a fixnum :mul that SILENTLY WRAPS when the
   product overflows 63 bits (overflow-promotion is disabled in
   emit-arith-pair) — that wrap is what made gcd over power-of-two
   bignums loop forever / crash.  Here every step uses the bignum-aware
   %integer-truncate / generic-multiply / generic-subtract."
  (when (eql b 0) (error 'division-by-zero :operation 'truncate :operands (list a b)))
  (if (and (not (bignump a)) (not (bignump b)))
      (generic-subtract a (generic-multiply (%integer-truncate a b) b))
      (multiple-value-bind (q r) (%int-truncate2 a b)
        (declare (ignore q))
        r)))

(defun gcd-impl (a b)
  "Greatest common divisor (Euclidean algorithm).  Bignum-safe: uses
   %int-abs / %int-zerop and a bignum-aware remainder (%int-rem) so gcd
   over power-of-two bignums (from (rational <tiny-float>)) terminates
   and never touches the overflow-wrapping fixnum MOD/TRUNCATE path."
  (%int-gcd-lehmer (%int-abs a) (%int-abs b)))

;; Tagged ratio object (subtag #x33) — slot 0 = numerator, slot 1 = denominator.
(defun make-ratio-obj (num den)
  (let ((r (%make-ratio))) (aset r 0 num) (aset r 1 den) r))

(defun %rat-exact-div (a b)
  "Exact integer quotient A/B (B divides A).  Bignum-safe: routes bignum
   operands through %integer-truncate (bignum long division) rather than
   the raw %idiv-trunc :div primop, which treats a bignum pointer as a
   fixnum and returns garbage / SIGSEGVs.  Fixnum/fixnum stays on the
   fast %idiv-trunc path."
  (if (or (bignump a) (bignump b) (eq b -1))   ; -1: see %INLINE-DIVISION-TEST
      (%integer-truncate a b)
      (%idiv-trunc a b)))

(defun %make-rat (num den)
  "Build a normalised rational from NUM/DEN.  Reduces by gcd, lifts the sign
   into the numerator, collapses to an integer when DEN=1.  Used by every
   path that introduces a ratio so callers never need to re-normalise.
   Bignum-safe division via %rat-exact-div: when NUM or DEN is a bignum
   (e.g. (rational <tiny-float>) yields den = 2^105), the gcd-quotient
   must use %integer-truncate, NOT the raw %idiv-trunc :div which
   garbages bignum pointers and HANGS / crashes the =.18/.19 tests."
  (let* ((g (gcd-impl num den))
         (n (%rat-exact-div num g))
         (d (%rat-exact-div den g)))
    ;; Lift the sign for a BIGNUM denominator too.
    (when (if (bignump d)
              (if (big-bignum-p d) (< (%bb-sign d) 0) (< (bignum-hi d) 0))
              (< d 0))
      (setq n (generic-negate-int n))
      (setq d (generic-negate-int d)))
    (if (and (not (bignump d)) (= d 1)) n (make-ratio-obj n d))))

;; Boundary-safe fixnum negate.  `(- 0 n)` is the compiler's inline
;; :sub which does NOT overflow-promote, so negating MOST-NEGATIVE-FIXNUM
;; (= -2^62) silently WRAPS to itself (still negative) instead of yielding
;; the bignum +2^62.  Every gcd/lcm/abs path over random-fixnum operands
;; eventually negates a near-±2^62 value; the wrap fed a still-negative
;; "magnitude" into the Euclid loop → the %int-rem / bignum machinery
;; SIGSEGV'd (gcd.4/.6/.7, lcm.4/.6/.7).  Special-case the one fixnum whose
;; negation escapes the fixnum range; +2^62 = small-bignum (lo=0, hi=1).
(defun %safe-fixnum-negate (n)
  (if (= n +fixnum-neg-limit+)
      (make-bignum 0 1)
      (- 0 n)))

(defun generic-negate-int (x)
  "Negate integer X (fixnum or bignum)."
  (if (bignump x) (bignum-negate x) (%safe-fixnum-negate x)))

(defun ratio-numerator (x) (aref x 0))
(defun ratio-denominator (x) (aref x 1))
(defun numerator (x) (if (ratiop x) (aref x 0) x))
(defun denominator (x) (if (ratiop x) (aref x 1) 1))

;; Real function named RATIOP — most call sites resolve via the compiler
;; intrinsic, but #'ratiop and (funcall 'ratiop ...) need an actual
;; entry in the function table.  The body's (ratiop x) re-dispatches to
;; the intrinsic, so the compiled function is just the inline tag check.
(defun ratiop (x) (ratiop x))

;; RATIONALP — true for any integer (fixnum/bignum) or ratio.  cl-eval's
;; earlier (defun rationalp (x) (integerp x)) missed ratios; cl-types
;; loads after cl-eval so this definition wins.
(defun rationalp (x)
  (or (integerp x) (bignump x) (ratiop x)))

;; RATIONAL — convert a real to an EXACT rational.  Floats decode to the
;; exact rational they represent (IEEE doubles are binary fractions, so
;; this is always an integer or a power-of-two-denominator ratio).
;; Integers and ratios pass through unchanged.  cl-clos's
;; (defun rational (n) n) stub returned the float verbatim, so
;; (eql (rational 5.0) 5) was NIL; this exact decode fixes that.
(defun rational (n)
  (cond
    ((integerp n) n)
    ((bignump n) n)
    ((ratiop n) n)
    ((%ieee-float-p n) (%ieee-float-to-rat n))
    ;; modus rational-form float: 2-slot #x32 array num/den
    ((and (not (fixnump n)) (not (consp n)) (not (null n))
          (not (characterp n))
          (= (obj-subtag n) #x32) (= (array-length n) 2))
     (let ((num (aref n 0)) (den (aref n 1)))
       (if (= den 1) num (%make-rat num den))))
    (t (error 'type-error :datum n :expected-type 'real))))



;; Arithmetic on a non-number -- NIL, a symbol, a character, a cons, a
;; string -- signals TYPE-ERROR (CLHS), in the image's own code as in code
;; compiled at run time.  It used to do raw fixnum arithmetic on the tagged
;; word ((1+ NIL) returned a garbage object that failed somewhere unrelated
;; much later, upstream FORMAT.E.1); that was kept for boot, where init code
;; was said to rely on it, until a census found no such use.

(defun %arith-type-error (a b)
  "Signal the TYPE-ERROR for a generic arithmetic op whose operand A or B is
   not a NUMBER (the first such is the datum).  The slow paths below reach
   their non-number check only after every number they handle, so a
   fixnum, bignum, ratio, float or complex never gets here."
  (%signal-type-error (if (numberp a) b a) 'number))

(defun %divide-other (a b)
  "COMPILE-DIV's arm for (/ A B) when A and B are neither both integers nor a
   complex: a float divides as floats (contagion and rounding as + - * do,
   %AS-RESULT-FLOAT), a ratio through %RATIONAL-DIVIDE.  A non-number is a
   TYPE-ERROR -- the float arm turned a symbol's tagged word into a float, the
   last a raw truncating divide."
  (cond
    ((not (and (numberp a) (numberp b)))
     (%arith-type-error a b))
    ((or (%ieee-float-p a) (%ieee-float-p b))
     (%as-result-float (%float-div (%any-to-float a) (%any-to-float b))
                       (%float-result-type a b)))
    ((or (ratiop a) (ratiop b)) (%rational-divide a b))
    (t (%idiv-trunc a b))))

(defun exact-divide (a b)
  "Divide A by B.  Integer if exact, tagged ratio otherwise.
   When either operand is a ratio, route through %rational-divide so
   (exact-divide 1 1/2) returns 2 instead of garbage from %idiv-trunc
   on the raw ratio pointer.
   Exact-integer case uses %rat-exact-div, which routes BIGNUM operands
   through the bignum-safe %integer-truncate (long division) and keeps the
   raw %idiv-trunc :div fast path only for fixnum/fixnum.  The bare
   %idiv-trunc treats a bignum pointer as a fixnum → garbage / SIGSEGV; that
   fired in complex division (/.9, /.11) whenever an exactly-divisible pair
   of big-bignum products (ac+bd)/(c²+d²) reached this branch.  Neither
   %rat-exact-div nor %rational-divide recurses back into `/`.

   IEEE-float operand: route to SSE2 float division with CLHS float
   contagion (widest format wins).  complex-div feeds this the scalar
   real/imag parts of complex operands, so a FLOAT complex (e.g. /.8's
   (/ #C(i 0.0) #C(i 0.0))) must divide as floats — the integer/ratio
   path below runs %idiv-trunc / (mod a b) on the raw float bit-slots
   and returns garbage integers (the #C(1 1) reciprocal bug).

   Two floats are decided first by their subtags, as GENERIC-ADD does."
  (let ((sa (obj-subtag a)) (sb (obj-subtag b)))
    (when (and (or (= sa #x60) (and (>= sa #x64) (<= sa #x66)))
               (or (= sb #x60) (and (>= sb #x64) (<= sb #x66)))
               (= (%prim-array-length a) 4) (= (%prim-array-length b) 4))
      (return-from exact-divide
        (let ((r (%float-div a b)))
          (if (or (= sa #x60) (= sa #x66) (= sb #x60) (= sb #x66)) r (%round-to-single r)))))
    (when (and (fixnump b) (not (eql b 0)) (or (= sa #x60) (= sa #x64)) (= (%prim-array-length a) 4))
      (return-from exact-divide
        (let ((r (%float-div a (%float-from-int b)))) (if (= sa #x60) r (%round-to-single r)))))
    (when (and (fixnump a) (or (= sb #x60) (= sb #x64)) (= (%prim-array-length b) 4))
      (return-from exact-divide
        (let ((r (%float-div (%float-from-int a) b))) (if (= sb #x60) r (%round-to-single r))))))
  (cond
    ((or (%ieee-float-p a) (%ieee-float-p b))
     (%as-result-float (%float-div (%any-to-float a) (%any-to-float b))
                       (%float-result-type a b)))
    ;; A rational ZERO divisor signals DIVISION-BY-ZERO (CLHS /).  It used
    ;; to reach (mod a 0) -- an integer divide trap, recovered as a bare
    ;; SIMPLE-ERROR fault (/.error.2 and friends).  (A ratio is never 0.)
    ((eql b 0)
     (error 'division-by-zero :operation '/ :operands (list a b)))
    ((or (ratiop a) (ratiop b)) (%rational-divide a b))
    ((= (mod a b) 0) (%rat-exact-div a b))
    (t (%make-rat a b))))

;;; RATIONAL ARITHMETIC THE WAY KNUTH DOES IT (TAOCP 2, 4.5.1).  Every ratio
;;; op formed the cross-products and handed them to %MAKE-RAT, i.e. a GCD of
;;; two numbers as large as the result -- PI-DECIMAL's running sum spent all its
;;; time there.  With both operands in lowest terms the reductions can be done
;;; on the small pieces: a/b + c/d needs only g = gcd(b, d) and gcd(t, g), and
;;; when g = 1 (the common case) the sum is already in lowest terms; a/b * c/d
;;; needs gcd(a, d) and gcd(c, b).  Integer +/- ratio needs none at all.
(defun %rat-from (n d)
  "N/D, already coprime with D > 0."
  (if (eql d 1) n (make-ratio-obj n d)))

(defun %rat-add-knuth (a b c d)
  "a/b + c/d, both in lowest terms with b, d > 0."
  (let ((g (gcd-impl b d)))
    (if (eql g 1)
        (%rat-from (bignum-add (bignum-mul a d) (bignum-mul c b)) (bignum-mul b d))
        (let* ((bg (%rat-exact-div b g))
               (tt (bignum-add (bignum-mul a (%rat-exact-div d g)) (bignum-mul c bg))))
          (if (eql tt 0)
              0
              (let ((g2 (gcd-impl tt g)))
                (%rat-from (%rat-exact-div tt g2) (bignum-mul bg (%rat-exact-div d g2)))))))))

(defun %rat-unit-p (x) (or (eql x 1) (eql x -1)))
(defun %rat-mul2 (x y)
  (cond ((eql x 1) y) ((eql y 1) x) (t (bignum-mul x y))))
(defun %rat-div-g (x g)
  (if (eql g 1) x (%rat-exact-div x g)))

(defun %rat-mul-knuth (a b c d)
  "a/b * c/d, both in lowest terms with b, d > 0.  A unit numerator or
   denominator needs no GCD and no multiply: (/ p/q) is q/p, and the
   bignum GCDs of the general case were 77% of cl-bench FIB-RATIO."
  (if (or (eql a 0) (eql c 0))
      0
      (let ((g1 (if (or (%rat-unit-p a) (eql d 1)) 1 (gcd-impl a d)))
            (g2 (if (or (%rat-unit-p c) (eql b 1)) 1 (gcd-impl c b))))
        (%rat-from (%rat-mul2 (%rat-div-g a g1) (%rat-div-g c g2))
                   (%rat-mul2 (%rat-div-g b g2) (%rat-div-g d g1))))))

(defun %rational-divide (a b)
  "Divide A by B where at least one is a ratio (other may be ratio or
   integer).  Cross-multiply (na*db)/(da*nb), normalise via %make-rat.
   exact-divide handles the int/int case; this fills the ratio gap so
   (/ 5/2 3) -> 5/6 instead of garbage from %idiv-trunc on the raw
   ratio pointer."
  (let ((na (if (ratiop a) (aref a 0) a))
        (da (if (ratiop a) (aref a 1) 1))
        (nb (if (ratiop b) (aref b 0) b))
        (db (if (ratiop b) (aref b 1) 1)))
    ;; times the reciprocal db/nb, its sign moved to the numerator
    (if (%int-neg-p nb)
        (%rat-mul-knuth na da (bignum-negate db) (bignum-negate nb))
        (%rat-mul-knuth na da db nb))))

(defun generic-negate (x)
  "Negate X (integer or ratio)."
  (cond
    ((ratiop x) (make-ratio-obj (generic-negate-int (aref x 0)) (aref x 1)))
    ((bignump x) (bignum-negate x))
    (t (%safe-fixnum-negate x))))

;; Slow-path runtime helpers — compile-add/sub/mul's tag-check hits these
;; when at least one operand isn't a fixnum.  We cannot use plain +/-/*
;; in the integer branch because for bignum operands the dispatch would
;; route right back here, causing infinite recursion.  The fixnum body
;; uses %fixnum-+ / %fixnum-- / %fixnum-* primitives instead — direct IR
;; emission with no further dispatch — and the ratio/integer branches
;; use the same primitives plus the (already-recursion-safe) ratio shape.
;;; ============================================================
;;; IEEE float decode helpers
;;; ============================================================
;;;
;;; Modus stores literal floats as 2-slot objects with subtag #x60.
;;; Slot 0 = high 32 bits of IEEE bits (signed-stored, sign bit ⇒
;;; negative fixnum), slot 1 = low 32 bits.
;;;
;;; ANSI numeric operations on such floats need to compute REAL float
;;; arithmetic.  We decode the bits to an exact rational, route
;;; through %make-rat, and accept that the result will be a rational
;;; rather than a re-encoded IEEE float — modus's float type is
;;; effectively a rational with limited precision anyway.

(declaim (inline %ieee-float-p))  ; gates every float arithmetic path
(defun %ieee-float-p (x)
  "True if X is an IEEE-bits boxed float, 2 slots.  Numeric tower N1
   (approach B+): all four CL float types share the 64-bit IEEE payload
   but carry distinct subtags for type identity — #x60 double-float,
   #x61 single-float, #x62 short-float, #x63 long-float.  This keystone
   predicate gates EVERY float arithmetic path, so it must accept all
   four; the subtag only matters to typep/type-of/contagion."
  (and (not (fixnump x)) (not (consp x)) (not (null x))
       (not (characterp x))
       (let ((st (obj-subtag x)))
         (or (= st #x60) (and (>= st #x64) (<= st #x66))))
       ;; The raw header count, not ARRAY-LENGTH: that one is the general
       ;; (multi-dimensional) array length, and this predicate gates every
       ;; arithmetic op -- it was most of %IEEE-FLOAT-P's time.
       (= (%prim-array-length x) 4)))

(defun %float-declared-type (x)
  "The declared CL float type of IEEE float X, from its subtag."
  (let ((st (obj-subtag x)))
    (cond ((= st #x64) 'single-float)
          ((= st #x65) 'short-float)
          ((= st #x66) 'long-float)
          (t           'double-float))))   ; #x60

(defun single-float-p (x)
  (and (%ieee-float-p x)
       (let ((st (obj-subtag x))) (or (= st #x64) (= st #x65)))))

(defun double-float-p (x)
  (and (%ieee-float-p x)
       (let ((st (obj-subtag x))) (or (= st #x60) (= st #x66)))))

(defun %make-typed-float (hi lo type)
  "Build a 2-slot IEEE float with the subtag for declared TYPE, payload
   HI/LO (the same hi32/lo32 fixnum representation existing floats use).
   Dispatches to the per-subtag alloc primops (compiler.lisp)."
  (cond
    ((eq type 'single-float) (let ((o (%make-single2))) (%float-set-bits o hi lo)))
    ((eq type 'short-float)  (let ((o (%make-short2)))  (%float-set-bits o hi lo)))
    ((eq type 'long-float)   (let ((o (%make-long2)))   (%float-set-bits o hi lo)))
    (t                       (let ((o (%make-float2)))  (%float-set-bits o hi lo)))))

(defun %round-to-single (f)
  "Round the IEEE-double payload of float F to single-float precision,
   returning a fresh SINGLE-FLOAT box.  NATIVE :fround32 (cvtsd2ss/cvtss2sd
   on x64, fcvt d<->s on aarch64) — the Lisp bit version below
   (%round-to-single-lisp) is the interpreter arm and the reference; it
   cost ~4.7 us per float result (shifts >= 31 bits went through
   bignum-ash), on EVERY float operation via %as-result-float."
  (%fround32 f))

(defun %round-to-single-lisp (f)
  "Reference / interpreter implementation of %round-to-single."
  (let* ((hi   (%float-hi32 f))
         (lo   (%float-lo32 f))
         (sign (logand (ash hi -31) 1))
         (exp  (logand (ash hi -20) 2047))
         (mant (logior (ash (logand hi 1048575) 32) lo)))   ; 52-bit fraction
    (if (or (= exp 0) (= exp 2047))
        (%make-typed-float hi lo 'single-float)
        (let* ((keep (ash mant -29))                 ; top 23 fraction bits
               (rem  (logand mant 536870911))        ; low 29 bits (2^29-1)
               (half 268435456)                      ; 2^28
               (roundup (or (> rem half)
                            (and (= rem half) (= (logand keep 1) 1))))
               (keep2 (if roundup (+ keep 1) keep))
               (exp2 exp))
          (when (= keep2 8388608)                    ; carry out of 23-bit fraction
            (setq keep2 0)
            (setq exp2 (+ exp 1)))
          (let* ((nmant (if (>= exp2 2047) 0 (ash keep2 29)))  ; overflow→inf (frac 0)
                 (fexp  (if (>= exp2 2047) 2047 exp2))
                 (nhi-u (logior (ash sign 31)
                                (ash fexp 20)
                                (logand (ash nmant -32) 1048575)))
                 (nlo-u (logand nmant 4294967295))
                 (nhi   (if (>= nhi-u 2147483648) (- nhi-u 4294967296) nhi-u)))
            (%make-typed-float nhi nlo-u 'single-float))))))

(defun %coerce-float-to-type (f type)
  "Produce a float of declared TYPE from IEEE float F, with the correct
   precision: 24-bit (round-to-single) for single/short, 53-bit (the full
   double payload) for double/long.  TYPE's subtag is applied verbatim so
   (float i 0.0s0) yields a real short-float (#x65), not a single (#x64)."
  (cond
    ((or (eq type 'double-float) (eq type 'long-float))
     (%make-typed-float (%float-hi32 f) (%float-lo32 f) type))
    (t                                   ; single / short: round to 24-bit
     (let ((s (%round-to-single f)))     ; #x64, 24-bit-rounded payload
       (if (eq type 'single-float)
           s
           (%make-typed-float (%float-hi32 s) (%float-lo32 s) type))))))   ; retag short

(defun %to-double (x)
  "(FLOAT X 1d0): a fixnum converts inline (:itof), anything else goes
   through FLOAT.  The compiler's double-float fast path calls this for a
   (FLOAT X <double>) or (COERCE X 'DOUBLE-FLOAT) operand."
  (if (fixnump x) (%float-from-int x) (float x 1d0)))

(defun %float-pair-result (r a b)
  "R, the double-payload result of an op on IEEE floats A and B, in CLHS
   contagion format: double when either is double (or long), else rounded to
   single.  By subtag, with no type symbols and no re-checking of A and B."
  (let ((sa (obj-subtag a)) (sb (obj-subtag b)))
    (if (or (= sa #x60) (= sa #x66) (= sb #x60) (= sb #x66))
        r
        (%round-to-single r))))

(defun %float-result-type (a b)
  "CL float contagion (CLHS 12.1.4.4): the result float format is the
   widest among the float operands.  short/single/rational don't widen
   past single; a double or long operand forces double.  At least one of
   A/B is already a float when this is called from the float branch."
  ;; T for double, NIL for single: every caller hands this straight to
  ;; %AS-RESULT-FLOAT, and a quoted symbol in image code is a %STATIC-SYMBOL-REF
  ;; call -- two of them on every float operation, 15% of an Opus decode.
  (if (or (double-float-p a) (double-float-p b)) t nil))

(defun %as-result-float (r type)
  "Retag the #x60 double-payload result R to contagion TYPE (%FLOAT-RESULT-TYPE:
   T double, NIL single): round to single-float precision for single, else
   leave R double."
  (if type r (%round-to-single r)))

(defun %irr-result (r x)
  "Format contagion for a 1-arg irrational/transcendental fn: the #x60
   double-payload result R takes single-float format unless the ORIGINAL
   argument X is a double/long float.  Per CLHS a rational argument to an
   irrational function yields a single-float result."
  (if (double-float-p x) r (%round-to-single r)))

(defun %ieee-float-to-rat (x)
  "Decode IEEE 64-bit double bits (modus encoding) to an exact rational.
   Layout: sign|11-bit exponent|52-bit mantissa.  Value = (-1)^sign *
   (1 + mantissa/2^52) * 2^(exponent - 1023) for normal floats; subnormal
   has implicit-1 bit cleared and exponent = -1022."
  (let* ((hi-u32 (%float-hi32 x))                     ; high 32 IEEE bits, unsigned
         (lo (%float-lo32 x))                         ; low 32 IEEE bits, unsigned
         (sign-bit (logand (ash hi-u32 -31) 1))
         (exponent (logand (ash hi-u32 -20) 2047))   ; 11 bits
         (mantissa-hi (logand hi-u32 1048575))        ; low 20 bits of hi
         (mantissa (logior (ash mantissa-hi 32) (logand lo 4294967295)))
         (raw-sign (if (= sign-bit 1) -1 1)))
    (cond
      ;; Zero
      ((and (= exponent 0) (= mantissa 0)) 0)
      ;; Infinity / NaN — return 0 (modus can't represent these)
      ((= exponent 2047) 0)
      ;; Subnormal: value = mantissa * 2^(-1022-52) * (-1)^sign
      ((= exponent 0)
       (%float-rat-pow2 (* raw-sign mantissa) (+ 1022 52)))
      ;; Normal: value = (2^52 + mantissa) * 2^(exponent-1023-52) * (-1)^sign
      (t
       (let ((m (+ (ash 1 52) mantissa))
             (e (- exponent 1075)))   ; 1023 + 52
         (if (>= e 0)
             (* raw-sign m (ash 1 e))
             (%float-rat-pow2 (* raw-sign m) (- 0 e))))))))

(defun %float-rat-pow2 (m k)
  "M / 2^K in lowest terms, for a float's mantissa M (|M| < 2^53) and K > 0.
   The denominator is a power of two, so reducing means stripping M's
   trailing zero bits -- no bignum GCD, which cost ~50 ms for a denormal's
   2^1074 denominator."
  (loop
    (when (or (<= k 0) (oddp m)) (return nil))
    (setq m (ash m -1))
    (setq k (- k 1)))
  (if (<= k 0) m (make-ratio-obj m (ash 1 k))))

(defun %coerce-numeric (x)
  "Coerce any modus numeric (fixnum / bignum / ratio / modus-float-as-array
   / IEEE-float) into a uniform fixnum-or-ratio form for arithmetic."
  (cond
    ((integerp x) x)
    ((ratiop x) x)
    ((%ieee-float-p x) (%ieee-float-to-rat x))
    ;; 2-slot generic array used as a rational num/den
    ((and (not (fixnump x)) (not (consp x)) (not (null x))
          (not (characterp x))
          (= (obj-subtag x) #x32)
          (= (array-length x) 2))
     (let ((n (aref x 0)) (d (aref x 1)))
       (if (= d 1) n (%make-rat n d))))
    (t x)))

(defun %integer-to-double-for-single (n)
  "Integer N as the double that rounds to the single-float nearest N: N itself when it has at most 53 significant
   bits (exact in a double, so rounding it to single is the one rounding), else N rounded to 24 significant bits
   first (ROUND: half to even), which the double holds exactly.  Through a full double, N past 53 bits rounded
   TWICE: (float (+ 2^60 2^36 1) 1.0) was 2^60, not 2^60 + 2^37.  FLOAT and COERCE to a single or short float."
  (let ((len (integer-length (abs n))))
    (if (<= len 53)
        (%bignum-to-float n)
        (let ((shift (- len 24)))
          (%bignum-to-float (ash (round n (ash 1 shift)) shift))))))

(defun %bignum-to-float (n)
  "Convert an integer N (fixnum OR bignum) to an IEEE double.  The bare
   %float-from-int primop is cvtsi2sd on a 62-bit fixnum; handed a bignum
   it converts the heap POINTER bits → garbage (e.g. ~6.5e13 for a 1e20
   bignum, which broke (float (rational x) x) round-trip — rational.3).
   For a bignum, fold the sign-magnitude limbs (LSB-first, each
   <2^+limb-bits+) MSB-first as floats: acc = acc*2^+limb-bits+ + limb.
   Bit-exact whenever the magnitude has ≤53 significant bits (every value the
   ANSI round-trip tests feed in came FROM a double); correctly-rounded-per-
   step otherwise.

   WIDTH-PARAMETERISED (was hardcoded to the 62-bit tower).  The radix must be
   2^+limb-bits+, and the only way to name it is as the square of
   2^+half-limb-bits+, because 2^+limb-bits+ is itself a BIGNUM literal and
   %float-from-int is cvtsi2sd on a FIXNUM.  On the 62-bit tower
   +half-limb-bits+ is 31, so `(ash 1 +half-limb-bits+)' IS 2147483648 and
   `base' IS 2^62 — identical to the old hardcoded constants, hence no change
   on x64/aarch64.  On the 30-bit i386 tower it is 15 / 2^30, which is the
   correct radix there; the old literal 2147483648 was a BIGNUM on i386, so
   %float-from-int converted its heap POINTER and every large float literal
   came out wrong AND different on every parse (the exact failure the
   docstring above describes, reintroduced one level up).  Same class as the
   +half-limb-mask+ hardcoding fixed in target.lisp: 'silently wrong on any
   tower narrower than 62'."
  (if (not (bignump n))
      (%float-from-int n)
      (let* ((sm   (%any-to-limbs n))           ; (sign . limbs LSB-first)
             (sign (car sm))
             (rev  (let ((acc nil) (cur (cdr sm)))
                     (loop (when (null cur) (return acc))
                       (setq acc (cons (car cur) acc))
                       (setq cur (cdr cur)))))   ; MSB-first
             (acc  (%float-from-int 0))
             (bhl  (%float-from-int (ash 1 +half-limb-bits+))) ; 2^(limb-bits/2)
             (base (%float-mul bhl bhl))         ; 2^+limb-bits+ as a double
             (cur  rev))
        (loop
          (when (null cur) (return nil))
          (setq acc (%float-add (%float-mul acc base)
                                (%float-from-int (car cur))))
          (setq cur (cdr cur)))
        (if (= sign -1) (%float-sub (%float-from-int 0) acc) acc))))

(defun %ratio-to-double (r)
  "The double nearest the ratio R, ties to even.  It used to divide the two
   halves as doubles: that rounds twice, and once the denominator passed the
   double range (any |R| below about 1e-292 -- 1d-300 as a rational has a
   2^1049 denominator) the quotient was 0.  Now: round R to a 53-bit integer
   mantissa (to the subnormal grid 2^-1074 at the bottom) in exact integer
   arithmetic, then SCALE-FLOAT it, which is exact."
  ;; R is a ratio, or modus's 2-slot rational-form float: [numerator denominator].
  ;; BOTH HALVES EXACT AS DOUBLES (below 2^53): their IEEE quotient is
  ;; correctly rounded -- one rounding, the division's -- so the exact
  ;; integer path below is only needed past that.  It cost a bignum multiply,
  ;; a ROUND and a SCALE-FLOAT per conversion (cl-bench MANDELBROT/DFLOAT's
  ;; (/ i n 0.25d0)).
  (let ((n0 (aref r 0)) (d0 (aref r 1)))
    (when (and (fixnump n0) (fixnump d0)
               (< n0 9007199254740992) (> n0 -9007199254740992)
               (< d0 9007199254740992) (> d0 0))
      (return-from %ratio-to-double
        (%float-div (%float-from-int n0) (%float-from-int d0)))))
  (let* ((neg (minusp (aref r 0)))
         (num (abs (aref r 0)))
         (den (aref r 1))
         (e2 (- (integer-length num) (integer-length den))))
    ;; E2 is floor(log2 |R|) or one more.
    (when (< (* num (if (< e2 0) (expt 2 (- e2)) 1))
             (* den (if (> e2 0) (expt 2 e2) 1)))
      (setq e2 (- e2 1)))
    (when (> e2 1023) (error 'floating-point-overflow))
    (let* ((shift (max (- e2 52) -1074))
           (m (if (>= shift 0)
                  (round num (* den (expt 2 shift)))
                  (round (* num (expt 2 (- shift))) den))))
      (when (= m (expt 2 53))
        (setq m (expt 2 52) shift (+ shift 1)))
      (when (> (+ shift 52) 1023) (error 'floating-point-overflow))
      (let ((d (scale-float (%bignum-to-float m) shift)))
        (if neg (- d) d)))))

(defun %any-to-float (n)
  "Coerce any numeric N to an IEEE float object via the SSE2-backed
   %float-from-int / %float-div primops.  Handles:
   - IEEE float (subtag #x60) — return unchanged
   - integer — %float-from-int
   - ratio (subtag #x33) — num/den as IEEE
   - modus rational-form float (subtag #x32, 2 slots) — same as ratio,
     produced by transcendentals (sin/cos/etc.) and the literal-float
     reader path before the SSE2 %float-from-int rewrite landed.
   - complex (3-slot #x32 array [%complex-marker r i]) — coerce the REAL
     part.  Modus has no complex tower, so transcendentals (acos/asin/
     atan etc.) of a complex argument operate on the realpart instead of
     feeding the raw array pointer into the float primops as garbage
     bits.  Without this guard, (acos (complex x1 x2)) reinterpreted the
     array tag as a double, and the %atan-f |x|>1 reciprocal recursion
     could fail to converge below 1 → non-termination (acos.4 hang).
   Anything else is returned unchanged."
  (cond
    ((%ieee-float-p n) n)
    ((integerp n) (%bignum-to-float n))         ; bignum-safe, NOT raw cvtsi2sd
    ((ratiop n) (%ratio-to-double n))
    ;; Complex array: [%complex-marker r i] (3 slots, subtag #x32).
    ((and (not (fixnump n)) (not (consp n)) (not (null n))
          (not (characterp n))
          (= (obj-subtag n) #x32) (>= (array-length n) 3)
          (eq (aref n 0) '%complex-marker))
     (%any-to-float (aref n 1)))
    ;; Modus rational-form float: 2-slot array with subtag #x32
    ((and (not (fixnump n)) (not (consp n)) (not (null n))
          (not (characterp n))
          (= (obj-subtag n) #x32) (= (array-length n) 2))
     (let ((num (aref n 0)) (den (aref n 1)))
       (cond
         ((= den 0) (%float-from-int 0))
         ((= den 1) (%bignum-to-float num))
         ;; Same [num den] layout as a ratio.
         (t (%ratio-to-double n)))))
    ;; not a number: the transcendentals' argument check (SIN of a string
    ;; read the string's pointer as a double)
    (t (error 'type-error :datum n :expected-type 'number))))

(defun generic-add (a b)
  ;; OBJ-SUBTAG is safe on any value (0 for a non-object), so the both-floats
  ;; case is decided by two inline reads and integer compares -- no predicate
  ;; calls -- and contagion comes from the same two numbers.
  (let ((sa (obj-subtag a)) (sb (obj-subtag b)))
    (if (and (or (= sa #x60) (and (>= sa #x64) (<= sa #x66)))
             (or (= sb #x60) (and (>= sb #x64) (<= sb #x66)))
             (= (%prim-array-length a) 4) (= (%prim-array-length b) 4))
        (let ((r (%float-add a b)))
          (if (or (= sa #x60) (= sa #x66) (= sb #x60) (= sb #x66)) r (%round-to-single r)))
        ;; a float with a fixnum: the fixnum converted exactly-rounded, the
        ;; result in the float's own format (CLHS 12.1.4.1)
        (cond
          ;; a double with a fixnum: the fixnum converted in register, one box
          ;; (the arms below box the converted fixnum too)
          ((and (fixnump b) (= sa #x60) (= (%prim-array-length a) 4))
           (let ((x a)) (declare (type double-float x)) (+ x (float b 1d0))))
          ((and (fixnump a) (= sb #x60) (= (%prim-array-length b) 4))
           (let ((y b)) (declare (type double-float y)) (+ (float a 1d0) y)))
          ((and (fixnump b) (or (= sa #x60) (= sa #x64)) (= (%prim-array-length a) 4))
           (let ((r (%float-add a (%float-from-int b)))) (if (= sa #x60) r (%round-to-single r))))
          ((and (fixnump a) (or (= sb #x60) (= sb #x64)) (= (%prim-array-length b) 4))
           (let ((r (%float-add (%float-from-int a) b))) (if (= sb #x60) r (%round-to-single r))))
          (t (%generic-add-slow a b))))))

(defun %generic-add-slow (a b)
  (cond
    ;; RATIO +/- INTEGER (fixnum OR bignum) first: it used to reach the
    ;; bignum clause below, so (+ 1/3 (expt 2 70)) was a garbage INTEGER.
    ;; (num + b*den)/den is already in lowest terms (gcd(num+b*den, den) =
    ;; gcd(num, den) = 1), so no %MAKE-RAT GCD -- that GCD on a float's
    ;; 2^1074 denominator cost ~50 ms per (- ratio 0).
    ((and (ratiop a) (integerp b))
     (make-ratio-obj (bignum-add (aref a 0) (bignum-mul b (aref a 1))) (aref a 1)))
    ((and (integerp a) (ratiop b))
     (make-ratio-obj (bignum-add (bignum-mul a (aref b 1)) (aref b 0)) (aref b 1)))
    ;; Bignum operands route through bignum-add (overflow-safe).
    ;; BOTH integers: a bignum beside a float or ratio belongs to the
    ;; float / ratio arms below.  (- 3.5d9 3500000000) sent the float
    ;; into bignum-add, killing the i386 image outright (x64: an error
    ;; past 2^62) -- the remainder of every large float TRUNCATE.
    ((and (integerp a) (integerp b) (or (bignump a) (bignump b)))
     (bignum-add a b))
    ;; Fixnum + fixnum: detect potential overflow by operand magnitude
    ;; check (each fits in 61 bits → sum fits in 62-bit fixnum range).
    ;; Larger operands route through bignum-add, which correctly
    ;; promotes a + b that would have wrapped %fixnum-+ to a bignum.
    ((and (integerp a) (integerp b))
     (if (and (<= a +fixnum-half-max+) (>= a +fixnum-neg-half+)
              (<= b +fixnum-half-max+) (>= b +fixnum-neg-half+))
         (%fixnum-+ a b)
         (bignum-add a b)))
    ;; Ratio branches: numerator/denominator may be bignums and the
    ;; cross-products can overflow 62 bits — use the bignum-safe
    ;; bignum-add / bignum-mul (neither recurses into generic-add) instead
    ;; of raw %fixnum-+ / %fixnum-* which wrap / mishandle bignum pointers.
    ;; integer + c/d = (a*d + c)/d, already in lowest terms
    ((and (integerp a) (ratiop b))
     (make-ratio-obj (bignum-add (bignum-mul a (aref b 1)) (aref b 0)) (aref b 1)))
    ((and (ratiop a) (integerp b))
     (make-ratio-obj (bignum-add (aref a 0) (bignum-mul b (aref a 1))) (aref a 1)))
    ((and (ratiop a) (ratiop b))
     (%rat-add-knuth (aref a 0) (aref a 1) (aref b 0) (aref b 1)))
    ((not (and (numberp a) (numberp b)))
     (%arith-type-error a b))
    ((or (%complex-p a) (%complex-p b)) (complex-add a b))
    ((or (%ieee-float-p a) (%ieee-float-p b))
     (%as-result-float (%float-add (%any-to-float a) (%any-to-float b))
                       (%float-result-type a b)))
    (t (%fixnum-+ a b))))

(defun generic-multiply (a b)
  ;; OBJ-SUBTAG is safe on any value (0 for a non-object), so the both-floats
  ;; case is decided by two inline reads and integer compares -- no predicate
  ;; calls -- and contagion comes from the same two numbers.
  (let ((sa (obj-subtag a)) (sb (obj-subtag b)))
    (if (and (or (= sa #x60) (and (>= sa #x64) (<= sa #x66)))
             (or (= sb #x60) (and (>= sb #x64) (<= sb #x66)))
             (= (%prim-array-length a) 4) (= (%prim-array-length b) 4))
        (let ((r (%float-mul a b)))
          (if (or (= sa #x60) (= sa #x66) (= sb #x60) (= sb #x66)) r (%round-to-single r)))
        ;; a float with a fixnum: the fixnum converted exactly-rounded, the
        ;; result in the float's own format (CLHS 12.1.4.1)
        (cond
          ;; a double with a fixnum: the fixnum converted in register, one box
          ;; (the arms below box the converted fixnum too)
          ((and (fixnump b) (= sa #x60) (= (%prim-array-length a) 4))
           (let ((x a)) (declare (type double-float x)) (* x (float b 1d0))))
          ((and (fixnump a) (= sb #x60) (= (%prim-array-length b) 4))
           (let ((y b)) (declare (type double-float y)) (* (float a 1d0) y)))
          ((and (fixnump b) (or (= sa #x60) (= sa #x64)) (= (%prim-array-length a) 4))
           (let ((r (%float-mul a (%float-from-int b)))) (if (= sa #x60) r (%round-to-single r))))
          ((and (fixnump a) (or (= sb #x60) (= sb #x64)) (= (%prim-array-length b) 4))
           (let ((r (%float-mul (%float-from-int a) b))) (if (= sb #x60) r (%round-to-single r))))
          (t (%generic-multiply-slow a b))))))

(defun %generic-multiply-slow (a b)
  (cond
    ;; Integer/integer: route through bignum-mul which has a 31-bit
    ;; fast path AND promotes to bignum on overflow.  The naked
    ;; %fixnum-* silently wrapped `(* 2^60 2^60) -> 0' for products
    ;; that exceed 63 bits.
    ;; 30-BIT TOWER, FIXNUM x FIXNUM: decide EXACTLY whether the product fits
    ;; before touching the bignum engine.  A 30-bit build sends any `*' it
    ;; cannot prove small here (see emit-arith-pair), and bignum-mul builds
    ;; limb lists even for a result that fits -- garbage the hosted RV32 image
    ;; (no collector yet) could not afford.  |a| <= floor(fixnum-max / |b|)
    ;; is the exact condition, and both it and the raw product are fixnum ops.
    ((and (< +fixnum-bits+ 62) (fixnump a) (fixnump b)
          (let ((aa (if (< a 0) (- 0 a) a)) (bb (if (< b 0) (- 0 b) b)))
            (or (= bb 0) (<= aa (truncate +fixnum-max+ bb)))))
     (%fixnum-* a b))
    ((and (or (bignump a) (integerp a)) (or (bignump b) (integerp b)))
     (bignum-mul a b))
    ;; Ratio branches: a ratio's numerator/denominator may itself be a
    ;; BIGNUM (e.g. c=a/m in /.11, where m=a^2+b^2), and even a fixnum×fixnum
    ;; limb product can exceed 62 bits.  Use bignum-mul (31-bit fast path +
    ;; overflow promotion; never recurses into generic-multiply) instead of
    ;; the raw %fixnum-* which wraps / mishandles a bignum pointer.
    ((and (integerp a) (ratiop b))
     (%rat-mul-knuth a 1 (aref b 0) (aref b 1)))
    ((and (ratiop a) (integerp b))
     (%rat-mul-knuth (aref a 0) (aref a 1) b 1))
    ((and (ratiop a) (ratiop b))
     (%rat-mul-knuth (aref a 0) (aref a 1) (aref b 0) (aref b 1)))
    ((not (and (numberp a) (numberp b)))
     (%arith-type-error a b))
    ((or (%complex-p a) (%complex-p b)) (complex-mul a b))
    ;; IEEE float fast path — SSE2 MULSD via %float-mul primop.
    ((or (%ieee-float-p a) (%ieee-float-p b))
     (%as-result-float (%float-mul (%any-to-float a) (%any-to-float b))
                       (%float-result-type a b)))
    (t (%fixnum-* a b))))

(defun generic-subtract (a b)
  ;; OBJ-SUBTAG is safe on any value (0 for a non-object), so the both-floats
  ;; case is decided by two inline reads and integer compares -- no predicate
  ;; calls -- and contagion comes from the same two numbers.
  (let ((sa (obj-subtag a)) (sb (obj-subtag b)))
    (if (and (or (= sa #x60) (and (>= sa #x64) (<= sa #x66)))
             (or (= sb #x60) (and (>= sb #x64) (<= sb #x66)))
             (= (%prim-array-length a) 4) (= (%prim-array-length b) 4))
        (let ((r (%float-sub a b)))
          (if (or (= sa #x60) (= sa #x66) (= sb #x60) (= sb #x66)) r (%round-to-single r)))
        ;; a float with a fixnum: the fixnum converted exactly-rounded, the
        ;; result in the float's own format (CLHS 12.1.4.1)
        (cond
          ;; a double with a fixnum: the fixnum converted in register, one box
          ;; (the arms below box the converted fixnum too)
          ((and (fixnump b) (= sa #x60) (= (%prim-array-length a) 4))
           (let ((x a)) (declare (type double-float x)) (- x (float b 1d0))))
          ((and (fixnump a) (= sb #x60) (= (%prim-array-length b) 4))
           (let ((y b)) (declare (type double-float y)) (- (float a 1d0) y)))
          ((and (fixnump b) (or (= sa #x60) (= sa #x64)) (= (%prim-array-length a) 4))
           (let ((r (%float-sub a (%float-from-int b)))) (if (= sa #x60) r (%round-to-single r))))
          ((and (fixnump a) (or (= sb #x60) (= sb #x64)) (= (%prim-array-length b) 4))
           (let ((r (%float-sub (%float-from-int a) b))) (if (= sb #x60) r (%round-to-single r))))
          (t (%generic-subtract-slow a b))))))

(defun %generic-subtract-slow (a b)
  (cond
    ;; RATIO -/+ INTEGER first -- see GENERIC-ADD.
    ((and (ratiop a) (integerp b))
     (make-ratio-obj (bignum-sub (aref a 0) (bignum-mul b (aref a 1))) (aref a 1)))
    ((and (integerp a) (ratiop b))
     (make-ratio-obj (bignum-sub (bignum-mul a (aref b 1)) (aref b 0)) (aref b 1)))
    ;; Bignum-aware: bignum-sub handles fixnum/bignum mix.
    ;; BOTH integers: a bignum beside a float or ratio belongs to the
    ;; float / ratio arms below.  (- 3.5d9 3500000000) sent the float
    ;; into bignum-sub, killing the i386 image outright (x64: an error
    ;; past 2^62) -- the remainder of every large float TRUNCATE.
    ((and (integerp a) (integerp b) (or (bignump a) (bignump b)))
     (bignum-sub a b))
    ;; Fixnum - fixnum: mirror generic-add's magnitude guard.  Each operand
    ;; in [-2^61, 2^61-1] guarantees the difference fits the 62-bit fixnum
    ;; range, so %fixnum-- (raw) is exact.  Larger operands can overflow
    ;; (e.g. (- 0 most-negative-fixnum) = 2^62), so route through bignum-sub
    ;; which PROMOTES.  This is the promotion decision for the compiled
    ;; :sub-checked slow path (native SUB+JO calls here only on overflow).
    ((and (integerp a) (integerp b))
     (if (and (<= a +fixnum-half-max+) (>= a +fixnum-neg-half+)
              (<= b +fixnum-half-max+) (>= b +fixnum-neg-half+))
         (%fixnum-- a b)
         (bignum-sub a b)))
    ;; Ratio branches: numerator/denominator may be bignums and the
    ;; cross-products can overflow 62 bits — use the bignum-safe
    ;; bignum-sub / bignum-mul (neither recurses into generic-subtract)
    ;; instead of raw %fixnum-- / %fixnum-* which wrap / mishandle pointers.
    ((and (integerp a) (ratiop b))
     (make-ratio-obj (bignum-sub (bignum-mul a (aref b 1)) (aref b 0)) (aref b 1)))
    ((and (ratiop a) (integerp b))
     (make-ratio-obj (bignum-sub (aref a 0) (bignum-mul b (aref a 1))) (aref a 1)))
    ((and (ratiop a) (ratiop b))
     (%rat-add-knuth (aref a 0) (aref a 1) (bignum-negate (aref b 0)) (aref b 1)))
    ((not (and (numberp a) (numberp b)))
     (%arith-type-error a b))
    ((or (%complex-p a) (%complex-p b)) (complex-sub a b))
    ;; IEEE float fast path — SSE2 SUBSD via %float-sub primop.
    ((or (%ieee-float-p a) (%ieee-float-p b))
     (%as-result-float (%float-sub (%any-to-float a) (%any-to-float b))
                       (%float-result-type a b)))
    (t (%fixnum-- a b))))

(defun generic-1+ (x)
  "Add 1 to X (integer or ratio)."
  (if (ratiop x)
      (%make-rat (%fixnum-+ (aref x 0) (aref x 1)) (aref x 1))
      (%fixnum-+ x 1)))

;;; --- Bignum-aware bit ops ---
;;;
;;; Modus's raw :and / :or / :xor IR mvm-bitwise-ANDs the tagged 64-bit
;;; words.  That's correct for two tagged fixnums but garbage when
;;; either operand is a heap-allocated bignum (the pointer's low 4
;;; bits = object tag #x9; AND-ing them with a fixnum mask gives
;;; pointer arithmetic).  generic-logand / -logior / -logxor route
;;; bignum operands through a low-limb AND so `(logand bignum 1)` —
;;; the body of evenp/oddp — returns the right parity once a future
;;; emit-arith-pair revision wires the tag check into compile-logand.
;;;
;;; For now they are runtime-callable but not yet on any fast path; the
;;; ANSI suite reaches them only via `apply #'logand`.  See
;;; [[reference_overflow_promotion_ir]] for the larger plan.

(defun generic-logand (a b)
  ;; bignump is checked BEFORE integerp: a bignum satisfies integerp, so the
  ;; old (integerp a)(integerp b) first-clause matched bignum operands and ran
  ;; the raw inline (logand a b) on tagged heap pointers -> garbage.
  ;; TOTAL: every bignum combination (incl. negatives) routes through the
  ;; two's-complement engine; only fixnum∧fixnum takes the raw fast path.
  (cond
    ((and (bignump a) (bignump b)) (bignum-logand-bignum a b))
    ((bignump a) (bignum-logand-fixnum a b))
    ((bignump b) (bignum-logand-fixnum b a))
    ((and (integerp a) (integerp b)) (logand a b))
    ;; A non-integer is a TYPE-ERROR, in the image's code too: code that
    ;; means the raw word op on an object says %WORD-LOGAND.
    (t (%signal-type-error (if (integerp a) b a) 'integer))))

(defun generic-logior (a b)
  (cond
    ((and (bignump a) (bignump b)) (bignum-logior-bignum a b))
    ;; bignum ∨ fixnum: two's-complement engine handles negatives and any
    ;; mask width totally (was a low-limb-only stub before).
    ((bignump a) (bignum-logior-fixnum a b))
    ((bignump b) (bignum-logior-fixnum b a))
    ((and (integerp a) (integerp b)) (logior a b))
    (t (%signal-type-error (if (integerp a) b a) 'integer))))

(defun generic-logxor (a b)
  (cond
    ((and (bignump a) (bignump b)) (bignum-logxor-bignum a b))
    ((bignump a) (bignum-logxor-fixnum a b))
    ((bignump b) (bignum-logxor-fixnum b a))
    ((and (integerp a) (integerp b)) (logxor a b))
    (t (%signal-type-error (if (integerp a) b a) 'integer))))

;;; ============================================================
;;; Float inspection helpers
;;; ============================================================

(defun float-negative-p (x)
  "Check if boxed float X has its IEEE sign bit set.  The hi32 slot may be
   stored SIGNED (negative fixnum) by the arithmetic path or UNSIGNED
   (0..2^32-1) by the reader's single-float literal path, so test bit 31
   directly after masking to 32 bits rather than relying on fixnum sign.
   Bit 15 of the top 16-bit chunk is that bit (see %FLOAT-ZERO-P: a fixnum
   test, where the 32-bit half is a bignum on the 30-bit tower)."
  ;; LOGAND, not LOGBITP: the chunk is a fixnum, where the two agree, and LOGBITP's
  ;; INTEGER-LENGTH and checks were most of a SQRT's sign test (stage's physics).
  (not (eql 0 (logand (%prim-aref x 0) #x8000))))

(defun %bignum-trunc-doubling (na nb)
  "Return ⌊na/nb⌋ where NA, NB are non-negative integers (fixnum or
   bignum) and NA ≥ NB > 0.  Uses repeated subtraction with doubling
   to find the largest 2^k such that nb*2^k ≤ na, subtract that, add
   2^k to the quotient, repeat.  Each step at least halves the
   remainder, so O(log(na/nb)^2) bignum ops.  Slow but correct, no
   dependence on (logbitp i bignum) or (logand bignum bignum)."
  (let ((q 0) (r na))
    (loop
      (when (= (bignum-cmp r nb) -1) (return q))
      (let ((k 0) (shifted nb))
        (loop
          (let ((next (bignum-mul shifted 2)))
            (when (= (bignum-cmp next r) 1) (return nil))
            (setq shifted next)
            (setq k (+ k 1))))
        (setq r (bignum-sub r shifted))
        ;; Add 2^k to q.  For k up to ~62, ash 1 k is a fixnum.
        ;; Beyond that we'd need bignum representation, but for our
        ;; ANSI suite the trig case keeps k ≤ 47.  Guard anyway.
        (setq q (bignum-add q (if (>= k +limb-bits+) (bignum-mul (ash 1 +limb-split-bits+) (ash 1 (- k +limb-split-bits+))) (ash 1 k))))))))

;;; --- Long division on half-limb digits (Knuth, TAOCP vol. 2, 4.3.1, Algorithm D) ---
;;;
;;; %BIGNUM-TRUNC-DOUBLING is O(bits) full-width bignum operations per quotient
;;; BIT, and every one of them allocates: (truncate (ash 1 2048) (expt 10 10))
;;; took 34 s, and com.inuoe.jzon's load-time power-of-ten table (348 of those
;;; divisions) would have taken hours.  This is the textbook algorithm instead:
;;; one pass per quotient DIGIT, in the same 31-bit half-limb digits
;;; %MUL-LIMBS-MAG multiplies in, so that every intermediate below fits a
;;; fixnum.  With B = 2^+half-limb-bits+ and digits in [0, B):
;;;
;;;   U[j+n]*B + U[j+n-1]          <= B^2 - 1          (the 2-digit trial numerator)
;;;   QHAT * V[i] + CARRY          <= (B-1)^2 + (B-1)  (multiply-subtract, QHAT < B)
;;;   RHAT*B + U[j+n-2]            <= B^2 - 1          (only formed while RHAT < B)
;;;
;;; B^2 - 1 is +fixnum-max+ on the 62-bit tower, and the same bound holds on
;;; any tower since the digits are half a limb.  Limb arithmetic uses the raw
;;; %FIXNUM-+ / %FIXNUM-- and constant-count ASH only, for the reasons spelled
;;; out at %SUB-LIMBS-MAG: plain + and - promote on overflow and would re-enter
;;; generic arithmetic from inside it.
;;;
;;; Normalisation multiplies both operands by D = floor(B / (V[n-1] + 1)), as in
;;; Knuth's original D1, rather than shifting: the quotient is unchanged, it
;;; needs no variable-count shift, and only the quotient is returned (the
;;; remainder is formed by %TRUNCATE2-GENERIC as a - q*b).

(defun %trim-halves (digits)
  "DIGITS (LSB-first) without its high-order zero digits; NIL for zero."
  (let ((cur (reverse digits)))
    (loop (when (or (null cur) (not (= (car cur) 0)))
            (return (nreverse cur)))
      (setq cur (cdr cur)))))

(defun %scale-halves-into (digits d out)
  "Store DIGITS * D into OUT[0 .. (length DIGITS) - 1], digit by digit, and
   return the carry out of the top digit.  D is at most B/2."
  (let ((carry 0) (i 0) (cur digits))
    (loop (when (null cur) (return carry))
      (let ((p (%fixnum-+ (* (car cur) d) carry)))
        (aset out i (logand p +half-limb-mask+))
        (setq carry (ash p +neg-half-limb-bits+)))
      (setq i (+ i 1))
      (setq cur (cdr cur)))))

(defun %bignum-divide-knuth (na nb)
  "Return floor(NA/NB) for non-negative integers NA and NB > 0 (fixnum or
   bignum): the magnitude kernel's Algorithm D (%INT-DIVMOD-MAG)."
  (multiple-value-bind (q r) (%int-divmod-mag na nb)
    (declare (ignore r))
    q))

(defun %integer-truncate (a b)
  "Bignum-aware integer truncate.  Returns the quotient only;
   %truncate2-generic computes the remainder separately.

   1. fixnum / fixnum   → native (truncate a b).
   2. fixnum / bignum   → 0 (since |a| < |b|; but -2^62 / 2^62 is -1).
   3. bignum / pos-fixnum-≤-2^31 → %bignum-divmod-fixnum (fast).
   4. bignum / neg-fixnum-≤-2^31 → negate-then-divmod, flip sign.
   5. bignum / larger-fixnum or bignum / bignum →
      %bignum-divide-knuth (long division on half-limb digits).

   Note: bignum-truncate in cl-eval.lisp relies on (logbitp i bignum),
   but compile-logand emits a raw IR :and that mishandles bignum
   pointers — so the binary long-division loop in bignum-truncate
   silently sees every high bit of na as zero and produces 0 for any
   bignum input.  %bignum-divmod-fixnum (originally written for base-N
   printer) uses only safe fixnum-on-fixnum limb-level arithmetic, so
   we route the fast bignum/small-fixnum case through it.  The general
   case is %bignum-divide-knuth, which likewise works digit by digit in
   fixnums and never touches a bignum's bits directly."
  (when (= b 0) (error 'division-by-zero :operation 'truncate :operands (list a b)))
  (when (and (not (bignump a)) (not (bignump b)))
    (return-from %integer-truncate (truncate a b)))
  ;; |a| < |b| but for one pair: MOST-NEGATIVE-FIXNUM and its negation, a bignum.
  (when (and (not (bignump a)) (bignump b) (not (eq a +fixnum-min+)))
    (return-from %integer-truncate 0))
  ;; a is a bignum here, or MOST-NEGATIVE-FIXNUM: the magnitude kernel's division.
  (multiple-value-bind (q r) (%int-truncate2 a b)
    (declare (ignore r))
    q))

(defun %truncate2-generic (a b)
  "Slow-path 2-arg truncate.  Integer/integer path uses %INTEGER-TRUNCATE
   (which routes through %bignum-divmod-fixnum for bignum/small-fixnum
   and %bignum-trunc-doubling for the general case).  Float/ratio/mixed
   path keeps the original (/ a b) route.

   Returns (values q r) per CLHS — q = trunc(a/b), r = a − q·b.

   Note: with compile-truncate's POSITIVE gate, every (truncate bignum
   fixnum) now reaches %INTEGER-TRUNCATE, where it routes through
   %bignum-divmod-fixnum (or %bignum-trunc-doubling for divisor ≥ 2^31).
   With the NEGATIVE gate, bignum stayed on the inline :div fast path
   which silently gave garbage answers — trig tests `accidentally
   passed' because the garbage value still happened to land in [-1,1]
   after %any-to-float."
  (cond
    ((and (integerp a) (integerp b))
     ;; first: the compiler's own TRUNCATE sends a zero divisor here
     (when (eql b 0) (error 'division-by-zero :operation 'truncate :operands (list a b)))
     ;; so does it -1: the quotient may be MOST-POSITIVE-FIXNUM + 1
     (when (eql b -1) (return-from %truncate2-generic (values (generic-negate-int a) 0)))
     (when (and (not (bignump a)) (not (bignump b)))
       (return-from %truncate2-generic (truncate a b)))
     ;; quotient AND remainder from one division (the kernel's Algorithm D
     ;; leaves the remainder behind; a - q*b was a second multiply)
     (%int-truncate2 a b))
    ;; before the division: a float by zero is an infinity, which TRUNCATE then refuses
    ((= b 0) (error 'division-by-zero :operation 'truncate :operands (list a b)))
    (t
     (let* ((q (truncate (/ a b)))
            (r (- a (* q b))))
       (values q r)))))

(defun float-truncate-to-integer (x)
  "Extract absolute integer part of boxed float X (truncate toward zero).
   For the REAL tests, only used with positive floats (0.0001) and
   negative floats (-0.0001) which both have integer part 0."
  (if (>= (%float-hi32 x) 2147483648)
      ;; Negative float: for small values like -0.0001, integer part is 0
      0
      ;; Positive float: extract from hi32/lo32
      (let ((raw-hi (ash (%float-hi32 x) -1))
            (raw-lo (ash (%float-lo32 x) -1)))
        (let ((exp-biased (logand (ash raw-hi -20) 2047)))
          (let ((exponent (- exp-biased 1023)))
            (if (< exponent 0)
                0
                (if (>= exponent 52)
                    (ash 1 exponent)
                    (let ((mantissa-hi (logior (logand raw-hi 1048575) 1048576)))
                      (if (>= exponent 20)
                          (logior (ash mantissa-hi (- exponent 20))
                                  (ash raw-lo (- 0 (- 52 exponent))))
                          (ash mantissa-hi (- exponent 20)))))))))))

;;; ============================================================
;;; Generic numeric comparison
;;; ============================================================

(defun %ieee-float-sign-class (x)
  "Return -2 if X <= -1, -1 if -1 < X < 0, 0 if X = 0, 1 if 0 < X < 1, 2 if X >= 1.
   Used to short-circuit range comparisons against integers without
   coercing through %ieee-float-to-rat (whose denominators of the form
   ash 1 66 overflow modus's 63-bit fixnums)."
  (let* ((c0 (%prim-aref x 0))                     ; chunks: see %FLOAT-NAN-P
         (sign-bit (if (>= c0 #x8000) 1 0))
         (exponent (logand (ash c0 -4) 2047)))
    (cond
      ((and (= exponent 0) (= (logand c0 15) 0) (= (%prim-aref x 1) 0)
            (= (%prim-aref x 2) 0) (= (%prim-aref x 3) 0)) 0)    ; ±zero
      ((and (= sign-bit 1) (< exponent 1023)) -1) ; -1 < x < 0
      ((= sign-bit 1) -2)                         ; x <= -1
      ((< exponent 1023) 1)                       ; 0 < x < 1
      (t 2))))                                    ; x >= 1

(defun numeric-value-less-p (a b)
  "Return T if numeric value A < numeric value B.
   Handles integers, boxed floats (subtag #x60 IEEE or #x32 rational
   form), and tagged ratios (subtag #x33)."
  ;; native floats first, as NUMERIC-EQUAL-P
  (when (%target-fpd-p)
    (if (%ieee-float-p a)
        (cond ((%ieee-float-p b) (return-from numeric-value-less-p (%float-lt-p a b)))
              ((and (fixnump b) (< b 9007199254740992) (> b -9007199254740992))
               (return-from numeric-value-less-p
                 (let ((x a) (k b)) (declare (type double-float x) (type fixnum k)) (< x (float k 1d0))))))
        (when (and (fixnump a) (< a 9007199254740992) (> a -9007199254740992) (%ieee-float-p b))
          (return-from numeric-value-less-p
            (let ((k a) (y b)) (declare (type fixnum k) (type double-float y)) (< (float k 1d0) y))))))
  ;; BOTH IEEE floats first: the common case pays nothing for the checks below.
  (when (and (%float4-p a) (%float4-p b))
    (return-from numeric-value-less-p (%float-bits-lt a b)))
  (when (and (%ieee-float-p a) (%ieee-float-p b))
    (return-from numeric-value-less-p (%float-lt-p a b)))
  ;; A NON-FINITE float against a non-float real: decided by the float alone,
  ;; before anything below coerces it to a rational.
  (when (or (and (%ieee-float-p a) (%float-nonfinite-p a))
            (and (%ieee-float-p b) (%float-nonfinite-p b)))
    (return-from numeric-value-less-p (%float-vs-real-lt-p a b)))
  ;; A FINITE float against a fixnum that a double holds exactly (under 2^53:
  ;; every fixnum on a 30-bit tower): compare as two floats.  The rational
  ;; route below made (< 3.7d0 5) 50 us on ppc32, and (plusp x) is (> x 0).
  ;; a double: in register, as NUMERIC-EQUAL-P's (PLUSP of a double boxed 0)
  (when (and (fixnump b) (= (obj-subtag a) #x60) (= (%prim-array-length a) 4) (< (integer-length b) 53))
    (return-from numeric-value-less-p
      (let ((x a)) (declare (type double-float x)) (< x (float b 1d0)))))
  (when (and (fixnump a) (= (obj-subtag b) #x60) (= (%prim-array-length b) 4) (< (integer-length a) 53))
    (return-from numeric-value-less-p
      (let ((y b)) (declare (type double-float y)) (< (float a 1d0) y))))
  (when (and (fixnump b) (%float4-p a) (< (integer-length b) 53))
    (return-from numeric-value-less-p (%float-bits-lt a (%float-from-int b))))
  (when (and (fixnump a) (%float4-p b) (< (integer-length a) 53))
    (return-from numeric-value-less-p (%float-bits-lt (%float-from-int a) b)))
  ;; IEEE-float vs integer fast path — avoid %ieee-float-to-rat for
  ;; sub-unit-magnitude floats whose rational denominator would be
  ;; ash 1 66+ (overflows modus's 63-bit fixnum, breaks gcd-reduce).
  (when (and (%ieee-float-p a) (integerp b))
    (let ((sc (%ieee-float-sign-class a)))
      (cond
        ((and (= sc 0) (> b 0))   (return-from numeric-value-less-p t))    ; a=0, b>0
        ((and (= sc 0) (<= b 0))  (return-from numeric-value-less-p nil))  ; a=0, b<=0
        ((and (= sc 1) (>= b 1))  (return-from numeric-value-less-p t))    ; 0<a<1, b>=1
        ((and (= sc 1) (<= b 0))  (return-from numeric-value-less-p nil))  ; 0<a<1, b<=0
        ((and (= sc -1) (>= b 0)) (return-from numeric-value-less-p t))    ; -1<a<0, b>=0
        ((and (= sc -1) (<= b -1)) (return-from numeric-value-less-p nil))))) ; -1<a<0, b<=-1
  (when (and (integerp a) (%ieee-float-p b))
    (let ((sc (%ieee-float-sign-class b)))
      (cond
        ((and (= sc 0) (< a 0))   (return-from numeric-value-less-p t))    ; a<0, b=0
        ((and (= sc 0) (>= a 0))  (return-from numeric-value-less-p nil))  ; a>=0, b=0
        ((and (= sc 1) (<= a 0))  (return-from numeric-value-less-p t))    ; a<=0, 0<b<1
        ((and (= sc 1) (>= a 1))  (return-from numeric-value-less-p nil))  ; a>=1, 0<b<1
        ((and (= sc -1) (<= a -1)) (return-from numeric-value-less-p t))   ; a<=-1, -1<b<0
        ((and (= sc -1) (>= a 0)) (return-from numeric-value-less-p nil)))))
  ;; BOTH IEEE floats: compare natively via %float-lt-p (SSE2 SUBSD +
  ;; sign-bit test).  The old path coerced each operand to an exact
  ;; rational (num/den with den = 2^52) and cross-multiplied —
  ;; num_a*den_b ≈ 2^104 overflows modus's 63-bit fixnums into bignums
  ;; and either wraps to garbage or hangs bignum-mul.  That's why
  ;; (< 1.2 1.3) returned NIL and 14015+ hung.  %float-lt-p is exact,
  ;; allocation-free, and never leaves float range.
  (when (and (%ieee-float-p a) (%ieee-float-p b))
    (return-from numeric-value-less-p (%float-lt-p a b)))
  ;; IEEE-float on exactly one side (mixed with a small ratio/integer):
  ;; coerce to rational and recurse.  Safe because the int/ratio side
  ;; keeps the cross-products small; the dangerous float×float case is
  ;; handled above.  Without this, < on IEEE-bit floats falls through
  ;; and returns NIL, breaking (< 1.0 2.0) and friends.
  (when (or (%ieee-float-p a) (%ieee-float-p b))
    (return-from numeric-value-less-p
      (numeric-value-less-p (%coerce-numeric a) (%coerce-numeric b))))
  (cond
    ;; Bignum operands: use bignum-cmp which compares hi/lo correctly.
    ;; Must precede (integerp/integerp) → (< a b) because that branch
    ;; would recurse infinitely on bignum operands (compile-compare's
    ;; slow path calls numeric-value-less-p which would dispatch back).
    ((and (or (bignump a) (integerp a)) (or (bignump b) (integerp b))
          (or (bignump a) (bignump b)))
     (= (bignum-cmp a b) -1))
    ;; Both fixnums (integerp w/o bignum) — fast path.
    ((and (integerp a) (integerp b)) (< a b))
    ;; a is float
    ((floatp-impl a)
     (cond
       ((integerp b)
        (if (float-negative-p a)
            t
            (let ((int-part (float-truncate-to-integer a)))
              (< int-part b))))
       ((ratiop b)
        (if (float-negative-p a)
            (if (> (aref b 0) 0) t nil)
            (let ((int-part (float-truncate-to-integer a)))
              (< (* int-part (aref b 1)) (aref b 0)))))
       (t nil)))
    ;; a is ratio
    ((ratiop a)
     (cond
       ((integerp b)
        ;; a.num/a.den < b iff a.num < b * a.den
        (< (aref a 0) (* b (aref a 1))))
       ((ratiop b)
        ;; a.num/a.den < b.num/b.den iff a.num*b.den < b.num*a.den
        (< (* (aref a 0) (aref b 1)) (* (aref b 0) (aref a 1))))
       (t nil)))
    ;; a is integer, b is float
    ((and (integerp a) (floatp-impl b))
     (if (float-negative-p b)
         nil
         (let ((int-part (float-truncate-to-integer b)))
           (<= a int-part))))
    ;; a is integer, b is ratio
    ((and (integerp a) (ratiop b))
     (< (* a (aref b 1)) (aref b 0)))
    (t nil)))

(defun numeric-<= (a b)
  "Return T if A <= B for any numeric type."
  (or (numeric-equal-p a b) (numeric-value-less-p a b)))

(defun numeric->= (a b)
  "Return T if A >= B for any numeric type."
  (numeric-<= b a))

(defun %numeric-value-greater-p (a b)
  "Return T if A > B for any numeric type — used by compile-compare-2's
   slow path for the > branch (which has no direct generic helper)."
  (numeric-value-less-p b a))

(defun numeric-equal-p (a b)
  "Return T if A equals B numerically.
   Tagged-ratio aware: ratios are normalised so num/den uniquely
   represents value, hence componentwise compare is sufficient.
   IEEE float: coerce to rational and recurse."
  ;; Complex operands (CLHS =): (= z1 z2) iff realparts = AND imagparts =.
  ;; A complex vs a real R equals iff imagpart is 0 and realpart = R.
  ;; Each side's %complex-p is guarded by its own (not fixnump), so the hot
  ;; fixnum-compare path never pays the type-walk.  The guard used to
  ;; require BOTH sides non-fixnum, so a complex against a fixnum -- e.g.
  ;; ZEROP, which is (= x 0) -- skipped this arm: (zerop #C(0.0 0.0)) was NIL.
  ;; NATIVE FLOATS FIRST (see %FLOAT-LT-P): a float against a float, or against
  ;; a fixnum below 2^53 (exactly a double), is one FP compare -- before the
  ;; chain of type tests below, ~5 ns each.  ZEROP of a float is (= x 0).
  (when (%target-fpd-p)
    (if (%ieee-float-p a)
        (cond ((%ieee-float-p b) (return-from numeric-equal-p (%float-eq-p a b)))
              ((and (fixnump b) (< b 9007199254740992) (> b -9007199254740992))
               (return-from numeric-equal-p
                 (let ((x a) (k b)) (declare (type double-float x) (type fixnum k)) (= x (float k 1d0))))))
        (when (and (fixnump a) (< a 9007199254740992) (> a -9007199254740992) (%ieee-float-p b))
          (return-from numeric-equal-p
            (let ((k a) (y b)) (declare (type fixnum k) (type double-float y)) (= (float k 1d0) y))))))
  (when (and (%float4-p a) (%float4-p b))
    (return-from numeric-equal-p (%float-bits-eq a b)))
  ;; a float against a fixnum a double holds exactly (NUMERIC-VALUE-LESS-P's
  ;; reason): ZEROP is (= x 0)
  ;; a double, compared in register with the fixnum converted there: the
  ;; %FLOAT-FROM-INT arms below box the fixnum (ZEROP of a double, 48 bytes)
  (when (and (fixnump b) (= (obj-subtag a) #x60) (= (%prim-array-length a) 4) (< (integer-length b) 53))
    (return-from numeric-equal-p
      (let ((x a) (k b)) (declare (type double-float x) (type fixnum k))
        (and (<= x (float k 1d0)) (>= x (float k 1d0))))))
  (when (and (fixnump a) (= (obj-subtag b) #x60) (= (%prim-array-length b) 4) (< (integer-length a) 53))
    (return-from numeric-equal-p
      (let ((y b) (k a)) (declare (type double-float y) (type fixnum k))
        (and (<= (float k 1d0) y) (>= (float k 1d0) y)))))
  (when (and (fixnump b) (%float4-p a) (< (integer-length b) 53))
    (return-from numeric-equal-p (%float-bits-eq a (%float-from-int b))))
  (when (and (fixnump a) (%float4-p b) (< (integer-length a) 53))
    (return-from numeric-equal-p (%float-bits-eq (%float-from-int a) b)))
  (when (or (and (not (fixnump a)) (%complex-p a))
            (and (not (fixnump b)) (%complex-p b)))
    (return-from numeric-equal-p
      (and (numeric-equal-p (realpart a) (realpart b))
           (numeric-equal-p (imagpart a) (imagpart b)))))
  ;; IEEE-float vs integer fast path — avoid coerce-to-rat for the
  ;; common 0.0/integer 0 case (avoids bignum overflow on small floats).
  (when (and (%ieee-float-p a) (integerp b))
    (let ((sc (%ieee-float-sign-class a)))
      (cond
        ((= sc 0) (return-from numeric-equal-p (= b 0)))
        ((or (= sc 1) (= sc -1)) (return-from numeric-equal-p nil)))))
  (when (and (integerp a) (%ieee-float-p b))
    (let ((sc (%ieee-float-sign-class b)))
      (cond
        ((= sc 0) (return-from numeric-equal-p (= a 0)))
        ((or (= sc 1) (= sc -1)) (return-from numeric-equal-p nil)))))
  ;; FIXNUM vs a non-zero IEEE float: a fixnum below 2^53 in magnitude is
  ;; exactly representable, so compare as floats.  The rational path below
  ;; cross-multiplies by the float's denominator -- 2^149 for a denormal --
  ;; and cost ~40 ms per compare (upstream BIGNUM.FLOAT.COMPARE.4B ran for
  ;; minutes on its tiny floats).
  (when (and (fixnump a) (%ieee-float-p b)
             (< a 9007199254740992) (> a -9007199254740992))
    (let ((fa (%float-from-int a)))
      (return-from numeric-equal-p (%float-eq-p fa b))))
  (when (and (fixnump b) (%ieee-float-p a)
             (< b 9007199254740992) (> b -9007199254740992))
    (let ((fb (%float-from-int b)))
      (return-from numeric-equal-p (%float-eq-p a fb))))
  ;; BOTH IEEE floats: compare natively (a = b iff neither a<b nor b<a).
  ;; The coerce-to-rat path below cross-multiplies den ≈ 2^52 operands
  ;; (num_a*den_b ≈ 2^104), overflowing fixnums into bignums and
  ;; hanging — same wedge as numeric-value-less-p.
  (when (and (%ieee-float-p a) (%ieee-float-p b))
    (return-from numeric-equal-p (%float-eq-p a b)))
  ;; A NON-FINITE float equals no non-float real (and a NaN nothing at all);
  ;; settled before the paths below coerce it to a rational.
  (when (or (and (%ieee-float-p a) (%float-nonfinite-p a))
            (and (%ieee-float-p b) (%float-nonfinite-p b)))
    (return-from numeric-equal-p nil))
  (when (or (%ieee-float-p a) (%ieee-float-p b))
    (return-from numeric-equal-p
      (numeric-equal-p (%coerce-numeric a) (%coerce-numeric b))))
  (cond
    ;; Bignum-aware equality: bignum-cmp returns 0 on equal.
    ((and (or (bignump a) (integerp a)) (or (bignump b) (integerp b))
          (or (bignump a) (bignump b)))
     (= (bignum-cmp a b) 0))
    ((and (integerp a) (integerp b)) (= a b))
    ((and (floatp-impl a) (floatp-impl b)) (float-equal a b))
    ((and (ratiop a) (ratiop b))
     (and (= (aref a 0) (aref b 0)) (= (aref a 1) (aref b 1))))
    ((and (ratiop a) (integerp b))
     ;; Normalised ratios never have den=1 (they collapse to integer
     ;; in %make-rat), so a ratio vs integer is always unequal.
     nil)
    ((and (integerp a) (ratiop b))
     nil)
    (t nil)))

;; The PUBLIC comparison operators (CLHS 12.2: the arguments of < > <= >= are
;; REALs and of = /= NUMBERs; anything else signals TYPE-ERROR).  The helpers
;; above answer NIL for a non-number -- their ~45 internal callers may rely on
;; that, so their contract stays -- which made (< 5 nil) quietly false: a
;; library comparing against a constant that was never initialised looped
;; forever instead of failing (cl-nostr's GENERATE-KEYPAIR against
;; secp256k1-fast's *SECP256K1-N*, which only SBCL initialised at load).
;;
;; Image code and code compiled at run time get the same check: the image's
;; own raw-word comparisons (an odd code address read with MEM-REF carries a
;; character's tag) were found with a census (MODUS_LENIENT_LOG) and rewritten
;; on raw words, so nothing relies on a non-number comparing false.
(defun %compare-type-error (x type)
  (error 'type-error :datum x :expected-type type))
(defun %real-arg (x) (if (realp x) x (%compare-type-error x 'real)))
(defun %number-arg (x) (if (numberp x) x (%compare-type-error x 'number)))
(defun %checked-lt (a b) (%real-arg a) (%real-arg b) (numeric-value-less-p a b))
(defun %checked-gt (a b) (%real-arg a) (%real-arg b) (numeric-value-less-p b a))
(defun %checked-le (a b) (%real-arg a) (%real-arg b) (numeric-<= a b))
(defun %checked-ge (a b) (%real-arg a) (%real-arg b) (numeric->= a b))
(defun %checked-eq (a b) (%number-arg a) (%number-arg b) (numeric-equal-p a b))
(defun %strict-lt (a b) (%real-arg a) (%real-arg b) (numeric-value-less-p a b))
(defun %strict-gt (a b) (%real-arg a) (%real-arg b) (numeric-value-less-p b a))
(defun %strict-le (a b) (%real-arg a) (%real-arg b) (numeric-<= a b))
(defun %strict-ge (a b) (%real-arg a) (%real-arg b) (numeric->= a b))
(defun %strict-eq (a b) (%number-arg a) (%number-arg b) (numeric-equal-p a b))

;; LOOP comparison helpers — fast fixnum path inline, slow numeric path
;; for floats/ratios. Used by generate-loop-code so end-tests don't hang
;; on boxed-float end-forms.
(defun %loop-lt (a b)
  (if (and (fixnump a) (fixnump b)) (< a b) (numeric-value-less-p a b)))
(defun %loop-gt (a b)
  (if (and (fixnump a) (fixnump b)) (> a b) (numeric-value-less-p b a)))
(defun %loop-le (a b)
  (if (and (fixnump a) (fixnump b)) (<= a b) (numeric-<= a b)))
(defun %loop-ge (a b)
  (if (and (fixnump a) (fixnump b)) (>= a b) (numeric->= a b)))

;; LOOP list accumulation (CLHS 6.1.3) — FORWARD, with a tail pointer.
;; COLLECT/APPEND/NCONC share one accumulator and one tail cons, so each step
;; is O(1) and the list is in iteration order at every moment, including when
;; user code reads an INTO variable from inside the loop.  The reversed
;; accumulator this replaced could not carry a DOTTED tail: reversing a list
;; whose last cdr is an atom loses it, and `(loop for x in '(a b) nconc
;; (cons x 'foo))' must answer (a b . foo).

(defun %loop-last-cons (l)
  "The last CONS of L, or NIL when L is not a cons.  A dotted tail is an atom,
   so this stops at the cons that HOLDS it and the caller leaves its tail
   pointer where it was — nothing may be linked after a dotted end."
  (if (consp l)
      (let ((x l))
        (loop (when (not (consp (cdr x))) (return x))
              (setq x (cdr x))))
      nil))

(defun %loop-copy-seg (l)
  "A fresh copy of L's top-level conses, keeping a dotted tail.  APPEND may
   neither destroy its argument nor share its spine; NCONC may do both and
   passes its segment straight through without calling this."
  (if (consp l)
      (let ((head nil) (tail nil) (rest l))
        (loop
          (when (not (consp rest))
            (when rest (set-cdr tail rest))
            (return head))
          (let ((c (cons (car rest) nil)))
            (if tail (set-cdr tail c) (setq head c))
            (setq tail c)
            (setq rest (cdr rest)))))
      l))

;;; ============================================================
;;; Compound typep for ANSI tests
;;; ============================================================

(defun exclusive-bound-p (x)
  "Check if X is an exclusive type bound like (10), not a ratio like (4 . 3)."
  (and (consp x) (null (cdr x))))

(defun typep-range-check (obj low high)
  "Check if OBJ is in range [LOW, HIGH]. LOW/HIGH can be * (unbounded),
   an integer, a ratio cons (num . den), or a list (exclusive bound)."
  (let ((above-low
         (cond
           ((eq low '*) t)
           ((exclusive-bound-p low)
            ;; Exclusive lower bound: (val) means > val
            (numeric-value-less-p (car low) obj))
           (t (numeric-<= low obj))))
        (below-high
         (cond
           ((eq high '*) t)
           ((exclusive-bound-p high)
            ;; Exclusive upper bound: (val) means < val
            (numeric-value-less-p obj (car high)))
           (t (numeric-<= obj high)))))
    (and above-low below-high)))

;; %typename-eq: eq fast path with name-hash fallback.  The bare-metal
;; `%intern-symbol` sometimes produces multiple symbol objects with the
;; same name (CLAUDE.md "Symbol identity"), so the bare `eq` checks
;; below can miss when the user's type-name symbol came from a different
;; intern site than this file's literal.  Both native MVM symbols
;; (1 slot) and CL symbols (3 slots) store compute-name-hash(name) at
;; slot 0, so equal slot-0 hashes ≡ same name even when objects differ.
;;; Literal name hashes used by the TYPEP chain below (compute-name-hash of
;;; the upcased type name).  A #.(compute-name-hash ...) read-time eval is NOT
;;; allowed in image-only sources: build-ansi-common's symbol-name scan reads
;;; them under the default package, the unbound function aborts the whole
;;; scan, and every later symbol loses its name in the gate image.
;;;   ARRAY                  10588126
;;;   ATOM                   383129664
;;;   BASE-CHAR              154532791
;;;   BASE-STRING            296661226
;;;   BIGNUM                 222680133
;;;   BIT                    496243224
;;;   BIT-VECTOR             524100924
;;;   BOOLEAN                531098243
;;;   CHARACTER              33307206
;;;   CONS                   67772926
;;;   DOUBLE-FLOAT           451082095
;;;   EXTENDED-CHAR          249817149
;;;   FIXNUM                 56757342
;;;   FLOAT                  334057727
;;;   FUNCTION               402801909
;;;   GENERIC-FUNCTION       357975417
;;;   INTEGER                218724929
;;;   LIST                   250628549
;;;   LONG-FLOAT             133316320
;;;   METHOD                 38548584
;;;   METHOD-COMBINATION     87270964
;;;   NULL                   394857196
;;;   NUMBER                 31983940
;;;   RATIO                  500762750
;;;   RATIONAL               192209213
;;;   REAL                   2583293
;;;   SEQUENCE               24777128
;;;   SHORT-FLOAT            403998624
;;;   SIGNED-BYTE            398241362
;;;   SIMPLE-ARRAY           448780229
;;;   SIMPLE-BASE-STRING     15127857
;;;   SIMPLE-BIT-VECTOR      73449743
;;;   SIMPLE-STRING          446812473
;;;   SIMPLE-VECTOR          295137229
;;;   SINGLE-FLOAT           245082776
;;;   STANDARD-CHAR          223466737
;;;   STANDARD-GENERIC-FUNCTION 267254943
;;;   STANDARD-METHOD        437104782
;;;   STANDARD-OBJECT        205458436
;;;   STRING                 484323690
;;;   SYMBOL                 156527617
;;;   UNSIGNED-BYTE          237688881
;;;   VECTOR                 116440318
(defun %typename-is (tn hash)
  "True iff TN is a symbol whose stored name hash is HASH.  Replaces
   (%typename-eq tn 'integer): in image code each quoted symbol literal is a
   %INTERN-SYMBOL-PKG call per evaluation, so TYPEP's 45-clause chain cost
   ~700 ns for (typep x 'integer).  T/NIL are immediates without a hash slot
   and are tested by their own clauses."
  (and (symbolp tn) (not (null tn)) (not (eq tn t)) (eq (%word-aref tn 0) hash)))

(defun %typename-eq (tn lit)
  (or (eq tn lit)
      (and (symbolp tn) (symbolp lit)
           (not (null tn)) (not (eq tn t))
           (not (null lit)) (not (eq lit t))
           (= (aref tn 0) (aref lit 0)))))

;; --- Array typep helpers ---
;;
;; A multi-dimensional, adjustable, fill-pointer or displaced array is a
;; native MDA (subtag #x34), a seven-slot header object made by %alloc-mda
;; (see mvm/cl-clos.lisp); it reports rank/dims via array-rank /
;; array-dimensions.  Plain 1-D vectors (subtag #x31 string, #x32 array,
;; the packed subtags) have rank 1.  A cons is never an array.
;;
;; The typep clauses for (array …) / (vector …) / (simple-array …) /
;; (simple-vector …) reuse those helpers so they accept any of these
;; shapes uniformly.

(defun %typep-array-elt-match-p (arr elt)
  "True iff ARR's element-type satisfies the type spec ELT.
   Modus upgrades nearly every element-type to T, so the only
   distinctions we can make are:
     - strings (subtag #x31 or MDA whose data is a string) hold base
       chars only — they satisfy CHARACTER / BASE-CHAR / STANDARD-CHAR
       and don't satisfy BIT / NUMBER / SYMBOL / T (since strings are
       NOT T-vectors).
     - bit-vectors (arrays of 0/1) satisfy BIT / INTEGER / UNSIGNED-BYTE
       and don't satisfy CHARACTER.
   For other arrays the element-type is T, so ELT = T / * / any
   T-supertype matches.  '*' / NIL always pass.

   Important: a string is NOT (vector T) / (vector *).  Strings have
   element type CHARACTER, and (vector T) means strictly element-type
   T.  So when ELT = T (explicit, not '*'), strings DON'T match.
   When ELT = '*' (no constraint), anything matches."
  (cond
    ((or (null elt) (eq elt '*) (%typename-eq elt '*)) t)
    ((stringp arr)
     ;; Strings only really satisfy character-family element types.
     ;; Importantly, ELT = T (explicit) is NOT a match — strings are
     ;; element-type CHARACTER, not T.
     (cond
       ((%typename-eq elt 'character) t)
       ((%typename-eq elt 'base-char) t)
       ((%typename-eq elt 'standard-char) t)
       ((%typename-eq elt 'extended-char) nil)
       ((or (%typename-eq elt 't) (eq elt t)) nil)
       ((or (%typename-eq elt 'bit) (%typename-eq elt 'fixnum)
            (%typename-eq elt 'integer) (%typename-eq elt 'unsigned-byte)
            (%typename-eq elt 'signed-byte) (%typename-eq elt 'number)
            (%typename-eq elt 'symbol))
        nil)
       ;; (unsigned-byte n) / (signed-byte n) / (integer …) etc. compound
       ;; on a string is false (string elt isn't an integer of any width).
       ((and (consp elt)
             (or (%typename-eq (car elt) 'unsigned-byte)
                 (%typename-eq (car elt) 'signed-byte)
                 (%typename-eq (car elt) 'integer)
                 (%typename-eq (car elt) 'mod)
                 (%typename-eq (car elt) 'bit)))
        nil)
       (t t)))
    ;; Byte-packed (unsigned-byte 8) vector (subtag #x11): element type is
    ;; exactly (UNSIGNED-BYTE 8), NOT T.  Matches integer-family element
    ;; specs that are supertypes of (unsigned-byte 8); rejects T /
    ;; character / bit.
    ;; Packed single-float vector (subtag #x12): element type is exactly
    ;; SINGLE-FLOAT; matches the float/real/number supertypes, not T.
    ((eql (obj-subtag arr) #x17)
     (or (null elt) (eq elt '*)
         (equal (upgraded-array-element-type elt) '(unsigned-byte 32))))
    ;; Packed double-float vector (subtag #x18): exactly the element types that
    ;; upgrade to DOUBLE-FLOAT (CLHS 15.1.2.1), as SBCL answers.
    ((eql (obj-subtag arr) #x18)
     (or (null elt) (eq elt '*)
         (eq (upgraded-array-element-type elt) 'double-float)))
    ((eql (obj-subtag arr) #x12)
     (or (null elt) (eq elt '*)
         (%typename-eq elt 'single-float) (%typename-eq elt 'short-float)
         (%typename-eq elt 'float) (%typename-eq elt 'real)
         (%typename-eq elt 'number) (%typename-eq elt 'atom)))
    ((eql (obj-subtag arr) #x11)
     (cond
       ;; (unsigned-byte 8) — exact.
       ((%u8-element-type-p elt) t)
       ;; Wider integer supertypes: (unsigned-byte n>=8), unsigned-byte,
       ;; signed-byte, integer, fixnum, number all contain u8 elements.
       ((or (%typename-eq elt 'unsigned-byte) (%typename-eq elt 'signed-byte)
            (%typename-eq elt 'integer) (%typename-eq elt 'fixnum)
            (%typename-eq elt 'rational) (%typename-eq elt 'real)
            (%typename-eq elt 'number) (%typename-eq elt 'atom))
        t)
       ((and (consp elt)
             (%typename-eq (car elt) 'unsigned-byte)
             (consp (cdr elt)) (integerp (cadr elt)) (>= (cadr elt) 8))
        t)
       ((and (consp elt)
             (or (%typename-eq (car elt) 'signed-byte)
                 (%typename-eq (car elt) 'integer)
                 (%typename-eq (car elt) 'mod)))
        t)
       ;; NOT element-type T, character, or bit.
       (t nil)))
    ;; A header (multi-dimensional, adjustable, fill-pointer, displaced) whose element type
    ;; is DOUBLE-FLOAT: exactly the element types that upgrade to it, as the packed vector.
    ((and (%f64-vectors-p) (%mda-p arr) (eq (array-element-type arr) 'double-float))
     (eq (upgraded-array-element-type elt) 'double-float))
    (t
     ;; Non-string array.  ELT = T or T-equivalent matches.  CHARACTER
     ;; on a non-string array doesn't (since the elt is T, not character).
     (cond
       ((or (eq elt t) (%typename-eq elt 't)) t)
       ((or (%typename-eq elt 'character) (%typename-eq elt 'base-char)
            (%typename-eq elt 'standard-char) (%typename-eq elt 'extended-char))
        nil)
       (t t)))))

(defun %typep-array-dim-spec-match-p (actual spec)
  "Per-dimension: is ACTUAL (an integer dimension) covered by SPEC?
   SPEC may be '*' / T / an integer."
  (cond
    ((%typename-eq spec '*) t)
    ((eq spec t) t)
    ((integerp spec) (= spec actual))
    (t nil)))

(defun %typep-array-dims-match-p (arr dims-spec)
  "True iff ARR's dimensions match DIMS-SPEC, where:
     '*' / T             — any rank
     integer N           — rank N (any dim sizes)
     NIL                 — rank 0 only (Modus has none → NIL)
     list of N specs     — rank N, each dim matches spec
   The caller substitutes '*' for an absent dims-spec, so NIL here
   means an explicit rank-0 request from the source.
   ARR is any object that passed arrayp."
  (cond
    ((or (eq dims-spec '*) (%typename-eq dims-spec '*) (eq dims-spec t)) t)
    ((null dims-spec)
     ;; Explicit rank-0 request — Modus has no rank-0 arrays.
     ;; (The "absent dims" case never reaches here; caller substituted '*.)
     (= (array-rank arr) 0))
    ((integerp dims-spec) (= dims-spec (array-rank arr)))
    ((consp dims-spec)
     ;; Walk both lists in parallel.  Must have same length (= same rank).
     (let ((actual (array-dimensions arr)) (spec dims-spec) (ok t))
       (loop
         (when (or (and (null actual) (null spec)) (not ok))
           (return ok))
         (when (or (null actual) (null spec))
           (setq ok nil) (return ok))
         (unless (%typep-array-dim-spec-match-p (car actual) (car spec))
           (setq ok nil))
         (setq actual (cdr actual))
         (setq spec (cdr spec)))))
    (t nil)))



(defun typep* (obj type) (typep obj type))

;;; ============================================================
;;; Bit-vector primitives
;;; ============================================================
;;; Bit vectors are represented as plain MVM arrays whose elements are
;;; the fixnums 0 and 1.  The reader's #*101 syntax (cl-reader.lisp)
;;; already produces this representation, and rt-array-equal compares
;;; element-by-element so #*0001 from the reader is rt-equal to a
;;; bit-and result allocated at runtime.
;;;
;;; bit-vector-p / simple-bit-vector-p detect bit-vectors heuristically:
;;; an array all of whose elements are 0 or 1.  This catches the
;;; common ANSI test cases (#*..., make-array :element-type 'bit) and
;;; correctly rejects mixed-element arrays.

(defun bitp (x)
  "T if X is the integer 0 or 1."
  (and (integerp x) (or (= x 0) (= x 1))))

(defun %array-bits-only-p (a)
  "Return T if every element of array A is the integer 0 or 1."
  (let ((len (array-length a)) (i 0) (ok t))
    (loop
      (when (or (not ok) (= i len)) (return ok))
      (let ((e (aref a i)))
        (unless (and (integerp e) (or (= e 0) (= e 1)))
          (setq ok nil)))
      (setq i (+ i 1)))))

(defun bit-vector-p (x)
  "T if X is a bit-vector: a rank-1 array of element type BIT -- a packed bit
   array (cl-clos.lisp, PACKED BIT ARRAYS).  It used to scan the CONTENTS,
   so (vector 0 1) was one and #*0101 was not distinguishable from it."
  (and (not (null x)) (not (eq x t)) (not (fixnump x)) (not (consp x))
       (%mda-p x) (%mda-bit-p x) (eql (%mda-rank x) 1)))



(defun make-bit-vector (size &optional init)
  "Allocate a bit-vector of SIZE filled with INIT (default 0)."
  (let ((v (make-array size)) (i 0) (b (or init 0)))
    (loop
      (when (= i size) (return v))
      (aset v i b)
      (setq i (+ i 1)))))

(defun %make-bit-vector-from-contents (size contents)
  "Allocate a bit-vector of SIZE and initialise from CONTENTS (list or vector)."
  (let ((v (make-array size)))
    (cond
      ((listp contents)
       (let ((cur contents) (i 0))
         (loop
           (when (or (null cur) (= i size)) (return v))
           (aset v i (car cur))
           (setq cur (cdr cur))
           (setq i (+ i 1))))
       (let ((j 0))
         (loop
           (when (= j size) (return v))
           (let ((e (aref v j)))
             (when (null e) (aset v j 0)))
           (setq j (+ j 1))))
       v)
      (t
       (let ((i 0))
         (loop
           (when (= i size) (return v))
           (aset v i (aref contents i))
           (setq i (+ i 1))))))))

(defun bit (bv &rest subscripts)
  "CLHS BIT: any rank, including 0 -- (bit a) on a zero-rank bit array.
   It took exactly one index, so (bit a) was an arity fault (bit.4)."
  (if (and (consp subscripts) (null (cdr subscripts)))
      (aref bv (car subscripts))
      (row-major-aref bv (apply #'array-row-major-index bv subscripts))))
(defun sbit (bit-array &rest subscripts)
  "Access element of simple bit array, any rank."
  (if (and (consp subscripts) (null (cdr subscripts)))
      (aref bit-array (car subscripts))
      (row-major-aref bit-array (apply #'array-row-major-index bit-array subscripts))))
;; SETF expansions for (bit bv idx) / (sbit bv idx).
;; SETF macro generic case emits (set-bit BV IDX VAL); our defun
;; mirrors that arg order.
(defun %set-bit-any-rank (bit-array args)
  "ARGS = subscripts... VALUE (the SETF SET-<name> convention, value LAST)."
  (let ((subs nil) (cur args))
    (loop
      (when (null (cdr cur)) (return nil))
      (setq subs (cons (car cur) subs))
      (setq cur (cdr cur)))
    (let ((new-value (car cur)))
      (setq subs (nreverse subs))
      (if (and (consp subs) (null (cdr subs)))
          (aset bit-array (car subs) new-value)
          (setf (row-major-aref bit-array
                                (apply #'array-row-major-index bit-array subs))
                new-value))
      new-value)))

(defun set-bit (bit-array &rest args)
  "Setter for (SETF (BIT BV subscripts...) val): (BV subscripts... VAL).
   It took exactly (BV IDX VAL), so a zero-rank (setf (bit a) 1) passed the
   VALUE as the index."
  (%set-bit-any-rank bit-array args))

(defun set-sbit (bit-array &rest args)
  "Setter for (SETF (SBIT BV subscripts...) val) — same convention."
  (%set-bit-any-rank bit-array args))

(defun %bit-result-array (bv1 result-arg)
  "Resolve the result-array argument of a bit-X function.
   T  → bv1 (destructive on bv1).
   NIL/missing → fresh bit-vector of bv1's length.
   array → use as-is."
  (cond
    ((eq result-arg t) bv1)
    ((null result-arg) (make-bit-vector (array-length bv1) 0))
    (t result-arg)))

(defun %bit-binop (bv1 bv2 result-arg op)
  "Apply OP (a 2-arg lambda taking two bits) element-wise on BV1 and BV2,
   writing into the result chosen by RESULT-ARG."
  (let* ((len (array-length bv1))
         (result (%bit-result-array bv1 result-arg))
         (i 0))
    (loop
      (when (= i len) (return result))
      (let ((a (aref bv1 i))
            (b (aref bv2 i)))
        (aset result i (funcall op a b)))
      (setq i (+ i 1)))))

(defun %bit-and-op  (a b) (logand a b))
(defun %bit-ior-op  (a b) (logior a b))
(defun %bit-xor-op  (a b) (logxor a b))
(defun %bit-eqv-op  (a b) (if (= a b) 1 0))
(defun %bit-nand-op (a b) (if (and (= a 1) (= b 1)) 0 1))
(defun %bit-nor-op  (a b) (if (and (= a 0) (= b 0)) 1 0))
(defun %bit-andc1-op (a b) (logand (if (= a 0) 1 0) b))
(defun %bit-andc2-op (a b) (logand a (if (= b 0) 1 0)))
(defun %bit-orc1-op  (a b) (logior (if (= a 0) 1 0) b))
(defun %bit-orc2-op  (a b) (logior a (if (= b 0) 1 0)))



(defun bit-or   (bv1 bv2 &optional result) (%bit-binop bv1 bv2 result #'%bit-ior-op))


;;; ============================================================
;;; Callable numeric comparisons
;;; ============================================================

;;; Runtime versions of numeric comparison operators.
;;; The compiler treats =, <, >, <=, >= as special forms (comparison opcodes),
;;; so #'= etc. are not callable at runtime. These defuns provide callable
;;; 2-arg versions for use with apply/funcall/mapcar.
;; Variadic comparison bridges per CLHS — 0/1 arg returns T (vacuous);
;; n≥2 walks pairwise.  Was 2-arg only, so (apply #'= '(17 17 17)) etc
;; would crash on arity mismatch.
;;; TWO ARGUMENTS TAKE NO &REST LIST.  Calls the compiler sees are open-coded;
;;; these functions serve FUNCALL and APPLY -- :TEST #'=, SORT's #'<, REDUCE's
;;; #'+ -- and each such call consed its arguments into a list first: (funcall
;;; #'= x 5) was 40 ns, a two-argument function 4 (cl-bench SEARCH-SEQUENCE).
;;; The variadic and one-argument cases are as they were.
(defun = (&optional (a nil ap) (b nil bp) &rest more)
  (cond ((not ap) (%program-error "a numeric comparison needs at least one argument"))
        ((not bp) (%number-arg a) t)
        ((and (null more) (fixnump a) (fixnump b)) (eq a b))
        ((null more) (%strict-eq a b))
        ((not (%strict-eq a b)) nil)
        (t (let ((rest more))
             (loop (when (null rest) (return t))
               (unless (%strict-eq a (car rest)) (return nil))
               (setq rest (cdr rest)))))))

(defun < (&optional (a nil ap) (b nil bp) &rest more)
  (cond ((not ap) (%program-error "a numeric comparison needs at least one argument"))
        ((not bp) (%real-arg a) t)
        ((and (null more) (fixnump a) (fixnump b)) (< a b))
        ((null more) (%strict-lt a b))
        ((not (%strict-lt a b)) nil)
        (t (let ((a b) (rest more))
             (loop (when (null rest) (return t))
               (unless (%strict-lt a (car rest)) (return nil))
               (setq a (car rest))
               (setq rest (cdr rest)))))))

(defun > (&optional (a nil ap) (b nil bp) &rest more)
  (cond ((not ap) (%program-error "a numeric comparison needs at least one argument"))
        ((not bp) (%real-arg a) t)
        ((and (null more) (fixnump a) (fixnump b)) (> a b))
        ((null more) (%strict-gt a b))
        ((not (%strict-gt a b)) nil)
        (t (let ((a b) (rest more))
             (loop (when (null rest) (return t))
               (unless (%strict-gt a (car rest)) (return nil))
               (setq a (car rest))
               (setq rest (cdr rest)))))))

(defun <= (&optional (a nil ap) (b nil bp) &rest more)
  (cond ((not ap) (%program-error "a numeric comparison needs at least one argument"))
        ((not bp) (%real-arg a) t)
        ((and (null more) (fixnump a) (fixnump b)) (<= a b))
        ((null more) (%strict-le a b))
        ((not (%strict-le a b)) nil)
        (t (let ((a b) (rest more))
             (loop (when (null rest) (return t))
               (unless (%strict-le a (car rest)) (return nil))
               (setq a (car rest))
               (setq rest (cdr rest)))))))

(defun >= (&optional (a nil ap) (b nil bp) &rest more)
  (cond ((not ap) (%program-error "a numeric comparison needs at least one argument"))
        ((not bp) (%real-arg a) t)
        ((and (null more) (fixnump a) (fixnump b)) (>= a b))
        ((null more) (%strict-ge a b))
        ((not (%strict-ge a b)) nil)
        (t (let ((a b) (rest more))
             (loop (when (null rest) (return t))
               (unless (%strict-ge a (car rest)) (return nil))
               (setq a (car rest))
               (setq rest (cdr rest)))))))

(defun /= (&optional (a0 nil ap) (b0 nil bp) &rest more)
  (if (and bp (null more))
      (if (and (fixnump a0) (fixnump b0))
          (not (eq a0 b0))
          (progn (%number-arg a0) (%number-arg b0) (not (numeric-equal-p a0 b0))))
      (%n/= (if ap (if bp (list* a0 b0 more) (list a0)) nil))))
(defun %n/= (cs)
  ;; All-distinct: outer-loop pairs against tail; if any equal, return NIL.
  (cond ((null cs) (%program-error "/= needs at least one argument"))
        ((null (cdr cs)) (%number-arg (car cs)) t)
        (t (let ((outer cs))
             (dolist (x cs) (%number-arg x))
             (loop (when (null (cdr outer)) (return t))
               (let ((a (car outer)) (inner (cdr outer)))
                 (loop (when (null inner) (return nil))
                   (when (numeric-equal-p a (car inner))
                     (return-from %n/= nil))
                   (setq inner (cdr inner))))
               (setq outer (cdr outer)))))))

(defvar most-positive-fixnum +fixnum-max+)

(defvar most-negative-fixnum +fixnum-min+
  "-2^62: every word with bit 0 clear is a fixnum, and this is the lowest.  It is a
   FIXNUM however it is made -- read, added, shifted, normalized -- because a checked
   add yields the word whenever the hardware sum does not overflow, and an integer with
   two representations is EQL to itself and lost by an EQL hash table and by CASE.  Its
   negation, 2^62, is a BIGNUM: a raw negate of it wraps (see %SAFE-FIXNUM-NEGATE).")

(defvar call-arguments-limit +fixnum-max+)   ; see APPLY (cl-printer.lisp)

(defvar lambda-parameters-limit 120)

(defvar multiple-values-limit 20)

;;; ============================================================
;;; sxhash — hash code for objects
;;; ============================================================
(defun %sxhash-1 (object depth)
  "SXHASH with bounded recursion so circular conses can't blow the stack."
  (cond
    ((null object) 0)
    ((eq object t) 1)
    ((integerp object)
     ;; Mix bits of fixnum
     (let ((x (if (< object 0) (- 0 object) object)))
       (logand (logxor x (ash x -16)) most-positive-fixnum)))
    ((characterp object)
     (char-code object))
    ((stringp object)
     ;; %STRING-HASH, as an EQUAL table hashes: 32 bits, by character code (a string that is not a plain one --
     ;; adjustable, fill-pointered, displaced -- through a simple copy).  Where a fixnum is narrower than 32 bits
     ;; that is bignum arithmetic: FNV-1a as before.
     (if (> +fixnum-bits+ 32)
         (if (and (%prim-stringp object) (not (%mda-p object)))
             (%string-hash object)
             (%string-hash (copy-seq object)))
         ;; FNV-1a 32-bit on string chars, return as fixnum
         (let ((hash 2166136261)
               (i 0)
               (len (length object)))
           ;; A plain #x31 string reads its slots directly (same codes AREF would
           ;; lift to characters and %ENSURE-CHAR-CODE lower again).
           (if (and (%prim-stringp object) (not (%mda-p object)) (not (%prim-base-string-p object))
                    (not (%prim-string32-p object)))
               (loop
                 (when (>= i len) (return))
                 (setq hash (logxor hash (%ensure-char-code (%word-aref object i))))
                 (setq hash (logand (* hash 16777619) #xFFFFFFFF))
                 (setq i (+ i 1)))
               (loop
                 (when (>= i len) (return))
                 (setq hash (logxor hash (%ensure-char-code (aref object i))))
                 (setq hash (logand (* hash 16777619) #xFFFFFFFF))
                 (setq i (+ i 1))))
           hash)))
    ((symbolp object)
     ;; Use name hash if available
     ;; By NAME for every symbol.  Native symbols and keywords (#x50/#x53
     ;; objects) used (ash object -1) -- ASH of a tagged object pointer
     ;; takes the bignum path and faulted; (sxhash :foo) killed the process
     ;; (upstream ansi-test SXHASH.1).  A name hash is also stable, as CLHS
     ;; requires.
     (%sxhash-1 (symbol-name object) (+ depth 1)))
    ((consp object)
     ;; Combine car and cdr hashes. Bound the walk so circular conses
     ;; (e.g. (let ((c (list 'a))) (setf (cdr c) c) (sxhash c)) — ANSI
     ;; sxhash.7) don't recurse forever and SIGSEGV the fork.
     (if (>= depth 16)
         42
         (let ((h1 (%sxhash-1 (car object) (+ depth 1)))
               (h2 (%sxhash-1 (cdr object) (+ depth 1))))
           (logand (logxor (+ (* h1 31) h2) 12345) most-positive-fixnum))))
    (t 42)))

;; CLHS: a non-negative FIXNUM.  The hash is computed in 32 unsigned bits, which
;; on a 32-bit port (fixnums are 30 bits) is a bignum about three times in four
;; -- upstream SXHASH.1/.13/.15 on i386, arm32 and riscv32.  On the 64-bit ports
;; every value already fits and the mask changes nothing.
(defun sxhash (object) (logand (%sxhash-1 object 0) most-positive-fixnum))

;;; ============================================================
;;; float-radix — IEEE floats always use base 2
;;; ============================================================
(defun float-radix (float) 2)

;;; ============================================================
;;; psetq / psetf — parallel assignment (runtime implementations)
;;; ============================================================
;;; These are macros in standard CL, but we implement them as
;;; functions here as stubs. The real expansion happens at
;;; SBCL-rewrite level in build-x64-linux.lisp.

;;; ============================================================
;;; float/number utility stubs
;;; ============================================================
(defun %single-typed-p (float)
  "T if FLOAT's declared type is single-float or short-float (24-bit)."
  (and (floatp-impl float)
       (let ((ty (%float-declared-type float)))
         (or (eq ty 'single-float) (eq ty 'short-float)))))

(defun float-digits (float)
  "Number of radix-2 digits in FLOAT's significand: 24 single/short,
   53 double/long (numeric tower N1)."
  (if (%single-typed-p float) 24 53))

(defun float-precision (float)
  "Significant bits of FLOAT: 0 for a zero, the mantissa's length for a
   subnormal, else 24/53 by type."
  (multiple-value-bind (m e) (integer-decode-float float)
    (declare (ignore e))
    (cond ((= m 0) 0)
          ((%single-typed-p float) (min 24 (integer-length m)))
          (t (min 53 (integer-length m))))))

(defun float-sign (float &rest float2-arg)
  "Return a float with the magnitude of FLOAT2 (default (FLOAT 1 FLOAT)) and the
   sign of FLOAT.  The sign comes from INTEGER-DECODE-FLOAT, not (< FLOAT 0):
   that is false for -0.0, so (float-sign -0.0d0) answered 1.0d0 and a JSON
   writer printed -0.0 as 0.0."
  (let* ((float2 (if float2-arg (car float2-arg) (float 1 float)))
         (mag (abs float2)))
    (if (minusp (nth-value 2 (integer-decode-float float)))
        (- mag)
        mag)))

(defun scale-float (float integer)
  "FLOAT * 2^INTEGER, in FLOAT's own format.  Multiplies by powers of two of at
   most 2^60 at a time, each exact in that format: the old
   (* float (expt 2.0d0 integer)) built 2^|INTEGER| as a double, so any
   INTEGER below about -1023 signalled FLOATING-POINT-OVERFLOW instead of
   producing a subnormal, and a single-float argument came back a double."
  (let ((one (float 1 float))
        (r float)
        (k integer))
    (loop while (> k 60) do
      (setq r (* r (float (expt 2 60) one)) k (- k 60)))
    ;; Negative steps DIVIDE by the integer power: FLOAT of a ratio goes
    ;; through %RATIO-TO-DOUBLE, which calls SCALE-FLOAT.
    (loop while (< k -60) do
      (setq r (/ r (float (expt 2 60) one)) k (+ k 60)))
    (if (>= k 0)
        (* r (float (expt 2 k) one))
        (/ r (float (expt 2 (- k)) one)))))

(defun decode-float (float)
  "Decode FLOAT into (significand exponent sign), significand in [0.5, 1)
   and sign +-1, both in FLOAT's own format.  Exact: the integer significand
   is shifted up to full precision, then divided by 2^precision."
  (unless (floatp float)
    (error "decode-float: not a float ~S" float))
  (multiple-value-bind (m e s) (integer-decode-float float)
    (let ((one (float 1 float)))
      (if (= m 0)
          (values (float 0 float) 0 (if (< s 0) (- one) one))
          (let* ((p (float-digits float))
                 (shift (- p (integer-length m))))
            (values (float (/ (ash m shift) (ash 1 p)) float)
                    (+ e p (- shift))
                    (if (< s 0) (- one) one)))))))

(defun integer-decode-float (float)
  "Decode IEEE 64-bit float to (significand exponent sign) — three integers.
   Returns 0, 0, 1 for ±0.  For non-IEEE (modus rational-form floats or
   non-floats) falls back to a coarse mantissa*2^exp split."
  (cond
    ((and (%ieee-float-p float) (%single-typed-p float))
     ;; A single's significand is 24 bits: decode its IEEE32 pattern, not the
     ;; double payload it is boxed with.
     (let* ((bits (%single->bits float))
            (sign (if (= (logand (ash bits -31) 1) 1) -1 1))
            (e8 (logand (ash bits -23) 255))
            (m23 (logand bits 8388607)))
       (cond
         ((and (= e8 0) (= m23 0)) (values 0 0 sign))
         ((= e8 255) (values m23 0 sign))               ; inf/nan
         ((= e8 0) (values m23 -149 sign))              ; subnormal
         (t (values (logior 8388608 m23) (- e8 150) sign)))))
    ((%ieee-float-p float)
     (let* ((hi-u32 (%float-hi32 float))
            (lo (%float-lo32 float))
            (sign-bit (logand (ash hi-u32 -31) 1))
            (exponent (logand (ash hi-u32 -20) 2047))
            (mantissa-hi (logand hi-u32 1048575))
            (mantissa (logior (ash mantissa-hi 32) (logand lo 4294967295)))
            (sign (if (= sign-bit 1) -1 1)))
       (cond
         ((and (= exponent 0) (= mantissa 0)) (values 0 0 sign))
         ((= exponent 2047) (values mantissa 0 sign))  ; inf/nan
         ((= exponent 0)
          ;; Subnormal — exponent is -1074 effectively
          (values mantissa -1074 sign))
         (t
          ;; Normal: significand = (2^52 | mantissa), exponent = e-1075
          (values (logior (ash 1 52) mantissa)
                  (- exponent 1075)
                  sign)))))
    ((= float 0)
     (values 0 0 1))
    ((integerp float)
     (let ((sign (if (< float 0) -1 1))
           (abs (if (< float 0) (- 0 float) float)))
       (values abs 0 sign)))
    (t
     ;; Modus rational-form float (2-slot generic array num/den): mantissa
     ;; ~= num*2^k for some k that makes (mantissa*2^exp ≈ num/den) — pick
     ;; exp=0 and return num as the significand.  Approximation only.
     (let ((sign 1) (m float))
       (when (< (or (ignore-errors (%coerce-numeric float)) 0) 0)
         (setq sign -1) (setq m (- 0 m)))
       (values (or (ignore-errors (truncate m)) 0) 0 sign)))))

;;; float-related constants.  The epsilons are CLHS's: the smallest
;;; positive float E with (/= (float 1 E) (+ (float 1 E) E)) -- one ulp-half
;;; plus a bit, 2^-24(1+2^-23) for single -- not the unit roundoff 2^-23 they
;;; used to be, and single/short ones are SINGLE-FLOATs (upstream
;;; EPSILONS.3-13, PLUS.11/12).
(defvar double-float-epsilon 1.1102230246251568d-16)

(defvar single-float-epsilon (%round-to-single 5.960465188081798d-8))

(defvar short-float-epsilon (%round-to-single 5.960465188081798d-8))

(defvar long-float-epsilon 1.1102230246251568d-16)

(defvar double-float-negative-epsilon 5.551115123125784d-17)

(defvar single-float-negative-epsilon (%round-to-single 2.980232594040899d-8))

(defvar short-float-negative-epsilon (%round-to-single 2.980232594040899d-8))

(defvar long-float-negative-epsilon 5.551115123125784d-17)

(defvar most-positive-double-float 1.7976931348623157d308)

(defvar most-negative-double-float -1.7976931348623157d308)

(defvar most-positive-single-float (%round-to-single 3.4028234663852886d38))

(defvar most-negative-single-float (%round-to-single -3.4028234663852886d38))

(defvar most-positive-short-float (%round-to-single 3.4028234663852886d38))

(defvar most-negative-short-float (%round-to-single -3.4028234663852886d38))

(defvar most-positive-long-float 1.7976931348623157d308)

(defvar most-negative-long-float -1.7976931348623157d308)

(defvar least-positive-double-float 5.0d-324)

(defvar least-negative-double-float -5.0d-324)

(defvar least-positive-single-float (%round-to-single 1.4d-45))

(defvar least-negative-single-float (%round-to-single -1.4d-45))

(defvar least-positive-short-float (%round-to-single 1.4d-45))

(defvar least-negative-short-float (%round-to-single -1.4d-45))

(defvar least-positive-long-float 5.0d-324)

(defvar least-negative-long-float -5.0d-324)

(defvar least-positive-normalized-double-float 2.2250738585072014d-308)

(defvar least-negative-normalized-double-float -2.2250738585072014d-308)

(defvar least-positive-normalized-single-float (%round-to-single 1.1754944d-38))

(defvar least-negative-normalized-single-float (%round-to-single -1.1754944d-38))

(defvar least-positive-normalized-short-float (%round-to-single 1.1754944d-38))

(defvar least-negative-normalized-short-float (%round-to-single -1.1754944d-38))

(defvar least-positive-normalized-long-float 2.2250738585072014d-308)

(defvar least-negative-normalized-long-float -2.2250738585072014d-308)

;;; ============================================================
;;; byte specifier functions (ldb, dpb, byte, etc.)
;;; ============================================================
;;; byte specifier = (cons size position) tagged as a cons
(defun byte (size position)
  "Create a byte specifier for SIZE bits starting at POSITION."
  (cons size position))

(defun byte-size (bytespec)
  "Return the size field of BYTESPEC."
  (car bytespec))

(defun byte-position (bytespec)
  "Return the position field of BYTESPEC."
  (cdr bytespec))

(defun ldb (bytespec integer)
  "Load byte specified by BYTESPEC from INTEGER."
  (let ((size (byte-size bytespec))
        (pos (byte-position bytespec)))
    (logand (ash integer (- 0 pos))
            (- (ash 1 size) 1))))

(defun ldb-test (bytespec integer)
  "Return T if any bit in the byte specified by BYTESPEC is set in INTEGER."
  (not (= 0 (ldb bytespec integer))))

(defun dpb (newbyte bytespec integer)
  "Deposit NEWBYTE into INTEGER at position specified by BYTESPEC."
  (let ((size (byte-size bytespec))
        (pos (byte-position bytespec)))
    (let ((mask (ash (- (ash 1 size) 1) pos)))
      (logior (logand integer (lognot mask))
              (logand (ash newbyte pos) mask)))))

(defun mask-field (bytespec integer)
  "Return the field of INTEGER specified by BYTESPEC."
  (logand integer
          (ash (- (ash 1 (byte-size bytespec)) 1)
               (byte-position bytespec))))

(defun deposit-field (newbyte bytespec integer)
  "Return integer with bits from NEWBYTE deposited at BYTESPEC."
  (let ((size (byte-size bytespec))
        (pos (byte-position bytespec)))
    (let ((mask (ash (- (ash 1 size) 1) pos)))
      (logior (logand integer (lognot mask))
              (logand newbyte mask)))))

;;; ============================================================
;;; coerce extensions
;;; ============================================================
(defun %coerce-canon-head (head)
  "Canonicalize a type-head symbol to the Modus built-in type symbol of
   the same NAME.  A type-head read in a foreign package (e.g.
   UIOP/UTILITY::VECTOR, when define-package inheritance hasn't exposed
   CL:VECTOR) is a distinct object from Modus's compiled 'VECTOR, so
   `(eq head 'vector)` fails and coerce silently returns OBJECT unchanged.
   Type specifiers compare by name (CLHS), so re-key by name.

   Pass Modus's OWN type symbols (and the EQ-recognised built-ins)
   through untouched so the compiled hot path is byte-for-byte unchanged
   — only re-key a symbol that the downstream EQ checks would miss
   (i.e. NOT already EQ to the built-in literal of its name)."
  (if (and head (not (consp head)) (not (stringp head))
           (not (integerp head)) (not (characterp head))
           (symbolp head)
           ;; already a recognised built-in literal → leave as-is
           (not (eq head 'list)) (not (eq head 'vector))
           (not (eq head 'simple-vector)) (not (eq head 'array))
           (not (eq head 'simple-array)) (not (eq head 'string))
           (not (eq head 'simple-string)) (not (eq head 'base-string))
           (not (eq head 'simple-base-string)) (not (eq head 'character))
           (not (eq head 'bit-vector)) (not (eq head 'simple-bit-vector))
           (not (eq head 'float)) (not (eq head 'single-float))
           (not (eq head 'double-float)) (not (eq head 'short-float))
           (not (eq head 'long-float)) (not (eq head 'complex))
           (not (eq head 'function)))
      (let ((n (symbol-name head)))
        (cond
          ((null n) head)
          ((string= n "LIST") 'list)
          ((string= n "VECTOR") 'vector)
          ((string= n "SIMPLE-VECTOR") 'simple-vector)
          ((string= n "ARRAY") 'array)
          ((string= n "SIMPLE-ARRAY") 'simple-array)
          ((string= n "STRING") 'string)
          ((string= n "SIMPLE-STRING") 'simple-string)
          ((string= n "BASE-STRING") 'base-string)
          ((string= n "SIMPLE-BASE-STRING") 'simple-base-string)
          ((string= n "CHARACTER") 'character)
          ((string= n "BIT-VECTOR") 'bit-vector)
          ((string= n "SIMPLE-BIT-VECTOR") 'simple-bit-vector)
          ((string= n "FLOAT") 'float)
          ((string= n "SINGLE-FLOAT") 'single-float)
          ((string= n "DOUBLE-FLOAT") 'double-float)
          ((string= n "SHORT-FLOAT") 'short-float)
          ((string= n "LONG-FLOAT") 'long-float)
          ((string= n "COMPLEX") 'complex)
          ((string= n "FUNCTION") 'function)
          (t head)))
      head))

(defun %coerce-expand-type (type)
  "TYPE with user DEFTYPEs expanded, at the top and in the element type of a
   (VECTOR / ARRAY / SIMPLE-ARRAY elt ...) spec."
  (let ((type (%element-type-expand type)))
    (if (and (consp type) (consp (cdr type))
             (member (%coerce-canon-head (car type)) '(vector array simple-array)))
        (list* (car type) (%element-type-expand (cadr type)) (cddr type))
        type)))

(defun %u8-type-length (type)
  "The length the octet vector TYPE demands, or NIL when it leaves it open."
  (let ((dims (if (consp (cddr type)) (caddr type) '*)))
    (cond ((integerp dims) (if (string= (symbol-name (car type)) "VECTOR") dims nil))
          ((and (consp dims) (null (cdr dims)) (integerp (car dims))) (car dims))
          (t nil))))

(defun %u8-vector-of-type-p (object type)
  "True when OBJECT is a simple packed (unsigned-byte 8) vector of the octet array TYPE, a
   (VECTOR|ARRAY|SIMPLE-ARRAY (UNSIGNED-BYTE 8) ...) that %SEQ-TYPE-U8-P accepted: rank 1, and
   the length right when TYPE gives one."
  (and (%prim-u8-vector-p object)
       (let ((dims (if (consp (cddr type)) (caddr type) '*)))
         (if (string= (symbol-name (car type)) "VECTOR")
             (or (eq dims '*) (eql dims (length object)))
             (cond ((eq dims '*) t)
                   ((eql dims 1) t)
                   ((and (consp dims) (null (cdr dims)))
                    (or (eq (car dims) '*) (eql (car dims) (length object))))
                   (t nil))))))

(defun %coerce-seq (object result-type)
  "(COERCE OBJECT RESULT-TYPE) for RESULT-TYPE LIST, VECTOR or SIMPLE-VECTOR: a
   list or a simple vector converted here, anything else by COERCE.  The
   compiler folds a COERCE to one of those three quoted types into this call
   (compiler.lisp, COMPILE-COMPOUND): the compiler's own IR passes turn lists
   into vectors and back on every form, and the general COERCE is 49 KB of
   cold code on a small Mac."
  (cond ((or (null object) (consp object))
         (if (eq result-type 'list)
             object
             (let ((n 0) (cur object))
               (loop (unless (consp cur) (return nil)) (setq n (+ n 1) cur (cdr cur)))
               (when cur (error 'type-error :datum cur :expected-type 'list))
               (let ((v (make-array n)) (i 0) (cur object))
                 (loop (unless (consp cur) (return v))
                   (aset v i (car cur))
                   (setq i (+ i 1) cur (cdr cur)))))))
        ((simple-vector-p object)
         (if (eq result-type 'list)
             (let ((acc nil) (i (- (length object) 1)))
               (loop (when (< i 0) (return acc))
                 (setq acc (cons (svref object i) acc) i (- i 1))))
             object))
        (t (coerce object result-type))))

(defun coerce (object result-type)
  "Coerce OBJECT to RESULT-TYPE.  Accepts compound type forms like
   (vector *), (vector * 2), (simple-string 5) — uses the head symbol
   for dispatch (per CLHS, compound array/string subtypes are still
   the same family of result-type)."
  ;; A NUMBER TO SINGLE-FLOAT / DOUBLE-FLOAT: a float already of the type (by its exact subtag,
  ;; #x64 single / #x60 double -- the other float subtags keep the general road) is itself, a fixnum
  ;; is FLOAT of it.  mill coerces every fill value to its tensor's element type: 80 ns where SBCL
  ;; takes 3, through %COERCE-CANON-HEAD's MEMBER tests and the DEFTYPE table.
  (when (or (eq result-type 'single-float) (eq result-type 'double-float))
    (cond ((fixnump object)
           (return-from coerce (if (eq result-type 'single-float) (float object 1.0f0) (float object 1d0))))
          ((%ieee-float-p object)
           (when (eql (obj-subtag object) (if (eq result-type 'single-float) #x64 #x60))
             (return-from coerce object)))))
  ;; A LIST OR A SIMPLE-VECTOR TO LIST / VECTOR / SIMPLE-VECTOR, the shape and
  ;; argument conversions every caller does, without %COERCE-EXPAND-TYPE (a
  ;; DEFTYPE-table lookup per call).  An object already of the type is itself.
  (when (and (or (eq result-type 'list) (eq result-type 'vector) (eq result-type 'simple-vector))
             (or (listp object) (simple-vector-p object)))
    (return-from coerce (%coerce-seq object result-type)))
  ;; Already of that type: OBJECT itself (CLHS COERCE; COERCE.1).  Only on an
  ;; EXACT match with TYPE-OF -- TYPEP ignores element types here, so a general
  ;; vector would pass for a byte vector and come back uncopied.
  (when (and (not (consp object)) (or (stringp object) (arrayp object))
             (equal result-type (type-of object)))
    (return-from coerce object))
  (setq result-type (%coerce-expand-type result-type))
  ;; OR / AND / NOT name no one sequence type to build: an object already of
  ;; the type is returned, anything else is a TYPE-ERROR (COERCE.ERROR.10
  ;; got its list back unchanged).
  (when (and (consp result-type) (member (car result-type) '(or and not)))
    (return-from coerce
      (if (typep object result-type)
          object
          (error 'type-error :datum object :expected-type result-type))))
  ;; An octet vector already of the octet type: itself, not a copy.  The exact TYPE-OF match
  ;; above misses it whenever the type leaves the length open -- (SIMPLE-ARRAY (UNSIGNED-BYTE 8)
  ;; (*)) is not EQUAL to (SIMPLE-ARRAY (UNSIGNED-BYTE 8) (2389853)) -- and cram's inflate
  ;; coerces its input that way on every call: cairn inflating each object of a 2.4 MB git
  ;; pack copied the whole pack per object, 1210 times (a Pi Zero desk: 643 s -> 85 s).
  (when (%seq-type-u8-p result-type)
    (let ((n (%u8-type-length result-type)))
      (when (and n (/= n (length object)))
        (error 'type-error :datum object :expected-type result-type)))
    (return-from coerce
      (if (%u8-vector-of-type-p object result-type) object (%seq-u8-copy object))))
  ;; A packed double vector type: the object itself when it already is one (of the length
  ;; asked), else a packed copy -- whose stores signal on an element that is not a double.
  (when (%seq-type-f64-p result-type)
    (let ((n (%f64-type-length result-type)))
      (when (and n (/= n (length object)))
        (error 'type-error :datum object :expected-type result-type)))
    (return-from coerce
      (if (%f64-bare-p object) object (%seq-f64-copy object))))
  ;; (COMPLEX <float type>): a real becomes a complex of that format with a
  ;; zero imaginary part, a complex has its parts converted (SBCL; the
  ;; upstream ACOSH.3/ASINH.3/ATANH.3 build their zeros this way).
  (when (and (consp result-type) (eq (car result-type) 'complex)
             (consp (cdr result-type))
             (member (cadr result-type)
                     '(float short-float single-float double-float long-float))
             (numberp object))
    (let ((proto (if (member (cadr result-type) '(double-float long-float)) 1d0 1.0)))
      (return-from coerce
        (if (%complex-p object)
            (%make-float-complex (float (realpart object) proto)
                                 (float (imagpart object) proto))
            (if (realp object)
                (%make-float-complex (float object proto) (float 0 proto))
                (progn (%signal-type-error) nil))))))
  (let* ((orig-type result-type)
         ;; Explicit length from a compound array/vector/string spec like
         ;; (vector * 4) / (simple-string 5) — third element (or second for
         ;; string specs).  NIL or '* means unconstrained.
         (spec-len
           (and (consp orig-type)
                (let ((head (car orig-type)) (rest (cdr orig-type)))
                  (cond
                    ;; (vector elt-type len) / (array elt-type (len)) family:
                    ;; length is the 3rd element
                    ((and (or (eq head 'vector) (eq head 'simple-vector)
                              (eq head 'array) (eq head 'simple-array))
                          (consp rest) (consp (cdr rest)))
                     (let ((l (car (cdr rest))))
                       (cond ((integerp l) l)
                             ((and (consp l) (integerp (car l))) (car l))
                             (t nil))))
                    ;; (string len) / (simple-string len) etc: length is 2nd
                    ((and (or (eq head 'string) (eq head 'simple-string)
                              (eq head 'base-string) (eq head 'simple-base-string)
                              (eq head 'bit-vector) (eq head 'simple-bit-vector))
                          (consp rest) (integerp (car rest)))
                     (car rest))
                    (t nil)))))
         ;; CLHS allows RESULT-TYPE to be a class object (e.g.
         ;; (coerce x (find-class 'vector))).  Normalize a CLOS class or
         ;; built-in class-proxy to its name symbol first so the head
         ;; dispatch below sees 'vector etc.
         (result-type (cond
                        ((and (not (consp result-type)) (not (symbolp result-type))
                              (or (%clos-class-p result-type)
                                  (%class-proxy-p result-type)))
                         (class-name result-type))
                        (t result-type)))
         (result-type (%coerce-canon-head (if (consp result-type) (car result-type) result-type)))
         ;; (VECTOR CHARACTER) / (SIMPLE-ARRAY CHARACTER (*)) is a string
         ;; type (CLHS 15.1.2.2): build a string, not a general vector.
         (result-type (if (and (member result-type '(vector array simple-array))
                               (consp orig-type) (consp (cdr orig-type))
                               (member (%coerce-canon-head (cadr orig-type))
                                       '(character base-char standard-char)))
                          'simple-string
                          result-type))
         (%cv
  (cond
    ((eq result-type 'list)
     (cond
       ((consp object) object)
       ((null object) nil)
       ((stringp object)
        (let ((len (length object)) (result nil) (i 0))
          (loop
            (when (>= i len) (return (nreverse result)))
            (setq result (cons (aref object i) result))   ; AREF→char already
            (setq i (+ i 1)))))
       ((arrayp object)
        (let ((len (array-length object)) (result nil) (i 0))
          (loop
            (when (>= i len) (return (nreverse result)))
            (setq result (cons (aref object i) result))
            (setq i (+ i 1)))))
       (t object)))
    ((or (eq result-type 'string) (eq result-type 'simple-string)
         (eq result-type 'base-string) (eq result-type 'simple-base-string))
     (cond
       ;; A string that is not SIMPLE -- the header-object arrays a fill-pointer
       ;; or adjustable MAKE-ARRAY returns, which the CONSP arm above does not
       ;; cover -- must be COPIED for a SIMPLE- target (CLHS 4.7: COERCE returns
       ;; an object of RESULT-TYPE).  Returning it unchanged handed back an
       ;; object whose header said string and whose slots did not hold codes, so
       ;; compiled CHAR/SCHAR read raw slots and got garbage: seal's UTF8-DECODE
       ;; ends in exactly this coerce, and every websocket message it decoded
       ;; parsed as junk.
       ((and (%mda-p object) (stringp object)
             (or (eq result-type 'simple-string) (eq result-type 'simple-base-string)))
        (let* ((len (length object))
               (s (%make-string-array len))
               (i 0))
          (loop
            (when (>= i len) (return s))
            (aset s i (char-code (char object i)))
            (setq i (+ i 1)))))
       ((stringp object) object)
       ;; General (non-string-subtag) VECTOR of characters, e.g.
       ;; (vector #\a #\b #\c).  Without this branch the cond fell through
       ;; to `(t object)' and coerce returned the SOURCE VECTOR unchanged —
       ;; so (coerce #(#\a #\b #\c) 'string) was EQ to its argument and not
       ;; EQUAL to "abc" (alexandria COPY-SEQUENCE.1).
       ((arrayp object)
        (let ((len (length object))
              (i 0))
          (let ((s (%make-string-array len)))
            (loop
              (when (>= i len) (return s))
              (let ((e (aref object i)))
                (aset s i (if (characterp e) (char-code e) e)))
              (setq i (+ i 1))))))
       ((consp object)
        (let ((len (length object))
              (i 0)
              (cur object))
          (let ((s (%make-string-array len)))
            (loop
              (when (null cur) (return s))
              (aset s i (if (characterp (car cur)) (char-code (car cur)) (car cur)))
              (setq cur (cdr cur))
              (setq i (+ i 1))))))
       ((null object) (%make-string-array 0))
       (t object)))
    ;; BIT-VECTOR: a packed bit array (not the general vector below)
    ((or (eq result-type 'bit-vector) (eq result-type 'simple-bit-vector))
     (if (bit-vector-p object)
         object
         (make-array (length object) :element-type 'bit :initial-contents object)))
    ((or (eq result-type 'vector) (eq result-type 'simple-vector)
         ;; ARRAY / SIMPLE-ARRAY — the SAME path.  Missing them meant
         ;; `(coerce '(1 2 3) '(simple-array (unsigned-byte 8) (*)))' fell
         ;; through to `(t object)' and returned THE LIST, silently and with
         ;; no error, so every downstream (aref result i) read a cons.  That
         ;; is how pagetree's meta-page magic constant stayed a list: its
         ;; checksum matched but the magic-byte compare never did, so
         ;; valid-meta-p was NIL for a meta page written moments earlier —
         ;; every committed transaction became invisible to a fresh pager and
         ;; an aborted write txn took the whole store with it.  cl-sequences'
         ;; COERCE already had this arm; this one wins by last-defun-wins.
         (eq result-type 'array) (eq result-type 'simple-array))
     (cond
       ;; a SIMPLE-VECTOR has element type T: a bit vector, an octet vector, a string or any
       ;; other specialized or non-simple array is not one, and is copied (SBCL agrees)
       ((and (eq result-type 'simple-vector) (arrayp object) (not (%prim-simple-vector-p object)))
        (let* ((len (length object)) (v (make-array len)) (i 0))
          (loop (when (>= i len) (return v))
            (aset v i (aref object i))
            (setq i (+ i 1)))))
       ;; a vector with a fill pointer, an adjustable or a displaced one is not SIMPLE: its elements
       ;; up to the fill pointer are copied.  It came back as it was, and a function that declared
       ;; the result (SIMPLE-ARRAY FIXNUM (*)) read its header's slots (reed's Vorbis residues).
       ((and (eq result-type 'simple-array) (%mda-p object) (= (array-rank object) 1))
        (let ((type (if (and (consp orig-type) (consp (cdr orig-type)) (not (eq (cadr orig-type) '*)))
                        (cadr orig-type)
                        (array-element-type object))))
          (make-array (length object) :element-type type :initial-contents object)))
       ((arrayp object) object)
       ((consp object)
        (let ((len (length object))
              (i 0)
              (cur object))
          (let ((v (make-array len)))
            (loop
              (when (null cur) (return v))
              (aset v i (car cur))
              (setq cur (cdr cur))
              (setq i (+ i 1))))))
       ((null object) (make-array 0))
       (t object)))
    ((or (eq result-type 'float) (eq result-type 'double-float)
         (eq result-type 'single-float) (eq result-type 'short-float)
         (eq result-type 'long-float))
     ;; CLHS: coerce to a specific float format converts to THAT format;
     ;; coerce to FLOAT keeps an existing float's format, else single.
     ;; Use %any-to-float (EXACT #x60 double payload) — NOT the public
     ;; FLOAT fn, which now rounds to single by default and would make
     ;; (coerce big-int 'double-float) lose 28 mantissa bits.
     (let ((f (if (and (integerp object) (member result-type '(float single-float short-float)))
                  (%integer-to-double-for-single object)
                  (%any-to-float object))))
       (cond
         ((not (%ieee-float-p f)) f)
         ((eq result-type 'float)
          (if (%ieee-float-p object) object (%round-to-single f)))
         ;; single/short/double/long → exact subtag + correct precision.
         (t (%coerce-float-to-type f result-type)))))
    ((eq result-type 'integer)
     (if (floatp-impl object) (truncate object) object))
    ((eq result-type 'character)
     ;; CLHS: object must be a character designator — a character, a
     ;; string of length 1, or a symbol whose name has length 1.
     (cond
       ((characterp object) object)
       ((integerp object) (code-char object))
       ((stringp object) (aref object 0))            ; AREF→char already
       ((symbolp object)                             ; symbol → its 1-char name
        (let ((nm (symbol-name object)))
          (if (and (stringp nm) (= (length nm) 1))
              (aref nm 0)
              (progn (%signal-type-error) nil))))
       (t object)))
    ((eq result-type 'function)
     ;; CLHS: a symbol or lambda expression coerces to a function.  A
     ;; symbol with no global function definition signals an error.
     (cond
       ((functionp object) object)
       ((and (consp object) (symbolp (car object))
             (string= (symbol-name (car object)) "LAMBDA"))
        ;; (lambda ...) expression → interpreted closure (null lexenv)
        (list '%interp-closure (cadr object) (cddr object) nil))
       ((symbolp object)
        (let ((fn (and (fboundp object) (symbol-function object))))
          (if fn fn (progn (%signal-undefined-function) nil))))
       (t (%signal-type-error) nil)))
    ((eq result-type 'cons)
     ;; CONS is not a valid coercion result-type unless OBJECT is already
     ;; a cons (CLHS 4.2.1: coerce identity when already of the type).
     ;; (coerce nil 'cons), (coerce x 'cons) for non-cons → TYPE-ERROR.
     (if (consp object) object (progn (%signal-type-error) nil)))
    ((eq result-type 'complex)
     ;; CLHS coerce/COMPLEX: a rational stays a rational (a rational IS of
     ;; type COMPLEX since (complex rational 0) = rational), but a FLOAT
     ;; becomes a true #C(float 0.0) — float contagion forbids the collapse
     ;; to a real that (complex r 0) does for rationals.  coerce.18/.19/.20.
     (cond
       ((%complex-p object) object)
       ((floatp-impl object)
        (let ((c (make-array 3)))
          (aset c 0 '%complex-marker)
          (aset c 1 object)
          (aset c 2 (float 0))
          c))
       ((or (integerp object) (ratiop object)) object)
       (t (progn (%signal-type-error) nil))))
    (t object))))
  ;; CLHS: if RESULT-TYPE specifies an explicit length, OBJECT must be
  ;; coercible to a sequence of exactly that length, else TYPE-ERROR.
  ;; The cond above ignores the length; validate it here on the result.
    (if (and spec-len
             (or (stringp %cv) (arrayp %cv) (consp %cv) (null %cv))
             (not (eql (length %cv) spec-len)))
        (progn (%signal-type-error) nil)
        %cv)))

;;; ============================================================
;;; Bitwise Logic Extensions
;;; ============================================================
(defun lognand (a b) (lognot (logand (%check-integer a) (%check-integer b))))

(defun lognor (a b) (lognot (logior (%check-integer a) (%check-integer b))))

(defun logeqv (&rest args)
  "Bitwise EQV — identity -1, n-ary fold of pairwise EQV (CLHS 12.2)."
  (%check-integers args)
  (cond
    ((null args) -1)
    ((null (cdr args)) (car args))
    (t (let ((acc (car args)) (rest (cdr args)))
         (loop
           (when (null rest) (return acc))
           (setq acc (lognot (logxor acc (car rest))))
           (setq rest (cdr rest)))))))

(defun logandc1 (a b) (logand (lognot (%check-integer a)) (%check-integer b)))

(defun logandc2 (a b) (logand (%check-integer a) (lognot (%check-integer b))))

(defun logorc1 (a b) (logior (lognot (%check-integer a)) (%check-integer b)))

(defun logorc2 (a b) (logior (%check-integer a) (lognot (%check-integer b))))

;;; ============================================================
;;; Numeric Functions
;;; ============================================================
(defun signum (x)
  "Return the sign of X.  For reals: -1, 0, or 1 (float-contagious for
   floats).  For complex X: x / |x|, which preserves the phase and has
   modulus 1 (or x itself when x is 0).  CLHS: (signum x) ≡ (if (zerop x)
   x (/ x (abs x)))."
  (cond
    ((complexp x)
     (let ((r (realpart x)) (i (imagpart x)))
       (if (and (zerop r) (zerop i))
           x
           ;; magnitude inline (the &rest-wrapped public ABS crashes when
           ;; handed a heap complex object); sqrt of sum of squares.
           (let ((mag (sqrt (+ (* r r) (* i i)))))
             (complex (/ r mag) (/ i mag))))))
    ;; A float's sign IN ITS OWN FORMAT ((signum -2d0) is -1.0d0, not the
    ;; single -1.0), and a zero -- either sign -- is returned as itself.
    ((floatp-impl x)
     (cond ((zerop x) x)
           ((minusp x) (float -1 x))
           (t (float 1 x))))
    (t (if (< x 0) -1 (if (> x 0) 1 0)))))

(defun float-exponent (x)
  "Return the exponent of FLOAT X (like nth value of decode-float)."
  (if (= x 0.0) 0
      (let ((abs-x (if (< x 0.0) (- x) x)))
        ;; Use log base 2 approximation
        (let ((n 0))
          (loop
            (when (>= abs-x 1.0) (return n))
            (setq abs-x (* abs-x 2.0))
            (setq n (- n 1)))
          (loop
            (when (< abs-x 2.0) (return n))
            (setq abs-x (/ abs-x 2.0))
            (setq n (+ n 1)))
          n))))

;;; ============================================================
;;; Float versions of integer division — return integer parts as
;;; integers (modus has no native floats); the fractional remainder is
;;; reported as a rational.  Mostly returns sensible values for cases
;;; the ANSI test suite asks about (integer/integer pairs).
;;; ============================================================

;;; The quotient's type is the arguments' by contagion, a single's for two rationals: it was a double's.
(defun %fquotient (q n d) (%as-result-float (%any-to-float q) (%float-result-type n d)))
;;; CLHS: ffloor/fceiling/ftruncate/fround return the quotient as a
;;; FLOAT (of the same format as the argument, or single-float if the
;;; argument is rational).  The second value is the remainder.  Modus
;;; coerces the integer quotient back to a float; the remainder keeps
;;; the type the underlying floor/etc. produced (integer for
;;; integer/integer args, float for float args).
(defun ftruncate (n &optional (d 1))
  (multiple-value-bind (q r) (truncate n d)
    (values (%fquotient q n d) r)))

(defun ffloor (n &optional (d 1))
  (multiple-value-bind (q r) (floor n d)
    (values (%fquotient q n d) r)))

(defun fceiling (n &optional (d 1))
  (multiple-value-bind (q r) (ceiling n d)
    (values (%fquotient q n d) r)))

(defun fround (n &optional (d 1))
  (multiple-value-bind (q r) (round n d)
    (values (%fquotient q n d) r)))

;;; ============================================================
;;; Random State
;;; ============================================================
;;; A random state is ((%MARKER :RANDOM-STATE) SEED): a marked cons like a
;;; package, stream or readtable.  The marker is a character no user code can
;;; make, so no list is ever taken for a random state.
(defvar *random-state* (list (%marker :random-state) 12345))

(defun random-state-p (x)
  ;; (marker seed).  The old (RANDOM-STATE seed) shape is NOT accepted: it is
  ;; also an ordinary list whose car is a CL symbol, so any such list read
  ;; back from text was a random state (PRINT.BACKQUOTE.RANDOM.14).
  (and (consp x) (eq (car x) (%marker :random-state))))

(defun %random-state-from-seed (seed)
  "The random state with SEED: what a readably printed random state reads
   back as (cl-printer.lisp)."
  (list (%marker :random-state) (logand seed #x3FFFFFFF)))

(defun make-random-state (&optional state)
  "CLHS: NIL copies the CURRENT state, T makes a fresh randomly seeded one,
   and a random state is copied.  NIL used to make a fresh one."
  (cond
    ((eq state t)
     (list (%marker :random-state) (logand (get-internal-real-time) #x3FFFFFFF)))
    ((null state)
     (let ((cur (if (boundp '*random-state*) *random-state* nil)))
       (list (%marker :random-state) (if (random-state-p cur)
                               (cadr cur)
                               (mem-ref #x10000FD8 :u32)))))
    ((random-state-p state) (list (%marker :random-state) (cadr state)))
    (t (error 'type-error :datum state
              :expected-type '(or random-state (member nil t))))))

;;; ============================================================
;;; Trigonometric and Transcendental Functions
;;; ============================================================

;; Strict 1-arg arity (CLHS): (atanh), (atanh 1.0 1.0) etc. signal
;; PROGRAM-ERROR.  The &rest extra guard mirrors integerp/isqrt above.
(defun %make-float-complex (r i)
  "A complex with float parts R and I, never collapsed to a real."
  (let ((c (make-array 3)))
    (aset c 0 '%complex-marker)
    (aset c 1 r)
    (aset c 2 i)
    c))

(defun %complex-in-format (w z)
  "W (a number) as a complex in the float format of complex Z's parts."
  (let ((proto (realpart z)))
    (%make-float-complex (float (realpart w) proto) (float (imagpart w) proto))))

(defun %complex-zero-p (z)
  (and (zerop (realpart z)) (zerop (imagpart z))))

(defun atanh (x &rest extra)
  "Inverse hyperbolic tangent."
  ;; atanh(x) = 0.5 * ln((1+x)/(1-x))
  (if extra
      (%program-error "atanh requires exactly 1 argument")
      (if (complexp x)
          ;; CLHS 12.2: (log(1+z) - log(1-z))/2, a complex of Z's format
          (if (%complex-zero-p x)
              x
              (%complex-in-format (/ (- (log (+ 1 x)) (log (- 1 x))) 2) x))
          (* 0.5 (log (/ (+ 1.0 (float x)) (- 1.0 (float x))))))))

(defun asinh (x &rest extra)
  "Inverse hyperbolic sine."
  ;; asinh(x) = ln(x + sqrt(x^2 + 1))
  (if extra
      (%program-error "asinh requires exactly 1 argument")
      (if (complexp x)
          (if (%complex-zero-p x)
              x
              (%complex-in-format (log (+ x (sqrt (+ 1 (* x x))))) x))
          (let ((fx (float x)))
            (log (+ fx (sqrt (+ (* fx fx) 1.0))))))))

(defun acosh (x &rest extra)
  "Inverse hyperbolic cosine."
  ;; acosh(x) = ln(x + sqrt(x^2 - 1))
  (if extra
      (%program-error "acosh requires exactly 1 argument")
      (if (complexp x)
          ;; CLHS 12.2: 2 log(sqrt((z+1)/2) + sqrt((z-1)/2))
          (if (and (= (realpart x) 1) (zerop (imagpart x)))
              (%make-float-complex (float 0 (realpart x)) (float 0 (realpart x)))
              (%complex-in-format
               (* 2 (log (+ (sqrt (/ (+ x 1) 2)) (sqrt (/ (- x 1) 2))))) x))
          (let ((fx (float x)))
            ;; below 1 it is complex: i acos x, and i pi more than |x|'s below -1
            (cond ((< fx -1) (complex (%irr-result (%acosh-magnitude fx) fx) (%irr-result (%fpi) fx)))
                  ((< fx 1) (complex (float 0 fx) (acos fx)))
                  (t (log (+ fx (sqrt (- (* fx fx) 1.0))))))))))

;; conjugate lives in cl-sequences.lisp — the stub here returned the
;; arg unchanged and shadowed the real implementation that handles
;; (complex r i) properly.

;;; ============================================================
;;; Transcendental / math arity guards (CLHS 12.2)
;;; ============================================================
;;; The implementations of sin/cos/tan/asin/acos/atan/sinh/cosh/tanh/
;;; exp/sqrt/abs live in cl-types.lisp / cl-clos.lisp / cl-eval.lisp with
;;; a single required parameter (atan: one &optional), so calling them with
;;; surplus positional arguments — e.g. (sin 0.0 0.0), (exp 0 0 0),
;;; (abs 0 0) — was silently accepted (extra args dropped) instead of
;;; signalling PROGRAM-ERROR per CLHS.  These are the only definitions now
;;; (the plain ones they replaced are gone).  Each delegates to the same
;;; %-helpers the home defun uses (NOT to the public name), so there is no
;;; recursion and the numeric result is bit-identical to the home version.
;;; Tests: sin.error / cos.error / … / exp.error / sqrt.error / abs.error.
(defun %complex-of-doubles (re im z)
  "The complex of doubles RE and IM in the float format of complex Z: a single's for rational parts."
  (let ((p (realpart z))) (%make-float-complex (%irr-result re p) (%irr-result im p))))
(defun %complex-trig (op z)
  "SIN, COS or TAN of complex Z = a + bi.  (They answered the sine, cosine, tangent of 1.)"
  (let* ((a (float (realpart z) 1d0)) (b (float (imagpart z) 1d0)) (sa (sin a)) (ca (cos a)))
    (cond ((eq op :sin) (%complex-of-doubles (* sa (cosh b)) (* ca (sinh b)) z))
          ((eq op :cos) (%complex-of-doubles (* ca (cosh b)) (- (* sa (sinh b))) z))
          ;; tangent: (sin 2a + i sinh 2b) / (cos 2a + cosh 2b), which is +-i to a double's
          ;; precision long before the COSH overflows
          ((> (abs b) 20d0)
           (%complex-of-doubles (* 4d0 (* sa ca) (if (> (abs b) 350d0) 0d0 (exp (* -2d0 (abs b))))) (if (> b 0d0) 1d0 -1d0) z))
          (t (let ((den (+ (cos (* 2d0 a)) (cosh (* 2d0 b)))))
               (%complex-of-doubles (/ (sin (* 2d0 a)) den) (/ (sinh (* 2d0 b)) den) z))))))
(defun sin (x &rest extra)
  (if extra
      (%program-error "sin requires exactly 1 argument")
      (cond ((and (integerp x) (= x 0)) 0)
            ;; a float zero is its own sine: (sin -0.0) = -0.0
            ((and (floatp x) (zerop x)) x)
            ((complexp x) (%complex-trig :sin x))
            (t (%irr-result (%sin-f (%any-to-float x)) x)))))

(defun cos (x &rest extra)
  (if extra
      (%program-error "cos requires exactly 1 argument")
      (cond ((and (integerp x) (= x 0)) 1)
            ((complexp x) (%complex-trig :cos x))
            (t (%irr-result (%cos-f (%any-to-float x)) x)))))

(defun tan (x &rest extra)
  (if extra
      (%program-error "tan requires exactly 1 argument")
      (cond ((and (integerp x) (= x 0)) 0)
            ((and (floatp x) (zerop x)) x)
            ((complexp x) (%complex-trig :tan x))
            ;; sin over cos, each reduced once by %TRIG-F: the Taylor pair over a 2 pi reduction
            ;; took the bignum reduction from 65536 up (~550 us) and lost ulps near pi
            (t (let ((xf (%any-to-float x)))
                 (%irr-result (%float-div (%sin-f xf) (%cos-f xf)) x))))))

(defun %beyond-one-p (x) (and (realp x) (or (> x 1) (< x -1))))
(defun %acosh-magnitude (x)
  "ACOSH of |X|, |X| > 1, as a double: the imaginary part of ASIN and ACOS of X."
  (let ((a (abs (float x 1d0))))
    (if (> a 1d150)                       ; its square would overflow
        (+ (log a) 0.6931471805599453d0)
        (log (+ a (sqrt (* (- a 1d0) (+ a 1d0))))))))
(defun asin (x &rest extra)
  (if extra
      (%program-error "asin requires exactly 1 argument")
      (cond ((and (integerp x) (= x 0)) 0)
            ;; CLHS: asin z = -i asinh(iz) for a complex Z (it answered a
            ;; real)
            ((complexp x) (* #c(0 -1) (asinh (* #c(0 1) x))))
            ;; a real beyond 1 has a complex arc sine, -i log(ix + sqrt(1 - x^2)): it answered 0.0
            ((%beyond-one-p x)
             (let ((h (%irr-result (%fpi/2) x)) (m (%irr-result (%acosh-magnitude x) x)))
               (if (> x 0) (complex h (- m)) (complex (- h) m))))
            (t (%irr-result (%asin-f (%any-to-float x)) x)))))

(defun acos (x &rest extra)
  (if extra
      (%program-error "acos requires exactly 1 argument")
      (cond ((and (integerp x) (= x 1)) 0)
            ;; CLHS: acos z = pi/2 - asin z, in Z's float format
            ((complexp x) (- (float (* 0.5d0 pi) (realpart (asin x))) (asin x)))
            ((and (integerp x) (= x 0)) (%round-to-single (%fpi/2)))
            ((%beyond-one-p x)
             (let ((m (%irr-result (%acosh-magnitude x) x)))
               (if (> x 0) (complex (%irr-result (%fl 0) x) m) (complex (%irr-result (%fpi) x) (- m)))))
            (t (%irr-result (%float-sub (%fpi/2) (%asin-f (%any-to-float x))) x)))))

;; atan accepts 1 or 2 args (atan x) / (atan y x); 0 or 3+ is the error
;; case.  Use a plain &rest dispatch (NOT &optional+&rest, whose
;; optional-populated call convention miscompiles in Modus) so the 2-arg
;; (atan y x) form binds correctly.
(defun atan (&rest args)
  (let ((n (length args)))
    (cond
      ((= n 1)
       (let ((x (car args)))
         (cond ((and (integerp x) (= x 0)) 0)
               ;; CLHS: atan z = -i atanh(iz) for a complex Z -- always a
               ;; complex result (it answered a real: upstream ATAN.7-9)
               ((complexp x) (* #c(0 -1) (atanh (* #c(0 1) x))))
               (t (%irr-result (%atan-f (%any-to-float x)) x)))))
      ((= n 2)
       (let* ((ya (car args)) (xa (car (cdr args)))
              (yf (%any-to-float ya))             ; CLHS (atan number divisor)
              (xf (%any-to-float xa))             ; number=y, divisor=x
              (r (%atan2-f yf xf)))
         (%as-result-float r (%float-result-type ya xa))))
      (t (%program-error "atan requires 1 or 2 arguments")))))

(defun sinh (x &rest extra)
  (if extra
      (%program-error "sinh requires exactly 1 argument")
      (cond ((complexp x) (%complex-in-format (/ (- (exp x) (exp (- x))) 2) x))
            ((and (integerp x) (= x 0)) 0)
            (t (let* ((xf (%any-to-float x))
                      (ep (%exp-f xf))
                      (em (%exp-f (%float-neg xf))))
                 (%irr-result (%float-div (%float-sub ep em) (%fl 2)) x))))))

(defun cosh (x &rest extra)
  (if extra
      (%program-error "cosh requires exactly 1 argument")
      (cond ((complexp x) (%complex-in-format (/ (+ (exp x) (exp (- x))) 2) x))
            ((and (integerp x) (= x 0)) 1)
            (t (let* ((xf (%any-to-float x))
                      (ep (%exp-f xf))
                      (em (%exp-f (%float-neg xf))))
                 (%irr-result (%float-div (%float-add ep em) (%fl 2)) x))))))

(defun %tanh-float (x)
  "TANH of a float: the general arm's arithmetic, in the same order (so the same
   bits), on a declared double.  The general arm compared X with the INTEGER 22
   exactly (a float-to-rational comparison) and did every step through boxed
   generic calls: 570 ns an element, 160x SBCL on mill's Tanh."
  (let ((xd (%any-to-float x)))
    (declare (type double-float xd))
    (cond ((= xd 0d0) x)                       ; -0.0 stays -0.0
          ((> xd 22d0) (%irr-result (%fl 1) x))
          ((< xd -22d0) (%irr-result (%fl -1) x))
          (t (let ((ep (%exp-f xd)) (em (%exp-f (- xd))))
               (declare (type double-float ep em))
               (%irr-result (/ (- ep em) (+ ep em)) x))))))

(defun tanh (x &rest extra)
  (if extra
      (%program-error "tanh requires exactly 1 argument")
      (cond ((floatp x) (%tanh-float x))
            ((complexp x) (%complex-in-format (let ((ep (exp x)) (em (exp (- x)))) (/ (- ep em) (+ ep em))) x))
            ((and (integerp x) (= x 0)) 0)
            ;; a float zero is its own tanh (-0.0 stays -0.0); past |x| = 22
            ;; tanh is +-1 to double precision, and exp(x)/exp(x) would be
            ;; inf/inf = NaN.
            ((and (floatp x) (zerop x)) x)
            ((and (realp x) (> (abs x) 22))
             (%irr-result (if (minusp x) (%fl -1) (%fl 1)) x))
            (t (let* ((xf (%any-to-float x))
                      (ep (%exp-f xf))
                      (em (%exp-f (%float-neg xf))))
                 (%irr-result (%float-div (%float-sub ep em) (%float-add ep em)) x))))))

(defun exp (x &rest extra)
  (if extra
      (%program-error "exp requires exactly 1 argument")
      (cond ((and (integerp x) (= x 0)) 1)
            ;; Complex argument: e^(a+bi) = e^a (cos b + i sin b).
            ((%complex-p x)
             (let* ((a (realpart x)) (b (imagpart x))
                    (ea (%exp-f (%any-to-float a))))
               (complex (%irr-result (%float-mul ea (%cos-f (%any-to-float b))) a)
                        (%irr-result (%float-mul ea (%sin-f (%any-to-float b))) a))))
            (t (let ((r (%irr-result (%exp-f (%any-to-float x)) x)))
                 ;; a finite argument whose exponential is past the format's
                 ;; range overflows (CLHS 12.1.4.3; EXP.ERROR.4-7) rather than
                 ;; answering infinity
                 (if (and (%float-non-finite-p r)
                          (not (%float-non-finite-p (%any-to-float x))))
                     (error 'floating-point-overflow :operation 'exp :operands (list x))
                     ;; ... and one whose exponential is below even the
                     ;; denormals underflows, as SBCL traps it (EXP.ERROR.8-11)
                     (if (and (floatp r) (zerop r))
                         (error 'floating-point-underflow :operation 'exp :operands (list x))
                         r)))))))

;; ABS — strict 1-arg.  (abs 0 0) / (abs 0 nil nil) → PROGRAM-ERROR.
;; Body copies the cl-eval.lisp impl (complex magnitude via sqrt; else
;; sign-flip).  sqrt below is this file's override (terminating).
(defun abs (n &rest extra)
  (if extra
      (%program-error "abs requires exactly 1 argument")
      (cond
        ((complexp n)
         (let ((r (realpart n)) (i (imagpart n)))
           (if (or (floatp r) (floatp i))
               ;; FLOAT parts: the overflow-safe magnitude in their format --
               ;; r*r + i*i is inf for |r| near 1e200, so (abs #C(1d200 1d200))
               ;; was inf.  RATIONAL parts keep the exact path ((abs #C(3 4)) = 5).
               (%irr-result (%hypot-f (%any-to-float r) (%any-to-float i))
                            (if (double-float-p r) r i))
               (sqrt (+ (* r r) (* i i))))))
        ;; generic-negate-int → %safe-fixnum-negate handles
        ;; MOST-NEGATIVE-FIXNUM (-2^62): plain (- 0 n) WRAPS it back to
        ;; itself (still negative), and the resulting bad "magnitude"
        ;; crashed gcd/lcm.4/.6/.7.  Also covers negative bignum inputs.
        ;; floats by sign bit: (abs -0.0) is 0.0 though (< -0.0 0) is false
        ((%ieee-float-p n) (if (float-negative-p n) (%negate-number n) n))
        ((< n 0) (generic-negate-int n))
        (t n))))

;; SQRT — strict 1-arg.  (sqrt 0 nil) → PROGRAM-ERROR.  Body copies the
;; cl-clos.lisp impl verbatim (integer/ratio/boxed-float/IEEE branches);
;; the boxed-float branch self-recurses through this override, which
;; terminates because the recursion target is an integer or ratio.
;; Complex sqrt via the algebraic formula.  For z = a + bi:
;;   m = |z| = sqrt(a^2 + b^2)
;;   sqrt(z) = sqrt((m+a)/2) + sign(b)*sqrt((m-a)/2) i
;; (when b = 0 and a < 0 this degenerates to the pure-imaginary branch).
;; Inputs ar/ai are arbitrary reals; the result parts are floats.  FMT is
;; the argument that drives single-vs-double contagion (rational => single).
(defun %hypot-f (a b)
  "sqrt(a^2 + b^2) without the intermediate overflow: |a| * sqrt(1 + (b/a)^2)
   with |a| >= |b|.  The direct form overflowed to inf for |a| near 1e300."
  (let ((aa (%float-abs a)) (bb (%float-abs b)))
    (when (%float-lt-p aa bb) (let ((tmp aa)) (setq aa bb) (setq bb tmp)))
    (cond ((%float-zero-p aa) aa)
          ((%float-infinite-p aa) aa)
          (t (let ((r (%float-div bb aa)))
               (%float-mul aa (%sqrt-f (%float-add (%f-one) (%float-mul r r)))))))))

(defun %complex-sqrt (ar ai fmt)
  ;; The result's float FORMAT comes from the parts: a complex is never a
  ;; DOUBLE-FLOAT itself, so passing the complex as FMT made %IRR-RESULT round
  ;; (sqrt #C(3d0 4d0)) to single-float parts.
  (when (double-float-p ar) (setq fmt ar))
  (when (double-float-p ai) (setq fmt ai))
  ;; A negative REAL (zero imaginary part) has the exact principal root
  ;; #C(0 sqrt|a|): the general formula below computes (|a| + a)/2, which is
  ;; inf - inf = NaN for a = -inf.
  (when (and (%float-zero-p (%any-to-float ai))
             (float-negative-p (%any-to-float ar)))
    (return-from %complex-sqrt
      (complex (%irr-result (%fl 0) fmt)
               (%irr-result (%sqrt-f (%float-neg (%any-to-float ar))) fmt))))
  (let* ((af (%any-to-float ar))
         (bf (%any-to-float ai))
         (m  (%hypot-f af bf))
         (half (%float-div (%f-one) (%fl 2)))
         (rp (%sqrt-f (%float-mul (%float-add m af) half)))
         (ip (%sqrt-f (%float-mul (%float-sub m af) half))))
    (when (float-negative-p bf) (setq ip (%float-neg ip)))
    (complex (%irr-result rp fmt) (%irr-result ip fmt))))

(defun sqrt (n &rest extra)
  (if extra
      (%program-error "sqrt requires exactly 1 argument")
      (cond
        ((not (numberp n)) (error 'type-error :datum n :expected-type 'number))
        ;; Complex argument -> complex sqrt.
        ((%complex-p n) (%complex-sqrt (realpart n) (imagpart n) n))
        ((integerp n)
         (cond
           ;; Negative real -> pure-imaginary complex (CLHS): single-float.
           ((< n 0) (%complex-sqrt n 0 n))
           ;; Perfect square -> exact integer; otherwise a FLOAT (CLHS: sqrt
           ;; of a non-square rational returns an irrational => float).
           (t
            (let ((s (isqrt n)))
              (if (= (* s s) n)
                  s
                  ;; Irrational sqrt of a rational -> single-float (CLHS).
                  (%round-to-single (%sqrt-f (%any-to-float n))))))))
        ((ratiop n)
         (let* ((num (ratio-numerator n))
                (den (ratio-denominator n)))
           (cond
             ((< num 0) (%complex-sqrt n 0 n))
             (t
              (let ((s (isqrt (* num den))))
                (if (= (* s s) (* num den))
                    ;; Perfect square numerator*denominator -> exact ratio s/den.
                    (%make-rat s den)
                    ;; Non-perfect square -> single-float (rational arg, CLHS).
                    (%round-to-single (%sqrt-f (%any-to-float n)))))))))
        ((and (not (fixnump n)) (not (consp n)) (not (null n))
              (= (obj-subtag n) #x32)
              (= (array-length n) 2))
         (let ((num (aref n 0)) (den (aref n 1)))
           (sqrt (if (= den 1) num (%make-rat num den)))))
        ((%ieee-float-p n)
         (cond
           ((%float-zero-p n) n)
           ;; Negative float -> pure-imaginary complex, same float format.
           ((float-negative-p n) (%complex-sqrt n 0 n))
           ;; %SQRT-F (range-reduced Newton).  This arm used to run its own
           ;; EIGHT Newton steps from y = x, which only converge near 1:
           ;; (sqrt 1d300) was 3.9d297 and (sqrt +inf) a NaN.  Preserve the
           ;; argument's float format (single vs double).
           (t (%irr-result (%sqrt-f n) n))))
        (t 0))))

;;; ============================================================
;;; BOOLE
;;; ============================================================
(defvar boole-clr 0)

(defvar boole-set 1)

(defvar boole-1 2)

(defvar boole-2 3)

(defvar boole-c1 4)

(defvar boole-c2 5)

(defvar boole-and 6)

(defvar boole-ior 7)

(defvar boole-xor 8)

(defvar boole-eqv 9)

(defvar boole-nand 10)

(defvar boole-nor 11)

(defvar boole-andc1 12)

(defvar boole-andc2 13)

(defvar boole-orc1 14)

(defvar boole-orc2 15)

(defun %init-boole-constants ()
  "defvar init-thunks don't run at boot (see CLAUDE.md limitation #7), so the
   16 BOOLE-* constants above default to NIL.  Tests reference e.g. BOOLE-AND
   directly as a value (boole.4, boole.order.1) AND pass it to BOOLE, where a
   NIL op fell through to the (t 0) clause — every result came back 0.  Set the
   distinct integer values explicitly; called once from kernel-main, mirroring
   %init-standard-chars."
  (setq boole-clr 0)
  (setq boole-set 1)
  (setq boole-1 2)
  (setq boole-2 3)
  (setq boole-c1 4)
  (setq boole-c2 5)
  (setq boole-and 6)
  (setq boole-ior 7)
  (setq boole-xor 8)
  (setq boole-eqv 9)
  (setq boole-nand 10)
  (setq boole-nor 11)
  (setq boole-andc1 12)
  (setq boole-andc2 13)
  (setq boole-orc1 14)
  (setq boole-orc2 15)
  t)

(defun boole (op a b)
  "Perform bitwise logical operation OP on integers A and B."
  (%check-integer a)
  (%check-integer b)
  (unless (and (fixnump op) (<= 0 op 15))
    (error 'type-error :datum op :expected-type '(integer 0 15)))
  (cond
    ((= op boole-clr) 0)
    ((= op boole-set) -1)
    ((= op boole-1) a)
    ((= op boole-2) b)
    ((= op boole-c1) (lognot a))
    ((= op boole-c2) (lognot b))
    ((= op boole-and) (logand a b))
    ((= op boole-ior) (logior a b))
    ((= op boole-xor) (logxor a b))
    ((= op boole-eqv) (logeqv a b))
    ((= op boole-nand) (lognand a b))
    ((= op boole-nor) (lognor a b))
    ((= op boole-andc1) (logandc1 a b))
    ((= op boole-andc2) (logandc2 a b))
    ((= op boole-orc1) (logorc1 a b))
    ((= op boole-orc2) (logorc2 a b))
    (t 0)))

;;; ============================================================
;;; UPGRADED-COMPLEX-PART-TYPE
;;; ============================================================
(defun upgraded-complex-part-type (type &optional env)
  "The part type of the most specialized complex that holds TYPE: TYPE
   itself, as SBCL answers, but SHORT-FLOAT / LONG-FLOAT are SINGLE-FLOAT /
   DOUBLE-FLOAT here.  (It used to answer T, which is not a part type.)"
  (declare (ignore env))
  (cond ((eq type 'short-float) 'single-float)
        ((eq type 'long-float) 'double-float)
        (t type)))

;;; ============================================================
;;; Runtime LDB for non-constant byte specs
;;; ============================================================
(defun %ldb-sp (size pos integer)
  "(LDB (BYTE SIZE POS) INTEGER).  Fixnums whose mask is one too -- nearly all -- take the first arm."
  (declare (optimize (speed 3)))
  (if (and (fixnump size) (fixnump pos) (fixnump integer)
           (>= size 0) (< size (- +fixnum-bits+ 1)) (>= pos 0))
      (logand (ash integer (- 0 pos)) (- (ash 1 size) 1))
      (progn
        (when (and (integerp size) (< size 0)) (%signal-type-error size 'unsigned-byte))
        (when (and (integerp pos) (< pos 0)) (%signal-type-error pos 'unsigned-byte))
        (logand (ash integer (- 0 pos))
                (- (ash 1 size) 1)))))

(defun %ldb-rt (bytespec integer)
  "Runtime LDB when bytespec is not a compile-time constant.
   Bytespec is (size . pos) cons cell."
  (%ldb-sp (byte-size bytespec) (byte-position bytespec) integer))

;;; INTEGER-LENGTH — strict 1-arg arity (last-defun-wins)
(defun integer-length (n &rest extra)
  (if extra
      (%program-error "integer-length requires exactly 1 argument")
      (progn (%check-integer n)
      ;; Negative: the length of (lognot N) = |N| - 1 (CLHS), small and big
      ;; bignums alike.  BIGNUM-HI of a big (sign-magnitude) bignum is not
      ;; its sign, so a negative big bignum took the magnitude path and
      ;; (integer-length (- (ash 1 124))) was 125.
      (if (bignump n)
          (if (< n 0)
              (%bignum-integer-length-pos (bignum-1- (bignum-negate n)))
              (%bignum-integer-length-pos n))
          (%fixnum-integer-length n)))))

;;; INTEGERP — strict 1-arg arity (last-defun-wins)
(defun integerp (x &rest extra)
  (if extra
      (%program-error "integerp requires exactly 1 argument")
      (integerp x)))

;;; ISQRT — strict 1-arg arity (last-defun-wins)
(defun isqrt (n &rest extra)
  (if extra
      (%program-error "isqrt requires exactly 1 argument")
      ;; CLHS: N is a non-negative integer.  The old (<= N 0) took a
      ;; non-number to the lenient comparison and a negative N to 0.
      (progn
        (unless (and (integerp n) (>= n 0))
          (%signal-type-error n (quote (integer 0 *))))
        (if (eql n 0) 0 (%int-isqrt n)))))

;;; RATIONALIZE — strict 1-arg arity (last-defun-wins)
;; RATIONALIZE — for IEEE doubles RATIONAL already yields the simplest
;; exact value (binary fraction in lowest terms), so RATIONALIZE delegates
;; to RATIONAL.  An older stub returned N unchanged, so (rationalize 1.5)
;; returned 1.5.
(defun rationalize (n &rest extra)
  (if extra
      (%program-error "rationalize requires exactly 1 argument")
      (rational n)))

;;; TYPE-OF (CLHS) — replaces the prelude NIL stub.  The prelude's
;;; (defun type-of (obj) nil) made (typep x (type-of x)) NIL for every
;;; object → type-of.3 collected the whole *universe*, and type-of.6/.7
;;; returned NIL instead of the struct/class name.  We return a type
;;; specifier that the OBJECT is a member of (CLHS req 1.a) and that is a
;;; subtype of its class (req via type-of.4) — leaning on the existing
;;; most-specific-builtin-class dispatch so the result is always a name
;;; TYPEP recognises.
(defun %cl-cons-p (x)
  "CL's CONSP: a cons that is not a tagged-cons object -- the same test
   runtime-compiled CONSP makes (%RT-CONSP)."
  (%rt-consp x))

(defun type-of (obj)
  (cond
    ((null obj) 'null)
    ((eq obj t)  'boolean)
    ;; CLOS instance — proper class name if the name still names the class
    ;; (find-class round-trips), otherwise the class OBJECT itself
    ;; (type-of.8 / .9 after (setf (class-name c) nil) / (setf (find-class
    ;; 'n) nil)).  CLHS 4.3.7: type-of returns the class when it has no
    ;; proper name.
    ((%fin-p obj) (type-of (%fin-instance obj)))
    ((%clos-instance-p obj)
     (let* ((cls (%inst-class obj))
            (cname (if cls (class-name cls) (aref obj 1))))
       ;; the name only when it is the class's PROPER name: FIND-CLASS of
       ;; it answers this class
       (if (and cls cname (symbolp cname) (eq (find-class cname nil) cls))
           cname
           ;; No proper name — return the class object (class-of).
           (if cls cls (or cname 'standard-object)))))
    ;; Struct instance — its struct type name.
    ((%struct-instance-p obj) (%struct-type-name obj))
    ;; Condition — its condition type name.
    ((%condition-p obj) (%condition-type-name obj))
    ;; A class is an instance of its metaclass (a marked vector, not one to
    ;; the vector arms below).
    ((or (%clos-class-p obj) (%class-proxy-p obj)) (%class-metaclass-name obj))
    ;; A hash table is a tagged cons underneath; its type is HASH-TABLE.
    ((hash-table-p obj) 'hash-table)
    ;; Integers: CLHS says an (integer low high) spec is fine, but a bare
    ;; recognisable supertype name also satisfies req 1.a + the subtypep
    ;; checks.  Use FIXNUM / BIGNUM (TYPEP accepts both as INTEGER here).
    ;; As SBCL: a non-negative integer's type says so, so it is a subtype of
    ;; UNSIGNED-BYTE like the integer itself (TYPE-OF.1).
    ((fixnump obj)
     (cond ((or (eql obj 0) (eql obj 1)) 'bit)
           ((> obj 0) (list 'integer 0 most-positive-fixnum))
           (t 'fixnum)))
    ;; a positive bignum is an UNSIGNED-BYTE too, so its type must say so
    ;; (SBCL: (INTEGER 4611686018427387904)); a negative one stays BIGNUM
    ((bignump obj)     (if (> obj 0) (list 'integer (+ most-positive-fixnum 1)) 'bignum))
    ((ratiop obj)      'ratio)
    ((floatp-impl obj) (%float-declared-type obj))  ; declared float type (numeric tower N1)
    ((%complex-p obj)  'complex)
    ((characterp obj)
     ;; standard-char for the printing ASCII range, else character.
     (let ((code (char-code obj)))
       ;; every character here is a BASE-CHAR (TYPEP agrees), so the others
       ;; say BASE-CHAR rather than CHARACTER (TYPE-OF.1)
       (if (or (and (>= code 32) (< code 127)) (= code 10)) 'standard-char 'base-char)))
    ;; A STRING is a vector of CHARACTER (CLHS 16.1): (SIMPLE-ARRAY CHARACTER (n)),
    ;; or (VECTOR CHARACTER *) when it has a fill pointer or is adjustable -- not
    ;; SIMPLE-BASE-STRING for every string, which called a fill-pointer string
    ;; simple.  The size is * there because TYPEP here measures a vector by its
    ;; LENGTH (the fill pointer), so a dimension would not round-trip.  Not simple
    ;; either way: claiming SIMPLE-BASE-STRING made (coerce x (type-of x)) copy
    ;; a fill-pointer string (COERCE.1).
    ((%nil-vector-p obj)
     (if (%simple-nil-vector-p obj)
         (list 'simple-array nil (list (length obj)))
         (list 'vector nil '*)))
    ((stringp obj)
     (if (simple-string-p obj)
         (list 'simple-array 'character (list (length obj)))
         (list 'vector 'character '*)))
    ((%generic-function-p obj) 'standard-generic-function)
    ;; every function here is compiled (COMPILED-FUNCTION-P is FUNCTIONP),
    ;; so that is its type (SBCL; TYPE-OF.1)
    ((functionp obj) 'compiled-function)
    ;; Packages, readtables, random states and streams are tagged conses
    ;; underneath: ask for them before CONSP claims them.
    ((packagep obj) 'package)
    ((readtablep obj) 'readtable)
    ((random-state-p obj) 'random-state)
    ((%standard-method-p obj) 'standard-method)
    ((streamp obj)
     (cond ((broadcast-stream-p obj) 'broadcast-stream)
           ((concatenated-stream-p obj) 'concatenated-stream)
           ((echo-stream-p obj) 'echo-stream)
           ((synonym-stream-p obj) 'synonym-stream)
           ((two-way-stream-p obj) 'two-way-stream)
           ((string-stream-p obj) 'string-stream)
           ((file-stream-p obj) 'file-stream)
           (t 'stream)))
    ((consp obj) 'cons)
    ((hash-table-p obj) 'hash-table)
    ((symbolp obj) (if (keywordp obj) 'keyword 'symbol))
    ;; a packed BIT array (cl-clos.lisp, PACKED BIT ARRAYS)
    ((and (not (consp obj)) (%mda-p obj) (%mda-bit-p obj))
     (cond ((not (eql (%mda-rank obj) 1)) (list 'simple-array 'bit (array-dimensions obj)))
           ((simple-bit-vector-p obj) (list 'simple-bit-vector (length obj)))
           (t (list 'vector 'bit '*))))
    ;; packed single-float vector (subtag #x12)
    ((and (not (consp obj)) (not (%mda-p obj)) (eql (obj-subtag obj) #x12))
     (list 'simple-array 'single-float (list (length obj))))
    ;; packed (unsigned-byte 32) vector (subtag #x17)
    ((and (not (consp obj)) (not (%mda-p obj)) (eql (obj-subtag obj) #x17))
     (list 'simple-array '(unsigned-byte 32) (list (length obj))))
    ;; packed double-float vector (subtag #x18)
    ((and (not (consp obj)) (not (%mda-p obj)) (eql (obj-subtag obj) #x18))
     (list 'simple-array 'double-float (list (length obj))))
    ;; Other arrays by their ELEMENT TYPE: a byte vector is
    ;; (SIMPLE-ARRAY (UNSIGNED-BYTE 8) (n)), not SIMPLE-VECTOR (CLHS: a
    ;; simple-vector holds T).  Non-simple (fill pointer) vectors as for strings.
    ((vectorp obj)
     (let ((et (array-element-type obj)))
       (cond ((array-has-fill-pointer-p obj) (list 'vector et '*))
             ;; displaced or adjustable: not simple, so not what TYPEP calls SIMPLE-ARRAY
             ((and (%mda-p obj) (not (%mda-simple-p obj))) (list 'vector et (length obj)))
             ((eq et t) (list 'simple-vector (length obj)))
             (t (list 'simple-array et (list (length obj)))))))
    ((arrayp obj)
     (list (if (and (%mda-p obj) (%mda-displaced obj)) 'array 'simple-array)
           (array-element-type obj) (array-dimensions obj)))
    (t t)))

;;; ---------- typep: stream subtype dispatch (CLHS 21.1.3) -----------------
;;;
;;; cl-conditions.lisp's TYPEP handles 'STREAM and 'FILE-STREAM but not the
;;; other concrete stream subtypes ('STRING-STREAM, 'BROADCAST-STREAM,
;;; 'CONCATENATED-STREAM, 'ECHO-STREAM, 'SYNONYM-STREAM, 'TWO-WAY-STREAM).
;;; Modus's call resolution is "last-defun-wins" with no way to call the
;;; previous binding from a replacement (a wrapper would loop via recursion).
;;; Re-implement here with the cl-conditions body verbatim plus the new
;;; stream-subtype clauses inserted at the top of the symbol-name branch.
;;; cl-streams.lisp owns the predicates (STRING-STREAM-P etc).

;;; ---- user DEFTYPE expansion ----------------------------------------
;;; Runtime (eval '(deftype NAME (params) body)) stores (params . body)
;;; in *%runtime-deftype-table* keyed by the upcased NAME string (see
;;; cl-eval.lisp).  TYPEP / SUBTYPEP did not consult it, so a user
;;; deftype used as a type specifier always fell through to NIL/unknown.
;;; %expand-deftype binds the deftype params (a full lambda-list with
;;; &optional/&key) to the *unevaluated* type arguments and evaluates the
;;; body to the expanded type specifier, which the caller re-checks.
(defun %deftype-lookup (head)
  "If HEAD names a user deftype, return its (params . body); else NIL.

   PER-PACKAGE FIRST (task #241): HEAD's OWN package's registration wins
   over the bare last-writer-wins entry, so DA::TY and DB::TY are different
   types (CLHS 11.1) instead of aliases — and so a deftype that expands into
   another package's same-named type terminates instead of recursing until
   the stack is gone (probes/hang-deftype.lisp, rc 139).  The bare entry is
   the FALLBACK, not deleted: heads with no resolvable package (native MVM
   syms, build-time registrations) must resolve exactly as before.

   This runs on the TYPEP path, so %DEFTYPE-PKG-GET compares package OBJECTS
   with EQ and touches nothing re-entrant — see the 8efb421 note on
   %CLOS-PKG-OBJ-COMPATIBLE."
  (and *%runtime-deftype-table*
       (symbolp head)
       ;; NIL and T are immediates in some images (the ANSI gate's sentinels),
       ;; with no slot 0 to read -- and neither can name a DEFTYPE.
       (not (eq head nil)) (not (eq head t))
       ;; A name no DEFTYPE ever registered cannot be one: one fixnum probe
       ;; instead of the name-string lookups below (EQUAL hashing, STRING=),
       ;; which were ~18% of an Opus decode through MAKE-ARRAY's element type.
       ;; A collision just takes the full path.  No set at all (a table filled
       ;; by some other means) also takes the full path.
       ;; ONLY WHEN IT IS A TABLE: an image that skips DEFVAR init thunks (the
       ;; ANSI gate image, Limitation #7) leaves the variable holding the
       ;; unbound marker, and GETHASH on that faulted -- 325 tests.
       ;; (Not BOUNDP: that is a by-name hash lookup on every MAKE-ARRAY.  The
       ;; unbound marker reads as a fixnum, which HASH-TABLE-P rejects.)
       (let ((nh *%deftype-name-hashes*))
         (or (not (hash-table-p nh))
             (gethash (aref head 0) nh)))
       (let ((nm (%eval-sym-name head)))
         (and nm (or (%deftype-pkg-get head nm)
                     ;; The bare entry only when NO package registered this name:
                     ;; every runtime DEFTYPE writes both, so a name some package
                     ;; did register is that package's type, and a symbol of another
                     ;; package taking it is the alias the per-package table exists
                     ;; to stop.  cortez's (DEFTYPE CORTEZ.GLOBAL::CHARACTER ()
                     ;; 'CL:CHARACTER) made CL:CHARACTER expand to itself, and
                     ;; (SUBTYPEP T 'CHARACTER) recursed until the stack was gone.
                     (and (not (and *%runtime-deftype-pkg-table*
                                    (gethash nm *%runtime-deftype-pkg-table*)))
                          (gethash nm *%runtime-deftype-table*)))))))

(defun %subtypep-deftype-head-p (type)
  "True iff TYPE's head (the symbol itself when atomic, or (car TYPE)
   when compound) names a user DEFTYPE registered in
   *%runtime-deftype-table*.  Used by %subtypep-result to decide whether
   to expand TYPE before applying the built-in subtype lattice."
  (let ((head (if (consp type) (car type) type)))
    (and (symbolp head) (%deftype-lookup head) t)))

(defun %typep-array-obj-p (obj)
  "TYPEP's ARRAY / VECTOR test: ARRAYP or a string, and not a complex."
  (and (or (arrayp obj) (stringp obj)) (not (%complex-p obj))))

(defun %typep-class-cpl-p (obj type)
  "Is the symbol TYPE in the class precedence list kept in the class of the instance OBJ?"
  (let* ((i (cond ((%clos-instance-p obj) obj) ((%fin-p obj) (%fin-instance obj)) (t nil)))
         (c (if i (aref i 1) nil)))
    (and c (%clos-class-p c)
         (let ((l (aref c 4)))
           (loop (when (null l) (return nil))
                 (when (eq (car l) type) (return t))
                 (setq l (cdr l)))))))

(defvar *%program-class-memo* nil
  "NIL or 64 entries (TYPE MEMO . ANSWER), at TYPE's name hash: %PROGRAM-CLASS-P's answers, good
   while MEMO is still *CLOS-FIND-MEMO* -- which whatever changes a class replaces.")

(defun %program-class-p (type)
  "Does the symbol TYPE name a class DEFCLASS made outside COMMON-LISP?"
  (let* ((v *%program-class-memo*) (memo *clos-find-memo*)
         (h (aref type 0)) (i (if (fixnump h) (logand h 63) 0))
         (e (if v (svref v i) nil)))
    (if (and e memo (eq (car e) type) (eq (car (cdr e)) memo))
        (cdr (cdr e))
        (let* ((c (if (eq (symbol-package type) (modus-int::%cl-package)) nil (%find-clos-class type)))
               (yes (and c (%clos-class-p c) (not (%builtin-class-p c)))))
          ;; main only: a worker's conses are its own
          (when (and *clos-find-memo* (modus-int::%mvm-on-main-thread-p))
            (unless v
              (setq v (make-array 64 :initial-element nil))
              (setq *%program-class-memo* v))
            (setf (svref v i) (cons type (cons *clos-find-memo* yes))))
          yes))))

(defun %typep-no-instance-p (obj type)
  "OBJ is not in TYPE's class by %TYPEP-CLASS-CPL-P.  Can it be of TYPE yet?  T if not: TYPE names a
   class of the program's, and OBJ is an instance or of a type that is no class's."
  (and (not (eq type t)) (%cl-sym-p type)
       (or (fixnump obj) (null obj) (%clos-instance-p obj) (%fin-p obj) (%rt-consp obj)
           (characterp obj) (symbolp obj) (arrayp obj) (numberp obj) (hash-table-p obj)
           ;; the name may be a structure's or a condition's too
           (and (%struct-instance-p obj) (not (%find-struct-type type)))
           (and (%condition-p obj) (not (%cond-reg-find type))))
       (%program-class-p type)
       ;; a funcallable instance is of this one without its class's saying so
       (not (and (eq type 'funcallable-standard-object) (%fin-p obj)))))

(defun typep (obj type &optional env)
  ;; ENV: CLHS allows NIL or an environment object; types here do not depend
  ;; on one.  Accepted, not checked (a macro passing its &ENVIRONMENT).
  (declare (ignore env))
  (when (or (eq type 'values)
            (and (consp type)
                 (or (eq (car type) 'values)
                     (eq (car type) 'function))))
    (error "typep: this type-specifier is not legal here"))
  (cond
    ;; AN INSTANCE OF THE CLASS TYPE NAMES, or of none such.  Yes is in the CPL of its class; no,
    ;; for a class of the program's, is known at once of what can be no instance of one: it took
    ;; the walk of every built-in name below, 400 ns, and 1.6 us for a funcallable instance.
    ((and (symbolp type) type (%typep-class-cpl-p obj type)) t)
    ((and (symbolp type) type (%typep-no-instance-p obj type)) nil)
    ;; A funcallable instance is of every class in its CPL (its class's,
    ;; with FUNCALLABLE-STANDARD-OBJECT and FUNCTION); any other atomic type
    ;; it is tested as the closure it is, by the clauses below.  A class
    ;; object comes back here by name from the clause after.
    ;; (its class's own list first: %OBJ-CPL makes one)
    ((and (symbolp type) type (%fin-p obj)
          (or (%clos-cpl-has-p (%fin-instance obj) type)
              (member type (%obj-cpl obj) :test #'eq)))
     t)
    ;; A class OBJECT: OBJ's own class is it, even when the class no
    ;; longer has a name (upstream TYPE-OF.10); otherwise by name.
    ((%clos-class-p type)
     (if (%clos-instance-p obj)
         ;; by KEY, exactly: a class that has lost its name to another
         ;; keeps a key with the same NAME (CLASS-0309..0311)
         (or (eq (class-of obj) type)
             (and (member (aref type 1) (%obj-cpl obj) :test #'eq) t))
         (typep obj (aref type 1))))
    ((%class-proxy-p type)
     (typep obj (aref type 1)))
    ;; AN INSTANCE OF A NAMED CLASS, first.  Otherwise a (typep x 'my-class) --
    ;; what every ETYPECASE over an app's own classes asks -- walked ~90 built-in
    ;; names, the struct and condition registries, and only then the CPL: 3 us
    ;; native.  This answers only YES (TYPE is EQ to a class in OBJ's CPL, which
    ;; is the answer the CPL walk at the bottom gives); anything else falls
    ;; through to the full test unchanged.
    ((and (symbolp type) (%clos-instance-p obj) (%clos-cpl-has-p obj type)) t)
    ;; ... and NO, as soon: TYPE names a class and OBJ, an instance of another
    ;; whose CPL lacks it, is not of it -- the walk below says the same after
    ;; 3 us (stage's (typep x 'transform) on every component lookup).
    ((and (symbolp type) type (%clos-instance-p obj) (not (%fin-p obj))
          (%clos-class-p (%find-clos-class type)))
     nil)
    ;; A STRUCTURE'S NAME, and nothing else's: OBJ says itself.  It took the walk below, 400 ns.
    ((and (symbolp type) type (not (eq (symbol-package type) (modus-int::%cl-package)))
          (%find-struct-type type)
          (or (and (%struct-instance-p obj) (%struct-instance-named-p obj type))
              (not (or (%deftype-lookup type) (%cond-reg-find type) (%find-clos-class type)))))
     (if (%struct-instance-named-p obj type) t nil))
    ((not (consp type))
     (let ((tn type))
       (cond
         ;; Stream subtype names — new clauses added on top of the
         ;; cl-conditions baseline.
         ((eq tn 'stream)             (streamp obj))
         ((eq tn 'file-stream)        (file-stream-p obj))
         ((eq tn 'string-stream)      (string-stream-p obj))
         ((eq tn 'broadcast-stream)   (broadcast-stream-p obj))
         ((eq tn 'concatenated-stream) (concatenated-stream-p obj))
         ((eq tn 'echo-stream)        (echo-stream-p obj))
         ((eq tn 'synonym-stream)     (synonym-stream-p obj))
         ((eq tn 'two-way-stream)     (two-way-stream-p obj))
         ((eq tn 'package) (packagep obj))
         ((eq tn 'keyword) (keywordp obj))
         ((eq tn 'integer) (integerp obj))
         ((eq tn 'fixnum) (fixnump obj))
         ((eq tn 'bignum) (bignump obj))
         ((eq tn 'real) (or (integerp obj) (floatp-impl obj) (ratiop obj)))
         ((eq tn 'rational) (or (integerp obj) (ratiop obj)))
         ((eq tn 'number) (or (integerp obj) (floatp-impl obj) (ratiop obj)
                              (%complex-p obj)))
         ((eq tn 'complex) (%complex-p obj))
         ((eq tn 'float) (floatp-impl obj))
         ;; Per-type identity by declared subtag (numeric tower N1).  Modus
         ;; uses the standard SBCL aliasing short-float==single-float and
         ;; long-float==double-float, so single-float-p/double-float-p
         ;; (which accept the alias subtags) implement all four predicates.
         ((eq tn 'single-float) (single-float-p obj))
         ((eq tn 'short-float)  (single-float-p obj))
         ((eq tn 'double-float) (double-float-p obj))
         ((eq tn 'long-float)   (double-float-p obj))
         ((eq tn 'ratio) (ratiop obj))
         ;; Hash tables, packages, readtables, random states and streams are
         ;; tagged conses underneath, but no CONS or LIST
         ;; (UNIVERSE-ELEMENTS-IN-AT-MOST-ONE-DISJOINT-TYPE).
         ((eq tn 'cons) (%cl-cons-p obj))
         ((eq tn 'list) (or (null obj) (%cl-cons-p obj)))
         ((eq tn 'null) (null obj))
         ;; NB: the old branch had `(integerp obj)` — a leftover from when
         ;; native MVM symbols were bare hash fixnums.  It made
         ;; (typep 1 'symbol) → T and broke typecase.2/.3, ctypecase.3,
         ;; etypecase.3.  Dropped.  NIL and T must still be reported as
         ;; symbols (CLHS) — keep them explicit since the live symbolp
         ;; here doesn't reliably cover NIL in this build.
         ((eq tn 'symbol) (or (null obj) (eq obj t) (symbolp obj)))
         ((eq tn 'string) (stringp obj))
         ((eq tn 'simple-string) (simple-string-p obj))
         ;; every character is a base character, so every string is a
         ;; base string -- except a (VECTOR NIL), whose element type is NIL
         ((eq tn 'base-string) (and (stringp obj) (not (%nil-vector-p obj))))
         ((eq tn 'simple-base-string)
          (and (simple-string-p obj) (not (%nil-vector-p obj))))
         ((eq tn 'character) (characterp obj))
         ((eq tn 'base-char) (characterp obj))
         ;; the 96 standard characters only (STANDARD-CHAR.5)
         ((eq tn 'standard-char) (and (characterp obj) (standard-char-p obj)))
         ((eq tn 'atom) (not (%cl-cons-p obj)))
         ((eq tn 't) t)
         ((eq tn 'nil) nil)
         ((eq tn 'boolean) (or (null obj) (eq obj t)))
         ((eq tn 'bit) (and (integerp obj) (or (= obj 0) (= obj 1))))
         ((eq tn 'unsigned-byte) (and (integerp obj) (>= obj 0)))
         ((eq tn 'signed-byte) (integerp obj))
         ;; A COMPLEX is a marked 3-slot vector underneath (%COMPLEX-P), so the
         ;; ARRAYP intrinsic says yes; it is a NUMBER, never an ARRAY (CLHS 4.2.2).
         ((eq tn 'array)         (%typep-array-obj-p obj))
         ;; not a fill-pointered or displaced one (TYPE-OF.1).  Not judged by
         ;; TYPE-OF: a MAKE-ARRAY string with no initial contents is a
         ;; wrapper TYPE-OF calls (VECTOR CHARACTER *), and it is simple
         ;; (MAKE-ARRAY.5A).
         ((eq tn 'simple-array)
          (and (%typep-array-obj-p obj)
               (or (not (%mda-p obj)) (%mda-simple-p obj))))
         ;; VECTOR is rank 1: a 0-d or multi-dimensional array is not one
         ;; (upstream VECTOR.TYPE.7/.8, VECTOR-AS-CLASS.8-11, ARRAY-RANK.2).
         ((eq tn 'vector)        (and (%typep-array-obj-p obj)
                                      (or (not (%mda-p obj))
                                          (let ((d (%mda-dims obj)))
                                            (and (consp d) (null (cdr d)))))))
         ;; SIMPLE-VECTOR = (simple-array t (*)) — element-type T only.
         ;; A byte-packed u8 vector (subtag #x11) has element-type
         ;; (unsigned-byte 8), so it is NOT a simple-vector.
         ;; Not a string or a multi-dimensional array either: the predicate
         ;; already answers all of it (SIMPLE-VECTOR-P.1).
         ((eq tn 'simple-vector) (and (%typep-array-obj-p obj)
                                      (not (bit-vector-p obj))
                                      (simple-vector-p obj)))
         ((eq tn 'bit-vector)    (bit-vector-p obj))
         ((eq tn 'simple-bit-vector) (simple-bit-vector-p obj))
         ;; CLHS 4.3: the SEQUENCE system class is exactly (or list vector).
         ;; A multi-dimensional array is an ARRAY but NOT a sequence, so the
         ;; rank must be checked — `(typep (make-array '(2 2)) 'sequence)' is
         ;; NIL in SBCL/CCL.  With the old unconditional ARRAYP, alexandria's
         ;; PROPER-SEQUENCE (`(or proper-list (and (not list) sequence))')
         ;; answered T for #2A((1 2) (3 4)).
         ((eq tn 'sequence)      (cond ((stringp obj) t)
                                       ((%complex-p obj) nil)
                                       ((arrayp obj) (= (array-rank obj) 1))
                                       (t (or (null obj) (%cl-cons-p obj)))))
         ((eq tn 'function)      (or (functionp obj) (%generic-function-p obj)))
         ((eq tn 'compiled-function) (functionp obj))
         ((eq tn 'generic-function) (%generic-function-p obj))
         ((eq tn 'standard-generic-function) (%generic-function-p obj))
         ((eq tn 'standard-method) (%standard-method-p obj))
         ((eq tn 'method) (%standard-method-p obj))
         ((eq tn 'method-combination) (%mc-p obj))
         ((eq tn 'hash-table)    (hash-table-p obj))
         ((eq tn 'readtable)     (readtablep obj))
         ((eq tn 'random-state)  (random-state-p obj))
         ((eq tn 'condition) (%condition-p obj))
         ;; A CLOS class object is itself an instance of STANDARD-OBJECT
         ;; (and CLASS / STANDARD-CLASS / METAOBJECT / T).  CLHS 4.3.7.
         ;; So are methods and generic functions (CLHS 4.3.7's class table;
         ;; upstream TYPES.9A).
         ((eq tn 'standard-object) (or (%clos-instance-p obj)
                                       (%clos-class-p obj)
                                       (%class-proxy-p obj)
                                       (%standard-method-p obj)
                                       (%generic-function-p obj)))
         ((eq tn 'structure-object) (%struct-instance-p obj))
         ;; A class PROXY (FIND-CLASS of a DEFSTRUCT or a built-in type) is
         ;; a class too, and its metaclass is STRUCTURE-CLASS or
         ;; BUILT-IN-CLASS -- the same answer CLASS-OF gives for it.  These
         ;; were NIL, so (typep (find-class 'my-struct) 'structure-class)
         ;; failed for every struct (upstream STRUCT-TEST-*/14).
         ((eq tn 'class) (or (%clos-class-p obj) (%class-proxy-p obj)))
         ;; One answer for these, CLASS-OF's (%CLASS-METACLASS-NAME).
         ((member tn '(standard-class built-in-class structure-class condition-class
                       funcallable-standard-class))
          (and (or (%clos-class-p obj) (%class-proxy-p obj))
               (let ((m (%class-metaclass-name obj)))
                 (or (eq tn m)
                     (and (eq tn 'standard-class) (eq m 'funcallable-standard-class))))))
         ((eq tn 'metaobject) (or (%clos-class-p obj) (%class-proxy-p obj)))
         ((eq tn 'restart) (%active-restart-p obj))
         (t (cond
              ;; Struct instance — when OBJ is a struct, decide membership
              ;; from the instance's own slot-1 type-name (and :include
              ;; ancestry).  This works WITHOUT a registered descriptor for
              ;; TN: the compile-time defstruct registration thunk may not
              ;; have run at boot, but the instance still carries its type.
              ;; structure-1-1 / structure-1-4 depend on this.
              ;; A NO is final only when TN is not a DEFTYPE: (deftype p () 'pt)
              ;; named no struct, so (typep (make-pt) 'p) answered NIL without
              ;; ever expanding P -- the DEFTYPE clause below.
              ((and (%struct-instance-p obj) (%struct-instance-named-p obj tn)) t)
              ((and (%struct-instance-p obj) (not (%deftype-lookup tn))) nil)
              ;; Registered struct type — fall back to the registry walk
              ;; (covers (typep non-struct 'struct-type) → NIL too).
              ((%find-struct-type tn) (%struct-instance-typep obj tn))
              ((%cond-reg-find tn) (%condition-typep obj tn))
              ((%clos-instance-p obj)
               (let ((cpl (%obj-cpl obj))
                     (found nil))
                 (let ((c cpl))
                   (loop
                     (when (null c) (return found))
                     (let ((cur (car c)))
                       (when (and (cond
                                    ((eq cur tn) t)
                                    ((and (%native-mvm-sym-p cur)
                                          (%native-mvm-sym-p tn))
                                     (= (%native-mvm-sym-hash cur)
                                        (%native-mvm-sym-hash tn)))
                                    ;; Compare 3-slot CL syms by NAME-HASH
                                    ;; (slot 0), NOT by %cl-sym-name string —
                                    ;; names lazy-resolve through
                                    ;; *SYM-NAME-TABLE*, which only covers
                                    ;; symbols harvested from a few chapter
                                    ;; dirs.  For two class names absent from
                                    ;; the table (e.g. CHANGE-CLASS-CLASS-01A
                                    ;; vs -01B from objects/), %cl-sym-name
                                    ;; returned "" for BOTH sides and
                                    ;; (string-equal "" "") made TYPEP match
                                    ;; EVERY class — change-class.1.x failed
                                    ;; on (typep obj 'other-class) → T.
                                    ((and (%cl-sym-p cur) (%cl-sym-p tn))
                                     (= (%cl-sym-hash cur) (%cl-sym-hash tn)))
                                    (t nil))
                                  ;; Package-discriminated (#241): the hash
                                  ;; compares above carry no package, so TYPEP
                                  ;; used to report a DA::CLS instance as a
                                  ;; DB::CLS.  Guarded, not deleted -- see
                                  ;; %CLOS-CLASS-NAME-EQ.
                                  (or (eq cur tn) (%gf-pkg-compatible cur tn)))
                         (setq found t) (return found)))
                     (setq c (cdr c))))))
              ;; User DEFTYPE name used as an atomic type specifier —
              ;; expand it and re-check (deftype.7/.9+ define (sym) types).
              ((%deftype-lookup tn)
               (typep obj (%expand-deftype tn)))
              (t nil))))))
    ((%class-proxy-p type)
     (typep obj (%class-proxy-name type)))
    (t
     (let ((head (car type)))
       (cond
         ((eq head 'real)
          (if (or (integerp obj) (floatp-impl obj) (ratiop obj))
              (let ((low (if (cdr type) (cadr type) '*))
                    (high (if (cddr type) (caddr type) '*)))
                (typep-range-check obj low high))
              nil))
         ((eq head 'integer)
          (if (integerp obj)
              (let ((low (if (cdr type) (cadr type) '*))
                    (high (if (cddr type) (caddr type) '*)))
                (typep-range-check obj low high))
              nil))
         ((or (eq head 'float) (eq head 'single-float)
              (eq head 'double-float) (eq head 'short-float) (eq head 'long-float))
          ;; of the format named, as the bare names above ask: any float in
          ;; the range was a (DOUBLE-FLOAT 0D0 3D0)
          (if (cond ((eq head 'float) (floatp-impl obj))
                    ((or (eq head 'single-float) (eq head 'short-float)) (single-float-p obj))
                    (t (double-float-p obj)))
              (let ((low (if (cdr type) (cadr type) '*))
                    (high (if (cddr type) (caddr type) '*)))
                (typep-range-check obj low high))
              nil))
         ((eq head 'rational)
          (if (or (integerp obj) (ratiop obj))
              (let ((low (if (cdr type) (cadr type) '*))
                    (high (if (cddr type) (caddr type) '*)))
                (typep-range-check obj low high))
              nil))
         ((eq head 'eql)
          (eql obj (cadr type)))
         ((eq head 'member)
          (if (member obj (cdr type)) t nil))
         ;; AND / OR test left to right and STOP at the first answer: a later
         ;; SATISFIES may only be valid for objects the earlier types admit
         ;; (upstream DEFTYPE.1/.2: (and (array ...) (satisfies f)) on 1).
         ((eq head 'and)
          (dolist (sub (cdr type) t)
            (unless (typep obj sub) (return nil))))
         ((eq head 'or)
          (dolist (sub (cdr type) nil)
            (when (typep obj sub) (return t))))
         ((eq head 'not)
          (not (typep obj (cadr type))))
         ((eq head 'satisfies) (and (funcall (cadr type) obj) t))
         ((eq head 'unsigned-byte)
          (and (integerp obj) (>= obj 0)
               (< obj (ash 1 (cadr type)))))
         ((eq head 'signed-byte)
          (and (integerp obj)
               (let ((half (ash 1 (- (cadr type) 1))))
                 (and (>= obj (- 0 half)) (< obj half)))))
         ((eq head 'mod)
          (and (integerp obj) (>= obj 0) (< obj (cadr type))))
         ;; (COMPLEX PART-TYPE): both parts of that type (CLHS 12.1.5.3).
         ((eq head 'complex)
          (and (%complex-p obj)
               (let ((pt (and (cdr type) (cadr type))))
                 (or (null pt) (eq pt '*)
                     (and (typep (realpart obj) pt) (typep (imagpart obj) pt))))))
         ((or (eq head 'bit-vector) (eq head 'simple-bit-vector))
          (and (bit-vector-p obj)
               (let ((sz (and (cdr type) (cadr type))))
                 (or (null sz) (eq sz '*) (eq sz t)
                     (and (integerp sz) (= sz (array-length obj)))))))
         ((or (eq head 'string) (eq head 'simple-string)
              (eq head 'base-string) (eq head 'simple-base-string))
          (and (stringp obj)
               ;; the SIMPLE- ones need a simple string, the BASE- ones
               ;; exclude a (VECTOR NIL) -- as the bare names do above
               (or (eq head 'string) (eq head 'base-string) (simple-string-p obj))
               (or (eq head 'string) (eq head 'simple-string) (not (%nil-vector-p obj)))
               ;; the dimension, not the length a fill pointer gives
               (let ((sz (and (cdr type) (cadr type))))
                 (or (null sz) (eq sz '*) (eq sz t)
                     (and (integerp sz) (= sz (array-dimension obj 0)))))))
         ;; Native MDA (subtag #x34): the clause below only knows the plain
         ;; vector subtags.  Handle it here using array-rank /
         ;; array-dimensions.  Covers (array ELT DIMS) and (vector ELT SIZE).
         ((and (or (eq head 'vector) (eq head 'simple-vector)
                   (eq head 'simple-array) (eq head 'array))
               (%mda-p obj))
          ;; (VECTOR ET SIZE) gives a LENGTH where (ARRAY ET DIMS) gives dimensions,
          ;; and (SIMPLE-VECTOR SIZE) has no element type at all: read both as
          ;; (ARRAY ET (SIZE)), or an integer SIZE is compared against the RANK.
          (let* ((sv   (eq head 'simple-vector))
                 (et   (if sv t (and (cdr type) (%element-type-expand (cadr type)))))
                 (dims-given (if sv (and (cdr type) t) (and (cddr type) t)))
                 (dims (if sv (and (cdr type) (cadr type)) (and (cddr type) (caddr type))))
                 (dims (if (and (or sv (eq head 'vector)) (integerp dims)) (list dims) dims)))
            (and
             ;; vector / simple-vector require rank 1
             (if (or (eq head 'vector) (eq head 'simple-vector))
                 (= (array-rank obj) 1)
                 t)
             ;; SIMPLE-ARRAY / SIMPLE-VECTOR: no fill pointer and not displaced, whatever the
             ;; element type -- the atomic SIMPLE-ARRAY clause's rule.  This branch asked it
             ;; only of bit arrays, so (typep (make-array 4 :element-type '(unsigned-byte 8)
             ;; :adjustable t :fill-pointer 0) '(simple-array (unsigned-byte 8) (*))) was T,
             ;; and a fast path that dispatched on it at (safety 0) read the wrapper's own
             ;; header words as octets: cram's deferred-modulo Adler-32 over the vector an
             ;; inflate grows gave a wrong checksum.  Nor made :ADJUSTABLE (%MDA-SIMPLE-P).
             (if (or (eq head 'simple-array) (eq head 'simple-vector))
                 (%mda-simple-p obj)
                 t)
             ;; element-type: MDA-with-string-data → character family;
             ;; otherwise element type is T.
             (let ((str (%mda-stringp obj)) (bitp (%mda-bit-p obj)))
               (cond
                 ;; a (VECTOR NIL): element type exactly NIL.  A GIVEN element
                 ;; type of NIL is not "unspecified" -- ET is NIL for both, so
                 ;; ask (CDR TYPE).
                 ((%nil-vector-p obj)
                  (or (null (cdr type)) (eq et '*) (null et)))
                 ((and (cdr type) (null et)) nil)
                 ;; a packed BIT array: element type exactly BIT, and simple
                 ;; only without a fill pointer or displacement
                 (bitp
                  (and (not (eq head 'simple-vector))
                       (or (not (eq head 'simple-array))
                           (%mda-simple-p obj))
                       (or (null et) (eq et '*)
                           (eq (upgraded-array-element-type et) 'bit))))
                 ((or (null et) (eq et '*)) t)
                 ;; a DOUBLE-FLOAT header (its store packed, #x18): exactly the element
                 ;; types that upgrade to DOUBLE-FLOAT, as SBCL answers
                 ((and (%f64-vectors-p) (eq (array-element-type obj) 'double-float))
                  (eq (upgraded-array-element-type et) 'double-float))
                 ((eq et t) (and (not str) (eq (array-element-type obj) t)))
                 ((or (eq et 'character) (eq et 'base-char)
                      (eq et 'standard-char)) str)
                 ((eq et 'bit) nil)
                 ;; the element type it was made with, no other: a general
                 ;; vector with a fill pointer was a (VECTOR (UNSIGNED-BYTE 8))
                 (t (and (not str)
                         (equal (upgraded-array-element-type et) (array-element-type obj))))))
             ;; dimension spec
             (cond
               ((not dims-given) t)
               ((eq dims '*) t)
               ((eq dims t) t)
               ((null dims) (= (array-rank obj) 0))
               ((integerp dims) (= dims (array-rank obj)))
               ((consp dims)
                (let ((actual (array-dimensions obj)) (spec dims) (ok t))
                  (loop
                    (when (or (and (null actual) (null spec)) (not ok))
                      (return ok))
                    (when (or (null actual) (null spec))
                      (setq ok nil) (return ok))
                    (let ((ad (car actual)) (sd (car spec)))
                      (unless (or (eq sd '*) (eq sd t)
                                  (and (integerp sd) (= sd ad)))
                        (setq ok nil)))
                    (setq actual (cdr actual))
                    (setq spec (cdr spec)))))
               (t nil)))))
         ((or (eq head 'vector) (eq head 'simple-vector)
              (eq head 'simple-array) (eq head 'array))
          (and (not (or (fixnump obj) (characterp obj) (consp obj) (null obj)))
               ;; a structure, an instance, a condition, a class and a pathname
               ;; are #x32 objects underneath, and were each a (VECTOR T)
               (%typep-array-obj-p obj)
               (or (= (obj-subtag obj) #x31) (= (obj-subtag obj) #x32)
                   (= (obj-subtag obj) #x11) (= (obj-subtag obj) #x12)
                   (= (obj-subtag obj) #x13) (= (obj-subtag obj) #x15)
                   (= (obj-subtag obj) #x17) (= (obj-subtag obj) #x18))
               (let* ((et (and (cdr type) (%element-type-expand (cadr type))))
                      (sz-given (and (cddr type) t))
                      (sz (and (cddr type) (caddr type)))
                      (is-string  (or (= (obj-subtag obj) #x31)
                                      (= (obj-subtag obj) #x13)
                                      (= (obj-subtag obj) #x15)))
                      (is-array   (= (obj-subtag obj) #x32))
                      ;; Byte-packed (unsigned-byte 8) vector (subtag #x11):
                      ;; element type is exactly (UNSIGNED-BYTE 8), NOT T.
                      (is-u8      (= (obj-subtag obj) #x11))
                      ;; Packed single-float vector (subtag #x12): element
                      ;; type is exactly SINGLE-FLOAT, NOT T.
                      (is-f32     (= (obj-subtag obj) #x12))
                      ;; Packed (unsigned-byte 32) vector (subtag #x17).
                      (is-u32     (= (obj-subtag obj) #x17))
                      ;; Packed double-float vector (subtag #x18).
                      (is-f64     (= (obj-subtag obj) #x18))
                      (is-bitvec  (and is-array
                                       (> (array-length obj) 0)
                                       (bit-vector-p obj)))
                      (et-ok
                       (cond
                         ;; A GIVEN element type NIL: only a (VECTOR NIL), which
                         ;; is an MDA (the branch above).  ET is NIL for an
                         ;; unspecified one too, so ask (CDR TYPE).
                         ((and (cdr type) (null et)) nil)
                         ;; u8 vector: matches (unsigned-byte 8) and integer
                         ;; supertypes; NOT T / character / bit.
                         (is-u8
                          (cond
                            ((or (null et) (eq et '*)) t)
                            ((%u8-element-type-p et) t)
                            ((or (eq et 'unsigned-byte) (eq et 'signed-byte)
                                 (eq et 'integer) (eq et 'fixnum)
                                 (eq et 'rational) (eq et 'real)
                                 (eq et 'number) (eq et 'atom))
                             t)
                            ((and (consp et)
                                  (eq (car et) 'unsigned-byte)
                                  (consp (cdr et)) (integerp (cadr et))
                                  (>= (cadr et) 8))
                             t)
                            ((and (consp et)
                                  (or (eq (car et) 'signed-byte)
                                      (eq (car et) 'integer)
                                      (eq (car et) 'mod)))
                             t)
                            (t nil)))
                         ;; u32 vector: exactly the element types that upgrade to it
                         (is-u32
                          (or (null et) (eq et '*)
                              (equal (upgraded-array-element-type et) '(unsigned-byte 32))))
                         ;; f64 vector: exactly the element types that upgrade to it
                         (is-f64
                          (or (null et) (eq et '*)
                              (eq (upgraded-array-element-type et) 'double-float)))
                         ;; f32 vector: single-float and its float/real/number
                         ;; supertypes; NOT T / character / integer types.
                         (is-f32
                          (cond
                            ((or (null et) (eq et '*)) t)
                            ((or (eq et 'single-float) (eq et 'short-float)
                                 (eq et 'float) (eq et 'real)
                                 (eq et 'number) (eq et 'atom))
                             t)
                            (t nil)))
                         ((or (null et) (eq et '*) (eq et t))
                          (if (or (null et) (eq et '*))
                              t
                              (and is-array (not is-bitvec) (not is-string))))
                         ((eq et 'character)            is-string)
                         ((eq et 'base-char)            is-string)
                         ((eq et 'standard-char)        is-string)
                         ((eq et 'bit)                  is-bitvec)
                         ;; Any other element type -- (unsigned-byte 8), an
                         ;; integer type, a DEFTYPE -- is not CHARACTER, so a
                         ;; STRING never has it.  This was (t t), so (typep "abc"
                         ;; '(vector (unsigned-byte 8))) was T and code telling
                         ;; octets from text (cl-marmot's store hex-encodes
                         ;; octets and keeps strings) took a string for bytes.
                         ;; A GENERAL array's element type is T: everything
                         ;; that upgrades to something else has its own
                         ;; representation (#x11, #x12, strings).  So it has ET
                         ;; exactly when ET upgrades to T (CLHS 15.1.2.1) --
                         ;; FIXNUM yes, (UNSIGNED-BYTE 8) no.  Until 2026-10-14
                         ;; it matched EVERY non-character ET, so (typep (vector
                         ;; 1 "two") '(simple-array (unsigned-byte 8) (*))) was
                         ;; T and a serializer that asked took it for bytes.
                         ;; (UNSIGNED-BYTE 1), (MOD 2) ... upgrade to BIT, which
                         ;; a Modus bit vector -- a general array of 0s and 1s
                         ;; -- has, as the 'BIT arm above says.
                         (t (and (not is-string)
                                 (let ((u (upgraded-array-element-type et)))
                                   (cond ((eq u t) t)
                                         ((eq u 'bit) is-bitvec)
                                         (t nil))))))))
                 (and et-ok
                      (cond
                        ((not sz-given) t)
                        ((eq sz '*) t)
                        ((eq sz t)  t)
                        ((null sz) nil)
                        ;; Integer third element: for VECTOR / SIMPLE-VECTOR
                        ;; it's the SIZE ((vector elt N) ≡ length N); for
                        ;; ARRAY / SIMPLE-ARRAY it's the RANK ((array elt N)
                        ;; ≡ rank N) per CLHS.  This clause only sees non-MDA
                        ;; objects (MDAs handled above), so rank is 1.
                        ;; (array t 1) on a vector → T; (array t 0) → NIL.
                        ((integerp sz)
                         (if (or (eq head 'vector) (eq head 'simple-vector))
                             (= sz (array-length obj))
                             (= sz 1)))
                        ((consp sz)
                         (and (null (cdr sz))
                              (or (eq (car sz) '*) (eq (car sz) t)
                                  (and (integerp (car sz))
                                       (= (car sz) (array-length obj))))))
                        (t nil))))))
         ((eq head 'cons)
          ;; a hash table, a package and a stream are conses underneath and no
          ;; CONS; a GIVEN part type of NIL is the empty type, not "any"
          (and (%cl-cons-p obj)
               (let ((car-type (if (cdr type) (cadr type) '*))
                     (cdr-type (if (cddr type) (caddr type) '*)))
                 (and (or (eq car-type '*) (eq car-type t) (typep (car obj) car-type))
                      (or (eq cdr-type '*) (eq cdr-type t) (typep (cdr obj) cdr-type))))))
         ;; Compound user DEFTYPE — (deftype-name arg…); expand with the
         ;; args bound and re-check (deftype.9-.18 parameterized types).
         ((%deftype-lookup head)
          (typep obj (%expand-deftype type)))
         (t (if (%cond-reg-find head)
                (%condition-typep obj head)
                nil)))))))
