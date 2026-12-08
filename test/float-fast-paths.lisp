;;;; test/float-fast-paths.lisp -- FLOAT's fast paths give what the general path gave.
;;;;
;;;;   ./modus --script test/float-fast-paths.lisp
;;;;
;;;; FLOAT returns a float already in the prototype's format (or any float, without one) at once, and turns a fixnum
;;;; under 2^53 into a single-float with one :ITOF and one rounding.  Each case's type and value, and the edges:
;;;; 2^53 and past it (the general path), a double to single and back, negative zero.  Past 2^53 an integer to a
;;;; single-float rounds once (it rounded twice, through a double: the 2^60 + 2^36 + 1 cases).  Passes on SBCL too, but
;;;; for the bignum cases SBCL rounds twice itself (#-sbcl).

(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok    ~a~%" name)
      (progn (incf *fails*) (format t "FAIL  ~a: got ~s want ~s~%" name got want))))

(defun ty (x) (cond ((typep x 'single-float) 'single-float) ((typep x 'double-float) 'double-float) (t (type-of x))))

(let ((s 1.5) (d 2.5d0))
  (check "single, single proto: itself" (eq (float s 1.0) s) t)
  (check "single, no proto: itself" (eq (float s) s) t)
  (check "double, no proto: itself" (eq (float d) d) t)
  (check "double, double proto: itself" (eq (float d 1d0) d) t)
  (check "single to double" (list (ty (float s 1d0)) (float s 1d0)) '(double-float 1.5d0))
  (check "double to single" (list (ty (float d 1.0)) (float d 1.0)) '(single-float 2.5)))
(check "fixnum, single proto" (list (ty (float 3 1.0)) (float 3 1.0)) '(single-float 3.0))
(check "fixnum, no proto" (list (ty (float -7)) (float -7)) '(single-float -7.0))
(check "zero" (float 0 1.0) 0.0)
(check "2^24 + 1 rounds to even" (float 16777217 1.0) 16777216.0)
(check "2^24 + 3 rounds to even" (float 16777219 1.0) 16777220.0)
(check "2^53 - 1" (float (1- (expt 2 53)) 1.0) 9.007199e15)
(check "2^53 (the general path)" (float (expt 2 53) 1.0) 9.007199e15)
;; past half a single's step: up -- through a double first it would be an exact tie, and round down to even
(check "2^60 + 2^36 + 1 rounds up (once)" (float (+ (expt 2 60) (expt 2 36) 1) 1.0) (float (+ (expt 2 60) (expt 2 37)) 1.0))
(check "negative: rounds up in magnitude" (float (- (+ (expt 2 60) (expt 2 36) 1)) 1.0) (- (float (+ (expt 2 60) (expt 2 37)) 1.0)))
(check "COERCE: once too" (coerce (+ (expt 2 60) (expt 2 36) 1) 'single-float) (float (+ (expt 2 60) (expt 2 37)) 1.0))
;; a bignum on every tower (COERCE's own road on i386, where 2^60 is one too).  2^100 + 2^76 + 1 is 2^76 - 1 from
;; 2^100 + 2^77 and 2^76 + 1 from 2^100: the nearest single is the upper.  SBCL gives 2^100 -- it rounds through a
;; double too -- so these are Modus's alone.
#-sbcl
(progn
  (check "a bignum everywhere: FLOAT once" (float (+ (expt 2 100) (expt 2 76) 1) 1.0) (float (+ (expt 2 100) (expt 2 77)) 1.0))
  (check "a bignum everywhere: COERCE once" (coerce (+ (expt 2 100) (expt 2 76) 1) 'single-float)
         (float (+ (expt 2 100) (expt 2 77)) 1.0))
  (check "COERCE to FLOAT: a single, once" (coerce (+ (expt 2 100) (expt 2 76) 1) 'float)
         (float (+ (expt 2 100) (expt 2 77)) 1.0)))
(check "no proto: once too" (float (+ (expt 2 60) (expt 2 36) 1)) (float (+ (expt 2 60) (expt 2 37)) 1.0))
(check "an exact tie past 2^53 to even" (float (+ (expt 2 60) (expt 2 36)) 1.0) (float (expt 2 60) 1.0))
(check "to a double past 2^53: rounds up" (float (+ (expt 2 60) (expt 2 7) 1) 1d0) (float (+ (expt 2 60) (expt 2 8)) 1d0))
(check "fixnum, double proto" (list (ty (float 5 1d0)) (float 5 1d0)) '(double-float 5d0))
(check "ratio, single proto" (float 1/4 1.0) 0.25)
(check "-0.0 stays negative" (minusp (float-sign (float -0.0 1.0))) t)

(format t "~&float-fast-paths: ~d failed~%" *fails*)
#+sbcl (sb-ext:exit :code (if (zerop *fails*) 0 1))
