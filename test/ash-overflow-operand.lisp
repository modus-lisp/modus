;;;; test/ash-overflow-operand.lisp -- a constant-count ASH whose result can leave the fixnum range, as the
;;;; right operand of a bit operation whose left operand is kept in an argument register.
;;;;
;;;;   ./modus --script test/ash-overflow-operand.lisp
;;;;
;;;; %PURE-SIMPLE-EXPR-P called (ash X 8) of a typed X pure, so the left operand of the LOGIOR stayed in V0 (the
;;;; outgoing argument of the enclosing call) across it, unsaved.  But when X's width plus the count can pass the
;;;; fixnum range, COMPILE-ASH emits its guarded path, whose overflow arm calls BIGNUM-ASH through V0/V1: the
;;;; result came back as (ash X 8) ORed with BIGNUM-ASH's own arguments -- 4D4F4450524F4600 or ...08 for ...01,
;;;; and K | (K << 8) at the REPL.  tools/prof's header word was the first casualty.  Runs on SBCL too.

(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok    ~a~%" name)
      (progn (incf *fails*) (format t "FAIL  ~a: got ~x want ~x~%" name got want))))

(defun ao-pass (x) x)
(defun ao-1 (a) (ao-pass (logior (ash #x4D4F4450524F46 8) a)))
(defun ao-2 (a) (ao-pass (logior a (ash #x4D4F4450524F46 8))))
(defun ao-3 (z a) (ao-pass (logxor (ash #x4D4F4450524F46 z) a)))
(defun ao-4 (a) (identity (logior (ash #x4D4F4450524F46 8) a)))
(defun ao-5 (arch) (ao-pass (logior (ash #x4D4F4450524F46 8) (if (eq arch :arm64) 2 1))))
(defun ao-6 (a) (ao-pass (logand (ash #x7F4F4450524F46 8) a)))
(defun ao-7 (a) (ao-pass (logior (ash #x0D4F4450524F46 8) a)))      ; fits: the shortcut is still right

(check "(f (logior (ash K 8) a))" (ao-1 1) #x4D4F4450524F4601)
(check "(f (logior a (ash K 8)))" (ao-2 1) #x4D4F4450524F4601)
(check "(f (logxor (ash K n) a)), a variable count" (ao-3 8 1) #x4D4F4450524F4601)
(check "(identity (logior (ash K 8) a))" (ao-4 1) #x4D4F4450524F4601)
(check "(f (logior (ash K 8) (if ...)))" (ao-5 :x86-64) #x4D4F4450524F4601)
(check "(f (logand (ash K 8) a))" (ao-6 (1- (ash 1 70))) #x7F4F4450524F4600)
(check "(f (logior (ash K 8) a)), K small enough to stay a fixnum" (ao-7 1) #x0D4F4450524F4601)
(check "the same at the REPL" (logior 1 (ash #x4D4F4450524F46 8)) #x4D4F4450524F4601)

(format t "~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
