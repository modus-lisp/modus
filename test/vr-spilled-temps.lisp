;;;; test/vr-spilled-temps.lisp -- a value in the result register survives the
;;;; spilled temps around it.
;;;;
;;;;   ./modus --script test/vr-spilled-temps.lisp      (or sbcl --script: same results)
;;;;
;;;; On x86-64 the temps past V8 live in the frame, and every push, pop or operation on
;;;; one goes through RAX, which is also VR, the register a function's value is built in.
;;;; A comparison holds two temps while it compiles its left operand, into VR when its
;;;; own value is wanted there, so a few comparisons inside each other reached V9, and:
;;;;   - the pops after a call put a temp's old value where the call's was;
;;;;   - an inline + or < of two fixnums lost its left operand;
;;;;   - a RETURN-FROM that discards pushed values returned the last one discarded;
;;;;   - after an out-of-range AREF or CODE-CHAR with no handler at all, where the
;;;;     access is skipped and its value is NIL, the value was the last temp popped.
;;;; Each form is compiled under 0 to 5 comparisons and must mean the same under each.

(defvar *checks* 0)
(defvar *fails* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equal got want)
    (setq *fails* (+ *fails* 1))
    (format t "~&FAIL ~a~%   got  ~s~%   want ~s~%" name got want)))

;;; (NEST 2 F) = (IF (= (IF (= F ONE) 1 0) ONE) 1 0), ONE being 1: F is 1 or not.
(defmacro nest (n form)
  (dotimes (i n form) (setq form `(if (= ,form one) 1 0))))

(defvar *cases* nil)
(defmacro defcase (name form)
  "Six functions of (V I ONE): FORM, a 1 or a 0, under 0 to 5 comparisons."
  (let ((fns nil))
    (dotimes (n 6)
      (push `(compile nil '(lambda (v i one) (declare (ignorable v i one)) (nest ,n ,form))) fns))
    `(push (cons ',name (list ,@(reverse fns))) *cases*)))

(defun run (name v i want)
  (chk (list name v i)
       (mapcar (lambda (f) (handler-case (funcall f v i 1) (error (e) (princ-to-string e))))
               (cdr (assoc name *cases*)))
       (list want want want want want want)))

(defvar *big* (expt 2 70))
(defvar *flag* nil)
(defun odd1 (v i) (declare (ignore v)) (if (eql i 1) t nil))
(compile 'odd1)

;;; The value of a call, tested for truth: the restoring pops come after it.
(defcase call (if (odd1 v i) 1 0))
(defcase funcall (if (funcall v v i) 1 0))
(defcase apply (if (apply v v i nil) 1 0))
(defcase special (if *flag* 1 0))
(defcase set-special (if (setq *flag* i) 1 0))
(defcase special-let (if (let ((*flag* i)) (odd1 v *flag*)) 1 0))
(defcase cleanup (if (unwind-protect (odd1 v i) (odd1 1 2)) 1 0))
(dolist (c '(call funcall apply special-let cleanup))
  (run c #'odd1 1 1)
  (run c #'odd1 2 0))
(run 'set-special 0 t 1)
(run 'special 0 0 1)
(run 'set-special 0 nil 0)
(run 'special 0 0 0)

;;; Inline operations, and the calls they make for what is not a fixnum.
(defcase add (- (+ v i) 6))
(defcase sub (- (- v i) 6))
(defcase mul (- (* v i) 6))
(defcase shift (- (ash v i) 6))
(defcase trunc (- (truncate v i) 6))
(defcase modulo (- (mod v i) 6))
(defcase less (if (< v i) 1 0))
(defcase same (if (eql v i) 1 0))
(run 'add 3 4 1)
(run 'add (+ *big* 7) (- *big*) 1)
(run 'sub 10 3 1)
(run 'mul 7/2 2 1)
(run 'shift 14 -1 1)
(run 'shift (* 7 *big*) -70 1)
(run 'trunc 70 10 1)
(run 'trunc (* 7 *big*) *big* 1)
(run 'modulo 17 10 1)
(run 'modulo (+ 7 *big*) *big* 1)
(run 'less 1 2 1)
(run 'less 3.0d0 2 0)
(run 'less 1.0d0 2 1)
(run 'same 1.5d0 1.5d0 1)
(run 'same 1.5d0 2.5d0 0)
(run 'same 1 2 0)
(defcase first (if (car v) 1 0))
(run 'first '(1) 0 1)
(run 'first '(nil) 0 0)
(defcase store (if (setf (aref v 1) i) 1 0))
(run 'store (vector 0 0) t 1)
(run 'store (vector 0 0) nil 0)

;;; A RETURN-FROM past pushed values.
(defcase exit (block b (car (list 0 8 (if (eql i 1) (return-from b 1) 9)))))
(defun exits (x)
  (block top (= (if (= (if (= (if (= (length (list 7 8 (return-from top x))) 3) 1 0) 1) 1 0) 1) 1 0) 1)))
(compile 'exits)
(run 'exit 0 1 1)
(run 'exit 0 2 0)
(chk 'exits (exits :value) :value)

;;; AREF and CODE-CHAR out of range: NIL when nothing handles the error.  Every ordinary
;;; way into user code has a frame that does, so it is taken away for the call.
#+(and modus x86-64)
(progn
  (defun unhandled (f)
    (let ((lo (modus-int::mem-ref #x10000180 :u32)) (hi (modus-int::mem-ref #x10000184 :u32))
          (binds modus-int::*handler-bind-stack*))
      (setq modus-int::*handler-bind-stack* nil)
      (setf (modus-int::mem-ref #x10000180 :u32) 0 (modus-int::mem-ref #x10000184 :u32) 0)
      (let ((r (funcall f)))
        (setf (modus-int::mem-ref #x10000180 :u32) lo (modus-int::mem-ref #x10000184 :u32) hi)
        (setq modus-int::*handler-bind-stack* binds)
        r)))
  (compile 'unhandled)
  (defcase ref (if (aref v i) 1 0))
  (defcase ref-u8 (if (aref (the (simple-array (unsigned-byte 8) (*)) v) i) 1 0))
  (defcase ref-sv (if (svref v i) 1 0))
  (defcase char-of (if (code-char i) 1 0))
  (defun run-unhandled (name v i want)
    (chk (list name v i)
         (mapcar (lambda (f) (unhandled (lambda () (funcall f v i 1)))) (cdr (assoc name *cases*)))
         (list want want want want want want)))
  (let ((u8 (make-array 4 :element-type '(unsigned-byte 8) :initial-element 7)))
    (run-unhandled 'ref u8 3 1)
    (run-unhandled 'ref u8 9 0)
    (run-unhandled 'ref-u8 u8 3 1)
    (run-unhandled 'ref-u8 u8 9 0)
    (run-unhandled 'ref-sv (vector 1 2) 1 1)
    (run-unhandled 'ref-sv (vector 1 2) 5 0)
    (run-unhandled 'char-of 0 65 1)
    (run-unhandled 'char-of 0 -5 0)))

(format t "~&vr-spilled-temps: ~d checks, ~d failed~%" *checks* *fails*)
(sb-ext:exit :code (if (zerop *fails*) 0 1))
