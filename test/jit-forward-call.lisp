;;;; test/jit-forward-call.lisp -- a function that calls one defined later is compiled, and the call works.
;;;;
;;;;   ./modus --script test/jit-forward-call.lisp
;;;;
;;;; FWD-CALLER calls FWD-CALLEE before FWD-CALLEE exists, from inside a closure (the shape that is compiled as a
;;;; module with an out-of-module call: stage's %MAKE-CONSTRAINT -> %WARM-START).  The aarch64 JIT refused such a
;;;; module, and it ran in the interpreter for good (x64 already bridged the call); now the call goes through
;;;; NAME's late-binding thunk.  So: no JIT fallback while this file loads (Modus), the call reaches the callee once it
;;;; is defined, a redefinition is followed, and a callee that never comes is an UNDEFINED-FUNCTION whose USE-VALUE
;;;; restart supplies one.

(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok    ~a~%" name)
      (progn (incf *fails*) (format t "FAIL  ~a: got ~s want ~s~%" name got want))))

(defun jit-fallbacks ()
  #+sbcl 0
  #-sbcl (let ((s (loop for p in (list-all-packages)
                        thereis (let ((s (find-symbol "*JIT-FALLBACK-COUNT*" p))) (and s (boundp s) s)))))
           (or (and s (symbol-value s)) 0)))

(defvar *before* (jit-fallbacks))
(defun fwd-caller (x)
  (let ((y (find-if (lambda (e) (> e 2)) (list 1 x))))
    (+ 1 (fwd-callee y))))
(defun fwd-never-caller (x) (mapcar (lambda (e) (fwd-never-defined e)) (list x)))
(defun fwd-callee (x) (* x 10))
(check "no fallback for a call to a later function" (- (jit-fallbacks) *before*) 0)
(check "the call reaches it" (fwd-caller 4) 41)
(defun fwd-callee (x) (* x 100))
(check "a redefinition is followed" (fwd-caller 4) 401)
(check "a callee that never comes: UNDEFINED-FUNCTION"
       (handler-case (fwd-never-caller 1) (undefined-function () :undefined))
       :undefined)
(check "USE-VALUE supplies one"
       (handler-bind ((undefined-function (lambda (c) (declare (ignore c)) (use-value (lambda (x) (- x))))))
         (fwd-never-caller 5))
       '(-5))

(format t "~&jit-forward-call: ~d failed~%" *fails*)
#+sbcl (sb-ext:exit :code (if (zerop *fails*) 0 1))
