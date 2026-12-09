;;;; test/bridge-many-args-native.lisp -- a native call with more than three
;;;; arguments, built while its callee was not native yet, calls the callee's
;;;; native code once it has some.
;;;;
;;;;   ./modus --script test/bridge-many-args-native.lisp     -> MANYARGS PASS / FAIL
;;;;
;;;; A caller translated before its callee (the usual order: a file's
;;;; functions call ones defined after them, and JIT-EAGER takes modules in
;;;; table order) reaches it through a bridge.  Up to three arguments the
;;;; bridge thunk patches its call site once the callee is native; with four
;;;; or more it was the any-arity thunk, which nothing patched, so every call
;;;; went through %JIT-BRIDGE-ANY's &REST list and APPLY for good.  Measured
;;;; on the T420 desk: glass's station clock blended each anti-aliased pixel
;;;; that way, 80 bytes of garbage a pixel, 210 KB a frame.  Such a site now
;;;; calls through the callee's linkage stub, which installing the native code
;;;; retargets.

(defvar *fail* 0)
(defun mac-check (what ok &optional detail)
  (format t "~&  ~a ~a~@[ ~s~]~%" (if ok "ok  " "FAIL") what detail)
  (unless ok (incf *fail*)))

;; THE CALLERS FIRST: their pages are built while the callees do not exist.
(defun mac-four-caller (n)
  (declare (fixnum n))
  (let ((s 0)) (declare (fixnum s))
    (dotimes (i n s) (setq s (+ s (mac-four i 1 2 3))))))
(defun mac-five-caller (n)
  (declare (fixnum n))
  (let ((s 0)) (declare (fixnum s))
    (dotimes (i n s) (setq s (+ s (mac-five i 1 2 3 4))))))
(defun mac-two-caller (n)
  (declare (fixnum n))
  (let ((s 0)) (declare (fixnum s))
    (dotimes (i n s) (setq s (+ s (mac-two i 1))))))
(ignore-errors (jit-eager))
(defun mac-four (a b c d) (declare (fixnum a b c d)) (+ a b c d))
(defun mac-five (a b c d e) (declare (fixnum a b c d e)) (+ a b c d e))
(defun mac-two (a b) (declare (fixnum a b)) (+ a b))
(ignore-errors (jit-eager))

(defun consed-by (thunk)
  (funcall thunk)
  (let ((a (sb-ext:get-bytes-consed))) (funcall thunk) (- (sb-ext:get-bytes-consed) a)))

(mac-check "four arguments: the sum" (= (mac-four-caller 1000) (+ 499500 6000)))
(mac-check "five arguments: the sum" (= (mac-five-caller 1000) (+ 499500 10000)))
(mac-check "two arguments: the sum" (= (mac-two-caller 1000) (+ 499500 1000)))
;; 10000 calls: through %JIT-BRIDGE-ANY each made a 4- or 5-cons &REST list,
;; 640 KB or more in all; through the stub, nothing
(let ((d (consed-by (lambda () (mac-four-caller 10000)))))
  (mac-check "four arguments: 10000 calls cons < 4 KB" (< d 4096) d))
(let ((d (consed-by (lambda () (mac-five-caller 10000)))))
  (mac-check "five arguments: 10000 calls cons < 4 KB" (< d 4096) d))
(let ((d (consed-by (lambda () (mac-two-caller 10000)))))
  (mac-check "two arguments: 10000 calls cons < 4 KB" (< d 4096) d))
;; and a later redefinition still reaches the caller
(defun mac-four (a b c d) (declare (fixnum a b c d)) (* a b c d))
(ignore-errors (jit-eager))
(mac-check "four arguments, redefined" (= (mac-four-caller 3) (+ 0 6 12)))
(defun mac-four (a b c d) (declare (fixnum a b c d)) (- a b c d))
(mac-check "four arguments, redefined again (no JIT-EAGER)" (= (mac-four-caller 3) (+ -6 -5 -4)))

(format t "~&MANYARGS ~a~%" (if (zerop *fail*) "PASS" "FAIL"))
