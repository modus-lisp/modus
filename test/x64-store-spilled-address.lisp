;;;; test/x64-store-spilled-address.lisp -- (setf (mem-ref K :u64) V) whose
;;;; address temp spills must store V, not the address.
;;;;   modus --script test/x64-store-spilled-address.lisp
;;;;     => X64-STORE-SPILLED-ADDRESS PASS
;;;;
;;;; On x86-64 V9 and up live in frame slots and an operation on one goes
;;;; through RAX, which is also VR.  COMPILE-SETF of MEM-REF left the value in
;;;; VR and then shifted the (spilled) address temp, and +OP-STORE+ loaded the
;;;; spilled address into RAX on top of the value: the word was written with its
;;;; own address.  The CATCH and special-binding cleanups of a deep enough
;;;; function do exactly such stores into main's binding log (prelude, THE MAIN
;;;; THREAD'S BINDING STACK: next-free at +0xC50, depth at +0xC58), so
;;;; ansi-test MISC.367 below left the log's next-free and depth holding
;;;; 0x10010C50 and 0x10010C58, and the next collection's root scan walked
;;;; ~134 M entries off the end of the BSS ("memory fault inside a garbage
;;;; collection ... address #x20000008"; the acceptance gate's shard 31).
(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok   ~A~%" name)
      (progn (setq *fails* (+ *fails* 1)) (format t "FAIL ~A: ~S, want ~S~%" name got want))))

(defun log-top ()
  "Main's binding log as (next-free depth) raw words, or NIL with no log."
  (unless (eql (modus-int::mem-ref #x10000D60 :u32) 0)
    (list (modus-int::mem-ref #x10010C50 :u32) (modus-int::mem-ref #x10010C58 :u32))))

(defun log-consistent-p (top)
  ;; next-free (tagged) = entries base 0x10011000 + 16 x depth
  (= (first top) (+ #x20022000 (* 16 (second top)))))

;; ansi-test MISC.367 (misc/misc.lsp), its declarations dropped
(defparameter *misc-367*
  '(lambda (a b)
     (flet ((%f17 (f17-1 f17-2) 0))
       (%f17 (numerator
              (%f17 (denominator
                     (catch 'ct5
                       (apply (constantly 0) 0
                              (unwind-protect
                                   (catch 'ct2 (throw 'ct5 (progn (%f17 a b) a))))
                              nil)))
                    0))
             (%f17 0 a)))))

(let ((before (log-top)))
  (check "MISC.367's value" (funcall (compile nil *misc-367*) 112475717 -25829) 0)
  (if (null before)
      (format t "skip the binding-log checks: this image has no main binding log~%")
      (let ((after (log-top)))
        (check "main's binding log is consistent before" (log-consistent-p before) t)
        (check "and after the throw through the cleanups" (log-consistent-p after) t)
        (check "and back where it was" after before))))

(format t "~A~%" (if (zerop *fails*) "X64-STORE-SPILLED-ADDRESS PASS" "X64-STORE-SPILLED-ADDRESS FAIL"))
(unless (zerop *fails*) (modus-int::sys-exit 1))
