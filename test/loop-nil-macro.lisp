;;;; loop-nil-macro.lisp -- a macro that expands to an atom, inside a simple LOOP.
;;;;
;;;; The register-promotion walkers took a LOOP whose body holds an atom for an extended one and
;;;; expanded it; the expansion holds the same atom, so compiling such a function never ended
;;;; (every AArch64 image, from %PROGV-SET's (%LAYOUT-IF ... NIL); 2026-12-23).
;;;; Prints LOOP-NIL-MACRO PASS, or FAIL and what differed.
(defmacro lnm-nil () nil)
(defmacro lnm-num () 7)
(defun lnm-list (vars vals)
  (let ((vc vars) (vlc vals) (n 0))
    (loop
      (when (null vc) (return n))
      (lnm-nil)
      (if (null vlc) (setq n (+ n 100)) (progn (setq n (+ n (car vlc))) (setq vlc (cdr vlc))))
      (lnm-num)
      (setq vc (cdr vc)))))
(defun lnm-first (k)
  (let ((i 0) (s 0))
    (loop (lnm-nil) (when (>= i k) (return s)) (let ((d (* i 2))) (setq s (+ s d))) (setq i (+ i 1)))))
(defun lnm-float (v)
  (let ((s 0.0d0) (i 0))
    (declare (double-float s) (fixnum i))
    (loop (when (>= i (length v)) (return s)) (lnm-nil) (setq s (+ s (aref v i))) (setq i (+ i 1)))))
(let ((got (list (lnm-list '(a b c) '(1 2)) (lnm-first 5) (lnm-float (vector 1.0d0 2.5d0))
                 (loop for x in '(1 2 3) do (lnm-nil) sum x))))
  (format t "LOOP-NIL-MACRO ~A ~S~%" (if (equal got '(103 20 3.5d0 6)) "PASS" "FAIL") got))
