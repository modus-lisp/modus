;;;; r37-exit-from-args.lisp -- expect 42
;;;;
;;; RETURN-FROM A FUNCTION AMONG A CALL'S ARGUMENTS, those already evaluated still
;;; pushed: (list b (return-from f 17)).  A lexical exit to a BLOCK, a LOOP or a TAG
;;; popped them; the exit to the function's own return label did not.  A port whose
;;; epilogue finds the saved registers from SP then restored the wrong words: arm32,
;;; ppc32 and ppc64 returned through one of them.  (68k restores D4-D7 from SP too, but
;;; the compiler keeps nothing in them over a call.)
;;; ANSI MISC.68 / MISC.72 crashed on arm32's native tier (2026-12-25).

(defun out-of-list (b)
  (list b (+ b 1) (return-from out-of-list 17)))

(defun three (a b c) (+ a (+ b c)))

(defun maybe-out (x)
  (three x (+ x 1) (if (= x 7) (return-from maybe-out 20) 5)))

(defun keep (a b c d f)
  (let ((p (+ a 1)) (q (+ b 1)) (r (+ c 1)) (s (+ d 1)))
    (let ((v (if f (out-of-list a) (maybe-out 7))))
      (if (= p 2) (if (= q 3) (if (= r 4) (if (= s 5) v 1000) 2000) 3000) 4000))))

(defun probe ()
  (let ((n 0) (i 0))
    ;; more than once: a stack left higher each time must not build up either
    (loop
      (when (= i 50) (return nil))
      (setq n (+ n (keep 1 2 3 4 t)))              ; 17
      (setq n (+ n (keep 1 2 3 4 nil)))            ; 20
      (setq i (+ i 1)))
    ;; 50 * 37 = 1850; (maybe-out 1) stays: 1 + 2 + 5 = 8
    (+ (- n 1850) (+ 34 (maybe-out 1)))))
