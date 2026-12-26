;;;; r38-mul26.lisp -- expect 42
;;;;
;;; MUL26LO / MUL26HI, the 32-bit ports' limb product (natrium's fe25519): the low 26 bits of
;;; a product of two 26-bit limbs, and the bits above them, which need the full 52-bit product.
;;; 68k took the high half's low word down by an immediate shift of 26, which its encoder made
;;; a shift by 2: X25519 and Ed25519 were wrong in native 68k code (2026-12-26), and only a
;;; comparison with another port's answer showed it.

(defun lo (a b) (mul26lo a b))
(defun hi (a b) (mul26hi a b))

(defun probe ()
  (let ((n 0))
    ;; 3 * 5: nothing above bit 26
    (when (= (lo 3 5) 15) (setq n (+ n 1)))
    (when (= (hi 3 5) 0) (setq n (+ n 2)))
    ;; 2^13 * 2^13 = 2^26 exactly
    (when (= (lo 8192 8192) 0) (setq n (+ n 3)))
    (when (= (hi 8192 8192) 1) (setq n (+ n 4)))
    ;; (2^26 - 1)^2 = 2^52 - 2^27 + 1
    (when (= (lo 67108863 67108863) 1) (setq n (+ n 5)))
    (when (= (hi 67108863 67108863) 67108862) (setq n (+ n 6)))
    ;; 48147246 * 121665 = 87288 * 2^26 + 36163758
    (when (= (lo 48147246 121665) 36163758) (setq n (+ n 10)))
    (when (= (hi 48147246 121665) 87288) (setq n (+ n 11)))
    n))
