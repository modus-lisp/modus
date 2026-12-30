;;;; jit-pads.lisp -- a redefined IMAGE function reaches the image's own callers, on the
;;;; targets whose native tier is one of the jit-*-native.lisp family
;;;;
;;;; mvm-eval.lisp (REDEFINING A KERNEL FUNCTION) has the design, for x64 and aarch64, and the
;;;; hook every redefinition calls; this file overrides its seams for i386, arm32, ppc32,
;;;; riscv32, riscv64 and hosted 68k.  Baked in front of the tier's own file.
;;;;
;;;; THE PAD (compiler.lisp, CALL PADS) does nothing, and notes 1 + the required count of a
;;;; function called with its &rest list PRE-PACKED or 0, 1 + the argument count of a function
;;;; whose callers do not store it (*ELIDE-FIXED-NARGS*) or 0.  A direct call lands on it, the
;;;; function object is past it.  Redirecting makes the pad's first instruction a jump over the
;;;; rest, where it is not one already, writes the rest, then the first: no caller sees half a pad.
;;;;
;;;; WHERE IT GOES: a thunk in the tier's code area that calls through NAME's CELL, the one
;;;; runtime code calls NAME through, which every redefinition refreshes.  A pre-packed call goes
;;;; to %KREST-N instead, with the cell's index out of band (%JIT-FNADDR-IDX-SLOT).
;;;;
;;;; What each tier supplies:
;;;;   (%pad-tier-ready)              its code area and cells exist (started if they do not)
;;;;   (%pad-tier-slot name)          the index of NAME's cell; (%pad-tier-cell i) what it holds
;;;;   (%pad-tier-bytes)              the pad's size
;;;;   (%pad-tier-pristine-p pad)     is PAD one, not yet redirected
;;;;   (%pad-tier-note pad i)         note I's byte: 0 the pre-packed count, 1 the fixed one
;;;;   (%pad-tier-patch pad to)       make it a jump to TO
;;;;   (%pad-tier-thunk slot krest fixed)
;;;;                                  a new thunk's address: through cell SLOT, the count FIXED
;;;;                                  stored first when given; or, KREST an address, SLOT stored
;;;;                                  as the index and a jump to KREST

(in-package :modus.mvm)

(defun %pad-size ()
  "Bytes of pad in front of this image's functions; 0 for an image built without.  Asked of
   %KREST-0, which nothing redefines."
  (if (%pad-tier-pristine-p (- (%val->word (function %krest-0)) 3 (%pad-tier-bytes)))
      (%pad-tier-bytes)
      0))

(defun %pad-note (pad i)
  "Note I (0: pre-packed, 1: fixed count) of PAD, or NIL."
  (let ((n (%pad-tier-note pad i)))
    (and (plusp n) (- n 1))))

(defun %kernel-pads-p () (and (plusp (%pad-size)) (%pad-tier-ready)))

(defun %kernel-pad-bytes () (%pad-tier-bytes))

(defun %kernel-pad-state (pad) (and (%pad-tier-pristine-p pad) :pristine))

(defun %kernel-pad-prepack (pad) (%pad-note pad 0))

(defun %kernel-patch-pad (pad to) (%pad-tier-patch pad to) t)

(defun %kernel-redirect-target (name prepack pad)
  (let ((slot (%pad-tier-slot name)))
    (if prepack
        (let ((to (%krest-entry prepack)))
          (if to
              (%pad-tier-thunk slot to nil)
              (%krest-too-many name prepack)))
        (%pad-tier-thunk slot nil (%pad-note pad 1)))))

(defun %krest-function (idx) (%pad-tier-cell idx))
