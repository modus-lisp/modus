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
;;;;   (%pad-tier-flush pad)         PAD was written: the caches
;;;;   (%pad-tier-paged-head)         the address of the two heads of the pager's list of patched pads
;;;;                                  and of which one counts, NIL where the image's code is not paged; (%pad-tier-area n) N octets of the
;;;;                                  code area, 16-aligned
;;;;   (%pad-tier-thunk slot krest fixed)
;;;;                                  a new thunk's address: through cell SLOT, the count FIXED
;;;;                                  stored first when given; or, KREST an address, SLOT stored
;;;;                                  as the index and a jump to KREST

;;;;
;;;; A SAVED CORE of a bare board is the image and its heap, not the image's code as it is then
;;;; (scripts/dos386-core.py, scripts/arm32-core.py, which refuses one that was written to): the
;;;; save puts the pads' own octets back (%PADS-UNPATCH), and %KERNEL-REDIRECTS-REAPPLY patches
;;;; them again as the core starts.  A redefinition made while the tier may not run (i386, a boot
;;;; to be saved) is only recorded, and patched then.
;;;;
;;;; PAGED CODE (the same two boards, from such a core) is read again from its store when its page
;;;; is next wanted.  So a patched pad there is in a list as well, #(NEXT PAD WORD WORD) in raw
;;;; words in the code area, and the pager writes the pads of the page it has read.

(in-package :modus.mvm)

(defvar *pad-patches* nil "(PAD THUNK . PAD's own octets) for each pad patched.")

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

(defun %kernel-pads-p () (plusp (%pad-size)))

(defun %kernel-pad-bytes () (%pad-tier-bytes))

(defun %kernel-pad-state (pad) (and (%pad-tier-pristine-p pad) :pristine))

(defun %kernel-pad-prepack (pad) (%pad-note pad 0))

(defun %pad-list-for-pager (pad to head)
  "PAD, just patched to go to TO, into the pager's list at HEAD."
  (let ((node (%pad-tier-area 16)))
    ;; its page may be read again at any time until it is in the list
    (loop
      (dotimes (i 4) (setf (mem-ref (+ node 8 (* 2 i)) :u16) (mem-ref (+ pad (* 2 i)) :u16)))
      (unless (or (%pad-tier-pristine-p pad) (%pad-tier-pristine-p (+ node 8))) (return nil))
      (%pad-tier-patch pad to))
    (setf (mem-ref (+ node 4) :u32) pad)
    ;; the head: a word is stored in two halves, and a page fault between them would find half an
    ;; address -- so the other of two heads is written, and one store of a half makes it the head
    (let ((now (mem-ref (+ head 8) :u16)))
      (setf (mem-ref node :u32) (mem-ref (+ head now) :u32))
      (setf (mem-ref (+ head (- 4 now)) :u32) node)
      (setf (mem-ref (+ head 8) :u16) (- 4 now)))
    (when (%pad-tier-pristine-p pad) (%pad-tier-patch pad to))))

(defun %kernel-patch-pad (pad to)
  (unless (eq to :later)
    (unless (assoc pad *pad-patches*)
      (let ((own nil))
        (dotimes (i (%pad-tier-bytes)) (setq own (cons (mem-ref (+ pad i) :u8) own)))
        (setq *pad-patches* (cons (list* pad to (nreverse own)) *pad-patches*))))
    (%pad-tier-patch pad to)
    (let ((head (%pad-tier-paged-head)))
      (when head (%pad-list-for-pager pad to head))))
  t)

(defun %pads-unpatch ()
  "Every pad as the image has it, for a core about to be saved."
  (dolist (p *pad-patches*)
    (let ((a (car p)))
      (dolist (o (cddr p)) (setf (mem-ref a :u8) o) (setq a (+ a 1)))
      (%pad-tier-flush (car p)))))

(defun %kernel-redirect-target (name prepack pad)
  (let ((before (assoc pad *pad-patches*)))
    (cond (before (cadr before))        ; a restored core's: its thunk is in the core too
          ((not (%pad-tier-ready)) :later)
          (t (let ((slot (%pad-tier-slot name)))
               (if prepack
                   (let ((to (%krest-entry prepack)))
                     (if to
                         (%pad-tier-thunk slot to nil)
                         (%krest-too-many name prepack)))
                   (%pad-tier-thunk slot nil (%pad-note pad 1))))))))

(defun %krest-function (idx) (%pad-tier-cell idx))
