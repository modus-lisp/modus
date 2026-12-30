;;;; mac68k-redefine.lisp -- a redefined IMAGE function reaches the image's own callers, on the
;;;; bare 68k Macintosh
;;;;
;;;; mvm-eval.lisp (REDEFINING A KERNEL FUNCTION) has the design and the hook every redefinition
;;;; calls; this file overrides its seams, as mvm/jit-pads.lisp does for the targets with a
;;;; native tier.  A Mac's image may be 1.4 MB on a floppy and have no tier at all, so its pads
;;;; (translate-68k M68K-EMIT-TRAP-PAD) are one word, which the functions' 16-octet alignment had
;;;; room for, and redirecting writes a word: TRAP #1.  The trap's handler looks the function up
;;;; in a table and enters %KREST-N (mvm-eval) in its place, which conses the arguments and
;;;; applies NAME's definition of the moment.  Nothing is generated.
;;;;
;;;; THE TABLE is an octet vector at #x1000607C (+68K-TRAP-PADS+).  Every disk read puts the
;;;; pads' own words back while it runs: a floppy's blocks are unpacked against the image's
;;;; functions (translate-68k M68K-EMIT-TRAP-PAD-ROUTINES).
;;;;
;;;; A SAVED CORE has the image's functions as they were built.  %KERNEL-REDIRECTS-REAPPLY, as it
;;;; starts, patches the pads of the table again; until then an exchange changes nothing, for the
;;;; table's words are the pads'.

(defvar *mac-pads* nil "The table, #x1000607C's.")
(defvar *mac-pads-n* nil "How many pads are in it; NIL: none yet.")
(defvar *mac-pad-names* nil "Hash: a function's entry -> (NAME . is it in the table?).")

(defun %kernel-pad-bytes () 2)

(defun %kernel-pad-state (pad)
  (and (= (ash (mem-ref pad :u16) -8) #x70) :pristine))   ; MOVEQ #note,D0

(defun %kernel-pads-p ()
  "Was this image built with pads?  Asked of %KREST-0, which nothing redefines."
  (eq (%kernel-pad-state (- (%val->word (function %krest-0)) 5)) :pristine))

(defun %kernel-pad-prepack (pad)
  (let ((n (logand (mem-ref pad :u16) 255)))
    (and (> n 127) (- n 129))))

(defun %kernel-redirect-target (name prepack pad)
  "(ADAPTER . 1 + the argument count the callers leave out, or 0)."
  (let ((to (%krest-entry (or prepack 0))))
    (cond ((null to) (%krest-too-many name prepack))
          (t (unless *mac-pad-names* (setq *mac-pad-names* (make-hash-table)))
             (unless (gethash (+ pad 2) *mac-pad-names*)
               (setf (gethash (+ pad 2) *mac-pad-names*) (cons name nil)))
             (cons to (if prepack 0 (logand (mem-ref pad :u16) 127)))))))

(defun %krest-function (entry)
  (gethash (car (gethash entry *mac-pad-names*)) *symbol-function-table*))

(defun %mac-pads-put32 (v i x)
  (setf (aref v i) (logand (ash x -24) 255) (aref v (+ i 1)) (logand (ash x -16) 255)
        (aref v (+ i 2)) (logand (ash x -8) 255) (aref v (+ i 3)) (logand x 255)))

(defun %kernel-patch-pad (pad to)
  (let* ((entry (+ pad 2)) (own (mem-ref pad :u16)) (known (gethash entry *mac-pad-names*)))
    (unless (cdr known)
      (let* ((n (or *mac-pads-n* 0)) (i (* 12 n)))
        ;; a zero longword stays behind the last
        (when (or (null *mac-pads*) (> (+ i 16) (length *mac-pads*)))
          (let ((v (make-array (+ 100 (* 2 i)) :element-type '(unsigned-byte 8) :initial-element 0)))
            (dotimes (j i) (setf (aref v j) (aref *mac-pads* j)))
            (setq *mac-pads* v)
            (setf (mem-ref #x1000607C :u64) v)))
        (%mac-pads-put32 *mac-pads* (+ i 4) (car to))
        (setf (aref *mac-pads* (+ i 8)) (ash own -8) (aref *mac-pads* (+ i 9)) (logand own 255)
              (aref *mac-pads* (+ i 10)) (cdr to) (aref *mac-pads* (+ i 11)) 0)
        (%mac-pads-put32 *mac-pads* i entry)
        (setq *mac-pads-n* (+ n 1))
        (rplacd known t)))
    (syscall3 9 0 0 0)                    ; the trap is ours
    (setf (mem-ref pad :u16) #x4E41)      ; TRAP #1
    (syscall3 3 0 0 0)                    ; the instruction cache
    t))
