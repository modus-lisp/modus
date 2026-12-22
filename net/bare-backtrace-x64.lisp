;;;; bare-backtrace-x64.lisp — a backtrace on bare x86-64.
;;;;
;;;; SB-DEBUG:LIST-BACKTRACE (net/sb-sys-shim.lisp) answers %BACKTRACE-LIST, which only the
;;;; hosted runtime defined (net/hosted-backtrace.lisp), so on a bare x64 image -- the PC
;;;; desk -- it was NIL on every thread, and micros' debugger (modus-swank) showed no frames.
;;;;
;;;; The frame chain is the same as hosted: every compiled function opens with push rbp /
;;;; mov rbp,rsp, so [FP] is the caller's frame pointer and [FP+8] the return address.  That
;;;; holds on bare threads too (net/bare-threads-x64.lisp gives each its own stack).  What
;;;; differs is naming: there is no ELF file to read, and hosted's *SYMBOL-FUNCTION-TABLE*
;;;; walk uses the per-thread scratch word at #x100050A0, which on bare x64 is a live heap
;;;; word (bare-x64-50a0) -- so a function's address is read with %VAL->WORD instead.  A
;;;; return address is named, first hit wins, by
;;;;   - *JIT-CODE-MAP* (mvm-eval.lisp): the exact extent of each function the JIT compiled,
;;;;     lambdas and toplevel thunks included;
;;;;   - PERF-NAME (vessel net/bare-perf.lisp) when the image has it: the kernel's symbol map,
;;;;     then the symbols;
;;;;   - else the nearest fbound symbol's entry at or below it, within 64 KB.
;;;; The walk stops at the first link that does not go UP the stack, goes implausibly far, or
;;;; is not 8-aligned: a corrupt chain ends the backtrace instead of faulting it.

(defun %bbt-word (addr)
  "The 64-bit word at ADDR, exactly (two 32-bit loads: a :U64 load is not exact)."
  (+ (mem-ref addr :u32) (* 4294967296 (mem-ref (+ addr 4) :u32))))

(defun %backtrace-addresses (&optional (max 60))
  "Return addresses up the frame chain from the caller of this function, innermost first."
  (let* ((fp (%frame-pointer)) (start fp) (out nil) (n 0))
    (loop
      (when (or (>= n max) (< fp 4096) (/= 0 (logand fp 7))) (return))
      (let ((next (%bbt-word fp)) (ret (%bbt-word (+ fp 8))))
        (when (< ret 4096) (return))
        (setq out (cons ret out) n (+ n 1))
        (when (or (<= next fp) (> (- next start) 268435456)) (return))
        (setq fp next)))
    (cdr (reverse out))))                    ; drop our own return into the caller

(defvar *%bbt-names* nil
  "(STARTS . NAMES), sorted by entry address: every fbound symbol's compiled entry.  Built on
   first use; code DEFUNed later is JIT code, which *JIT-CODE-MAP* names.")

(defun %bbt-names ()
  (or *%bbt-names*
      (let ((l nil))
        (dolist (p (list-all-packages))
          (%do-symbols-fn
           (lambda (s)
             (let ((f (and (fboundp s) (not (special-operator-p s)) (not (macro-function s))
                           (ignore-errors (symbol-function s)))))
               (when (functionp f)
                 (let ((w (%val->word f)))
                   (when (eql (logand w 15) 3)
                     (setq l (cons (cons (- w 3) s) l)))))))
           p))
        (setq l (sort l (function <) :key (function car)))
        (let ((starts (make-array (length l))) (names (make-array (length l))) (i 0))
          (dolist (e l)
            (setf (svref starts i) (car e) (svref names i) (cdr e))
            (setq i (+ i 1)))
          (setq *%bbt-names* (cons starts names))))))

(defun %bbt-symbol-text (s)
  (let ((p (symbol-package s)))
    (if (or (null p) (eq p (find-package "COMMON-LISP-USER")) (eq p (find-package "COMMON-LISP")))
        (symbol-name s)
        (format nil "~a::~a" (package-name p) (symbol-name s)))))

(defun %bbt-jit-name (addr)
  "The JIT function whose extent holds ADDR, as a readable name, or NIL."
  (let ((m (and (boundp '*jit-code-map*) (symbol-value '*jit-code-map*))))
    (dolist (e (if (consp m) m nil) nil)
      (when (and (consp e) (integerp (first e)) (integerp (second e))
                 (<= (first e) addr) (< addr (second e)))
        (let* ((nm (third e))
               (nm (if (stringp nm) nm (princ-to-string nm)))
               (cut (search "$$" nm))
               (owner (if cut (subseq nm 0 cut) nm)))
          (when (string= owner "%MVM-EVAL-THUNK") (setq owner "toplevel form"))
          (return (format nil "~a [jit]"
                          (cond (cut (format nil "(lambda in ~a)" owner))
                                ((string= owner "toplevel form") "(toplevel form)")
                                (t owner)))))))))

(defun %bbt-name (addr)
  (or (%bbt-jit-name addr)
      (and (fboundp 'perf-name) (ignore-errors (funcall 'perf-name addr)))
      (let* ((tab (%bbt-names)) (starts (car tab)) (lo 0) (hi (- (length starts) 1)))
        (if (or (< hi 0) (< addr (svref starts 0)))
            (format nil "?@~x" addr)
            (progn
              (loop (when (>= lo hi) (return))
                    (let ((mid (ash (+ lo hi 1) -1)))
                      (if (<= (svref starts mid) addr) (setq lo mid) (setq hi (- mid 1)))))
              (let ((off (- addr (svref starts lo))))
                (if (> off 65536)
                    (format nil "?@~x" addr)
                    (format nil "~a+0x~x" (%bbt-symbol-text (svref (cdr tab) lo)) off))))))))

(defun %backtrace-list (&optional (max 60))
  "The current stack as a list of frame descriptions, innermost first (this call excluded)."
  (mapcar (function %bbt-name) (%backtrace-addresses max)))

(defun %print-backtrace (&optional (stream *error-output*) (max 60))
  (let ((i 0))
    (dolist (f (%backtrace-list max))
      (format stream "~&~3d: ~a~%" i f)
      (setq i (+ i 1))))
  (force-output stream)
  nil)
