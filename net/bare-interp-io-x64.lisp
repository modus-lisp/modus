;;;; bare-interp-io-x64.lisp -- port I/O in the interpreter on bare x86-64.
;;;;
;;;; IO-OUT-BYTE and its kind are instructions, and the interpreter had none of its own: it kept what
;;;; was written in a table and read 0 back.  On a bare machine that is a driver doing nothing, and
;;;; saying nothing: a function just defined is interpreted at its first calls (*JIT-HOT-ONLY*), so
;;;; after a live update a desk that wrote to the reset port went on running.
;;;; These are the instructions, a few octets each in the JIT's arena, called with (PORT) and
;;;; (PORT VALUE): fixnums in RSI and RDI, the answer in RAX.  RDX is a register of the compiler's.
;;;; Reached through mvm/interp.lisp's %INTERP-PORT-IN and %INTERP-PORT-OUT, replaced here.

(defvar *%interp-port-code* nil "#(IN-BYTE IN-WORD IN-DWORD OUT-BYTE OUT-WORD OUT-DWORD), once one was wanted.")

(defun %interp-port-code (k)
  (let ((code *%interp-port-code*))
    (unless code
      (let ((page (%mmap-exec-page 4096)) (v (make-array 6)) (n 0))
        (when (and (integerp page) (> page 4096))
          (dolist (bytes '((#x52 #x48 #x89 #xF2 #x48 #xD1 #xFA #xEC #x48 #x0F #xB6 #xC0 #x48 #xD1 #xE0 #x5A #xC3)
                           (#x52 #x48 #x89 #xF2 #x48 #xD1 #xFA #x66 #xED #x48 #x0F #xB7 #xC0 #x48 #xD1 #xE0 #x5A #xC3)
                           (#x52 #x48 #x89 #xF2 #x48 #xD1 #xFA #xED #x48 #xD1 #xE0 #x5A #xC3)
                           (#x52 #x48 #x89 #xF2 #x48 #xD1 #xFA #x48 #x89 #xF8 #x48 #xD1 #xF8 #xEE #x5A #x31 #xC0 #xC3)
                           (#x52 #x48 #x89 #xF2 #x48 #xD1 #xFA #x48 #x89 #xF8 #x48 #xD1 #xF8 #x66 #xEF #x5A #x31 #xC0 #xC3)
                           (#x52 #x48 #x89 #xF2 #x48 #xD1 #xFA #x48 #x89 #xF8 #x48 #xD1 #xF8 #xEF #x5A #x31 #xC0 #xC3)))
            (let ((a (+ page (* n 64))) (i 0))
              (dolist (b bytes) (setf (mem-ref (+ a i) :u8) b) (setq i (+ i 1)))
              (setf (svref v n) (%word->val (logior a 3)) n (+ n 1))))
          (setq *%interp-port-code* v code v))))
    (and code (svref code k))))

(defun %interp-port-in (port width)
  (let ((f (%interp-port-code width))) (and f (funcall f port))))

(defun %interp-port-out (port width value)
  (let ((f (%interp-port-code (+ 3 width)))) (when f (funcall f port value) t)))
