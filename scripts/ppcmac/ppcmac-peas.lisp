;;;; ppcmac-peas.lisp -- install the payload's peas (scripts/ppcmac-glass-payload.lisp --peas).
;;;;
;;;; The desk's libraries as `kiln peas' writes them, each a payload entry NAME.pea, in the order
;;;; they must be installed: each replays the bytecode its pea carries, which this image's native
;;;; tier turns into PowerPC code, and is registered (lib/pea.lisp *PEA-INSTALLED*) -- so a pea on
;;;; the data volume that needs glass finds it.  They are vouched for as the rest of the payload is:
;;;; whoever wrote the payload could have written anything in it.  A file is compiled from
;;;; source when its layer is declined, slower and as right, and the line here says how many were
;;;; replayed.

(in-package :cl-user)

(defun mac-payload-peas ()
  (let ((names (loop for (name) in (reverse modus-int::*ppcmac-files*)   ; the newest is first there
                     for n = (length name)
                     when (and (> n 4) (string= (subseq name (- n 4)) ".pea")) collect name))
        (t0 (get-internal-real-time)) (files 0) (bad nil))
    (dolist (name names)
      (let ((octets (modus-int::ppcmac-file name)) (t1 (get-internal-real-time)))
        ;; out of the list first: the heap holds one pea at a time, and the core none
        (setf modus-int::*ppcmac-files*
              (remove name modus-int::*ppcmac-files* :key #'car :test #'string=))
        (handler-case
            (let ((pea (pea-from-octets octets)))
              (setq octets nil)
              (pea-vouch (pea-id pea))
              (let* ((missing (remove-if #'pea-installed (pea-depends-on pea)))
                     (k (if missing
                            (error "needs ~{~A~^, ~}" missing)
                            (or (getf (pea-install-in-memory pea) :layer-files) 0))))
                (incf files k)
                (when (zerop k) (push name bad))
                (format t "~&PEA ~A: ~D files replayed, ~D ms~%" (pea-name pea) k
                        (round (* 1000 (- (get-internal-real-time) t1)) internal-time-units-per-second))))
          (serious-condition (c) (push name bad) (format t "~&PEA-FAILED ~A: ~A~%" name c)))
        (pea-preload-clear)))
    (format t "~&PEAS ~D, ~D files replayed, ~D s~@[; NOT REPLAYED:~{ ~A~}~]~%" (length names) files
            (round (- (get-internal-real-time) t0) internal-time-units-per-second) (reverse bad))))

(mac-payload-peas)
