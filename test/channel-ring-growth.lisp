;;;; channel-ring-growth.lisp -- MODUS:MAKE-CHANNEL with a ring that starts small.
;;;;
;;;; *CHANNEL-RING-START* (net/modus-channel.lisp) is set by the PowerPC Mac; set here, so any CLI
;;;; checks it.  Random sends and receives against a model queue: every message must arrive, in
;;;; order, across growth, wrap-around and trimming; the bound must stay the capacity.
;;;; First what THIS image gives a 1 MB channel (the Mac: 4096; elsewhere all of it).
;;;; Prints CHANNEL-RING-GROWTH PASS (grown trimmed full), or FAIL and what.
(format t "A 1 MB CHANNEL'S FIRST RING: ~D~%" (length (svref (modus:make-channel :capacity 1048576) 3)))
(modus:make-channel :capacity 64)       ; installs the file, and so its variables, where it is not yet
(let* ((sym (find-symbol "*CHANNEL-RING-START*" "MODUS-INT"))
       (keep (find-symbol "*CHANNEL-RING-KEEP*" "MODUS-INT"))
       (old (symbol-value sym)) (oldk (symbol-value keep))
       (cap 20000) (x 12345) (bad nil) (grown 0) (trimmed 0) (full 0) (next 0) (q nil))
  (setf (symbol-value sym) 128 (symbol-value keep) 4096)
  (unwind-protect
       (let ((c (modus:make-channel :capacity cap)))
         (flet ((rnd (n) (setq x (mod (+ (* x 1103) 12347) 65521)) (mod x n))
                (size () (length (svref c 3)))
                (note (what) (when (< (length bad) 5) (push what bad))))
           (unless (= (size) 128) (note (list :first-ring (size))))
           (dotimes (i 3000)
             (let ((s0 (size)))
               (if (< (rnd 10) (if (< (mod i 600) 300) 6 3))
                   (let* ((n (if (= 0 (rnd 25)) (rnd 6000) (rnd 90)))
                          (v (make-array n :element-type '(unsigned-byte 8) :initial-element (mod next 251)))
                          (ok (modus:channel-send c (list next v) :timeout 0)))
                     (if ok (setq q (append q (list (cons next n)))) (setq full (+ full 1)))
                     (setq next (+ next 1)))
                   (multiple-value-bind (m got) (modus:channel-receive c :timeout 0)
                     (cond ((null q) (when got (note (list :from-nowhere i))))
                           ((not got) (note (list :missing i)))
                           ((not (and (= (first m) (car (first q))) (= (length (second m)) (cdr (first q)))
                                      (every (lambda (b) (= b (mod (first m) 251))) (second m))))
                            (note (list :wrong i (first m)))))
                     (setq q (cdr q))))
               (when (> (size) s0) (setq grown (+ grown 1)))
               (when (< (size) s0) (setq trimmed (+ trimmed 1)))
               (when (> (size) cap) (note (list :over (size))))))
           (unless (eq :refused (handler-case (progn (modus:channel-send c (make-array cap :element-type '(unsigned-byte 8))) :sent)
                                  (error () :refused)))
             (note :too-big-was-sent))))
    (setf (symbol-value sym) old (symbol-value keep) oldk))
  (format t "CHANNEL-RING-GROWTH ~A ~S~%"
          (if (and (null bad) (> grown 3) (> trimmed 0) (> full 0)) "PASS" "FAIL")
          (list grown trimmed full bad)))
