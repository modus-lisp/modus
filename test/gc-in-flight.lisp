;;; Collections with live data of every kind in hand: tables keyed by address, symbols, compiled
;;; functions, strings, byte vectors, conditions.  Where the collector works in place (PowerPC:
;;; to_start is from_start) every other one is told to slide the heap together, which allocation
;;; asks for only when no free run is long enough (translate-ppc.lisp +PPC-IGC-REQUEST+).
(defvar *slides* (and (equal (machine-type) "ppc")
                      (= (modus-int::%gc-read64 #x10000040) (modus-int::%gc-read64 #x10000048))))
(defun collect (slide)
  (when (and slide *slides*) (setf (mem-ref #x10000E7C :u32) 1))
  (modus-int::%gc-collect-here))
(defun churn (n) (let ((k nil)) (dotimes (i n) (setq k (make-array (mod (* i 37) 300))) (when (null k) (print i)))))
(let* ((h (make-hash-table :test 'eq)) (bad 0) (g0 (modus-int::%gc-count))
       (keys (loop for i below 400 collect (if (evenp i) (list i) (make-array 3 :initial-element i))))
       (strings (loop for i below 80 collect (make-string (+ 1 i) :initial-element (code-char (+ 40 (mod i 80))))))
       (bytes (loop for i below 60 collect (make-array (* 7 i) :element-type '(unsigned-byte 8) :initial-element i))))
  (flet ((check (ok) (unless ok (incf bad))))
    (loop for k in keys for i from 0 do (setf (gethash k h) i))
    (dotimes (r 6)
      (let ((s (intern (format nil "GIF-~D" r)))) (setf (symbol-value s) (list r s)))
      (eval (list 'defun (intern (format nil "GIF-F~D" r)) '(x) (list '+ 'x r)))
      (churn 400)
      (collect (oddp r))
      (loop for k in keys for i from 0 do (check (eql (gethash k h) i)))
      (loop for s in strings for i from 0
            do (check (and (= (length s) (+ 1 i)) (every (lambda (c) (eql (char-code c) (+ 40 (mod i 80)))) s))))
      (loop for b in bytes for i from 0 do (check (and (= (length b) (* 7 i)) (every (lambda (x) (eql x i)) b))))
      (dotimes (q (1+ r))
        (let ((s (intern (format nil "GIF-~D" q))))
          (check (equal (symbol-value s) (list q s)))
          (check (eql (funcall (intern (format nil "GIF-F~D" q)) 10) (+ 10 q)))))
      (check (equal (handler-case (error "e~D" r) (error (c) (collect t) (princ-to-string c))) (format nil "e~D" r))))
    ;; a request is honoured even when the free run in hand is exactly used up
    (let ((g (modus-int::%gc-count)))
      (dotimes (i 100) (let ((z nil)) (dotimes (k (mod (* i 37) 64)) (push k z)) (collect nil)))
      (check (>= (- (modus-int::%gc-count) g) 100))))
  (format t "~&GC-IN-FLIGHT ~A ~D bad, ~D collections~A~%" (if (= bad 0) "PASS" "FAIL") bad
          (- (modus-int::%gc-count) g0) (if *slides* ", sliding" ""))
  (finish-output)
  #+modus (sb-ext:exit :code (if (zerop bad) 0 1) :abort t))
