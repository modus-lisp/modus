;;;; ppcmac-settings.lisp -- a PowerPC Mac's tab of the Settings window (vessel src/desk-settings.lisp), and the
;;;; thread that does what is slow there.

(in-package :cl-user)

(defun %mac-processor ()
  "The processor as the firmware's device tree names it, and its speed."
  (let ((n (find "cpu" (dt-all) :key (lambda (n) (dt-string n "device_type")) :test #'equal)))
    (when n
      (let* ((name (or (dt-string n "name") "PowerPC")) (comma (position #\, name)) (hz (first (dt-words n "clock-frequency"))))
        (format nil "~A~@[, ~D MHz~]" (if comma (concatenate 'string (subseq name 0 comma) " " (subseq name (+ comma 1))) name)
                (and hz (round hz 1000000)))))))

(defun %mac-memory-mb ()
  "The memory in the machine's slots, megabytes, or NIL."
  (let ((n (find "memory" (dt-all) :key (lambda (n) (dt-string n "device_type")) :test #'equal)))
    (when n (loop for (nil size) on (dt-words n "reg") by #'cddr sum (ash (or size 0) -20)))))

(defvar *mac-facts* nil "The tab's lines that do not change, ((LABEL . VALUE) ...).")
(defun %mac-facts ()
  (or *mac-facts*
      (setq *mac-facts*
            (let ((disk (first *mac-volume-disk*)))
              (remove nil
                      (list (cons "Model" (or (ignore-errors (dt-string (dt) "model")) "a PowerPC Mac"))
                            (cons "Processor" (or (ignore-errors (%mac-processor)) "PowerPC"))
                            (cons "Screen" (format nil "~D x ~D, ~D bits~:[~;, windows moved by the graphics chip~]"
                                                   *screen-w* *screen-h* *screen-depth* *desk-accel*))
                            (and disk (cons "Disk" (format nil "~A, ~D GB" (string-trim " " (ata-model disk))
                                                           (floor (ata-sectors disk) 1953125))))))))))

(defun %mac-panel (y)
  (loop for (label . value) in (%mac-facts) do (setq y (%t4s-row y label value)))
  (let ((heat (ignore-errors (mac-heat-line)))) (when heat (setq y (%t4s-row y "Running at" heat))))
  (multiple-value-bind (used size) (%act-heap-mb)
    (let ((mb (ignore-errors (%mac-memory-mb))))
      (setq y (%t4s-row y "Memory" (format nil "~@[~D MB; ~]the heap has ~D of ~D MB in use" mb (or used 0) (or size 0))))))
  (setq y (%t4s-row y "Files" (t4-data-status)))
  (incf y 10)
  (%t4s-row y "System" (cond ((null *lv-channel*) "made by hand: it takes no releases")
                             (t (multiple-value-bind (slot trial) (ignore-errors (pc-slot-running))
                                  (format nil "~A, build ~D~@[, in place ~A~]~:[~;, on trial~]" *lv-channel* *lv-build* slot trial)))))
  (when *lv-channel*
    (%t4s-row (+ y 20) "Updates" (if (plusp (length *lv-note*)) *lv-note* "nothing new") :color +t4s-dim+)
    (%t4s-button 112 (+ y 46) 90 24 "Look now" (lambda () (setq *lv-ask* t) "looking"))))

(setq *t4s-tabs* (list (list :mac "This Mac" 84 '%mac-panel t)))

;;; ---- what is slow ----------------------------------------------------------------------------------
;;; A name looked up, a file server asked: on the gateway's thread (ppcmac-gateway.lisp), between two of its passes, so
;;; that neither the desk waits nor the gateway's settings change under it.
(defvar *mac-aside* '() "Functions to call there, the oldest first.")
(defvar *mac-aside-lock* (sb-thread:make-mutex :name "settings"))
(defun mac-aside (f)
  (sb-thread:with-mutex (*mac-aside-lock*) (setq *mac-aside* (append *mac-aside* (list f)))))
(defun mac-aside-run ()
  (loop (let ((f (sb-thread:with-mutex (*mac-aside-lock*) (pop *mac-aside*))))
          (unless f (return))
          (funcall f))))
(setq *t4s-aside* 'mac-aside)
