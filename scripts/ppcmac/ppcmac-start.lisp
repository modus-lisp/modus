;;;; ppcmac-start.lisp -- the boot payload's last entry: the desk (ppcmac-desk.lisp), at every start of the Mac.
;;;; With a serial console (the firmware's was one: boot info +48) it shows one frame and the REPL follows -- (DESK)
;;;; starts it again from there.
;;;; Without one (a PowerBook: its screen was the console) nobody could type at that REPL, so the desk keeps the
;;;; machine.

(in-package :cl-user)

(handler-case
    (cond ((and (= (mem-ref #x07F80000 :u16) #x5050) (= (mac-boot-info 48) 0))
           ;; first, so that the start itself is twice as fast
           (when (fboundp 'mac-speed-start) (ignore-errors (funcall 'mac-speed-start)))
           (ignore-errors (sound-start))
           ;; before the desk, which opens the windows of the last time from it
           (when (fboundp 'mac-data-boot) (ignore-errors (funcall 'mac-data-boot)))
           (desk-net-start)
           (desk))
          (t (desk :once t)))
  (error (c) (modus-int::write-string-serial "glass.wm: ") (princ c) (modus-int::write-char-serial 10)
    (when (fboundp 'mac-desk-died) (funcall 'mac-desk-died c))))
