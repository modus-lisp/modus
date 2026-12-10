;;;; test/setjmp-resume.lisp -- the x64 SETJMP resumes exactly at its own end.
;;;;   sbcl --script test/setjmp-resume.lisp
;;;;
;;;; TRAP #x0510 (translate-x64) records its resume IP with `lea rax, [rip+N]',
;;;; N hand-counted over the bytes between that LEA and the end of the trap
;;;; block, where the landing pops back the R11, R10 and RCX it saved.  The
;;;; Linux arm counted the FS override the per-thread window puts on
;;;; `mov [rcx+16], rax'; the bare arm was a fixed 26.  Bare images with the
;;;; window (a MODUS_X64_THREADS build's AOT code, and every bare desk's
;;;; runtime JIT, whose co-init turns the window on) resumed one byte early,
;;;; inside the movabs: `00 41 5B' is a stray byte store that swallows POP R11,
;;;; so the stack came back a word off.  Measured on the T420 desk:
;;;; (list a (catch 'x (throw 'x 7))) => (#<FUNCTION> 7), and webrtc-data's
;;;; PARSE-SDP failed with `unknown keyword argument "application"' because an
;;;; IGNORE-ERRORS that caught sat inside MAKE-SDP-MEDIA's arguments.
;;;;
;;;; This emits the trap in all four modes and follows the LEA: it must land on
;;;; POP R11 (41 5B), followed by POP R10 and POP RCX.
(load (merge-pathnames "../lib/load-mvm.lisp" *load-truename*))
(in-package :modus.mvm.x64)

(defvar *fails* 0)

(defun setjmp-bytes (linux window)
  (let* ((*x64-linux-mode* linux)
         (*x64-tls-window* window)
         (buf (modus.asm::make-code-buffer
               :bytes (make-array 4096 :element-type '(unsigned-byte 8))))
         (state (make-translate-state :buf buf :handler-push-label (make-label))))
    (translate-instruction state modus.mvm::+op-trap+ (list #x0510) 0)
    (subseq (modus.asm::code-buffer-bytes buf) 0 (modus.asm::code-buffer-position buf))))

(defun resume-target (bytes)
  "The address the setjmp's LEA RAX,[RIP+disp32] names, or NIL."
  (loop for i from 0 below (- (length bytes) 7)
        when (and (= (aref bytes i) #x48) (= (aref bytes (+ i 1)) #x8D)
                  (= (aref bytes (+ i 2)) #x05))
          do (let ((d (logior (aref bytes (+ i 3)) (ash (aref bytes (+ i 4)) 8)
                              (ash (aref bytes (+ i 5)) 16) (ash (aref bytes (+ i 6)) 24))))
               (return (+ i 7 (if (>= d #x80000000) (- d #x100000000) d))))))

(dolist (mode '((t nil) (t t) (nil nil) (nil t)))
  (destructuring-bind (linux window) mode
    (let* ((b (setjmp-bytes linux window))
           (at (resume-target b))
           (ok (and at (<= (+ at 4) (length b))
                    (= (aref b at) #x41) (= (aref b (+ at 1)) #x5B)       ; pop r11
                    (= (aref b (+ at 2)) #x41) (= (aref b (+ at 3)) #x5A)  ; pop r10
                    (= (aref b (+ at 4)) #x59))))                          ; pop rcx
      (unless ok (incf *fails*))
      (format t "~:[FAIL~;ok  ~] ~:[bare~;linux~] window ~:[off~;on~]: resume at ~a~@[ (bytes ~{~2,'0X~^ ~})~]~%"
              ok linux window at
              (and (not ok) at (coerce (subseq b (max 0 (1- at)) (min (length b) (+ at 4))) 'list))))))

(format t "~&setjmp-resume: ~:[~d FAILED~;all ok~]~%" (zerop *fails*) *fails*)
(sb-ext:exit :code (if (zerop *fails*) 0 1))
