;;;; riscv64-syscalls.lisp -- the shared runtime's syscall numbers, on hosted riscv64
;;;;
;;;; The shared runtime (net/, and a few places in mvm/) writes x86-64 syscall numbers.  The
;;;; AArch64 back end translates them in its syscall traps; RISC-V has the same generic numbers
;;;; as AArch64, but its traps pass a number through, because build-riscv64-cli.lisp's overrides
;;;; are written in the generic numbers.  So the numbers are changed in the source TEXT, as the
;;;; build reads it: untranslated, a socket call was another system call altogether (x86-64's
;;;; socket, 41, is pivot_root).  The table is translate-aarch64's own.

(in-package :cl-user)

(defparameter *rv64-syscall-operators*
  '("syscall3" "syscall6" "%gc-safe-syscall6" "%gc-safe-block-3" "%gc-safe-block-6"))

(defparameter *rv64-no-generic-call* '(2 4 6 7 21 82 83 84 87 88 89 90 158 201 318)
  "x86-64 calls with no generic form of the same shape.  Every function that makes one is
   replaced on this target (an *AT form, or an arm the layout drops); were one reached, it is
   ENOSYS and not whatever has that number here.")

(defun %rv64-syscall-number (n generic-file)
  "N as RISC-V Linux numbers it.  GENERIC-FILE: an AArch64 file, where a number the table does
   not translate is a generic one already."
  (let* ((table (symbol-value (find-symbol "*AARCH64-LINUX-SYSCALL-REMAP*" :modus.mvm)))
         (e (assoc n table)))
    (cond (e (cdr e))
          ((or generic-file (= n 222)) n)
          ((member n *rv64-no-generic-call*) 65535)
          (t nil))))

(defun %rv64-syscall-text (text path)
  "TEXT with the literal syscall numbers of its calls translated (see the header)."
  (let* ((name (file-namestring path)) (dir (car (last (pathname-directory path))))
         (generic (or (search "-a64" name) (search "riscv" name))))
    (if (or (not (or (equal dir "net") (equal dir "mvm") (equal dir "lib")))
            ;; other back ends, and their tiers: not in this image, or never reached
            (search "translate-" name) (search "jit-" name) (search "compiler" name)
            (search "-i386" name) (search "-darwin" name))
        text
        (with-output-to-string (out)
          (let ((pos 0))
            (loop
              (let ((open (position #\( text :start pos)))
                (unless open (write-string text out :start pos) (return))
                (write-string text out :start pos :end (1+ open))
                (setq pos (1+ open))
                (let ((op (find-if (lambda (o)
                                     (let ((e (+ pos (length o))))
                                       (and (< e (length text)) (string= o text :start2 pos :end2 e)
                                            (char= (char text e) #\Space))))
                                   *rv64-syscall-operators*)))
                  (when op
                    (let* ((s (+ pos (length op) 1))
                           (e (or (position-if-not #'digit-char-p text :start s) (length text))))
                      (when (> e s)
                        (let* ((n (parse-integer text :start s :end e))
                               (new (%rv64-syscall-number n generic)))
                          (unless new
                            (error "~A: syscall ~D has no riscv64 number: add it to translate-aarch64's ~
                                    *AARCH64-LINUX-SYSCALL-REMAP* or to *RV64-NO-GENERIC-CALL*" name n))
                          (format out "~A ~D" op new)
                          (setq pos e)))))))))))))

(setq *source-text-filter* '%rv64-syscall-text)
