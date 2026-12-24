;;;; hosted-storage.lisp -- fsync, fdatasync, ftruncate and BLOCK-OPEN must be those calls.
;;;;
;;;; Run: ./modus --script test/hosted-storage.lisp   (every hosted port)
;;;;
;;;; net/hosted-storage.lisp issued x86-64's numbers everywhere.  On AArch64 ftruncate was tee,
;;;; which answers 0 for a zero length: SB-POSIX:FTRUNCATE "worked" and the file kept its size.
;;;; BLOCK-OPEN was io_cancel (AArch64) or fork (i386).
;;;;
;;;; A descriptor that is not open must be EBADF (-9) from all three: the calls those numbers
;;;; really named answered something else.

(defun size-of (path) (with-open-file (i path) (file-length i)))

(let ((path "hosted-storage-test.tmp") (bad 0))
  (flet ((check (what got want)
           (unless (equal got want)
             (incf bad)
             (format t "~&hosted-storage: ~A: got ~S, want ~S~%" what got want))))
    (with-open-file (o path :direction :output :if-exists :supersede)
      (write-string "0123456789" o))
    (let ((fd (modus-int::block-open path)))
      (check "block-open gives a descriptor" (and (integerp fd) (> fd 2)) t)
      (check "ftruncate" (modus-int::%sys-ftruncate fd 4) 0)
      (check "the size after it" (size-of path) 4)
      (check "fsync" (modus-int::%sys-fsync fd) 0)
      (check "fdatasync" (modus-int::%sys-fdatasync fd) 0)
      (modus-int::block-close fd))
    (check "fsync, bad descriptor" (modus-int::%sys-fsync 999) -9)
    (check "fdatasync, bad descriptor" (modus-int::%sys-fdatasync 999) -9)
    (check "ftruncate, bad descriptor" (modus-int::%sys-ftruncate 999 0) -9)
    (check "the block round trip" (modus-int::block-store-selftest path) '(4096 12288))
    (delete-file path))
  (if (zerop bad)
      (format t "~&hosted-storage: PASS~%")
      (error "hosted-storage: ~D wrong" bad)))
