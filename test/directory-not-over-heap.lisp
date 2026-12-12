;;; DIRECTORY's getdents64 buffer must not be heap.  cl-fileio's default
;;; scratch is a fixed #x1DD00000, inside the i386, 68k, arm32 and ppc32
;;; hosted heaps; a CLI that did not move it had the kernel write dirent
;;; records over live objects.  Fill the heap with a list whose every cell is
;;; known (~80 MB on a 32-bit image, so some of it sits at that address),
;;; list a directory, and check the list.
(defparameter *dnh-dir* "/tmp/modus-dnh/")
(ensure-directories-exist *dnh-dir*)
(dotimes (i 60)
  (with-open-file (o (format nil "~afile-number-~d-with-a-long-name-to-fill-dirents.dat" *dnh-dir* i)
                     :direction :output :if-exists :supersede)
    (write-line "x" o)))
(defun dnh-build (n) (let (l) (dotimes (i n) (push i l)) l))
(defun dnh-bad (l n)
  (handler-case
      (let ((k (- n 1)) (bad 0))
        (dolist (x l) (unless (eql x k) (incf bad)) (decf k))
        (+ bad (abs (+ k 1))))
    (error () 1)))
(defparameter *dnh-n* (* 5 1024 1024))
(defparameter *dnh-l* (dnh-build *dnh-n*))
(defparameter *dnh-bad* 0)
(dotimes (r 4)
  (dotimes (j 3) (directory (concatenate 'string *dnh-dir* "*.dat")))
  (incf *dnh-bad* (dnh-bad *dnh-l* *dnh-n*))
  (when (> *dnh-bad* 0) (return))
  ;; a fresh copy moves the list, so another part of it lands on the scratch
  (setq *dnh-l* (copy-list *dnh-l*)))
(format t "~&directory-not-over-heap: ~a~%" (if (= *dnh-bad* 0) "PASS" "FAIL"))
(sys-exit (if (= *dnh-bad* 0) 0 1))
