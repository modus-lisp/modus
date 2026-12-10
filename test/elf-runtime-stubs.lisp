;;;; test/elf-runtime-stubs.lisp — a hosted x86-64 image's ELF symbols name the
;;;; runtime's stubs (%RUNTIME-STUBS) instead of folding them into the last
;;;; function's size, so a profile can tell them apart.  Reads /proc/self/exe.
;;;; Skipped (ALL PASS) when not run by a modus image.
;;;; Run: ./modus --load test/elf-runtime-stubs.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun ers-bytes ()
  (with-open-file (s "/proc/self/exe" :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence v s) v)))
(defun ers-u (v off n) (let ((x 0)) (dotimes (i n x) (setq x (logior x (ash (aref v (+ off i)) (* 8 i)))))))
(defun ers-cstr (v off) (let ((e (position 0 v :start off))) (map 'string #'code-char (subseq v off e))))

(defun ers-symbols (v)
  "(NAME VALUE SIZE) of every symbol in .symtab, in table order."
  (let* ((shoff (ers-u v #x28 8)) (shentsize (ers-u v #x3A 2)) (shnum (ers-u v #x3C 2))
         (symtab nil) (strtab nil))
    (dotimes (i shnum)
      (let* ((h (+ shoff (* i shentsize))) (type (ers-u v (+ h 4) 4)))
        (cond ((= type 2) (setq symtab (list (ers-u v (+ h 24) 8) (ers-u v (+ h 32) 8) (ers-u v (+ h 40) 4))))
              ((and (= type 3) symtab (= i (third symtab))) (setq strtab (ers-u v (+ h 24) 8))))))
    ;; the strtab is the section symtab's sh_link names; find it if it came first
    (unless strtab
      (dotimes (i shnum)
        (let ((h (+ shoff (* i shentsize))))
          (when (= i (third symtab)) (setq strtab (ers-u v (+ h 24) 8))))))
    (loop for off from (+ (first symtab) 24) below (+ (first symtab) (second symtab)) by 24
          collect (list (ers-cstr v (+ strtab (ers-u v off 4))) (ers-u v (+ off 8) 8) (ers-u v (+ off 16) 8)))))

(if (not (find-package "MODUS-INT"))
    (format t "~&  skip  not a modus image~%")
    (let* ((syms (ers-symbols (ers-bytes)))
           (stubs (find "%RUNTIME-STUBS" syms :key #'first :test #'string=))
           (sorted (sort (copy-list syms) #'< :key #'second))
           (pos (position "%RUNTIME-STUBS" sorted :key #'first :test #'string=)))
      (check "the image has thousands of function symbols" (> (length syms) 1000))
      (check "%RUNTIME-STUBS is one of them, with a size" (and stubs (plusp (third stubs))))
      (check "it is the highest-addressed symbol"
             (and pos (= pos (1- (length sorted)))))
      (check "the function before it ends where it begins"
             (and pos (plusp pos)
                  (let ((prev (nth (1- pos) sorted)))
                    (= (+ (second prev) (third prev)) (second stubs)))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
