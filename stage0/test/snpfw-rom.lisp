;;;; snpfw-rom.lisp SNPFW-DIR SNPFW.rom -- fwl.lisp against snpfw's proved compiler, on
;;;; snpfw's own program: compile its seven units, put together as lean/Snpfw/Linked.lean does, and
;;;; compare with the start of the ROM Lean wrote (rom/build.sh), byte for byte.
(load (merge-pathnames "../fwl.lisp" *load-truename*))
(in-package #:fwl)
(destructuring-bind (dir rom) (last sb-ext:*posix-argv* 2)
  (flet ((text (path) (with-open-file (i path) (let ((s (make-string (file-length i)))) (subseq s 0 (read-sequence s i)))))
         (hex (s) (loop for p = (search "0x" s) then (search "0x" s :start2 (+ p 2)) while p
                        collect (parse-integer s :start (+ p 2) :radix 16 :junk-allowed t))))
    (let* ((procs '())
           (enc (text (concatenate 'string dir "/lean/Snpfw/Fwl/Encode.lean")))
           (gen (text (concatenate 'string dir "/lean/Snpfw/Gen/Handlers.lean")))
           (fail (let ((a (search "def failRoutine" enc))) (hex (subseq enc a (search "]" enc :start2 a)))))
           (*stack-top* #x80000))
      (dolist (u '("fwcfg" "sha256" "validate" "hashes" "linux" "boot" "rom"))
        (dolist (p (unit-procs (load-unit (format nil "~A/src/~A.fw" dir u))))
          (unless (find (proc-name p) procs :key #'proc-name) (setf procs (append procs (list p))))))
      (flet ((label (n) (+ #xFFFFF400 (first (hex (subseq gen (search (format nil "def ~A : Nat" n) gen)))))))
        (multiple-value-bind (code starts) (program-code (make-unit :procs procs) 'rom-main)
          (let ((bytes (image code starts
                              `(("fw_prim_io_out" #x48 #x89 #xD0 #x89 #xF2 #x48 #x83 #xFF 1 #x0F #x84 12 0 0 0 #x48 #x83 #xFF 2
                                 #x0F #x84 4 0 0 0 #xEF #xC3 #xEE #xC3 #x66 #xEF #xC3)
                                ("fw_prim_io_in" #x89 #xF2 #x31 #xC0 #x48 #x83 #xFF 1 #x0F #x84 12 0 0 0 #x48 #x83 #xFF 2
                                 #x0F #x84 4 0 0 0 #xED #xC3 #xEC #xC3 #x66 #xED #xC3)
                                ("fw_prim_load8" #x48 #x0F #xB6 7 #xC3) ("fw_prim_load64" #x48 #x8B 7 #xC3)
                                ("fw_prim_store8" #x40 #x88 #x37 #xC3) ("fw_prim_store64" #x48 #x89 #x37 #xC3)
                                ("fw_prim_handover" #xFA #xFF #xE7) ("fw_prim_fail" ,@fail))
                              #xFFFF0000
                              (loop for n in '("fw_prim_vmgexit_msr" "fw_prim_pvalidate") collect (cons n (label n)))))
                (lean (with-open-file (i rom :element-type '(unsigned-byte 8))
                        (let ((v (make-array (file-length i) :element-type '(unsigned-byte 8)))) (read-sequence v i) v))))
            (let ((bad (loop for b in bytes for k from 0 unless (= b (aref lean k)) return k)))
              (format t "~A: ~D instructions, ~D bytes, ~:[identical to Lean's~;different from Lean's at ~X~]~%"
                      (if bad "FAIL" "PASS") (length code) (length bytes) bad bad)
              (sb-ext:exit :code (if bad 1 0)))))))))
