;;;; snp-asm-build.lisp WHAT OUT -- run by scripts/snp-asm.sh (and ddc-builder.sh) in a Lisp with the MVM
;;;; system loaded.  WHAT is `builder' (the attested builder's entry shim, scripts/snp-stage0-builder.lisp),
;;;; `payload' (stage 0's test payload) or `battery' (test/snp/asm-host.lisp).  Writes OUT, OUT.s (the same
;;;; program as GNU-as source, which snp-asm.sh assembles with GNU as and llvm-mc and compares) and
;;;; OUT.lst (a listing).
(let ((here (make-pathname :name nil :type nil :defaults *load-truename*)))
  (dolist (f '("snp-asm" "snp-gcm-forms" "snp-stage0-payload" "../test/snp/asm-host" "snp-stage0-builder"))
    (load (merge-pathnames (concatenate 'string f ".lisp") here))))
(destructuring-bind (what out) (last sb-ext:*posix-argv* 2)
  (multiple-value-bind (bytes gas lst)
      (cond ((string= what "builder")         ; SNP_STAGE0_LAYOUT, SNP_STAGE0_KSIZE (snp-asm.sh)
             (multiple-value-prog1
                 (snp-asm:assemble (snp-stage0-builder:program
                                    (with-open-file (i (sb-ext:posix-getenv "SNP_STAGE0_LAYOUT")) (read i))
                                    (parse-integer (sb-ext:posix-getenv "SNP_STAGE0_KSIZE")))
                                   #x1000000)
               ;; its blocks each end before the next (ORG says so); the last has a page
               (when (> (- (snp-asm:address 'low-end) (snp-asm:address 'crypto-start)) 4096)
                 (error "the builder's crypto block is more than its page"))
               (when (> (snp-asm:address 'low-end) #x1010000)
                 (error "the builder's entry shim is more than its #x10000 pad"))))
            ((string= what "payload") (snp-asm:assemble (snp-stage0-payload:program) #x1000000))
            ((string= what "battery") (snp-asm:assemble (asm-host-test:program) 0))
            (t (error "snp-asm-build: ~A?" what)))
    (with-open-file (s out :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
      (write-sequence bytes s))
    (with-open-file (s (format nil "~A.s" out) :direction :output :if-exists :supersede)
      (write-string gas s))
    (with-open-file (s (format nil "~A.lst" out) :direction :output :if-exists :supersede)
      (write-string lst s))))
