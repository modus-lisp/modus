;;;; snp-stage0-build.lisp WHAT HASH OUT -- run by scripts/snp-stage0.sh in an SBCL with the
;;;; MVM system loaded.  WHAT is `rom' (the firmware for the blob whose SHA-256 is HASH, 64 hex
;;;; digits), `payload' (the test payload), `builder' (the attested builder's entry shim,
;;;; scripts/snp-stage0-builder.lisp) or `battery' (test/snp/asm-host.lisp).  Writes OUT,
;;;; OUT.s (the same program as GNU-as source, which snp-stage0.sh assembles with GNU as and
;;;; llvm-mc and compares) and OUT.lst (a listing).
(let ((here (make-pathname :name nil :type nil :defaults *load-truename*)))
  (load (merge-pathnames "snp-stage0-forms.lisp" here))
  (load (merge-pathnames "snp-stage0.lisp" here))
  (load (merge-pathnames "snp-stage0-payload.lisp" here))
  (load (merge-pathnames "../test/snp/asm-host.lisp" here))
  (load (merge-pathnames "snp-stage0-builder.lisp" here)))
(destructuring-bind (what hash out) (last sb-ext:*posix-argv* 3)
  (multiple-value-bind (bytes gas lst)
      (cond ((string= what "rom")
             (snp-stage0-forms:assemble
              (apply #'snp-stage0:program
                     (loop for i below 64 by 2 collect (parse-integer hash :start i :end (+ i 2) :radix 16))
                     ;; test builds only (test/snp/stage0-boot.sh)
                     (append
                      (let ((m (sb-ext:posix-getenv "SNP_STAGE0_TEST_STATUS_MSR")))
                        (and m (list :status-msr (parse-integer m :radix 16))))
                      (and (sb-ext:posix-getenv "SNP_STAGE0_TEST_SIMULATE_SNP") (list :simulate-snp t))))
              #xFFFF0000))
            ((string= what "builder")         ; SNP_STAGE0_LAYOUT, SNP_STAGE0_KSIZE (snp-stage0.sh)
             (let ((layout (with-open-file (i (sb-ext:posix-getenv "SNP_STAGE0_LAYOUT")) (read i)))
                   (ksize (parse-integer (sb-ext:posix-getenv "SNP_STAGE0_KSIZE"))))
               (multiple-value-bind (bytes gas lst)
                   (snp-stage0-forms:assemble (snp-stage0-builder:program layout ksize) #x1000000)
                 (when (> (length bytes) #x10000)
                   (error "the builder's entry shim is ~D bytes: more than its #x10000 pad" (length bytes)))
                 (flet ((at (n) (gethash n snp-stage0-forms::*new-labels*)))
                   (when (> (- (at "RESIDENT-END") (at "RESIDENT-START")) 4096)
                     (error "the builder's resident block is more than its page")))
                 (values bytes gas lst))))
            ((string= what "payload")
             (snp-stage0-forms:assemble (snp-stage0-payload:program) #x1000000))
            (t (snp-stage0-forms:assemble (asm-host-test:program) 0)))
    (with-open-file (s out :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
      (write-sequence bytes s))
    (with-open-file (s (format nil "~A.s" out) :direction :output :if-exists :supersede)
      (write-string gas s))
    (with-open-file (s (format nil "~A.lst" out) :direction :output :if-exists :supersede)
      (write-string lst s))))
