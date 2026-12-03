;;;; snp-stage0-build.lisp -- sbcl --script scripts/snp-stage0-build.lisp WHAT HASH OUT
;;;; WHAT is `rom' (the firmware, for the blob whose SHA-256 is HASH, 64 hex digits) or `payload'
;;;; (the test payload; HASH ignored).  Writes OUT (the bytes), OUT.s (the same program as GNU-as
;;;; source) and OUT.lst (a listing).  scripts/snp-stage0.sh is the caller that checks OUT.s.
(let ((here (make-pathname :name nil :type nil :defaults *load-truename*)))
  (load (merge-pathnames "x86-forms.lisp" here))
  (load (merge-pathnames "snp-stage0.lisp" here))
  (load (merge-pathnames "snp-stage0-payload.lisp" here)))
(destructuring-bind (what hash out) (rest sb-ext:*posix-argv*)
  (multiple-value-bind (bytes gas lst)
      (if (string= what "rom")
          (x86-forms:assemble
           (apply #'snp-stage0:program
                  (loop for i below 64 by 2 collect (parse-integer hash :start i :end (+ i 2) :radix 16))
                  ;; test builds only (test/snp/stage0-boot.sh): read another MSR as SEV_STATUS
                  (append
                   (let ((m (sb-ext:posix-getenv "SNP_STAGE0_TEST_STATUS_MSR")))
                     (and m (list :status-msr (parse-integer m :radix 16))))
                   (and (sb-ext:posix-getenv "SNP_STAGE0_TEST_SIMULATE_SNP") (list :simulate-snp t))))
           :base #xFFFF0000)
          (x86-forms:assemble (snp-stage0-payload:program) :base #x1000000))
    (x86-forms:write-file-bytes out bytes)
    (with-open-file (s (format nil "~A.s" out) :direction :output :if-exists :supersede)
      (write-string gas s))
    (with-open-file (s (format nil "~A.lst" out) :direction :output :if-exists :supersede)
      (write-string lst s))))
