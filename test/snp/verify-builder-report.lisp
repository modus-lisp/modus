;;;; verify-builder-report.lisp -- the attested builder's report, checked with cl-sev-snp.
;;;;
;;;;   sbcl --script test/snp/verify-builder-report.lisp REPORT.bin MANIFEST.txt VCEK.pem CHAIN.pem \
;;;;        MEASUREMENT-HEX HOST-DATA-HEX CHIP-ID-HEX MIN-TCB-HEX
;;;;
;;;; cl-sev-snp (CL_SEV_SNP, default /home/claude/cl-sev-snp; its dependencies cram, json-simple
;;;; and natrium beside it, or CL_SEV_SNP_DEPS) checks the chain ARK -> ASK -> VCEK (RSASSA-PSS),
;;;; the report's ECDSA P-384 signature, the certificates' validity, chip_id and the TCB against
;;;; the VCEK's extensions, debug off and VMPL 0.  This file adds what is particular to the
;;;; builder, from the report's bytes:
;;;;   MEASUREMENT == the builder's (one measurement for every release)
;;;;   HOST_DATA   == H, the SHA-256 of the release archive, and not zero
;;;;   REPORT_DATA == SHA-512(MANIFEST)
;;;;   chip_id     == CHIP-ID
;;;;   no migration agent, and a MEASUREMENT scripts/release-pins.txt does not revoke
;;;;   reported_tcb and launch_tcb >= MIN-TCB in each component (bytes 0, 1, 6, 7 of the little-endian u64)
;;;; Exit 0 and "VERDICT PASS" only when every check holds.  test/snp/verify-report.py makes the
;;;; same checks independently (Python's cryptography); scripts/stage0-attested-build.sh runs both.
(require :asdf)
(let* ((root (or (sb-ext:posix-getenv "CL_SEV_SNP") "/home/claude/cl-sev-snp/"))
       (deps (or (sb-ext:posix-getenv "CL_SEV_SNP_DEPS") "/home/claude/")))
  (dolist (d (list root (concatenate 'string deps "cram/") (concatenate 'string deps "json-simple/")
                   (concatenate 'string deps "natrium/")))
    (push (pathname (if (char= (char d (1- (length d))) #\/) d (concatenate 'string d "/")))
          asdf:*central-registry*)))
(let ((*standard-output* (make-broadcast-stream)) (*error-output* (make-broadcast-stream)))
  (asdf:load-system :cl-sev-snp))

(defun octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length s) :element-type '(unsigned-byte 8)))) (read-sequence v s) v)))
(defun unhex (s)
  (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v) (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))
(defun hex (v) (format nil "~(~{~2,'0x~}~)" (coerce v 'list)))

(destructuring-bind (report-path manifest-path vcek-path chain-path meas host-data chip min-tcb)
    (cdr sb-ext:*posix-argv*)
  (let* ((raw (octets report-path))
         (report (cl-sev-snp:parse-snp-report raw))
         (ders (cl-sev-snp:pem-to-der-list
                (with-open-file (s chain-path) (let ((x (make-string (file-length s)))) (subseq x 0 (read-sequence x s))))))
         (vcek (let ((d (cl-sev-snp:pem-to-der-list
                         (with-open-file (s vcek-path) (let ((x (make-string (file-length s)))) (subseq x 0 (read-sequence x s)))))))
                 (first d)))
         (ok t))
    (flet ((check (what pass &optional detail)
             (format t "~A: ~:[NO~;yes~]~@[  (~A)~]~%" what pass detail)
             (unless pass (setq ok nil))))
      (multiple-value-bind (good failures)
          (cl-sev-snp:verify-snp-report report (second ders) (first ders) vcek)
        (check "cl-sev-snp: chain ARK->ASK->VCEK, signature, validity, chip_id/TCB == VCEK, debug off, VMPL 0"
               good (and failures (format nil "~{~A~^; ~}" failures))))
      (check "the root is the pinned ARK (scripts/release-pins.txt)"
             (with-open-file (s (merge-pathnames "../../scripts/release-pins.txt" *load-truename*))
               (let ((got (hex (natrium:sha256 (second ders)))))
                 (loop for l = (read-line s nil) while l
                       thereis (and (eql 0 (search "ark " l))
                                    (string= got (subseq l (1+ (position #\Space l :from-end t)))))))))
      (check "measurement == the builder's" (equalp (subseq raw #x90 #xC0) (unhex meas)) (hex (subseq raw #x90 #xC0)))
      (let ((hd (subseq raw #xC0 #xE0)))
        (check "host_data == H (SHA-256 of the release archive), not zero"
               (and (equalp hd (unhex host-data)) (notevery #'zerop hd)) (hex hd)))
      (check "report_data == SHA-512(manifest)"
             (equalp (subseq raw #x50 #x90) (cl-sev-snp:sha512 (octets manifest-path))))
      (check "chip_id == CHIP_ID" (equalp (subseq raw #x1A0 #x1E0) (unhex chip)))
      (check "policy debug off" (not (cl-sev-snp:snp-report-debug-p report)))
      (check "no migration agent (policy MIGRATE_MA off, REPORT_ID_MA all ones)"
             (and (not (logbitp 2 (aref raw 10))) (every (lambda (b) (= b #xFF)) (subseq raw #x160 #x180))))
      (check "measurement not revoked (scripts/release-pins.txt)"
             (with-open-file (s (merge-pathnames "../../scripts/release-pins.txt" *load-truename*))
               (loop with want = (concatenate 'string "revoked " (hex (subseq raw #x90 #xC0)) " ")
                     for l = (read-line s nil) while l never (eql 0 (search want l)))))
      (check "vmpl 0" (zerop (cl-sev-snp::snp-report-vmpl report)))
      (let ((mt (unhex (format nil "~16,'0x" (parse-integer min-tcb :radix 16)))))
        ;; MIN-TCB is the u64 as hex; its little-endian byte K is (reverse mt)[K]
        (setq mt (reverse mt))
        (check (format nil "reported_tcb >= ~A" min-tcb)
               (every (lambda (k) (>= (aref raw (+ #x180 k)) (aref mt k))) '(0 1 6 7))
               (hex (subseq raw #x180 #x188)))
        (check (format nil "launch_tcb >= ~A" min-tcb)
               (every (lambda (k) (>= (aref raw (+ #x1F0 k)) (aref mt k))) '(0 1 6 7))
               (hex (subseq raw #x1F0 #x1F8))))
      (format t "VERDICT ~:[FAIL~;PASS~]~%" ok)
      (sb-ext:exit :code (if ok 0 1)))))
