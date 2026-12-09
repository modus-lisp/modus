;;;; test/pea-sign.lisp -- lib/pea.lisp's trust: a compiled layer is used only from
;;;; a pea signed (nostr style: a NIP-01 event, BIP-340) by a trusted key, or vouched
;;;; for.  Needs secp256k1-fast (and natrium): PEA_SIGN_DIRS names the directories
;;;; ASDF finds them in, colon-separated.
;;;; Run: PEA_SIGN_DIRS=... ./modus --load test/pea-sign.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *here* (make-pathname :name nil :type nil :defaults *load-truename*))
(load (merge-pathnames "../lib/pea.lisp" *here*))
(require "asdf")
(let ((dirs (%pea-getenv "PEA_SIGN_DIRS")) (start 0))
  (loop (let ((c (position #\: dirs :start start)))
          (push (%pea-dirstring (subseq dirs start c)) (symbol-value (find-symbol "*CENTRAL-REGISTRY*" "ASDF")))
          (if c (setq start (+ c 1)) (return)))))
(find-package "SB-THREAD")   ; its surface installs on first use: natrium makes a mutex as it loads
(funcall (find-symbol "LOAD-SYSTEM" "ASDF") "secp256k1-fast")
;; these keys are no secrets: no fixed memory for them (a hosted i386 image has no secret arena)
(setf (symbol-value (find-symbol "*ALLOW-UNFIXED*" "GOSSAMER")) t)

(pea-define-format "tt" :load (lambda (&rest r) (declare (ignore r)) t))
(defun octs (s) (%pea-octets-of-string s))
(defun make-test-pea (name)
  (pea-build :name name :systems nil
             :layers (list (cons '(:kind :source) (list (cons "src/x.lisp" (octs "(+ 1 2)"))))
                           (cons '(:kind :bytecode :format "tt" :root "tt/") (list (cons "src/x.lisp" (octs "3")))))))
(defun key (start) (let ((v (make-array 32 :element-type '(unsigned-byte 8)))) (dotimes (i 32 v) (setf (aref v i) (+ start i)))))
(defun layers (octets) (length (pea-usable-layers (pea-from-octets octets))))
(defun reset () (setq *pea-trust* :signed *pea-trusted-keys* nil *pea-vouched* nil *pea-trusted-cache* nil))

(let* ((p (make-test-pea "signed-one"))
       (k1 (key 1)) (k2 (key 100))
       (pub1 (%pea-hex (funcall (%pea-schnorr "PUBKEY-XONLY") k1)))
       (pub2 (%pea-hex (funcall (%pea-schnorr "PUBKEY-XONLY") k2)))
       (s1 (pea-sign p k1 :created-at 1765000000)))
  (reset)
  (check "unsigned, untrusted: no compiled layer" (= 0 (layers p)))
  (setq *pea-trust* :any)
  (check "*pea-trust* :any: the layer" (= 1 (layers p)))
  (reset) (pea-vouch (pea-id (pea-from-octets p)))
  (check "vouched for: the layer" (= 1 (layers p)))
  (reset)
  (check "signing leaves the :id" (equal (pea-id (pea-from-octets s1)) (pea-id (pea-from-octets p))))
  (check "the signer is its key" (equal (pea-signers (pea-from-octets s1)) (list pub1)))
  (check "signed, key not trusted: no layer" (= 0 (layers s1)))
  (pea-trust-key pub2)
  (check "signed, another key trusted: no layer" (= 0 (layers s1)))
  (pea-trust-key pub1) (setq *pea-trusted-cache* nil)
  (check "signed by a trusted key: the layer" (= 1 (layers s1)))
  (let* ((ev (cdr (%pea-json-read (%pea-string-of-octets (pea-entry (pea-from-octets s1) (concatenate 'string "sig/" pub1)))))))
    (check "the event is NIP-01's: id = sha256 of [0,pubkey,created_at,kind,tags,content]"
           (equal (%pea-getf ev "id")
                  (%pea-hex (pea-sha256 (octs (format nil "[0,\"~a\",1765000000,7473,[[\"pea\",\"signed-one\"],[\"x\",\"~a\"]],\"\"]"
                                                      pub1 (pea-id (pea-from-octets p)))))))))
  ;; a signature altered, or one of another pea moved over: not a signer
  (flet ((with-sig (octets sigtext)
           (let ((pe (pea-from-octets octets)) (nm (concatenate 'string "sig/" pub1)))
             (pea-encode (cons (cons nm (octs sigtext)) (remove nm (pea-entries pe) :key #'car :test #'string=))))))
    (let* ((text (%pea-string-of-octets (pea-entry (pea-from-octets s1) (concatenate 'string "sig/" pub1))))
           (at (+ (search "\"sig\":\"" text) 7))
           (bad (copy-seq text)))
      (setf (char bad at) (if (char= (char bad at) #\0) #\1 #\0))
      (setq *pea-trusted-cache* nil)
      (check "a changed signature: no signer, no layer"
             (and (null (pea-signers (pea-from-octets (with-sig p bad)))) (= 0 (layers (with-sig p bad))))))
    (let* ((other (pea-sign (make-test-pea "another") k1 :created-at 1765000000))
           (moved (%pea-string-of-octets (pea-entry (pea-from-octets other) (concatenate 'string "sig/" pub1)))))
      (setq *pea-trusted-cache* nil)
      (check "another pea's signature: no signer" (null (pea-signers (pea-from-octets (with-sig p moved))))))))

;;; a pod vouched for by its SHA-256
(reset)
(let* ((pod (pod-build :name "v" :members (list (make-test-pea "member")))))
  (check "a pod whose octets are not the vouched ones is refused"
         (null (ignore-errors (pod-install-in-memory pod :sha256 (%pea-hex (pea-sha256 (octs "other"))))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
