;;;; mvm/macho-sign.lisp -- sign an app bundle as codesign does: its resources sealed, its executable's signature
;;;; rewritten with a CodeDirectory that names them, a designated requirement, and -- signed by a developer's
;;;; certificate -- a CMS signature over the CodeDirectory.  What `codesign --force --sign IDENTITY APP` writes, from
;;;; Lisp, with no Apple tool.
;;;;
;;;;   (sign-bundle "Modus.app" :identifier "org.modus-lisp.modus")                     ; ad hoc
;;;;   (sign-bundle "Modus.app" :identifier ... :team "ABCDE12345" :common-name "Apple Development: ..."
;;;;                :chain (list leaf-der intermediate-der root-der) :signer fn)        ; a developer's
;;;;
;;;; SIGNER is a function of octets returning their RSA PKCS#1 v1.5 SHA-256 signature by the leaf's private key: the
;;;; key stays where it is (vessel's darwin-sign.lisp asks Security.framework, so it never leaves the keychain).
;;;; This file is pure: it reads and writes files and hashes them with natrium, and runs on SBCL or modus alike.
;;;;
;;;; THE PARTS (xnu osfmk/kern/cs_blobs.h; Security's codesigning sources for the requirement language):
;;;;   Contents/_CodeSignature/CodeResources  every file under Contents but the executable, Info.plist and the seal
;;;;          itself, by SHA-1 (files) and SHA-1 + SHA-256 (files2), with codesign's default rules
;;;;   the executable's signature, in place of the old one at LC_CODE_SIGNATURE (__LINKEDIT grown or shrunk to it):
;;;;     a SuperBlob of the CodeDirectory (SHA-256 over 4 KB pages; special slots 1 Info.plist, 2 the requirements,
;;;;     3 CodeResources, 5 and 7 the entitlements; the team's ID), the requirements (the designated one: the
;;;;     identifier, Apple's anchor, the leaf's common name, a WWDR intermediate), the entitlements (XML and DER,
;;;;     when given), and the CMS SignedData: detached, the chain's certificates, and as signed attributes the
;;;;     content type, the signing time, the CodeDirectory's digest and Apple's two CDHash attributes
;;;;     (1.2.840.113635.100.9.1, a plist of the truncated hash; .9.2, the hash with its algorithm).
;;;;   Ad hoc: CS_ADHOC, an empty requirement set and an empty CMS blob.

(defpackage #:modus.macho-sign
  (:use #:cl)
  (:export #:sign-bundle #:sign-file #:sign-macho #:certificate-subject #:certificate-validity
           #:profile #:profile-get #:plist-xml #:entitlements-der-blob))

(in-package #:modus.macho-sign)

;;; ---- hashing: natrium's, found at run time ----------------------------------------------------------------------------

(defun %nat (name) (or (find-symbol name "NATRIUM") (error "macho-sign: natrium is not loaded (~a)" name)))

(defun sha256 (octets &optional (start 0) (end (length octets)))
  (let ((st (funcall (%nat "MAKE-SHA256-STATE"))))
    (funcall (%nat "SHA256-UPDATE") st octets :start start :end end)
    (funcall (%nat "SHA256-FINAL-INTO") st (make-array 32 :element-type '(unsigned-byte 8)))))

(defun file-hashes (path)
  "PATH's SHA-1 and SHA-256, read a megabyte at a time."
  (let ((s1 (funcall (%nat "SHA1-INIT"))) (s2 (funcall (%nat "MAKE-SHA256-STATE")))
        (buf (make-array (* 1024 1024) :element-type '(unsigned-byte 8))))
    (with-open-file (in path :element-type '(unsigned-byte 8))
      (loop for n = (read-sequence buf in) while (plusp n)
            do (funcall (%nat "SHA1-UPDATE") s1 buf 0 n)
               (funcall (%nat "SHA256-UPDATE") s2 buf :start 0 :end n)))
    (values (funcall (%nat "SHA1-FINAL") s1)
            (funcall (%nat "SHA256-FINAL-INTO") s2 (make-array 32 :element-type '(unsigned-byte 8))))))

(defun b64 (octets) (funcall (%nat "BASE64-ENCODE") (coerce octets '(simple-array (unsigned-byte 8) (*)))))

;;; ---- octets ----------------------------------------------------------------------------------------------------------

(defun octets (&rest parts)
  "PARTS (octet vectors, lists of them, strings as UTF-8 -- ASCII here) joined."
  (let ((out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (labels ((add (p)
               (etypecase p
                 (null)
                 (cons (mapc #'add p))
                 (string (loop for c across p do (vector-push-extend (char-code c) out)))
                 (vector (loop for b across p do (vector-push-extend b out))))))
      (mapc #'add parts))
    (coerce out '(simple-array (unsigned-byte 8) (*)))))

(defun be (n bytes) (let ((v (make-array bytes :element-type '(unsigned-byte 8))))
                      (dotimes (i bytes v) (setf (aref v i) (ldb (byte 8 (* 8 (- bytes 1 i))) n)))))
(defun get-be (buf at n) (let ((v 0)) (dotimes (i n v) (setf v (logior (ash v 8) (aref buf (+ at i)))))))
(defun get-le (buf at n) (let ((v 0)) (dotimes (i n v) (setf v (logior v (ash (aref buf (+ at i)) (* 8 i)))))))
(defun put-le (buf at n v) (dotimes (i n) (setf (aref buf (+ at i)) (ldb (byte 8 (* 8 i)) v))))
(defun put-be (buf at n v) (dotimes (i n) (setf (aref buf (+ at i)) (ldb (byte 8 (* 8 (- n 1 i))) v))))

(defun read-file (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8)))) (read-sequence b s) b)))

(defun write-file (path bytes)
  (with-open-file (o path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence bytes o))
  path)

;;; ---- DER ----------------------------------------------------------------------------------------------------------------

(defun der-len (n)
  (if (< n 128) (be n 1)
      (let ((k (ceiling (integer-length n) 8))) (octets (be (logior #x80 k) 1) (be n k)))))

(defun tlv (tag &rest content)
  (let ((c (apply #'octets content))) (octets (be tag 1) (der-len (length c)) c)))

(defun seq (&rest parts) (apply #'tlv #x30 parts))

(defun set-of (&rest parts)
  "A DER SET OF: its elements' encodings in order (DER sorts them)."
  (let ((sorted (sort (mapcar #'octets parts)
                      (lambda (a b) (let ((m (mismatch a b)))
                                      (cond ((null m) nil) ((>= m (length a)) t) ((>= m (length b)) nil)
                                            (t (< (aref a m) (aref b m)))))))))
    (apply #'tlv #x31 sorted)))

(defun oid (dotted)
  "The OBJECT IDENTIFIER DOTTED (\"1.2.840.113549.1.7.2\")."
  (let* ((arcs (loop with start = 0 for dot = (position #\. dotted :start start)
                     collect (parse-integer dotted :start start :end dot)
                     while dot do (setf start (1+ dot))))
         (body (cons (+ (* 40 (first arcs)) (second arcs)) (cddr arcs))))
    (tlv #x06 (mapcar (lambda (a)
                        (let ((groups (loop for v = a then (ash v -7) collect (logand v 127) until (< v 128))))
                          (loop for g in (reverse groups) for i from (1- (length groups)) downto 0
                                collect (be (if (plusp i) (logior g 128) g) 1))))
                      body))))

(defun oid-content (dotted) (let ((o (oid dotted))) (subseq o (- (length o) (aref o 1)))))

(defun der-integer (n) (tlv #x02 (let ((k (1+ (floor (integer-length n) 8)))) (be n k))))
(defun octet-string (bytes) (tlv #x04 bytes))
(defun der-null () (octets (be 5 1) (be 0 1)))

(defun utc-time (universal)
  (multiple-value-bind (s mi h d mo y) (decode-universal-time universal 0)
    (tlv #x17 (format nil "~2,'0d~2,'0d~2,'0d~2,'0d~2,'0d~2,'0dZ" (mod y 100) mo d h mi s))))

(defun der-read (buf at)
  "The TLV at AT: (values tag content-start content-end)."
  (let ((tag (aref buf at)) (l (aref buf (1+ at))) (p (+ at 2)))
    (if (< l 128)
        (values tag p (+ p l))
        (let ((n (get-be buf p (logand l 127))))
          (values tag (+ p (logand l 127)) (+ p (logand l 127) n))))))

(defun der-children (buf start end)
  "The TLVs from START below END: (tag tlv-start content-start content-end) each."
  (loop while (< start end)
        collect (multiple-value-bind (tag cs ce) (der-read buf start)
                  (prog1 (list tag start cs ce) (setf start ce)))))

(defun issuer-and-serial (cert)
  "CERT's issuer Name and serial INTEGER, as their DER: what a SignerInfo names the signer by."
  (multiple-value-bind (tag cs ce) (der-read cert 0)
    (declare (ignore tag))
    (let* ((tbs (first (der-children cert cs ce)))
           (fields (der-children cert (third tbs) (fourth tbs)))
           (fields (if (= (first (first fields)) #xA0) (rest fields) fields)))   ; [0] the version, if there
      (values (subseq cert (second (third fields)) (fourth (third fields)))     ; issuer: serial, signature, issuer
              (subseq cert (second (first fields)) (fourth (first fields)))))))

(defun certificate-subject (cert)
  "CERT's subject as an alist of (oid-dotted . text): its common name is \"2.5.4.3\", its organizational unit (a
   developer certificate's team ID) \"2.5.4.11\"."
  (multiple-value-bind (tag cs ce) (der-read cert 0)
    (declare (ignore tag))
    (let* ((tbs (first (der-children cert cs ce)))
           (fields (der-children cert (third tbs) (fourth tbs)))
           (fields (if (= (first (first fields)) #xA0) (rest fields) fields))
           (subject (fifth fields)))                    ; serial, signature, issuer, validity, subject
      (loop for rdn in (der-children cert (third subject) (fourth subject))
            append (loop for atv in (der-children cert (third rdn) (fourth rdn))
                         collect (destructuring-bind (o v) (der-children cert (third atv) (fourth atv))
                                   (cons (oid-dotted cert (third o) (fourth o))
                                         (map 'string #'code-char (subseq cert (third v) (fourth v))))))))))

(defun certificate-validity (cert)
  "CERT's validity: (values not-before not-after), each \"YYYY-MM-DDTHH:MM:SSZ\" (so STRING< orders them), from its
   UTCTime (a two-digit year, 1950-2049) or GeneralizedTime."
  (multiple-value-bind (tag cs ce) (der-read cert 0)
    (declare (ignore tag))
    (let* ((tbs (first (der-children cert cs ce)))
           (fields (der-children cert (third tbs) (fourth tbs)))
           (fields (if (= (first (first fields)) #xA0) (rest fields) fields))
           (validity (fourth fields)))                   ; serial, signature, issuer, validity
      (flet ((iso (time)
               (let* ((s (map 'string #'code-char (subseq cert (third time) (fourth time))))
                      (s (if (= (first time) #x17)
                             (concatenate 'string (if (< (parse-integer s :end 2) 50) "20" "19") s)
                             s)))
                 (format nil "~a-~a-~aT~a:~a:~aZ" (subseq s 0 4) (subseq s 4 6) (subseq s 6 8)
                         (subseq s 8 10) (subseq s 10 12) (subseq s 12 14)))))
        (destructuring-bind (from to) (der-children cert (third validity) (fourth validity))
          (values (iso from) (iso to)))))))

(defun oid-dotted (buf start end)
  (let ((arcs '()) (v 0))
    (loop for i from start below end
          do (setf v (logior (ash v 7) (logand (aref buf i) 127)))
             (unless (logbitp 7 (aref buf i)) (push v arcs) (setf v 0)))
    (setf arcs (nreverse arcs))
    (format nil "~d.~d~{.~d~}" (min 2 (floor (first arcs) 40)) (- (first arcs) (* 40 (min 2 (floor (first arcs) 40))))
            (rest arcs))))

;;; ---- the CMS signature ----------------------------------------------------------------------------------------------

(defun cdhash-plist (cdhash)
  (octets (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\">
<dict>
	<key>cdhashes</key>
	<array>
		<data>
		~a
		</data>
	</array>
</dict>
</plist>
" (b64 (subseq cdhash 0 20)))))

(defun cms-signature (cd chain signer &key (time (get-universal-time)))
  "The CMS SignedData (detached) over the CodeDirectory CD, by the first certificate of CHAIN, through SIGNER."
  (let* ((sha256-alg (seq (oid "2.16.840.1.101.3.4.2.1")))
         (digest (sha256 cd))
         (attrs (list (seq (oid "1.2.840.113549.1.9.3") (set-of (oid "1.2.840.113549.1.7.1")))      ; content type
                      (seq (oid "1.2.840.113549.1.9.5") (set-of (utc-time time)))                     ; signing time
                      (seq (oid "1.2.840.113549.1.9.4") (set-of (octet-string digest)))               ; message digest
                      (seq (oid "1.2.840.113635.100.9.1") (set-of (octet-string (cdhash-plist digest))))
                      (seq (oid "1.2.840.113635.100.9.2")
                           (set-of (seq (oid "2.16.840.1.101.3.4.2.1") (octet-string digest))))))
         (signed (apply #'set-of attrs))                    ; what is signed: the attributes as a SET
         (signature (funcall signer signed)))
    (multiple-value-bind (issuer serial) (issuer-and-serial (first chain))
      (seq (oid "1.2.840.113549.1.7.2")
           (tlv #xA0
                (seq (der-integer 1)
                     (set-of sha256-alg)
                     (seq (oid "1.2.840.113549.1.7.1"))
                     (apply #'tlv #xA0 chain)                                       ; [0] the certificates
                     (set-of (seq (der-integer 1)
                                  (seq issuer serial)
                                  sha256-alg
                                  (octets (be #xA0 1) (subseq signed 1))            ; [0] IMPLICIT, the same SET
                                  (seq (oid "1.2.840.113549.1.1.1") (der-null))
                                  (octet-string signature)))))))))

;;; ---- the requirements ---------------------------------------------------------------------------------------------

(defun req-data (bytes)
  (let ((b (octets bytes))) (octets (be (length b) 4) b (make-array (mod (- (length b)) 4) :element-type '(unsigned-byte 8)))))

(defun designated-requirement (identifier common-name)
  "identifier IDENTIFIER and anchor apple generic and certificate leaf[subject.CN] = COMMON-NAME and
   certificate 1[field.1.2.840.113635.100.6.2.1] exists -- codesign's for an Apple Development certificate."
  (let ((expr (octets (be 6 4) (be 2 4) (req-data identifier)                       ; and, identifier
                      (be 6 4) (be 15 4)                                            ; and, anchor apple generic
                      (be 6 4) (be 11 4) (be 0 4) (req-data "subject.CN") (be 1 4) (req-data common-name)
                      (be 14 4) (be 1 4) (req-data (oid-content "1.2.840.113635.100.6.2.1")) (be 0 4))))
    (octets (be #xFADE0C00 4) (be (+ 12 (length expr)) 4) (be 1 4) expr)))

(defun requirements (dr)
  "The requirement set: DR as the designated requirement (type 3), or none."
  (if dr
      (octets (be #xFADE0C01 4) (be (+ 20 (length dr)) 4) (be 1 4) (be 3 4) (be 20 4) dr)
      (octets (be #xFADE0C01 4) (be 12 4) (be 0 4))))

;;; ---- the entitlements ---------------------------------------------------------------------------------------------

(defun entitlements-blob (xml) (let ((b (octets xml))) (octets (be #xFADE7171 4) (be (+ 8 (length b)) 4) b)))

(defun entitlements-der (pairs)
  "PAIRS -- (key . value), a value a string, T, NIL or a list of strings -- as the DER form iOS wants (slot 7):
   [APPLICATION 16] { INTEGER 1, [CONTEXT 16] { SEQUENCE { UTF8String key, value } ... } }."
  (let ((entries (mapcar (lambda (kv)
                           (seq (tlv #x0C (car kv))
                                (let ((v (cdr kv)))
                                  (cond ((eq v t) (tlv #x01 (be #xFF 1)))
                                        ((null v) (tlv #x01 (be 0 1)))
                                        ((stringp v) (tlv #x0C v))
                                        (t (apply #'seq (mapcar (lambda (s) (tlv #x0C s)) v)))))))
                         (sort (copy-list pairs) #'string< :key #'car))))
    (let ((der (tlv #x70 (der-integer 1) (apply #'tlv #xB0 entries))))
      (octets (be #xFADE7172 4) (be (+ 8 (length der)) 4) der))))

;;; ---- a provisioning profile: its plist, out of its CMS ---------------------------------------------------------------
;;; A .mobileprovision is a CMS SignedData whose content is an XML plist: the app id, the team, the devices, the
;;; expiry, and the entitlements the app may have.  Read here as data -- the profile's own signature (Apple's) is the
;;; phone's to check.  Plist values: a string, an integer, T or NIL, (:date "..."), (:data octets), (:array v ...), and
;;; (:dict (key . v) ...).

(defun cms-content (der)
  "The encapsulated content of the CMS SignedData DER (its eContent's octets)."
  (labels ((kids (start end) (der-children der start end))
           (inside (node) (kids (third node) (fourth node))))
    (let* ((top (first (kids 0 (length der))))               ; ContentInfo
           (signed (first (inside (second (inside top)))))     ; [0] { SignedData }
           (encap (third (inside signed)))                     ; version, digestAlgorithms, encapContentInfo
           (explicit (second (inside encap)))                  ; [0] EXPLICIT
           (octets (first (inside explicit))))                 ; OCTET STRING (perhaps constructed)
      (if (= (first octets) #x24)
          (apply #'octets (mapcar (lambda (k) (subseq der (third k) (fourth k))) (inside octets)))
          (subseq der (third octets) (fourth octets))))))

(defun xml-unescape (s)
  (with-output-to-string (o)
    (loop with i = 0 while (< i (length s))
          do (let ((c (char s i)))
               (if (char= c #\&)
                   (let ((semi (position #\; s :start i)))
                     (let ((ent (subseq s (1+ i) semi)))
                       (write-char (cond ((string= ent "amp") #\&) ((string= ent "lt") #\<) ((string= ent "gt") #\>)
                                         ((string= ent "quot") #\") ((string= ent "apos") #\')
                                         (t #\?))
                                   o))
                     (setf i (1+ semi)))
                   (progn (write-char c o) (incf i)))))))

(defun parse-plist (text)
  "The value in an XML plist TEXT (a string)."
  (let ((i 0) (n (length text)))
    (labels ((skip () (loop while (and (< i n) (member (char text i) '(#\Space #\Tab #\Newline #\Return))) do (incf i)))
             (tag ()                                          ; the next tag: (values name closing empty)
               (loop
                 (skip)
                 (unless (and (< i n) (char= (char text i) #\<)) (error "plist: a tag expected at ~d" i))
                 (let ((end (position #\> text :start i)))
                   (if (member (char text (1+ i)) '(#\? #\!))
                       (setf i (1+ end))                        ; <?xml ...?>, <!DOCTYPE ...>
                       (let* ((inner (subseq text (1+ i) end))
                              (closing (char= (char inner 0) #\/))
                              (empty (char= (char inner (1- (length inner))) #\/))
                              (name (string-trim "/" (subseq inner 0 (or (position #\Space inner) (length inner))))))
                         (setf i (1+ end))
                         (return (values name closing empty)))))))
             (body (name)                                     ; the text up to </NAME>
               (let* ((close (search (format nil "</~a>" name) text :start2 i)) (s (subseq text i close)))
                 (setf i (+ close (length name) 3))
                 (xml-unescape s)))
             (value (name empty)
               (cond ((string= name "true") t)
                     ((string= name "false") nil)
                     ((string= name "string") (if empty "" (body name)))
                     ((string= name "integer") (parse-integer (string-trim " " (body name))))
                     ((string= name "real") (body name))
                     ((string= name "date") (list :date (body name)))
                     ((string= name "data") (list :data (funcall (%nat "BASE64-DECODE")
                                                                  (remove-if (lambda (c) (member c '(#\Space #\Tab #\Newline #\Return)))
                                                                             (body name)))))
                     ((string= name "array")
                      (if empty (list :array)
                          (let ((items '()))
                            (loop (multiple-value-bind (nm closing e) (tag)
                                    (when closing (return))
                                    (push (value nm e) items)))
                            (cons :array (nreverse items)))))
                     ((string= name "dict")
                      (if empty (list :dict)
                          (let ((pairs '()))
                            (loop (multiple-value-bind (nm closing) (tag)
                                    (when closing (return))
                                    (unless (string= nm "key") (error "plist: a key expected, not ~a" nm))
                                    (let ((k (body "key")))
                                      (multiple-value-bind (vn vc ve) (tag)
                                        (declare (ignore vc))
                                        (push (cons k (value vn ve)) pairs)))))
                            (cons :dict (nreverse pairs)))))
                     ((string= name "plist") (multiple-value-bind (nm c e) (tag) (declare (ignore c)) (value nm e)))
                     (t (error "plist: ~a" name)))))
      (multiple-value-bind (name closing empty) (tag) (declare (ignore closing)) (value name empty)))))

(defun profile (path)
  "The provisioning profile at PATH, its plist's top dictionary: (:dict (key . value) ...)."
  (parse-plist (map 'string #'code-char (cms-content (read-file path)))))

(defun profile-get (plist key) (cdr (assoc key (rest plist) :test #'string=)))

(defun plist-xml (value)
  "VALUE as an XML plist document (octets)."
  (labels ((out (v o depth)
             (let ((pad (make-string depth :initial-element #\Tab)))
               (cond ((eq v t) (format o "~a<true/>~%" pad))
                     ((null v) (format o "~a<false/>~%" pad))
                     ((stringp v) (format o "~a<string>~a</string>~%" pad (xml-escape v)))
                     ((integerp v) (format o "~a<integer>~d</integer>~%" pad v))
                     ((eq (first v) :date) (format o "~a<date>~a</date>~%" pad (second v)))
                     ((eq (first v) :data) (format o "~a<data>~a</data>~%" pad (b64 (second v))))
                     ((eq (first v) :array)
                      (format o "~a<array>~%" pad) (dolist (x (rest v)) (out x o (1+ depth))) (format o "~a</array>~%" pad))
                     ((eq (first v) :dict)
                      (format o "~a<dict>~%" pad)
                      (dolist (kv (rest v))
                        (format o "~a	<key>~a</key>~%" pad (xml-escape (car kv)))
                        (out (cdr kv) o (1+ depth)))
                      (format o "~a</dict>~%" pad))))))
    (octets (with-output-to-string (o)
              (format o "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\">~%")
              (out value o 0)
              (format o "</plist>~%")))))

(defun entitlements-der-blob (dict)
  "The entitlements DICT (:dict ...) as the DER blob iOS wants (slot 7)."
  (entitlements-der (mapcar (lambda (kv) (cons (car kv)
                                               (let ((v (cdr kv)))
                                                 (if (and (consp v) (eq (first v) :array)) (rest v) v))))
                            (rest dict))))

;;; ---- the resources' seal (CodeResources) ----------------------------------------------------------------------

(defparameter +rules+ "	<key>rules</key>
	<dict>
		<key>^Resources/</key>
		<true/>
		<key>^Resources/.*\\.lproj/</key>
		<dict>
			<key>optional</key>
			<true/>
			<key>weight</key>
			<real>1000</real>
		</dict>
		<key>^Resources/.*\\.lproj/locversion.plist$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>1100</real>
		</dict>
		<key>^Resources/Base\\.lproj/</key>
		<dict>
			<key>weight</key>
			<real>1010</real>
		</dict>
		<key>^version.plist$</key>
		<true/>
	</dict>
	<key>rules2</key>
	<dict>
		<key>.*\\.dSYM($|/)</key>
		<dict>
			<key>weight</key>
			<real>11</real>
		</dict>
		<key>^(.*/)?\\.DS_Store$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>2000</real>
		</dict>
		<key>^(Frameworks|SharedFrameworks|PlugIns|Plug-ins|XPCServices|Helpers|MacOS|Library/(Automator|Spotlight|LoginItems))/</key>
		<dict>
			<key>nested</key>
			<true/>
			<key>weight</key>
			<real>10</real>
		</dict>
		<key>^.*</key>
		<true/>
		<key>^Info\\.plist$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^PkgInfo$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^Resources/</key>
		<dict>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^Resources/.*\\.lproj/</key>
		<dict>
			<key>optional</key>
			<true/>
			<key>weight</key>
			<real>1000</real>
		</dict>
		<key>^Resources/.*\\.lproj/locversion.plist$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>1100</real>
		</dict>
		<key>^Resources/Base\\.lproj/</key>
		<dict>
			<key>weight</key>
			<real>1010</real>
		</dict>
		<key>^[^/]+$</key>
		<dict>
			<key>nested</key>
			<true/>
			<key>weight</key>
			<real>10</real>
		</dict>
		<key>^embedded\\.provisionprofile$</key>
		<dict>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^version\\.plist$</key>
		<dict>
			<key>weight</key>
			<real>20</real>
		</dict>
	</dict>
")

(defparameter +ios-rules+ "	<key>rules</key>
	<dict>
		<key>^.*</key>
		<true/>
		<key>^.*\\.lproj/</key>
		<dict>
			<key>optional</key>
			<true/>
			<key>weight</key>
			<real>1000</real>
		</dict>
		<key>^.*\\.lproj/locversion.plist$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>1100</real>
		</dict>
		<key>^Base\\.lproj/</key>
		<dict>
			<key>weight</key>
			<real>1010</real>
		</dict>
		<key>^version.plist$</key>
		<true/>
	</dict>
	<key>rules2</key>
	<dict>
		<key>.*\\.dSYM($|/)</key>
		<dict>
			<key>weight</key>
			<real>11</real>
		</dict>
		<key>^(.*/)?\\.DS_Store$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>2000</real>
		</dict>
		<key>^.*</key>
		<true/>
		<key>^.*\\.lproj/</key>
		<dict>
			<key>optional</key>
			<true/>
			<key>weight</key>
			<real>1000</real>
		</dict>
		<key>^.*\\.lproj/locversion.plist$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>1100</real>
		</dict>
		<key>^Base\\.lproj/</key>
		<dict>
			<key>weight</key>
			<real>1010</real>
		</dict>
		<key>^Info\\.plist$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^PkgInfo$</key>
		<dict>
			<key>omit</key>
			<true/>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^embedded\\.provisionprofile$</key>
		<dict>
			<key>weight</key>
			<real>20</real>
		</dict>
		<key>^version\\.plist$</key>
		<dict>
			<key>weight</key>
			<real>20</real>
		</dict>
	</dict>
"
  "codesign's default rules for an iPhone app's bundle (shallow: no Contents/), as it writes them.")

(defun xml-escape (s)
  (with-output-to-string (o)
    (loop for c across s do (case c (#\& (write-string "&amp;" o)) (#\< (write-string "&lt;" o))
                              (#\> (write-string "&gt;" o)) (t (write-char c o))))))

(defun bundle-files (root)
  "Every file under ROOT (a directory pathname), as paths relative to it, sorted as codesign lists them."
  (let ((out '()))
    (dolist (p (directory (merge-pathnames "**/*.*" root)))
      (when (pathname-name p)
        (push (enough-namestring p root) out)))
    (sort out #'string<)))

(defun code-resources (contents &key (executable "MacOS/") ios)
  "The seal of CONTENTS (a Mac bundle's Contents/, or -- IOS -- an iPhone app's top directory): its plist's octets.
   Not sealed: the main executable (EXECUTABLE, a path or a prefix), _CodeSignature/; nor, in files2, Info.plist and
   PkgInfo.  The legacy list (files) is a Mac's Resources/, an iPhone's everything."
  (let ((files '()) (files2 '()))
    (dolist (rel (bundle-files contents))
      (unless (or (if (char= (char executable (1- (length executable))) #\/)   ; a folder (MacOS/), or the file itself
                      (eql 0 (search executable rel))
                      (string= executable rel))
                  (eql 0 (search "_CodeSignature/" rel))
                  (let ((slash (position #\/ rel :from-end t)))
                    (string= (subseq rel (if slash (1+ slash) 0)) ".DS_Store")))
        (let ((plist (or (string= rel "Info.plist") (string= rel "PkgInfo"))))
          (when (or ios (not plist))
            (multiple-value-bind (h1 h2) (file-hashes (merge-pathnames rel contents))
              (when (or ios (eql 0 (search "Resources/" rel))) (push (list rel h1) files))
              (unless plist (push (list rel h1 h2) files2)))))))
    (octets
     (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\">
<dict>
	<key>files</key>
	<dict>
~{		<key>~a</key>
		<data>
		~a
		</data>
~}	</dict>
	<key>files2</key>
	<dict>
~{		<key>~a</key>
		<dict>
			<key>hash</key>
			<data>
			~a
			</data>
			<key>hash2</key>
			<data>
			~a
			</data>
		</dict>
~}	</dict>
~a</dict>
</plist>
"
             (loop for (rel h1) in (nreverse files) append (list (xml-escape rel) (b64 h1)))
             (loop for (rel h1 h2) in (nreverse files2) append (list (xml-escape rel) (b64 h1) (b64 h2)))
             (if ios +ios-rules+ +rules+)))))

;;; ---- the executable's signature -----------------------------------------------------------------------------------

(defun macho-word (buf)
  "BUF's word: 8 for a 64-bit Mach-O, 4 for a 32-bit one (arm64_32, a watch: mach_header, LC_SEGMENT)."
  (case (get-le buf 0 4)
    (#xFEEDFACF 8)
    (#xFEEDFACE 4)
    (t (error "macho-sign: not a Mach-O"))))

(defun macho-layout (buf)
  "BUF's (values sig-off sig-size cmd-at linkedit-at text-filesize): its LC_CODE_SIGNATURE and __LINKEDIT
   commands' offsets, and __TEXT's file size (the executable segment's limit).  A segment command's vmaddr, vmsize,
   fileoff and filesize are words from +24: 8 bytes each in LC_SEGMENT_64, 4 in LC_SEGMENT."
  (let* ((w (macho-word buf)) (at (if (= w 8) 32 28)) (sig-cmd nil) (linkedit nil) (text 0))
    (dotimes (i (get-le buf 16 4))
      (let ((cmd (get-le buf at 4)) (size (get-le buf (+ at 4) 4)))
        (cond ((= cmd (if (= w 8) #x19 #x1))
               (let ((name (map 'string #'code-char (remove 0 (subseq buf (+ at 8) (+ at 24))))))
                 (cond ((string= name "__LINKEDIT") (setf linkedit at))
                       ((string= name "__TEXT") (setf text (get-le buf (+ at 24 (* 3 w)) w))))))
              ((= cmd #x1D) (setf sig-cmd at)))
        (incf at size)))
    (unless (and sig-cmd linkedit) (error "macho-sign: no LC_CODE_SIGNATURE or __LINKEDIT"))
    (values (get-le buf (+ sig-cmd 8) 4) (get-le buf (+ sig-cmd 12) 4) sig-cmd linkedit text)))

(defun code-directory (buf code-limit &key identifier team special flags text-limit)
  "The CodeDirectory over BUF[0, CODE-LIMIT): SPECIAL the special slots' hashes (slot 1 first; NIL a zero slot)."
  (let* ((nslots (ceiling code-limit 4096))
         (nspecial (length special))
         (ident (octets identifier (be 0 1)))
         (team-b (if team (octets team (be 0 1)) #()))
         (hash-off (+ 88 (length ident) (length team-b) (* 32 nspecial)))
         (len (+ hash-off (* 32 nslots)))
         (cd (make-array len :element-type '(unsigned-byte 8) :initial-element 0)))
    (put-be cd 0 4 #xFADE0C02) (put-be cd 4 4 len) (put-be cd 8 4 #x20400) (put-be cd 12 4 flags)
    (put-be cd 16 4 hash-off) (put-be cd 20 4 88) (put-be cd 24 4 nspecial) (put-be cd 28 4 nslots)
    (put-be cd 32 4 code-limit)
    (setf (aref cd 36) 32 (aref cd 37) 2 (aref cd 38) 0 (aref cd 39) 12)          ; SHA-256, 4 KB pages
    (put-be cd 48 4 (if team (+ 88 (length ident)) 0))                           ; teamOffset
    (put-be cd 72 8 text-limit) (put-be cd 80 8 1)                                ; execSeg: main binary
    (replace cd ident :start1 88)
    (replace cd team-b :start1 (+ 88 (length ident)))
    (loop for h in special for i from 1
          when h do (replace cd h :start1 (- hash-off (* 32 i))))
    (dotimes (k nslots)
      (replace cd (sha256 buf (* k 4096) (min code-limit (* (1+ k) 4096))) :start1 (+ hash-off (* 32 k))))
    cd))

(defun superblob (blobs)
  "BLOBS -- (slot . octets) -- as an embedded-signature SuperBlob."
  (let* ((header (+ 12 (* 8 (length blobs))))
         (offsets (loop with at = header for (nil . b) in blobs collect at do (incf at (length b))))
         (total (+ header (reduce #'+ blobs :key (lambda (e) (length (cdr e)))))))
    (octets (be #xFADE0CC0 4) (be total 4) (be (length blobs) 4)
            (loop for (slot . nil) in blobs for off in offsets collect (octets (be slot 4) (be off 4)))
            (mapcar #'cdr blobs))))

(defun sign-macho (buf &key identifier team common-name chain signer info-plist resources entitlements
                         entitlements-der)
  "BUF (a Mach-O, 64- or 32-bit, with an LC_CODE_SIGNATURE) signed anew: a fresh array.  INFO-PLIST and RESOURCES the
   octets the special slots name; ENTITLEMENTS an XML plist's octets, ENTITLEMENTS-DER their DER blob."
  (multiple-value-bind (sig-off old-size sig-cmd linkedit text) (macho-layout buf)
    (declare (ignore old-size))
    (let* ((dr (and signer (designated-requirement identifier common-name)))
           (reqs (requirements dr))
           (ents (and entitlements (entitlements-blob entitlements)))
           (special (list (and info-plist (sha256 info-plist)) (sha256 reqs) (and resources (sha256 resources)) nil
                          (and ents (sha256 ents)) nil (and entitlements-der (sha256 entitlements-der))))
           (special (subseq special 0 (1+ (or (position-if-not #'null special :from-end t) 0))))
           ;; the room the signature takes, set before the pages are hashed (the header's sizes are in page 0):
           ;; the CodeDirectory's size is known now, and the CMS's within the chain's size and a margin
           (cd-size (+ 88 (1+ (length identifier)) (if team (1+ (length team)) 0) (* 32 (length special))
                       (* 32 (ceiling sig-off 4096))))
           (room (* 16 (ceiling (+ 12 (* 8 6) cd-size (length reqs) (if ents (length ents) 0)
                                   (if entitlements-der (length entitlements-der) 0)
                                   (+ 8 (if signer (+ 4096 (reduce #'+ chain :key #'length)) 0)))
                                16)))
           (out (make-array (+ sig-off room) :element-type '(unsigned-byte 8) :initial-element 0)))
      (replace out buf :end2 sig-off)
      (put-le out (+ sig-cmd 12) 4 room)
      (let* ((w (macho-word out)) (fileoff (get-le out (+ linkedit 24 (* 2 w)) w)))
        (put-le out (+ linkedit 24 (* 3 w)) w (- (+ sig-off room) fileoff))                       ; filesize
        (put-le out (+ linkedit 24 w) w (* 16384 (ceiling (- (+ sig-off room) fileoff) 16384))))   ; vmsize
      (let* ((cd (code-directory out sig-off :identifier identifier :team (and signer team) :special special
                                             :flags (if signer 0 2) :text-limit text))
             (cms (if signer (cms-signature cd chain signer) #()))
             (blob (superblob (append (list (cons 0 cd) (cons 2 reqs))
                                      (and ents (list (cons 5 ents)))
                                      (and entitlements-der (list (cons 7 entitlements-der)))
                                      (list (cons #x10000 (octets (be #xFADE0B01 4) (be (+ 8 (length cms)) 4) cms)))))))
        (when (> (length blob) room) (error "macho-sign: the signature (~d bytes) outgrew its room (~d)" (length blob) room))
        (replace out blob :start1 sig-off)
        out))))

;;; ---- a lone executable, or a bundle --------------------------------------------------------------------------------

(defun sign-file (exe &key identifier team common-name chain signer)
  "The executable EXE (no bundle around it: no Info.plist, no resources) signed anew in place."
  (let* ((exe (namestring exe))
         (signed (sign-macho (read-file exe) :identifier identifier :team team :common-name common-name
                                             :chain chain :signer signer))
         (tmp (concatenate 'string exe "-signing")))
    (write-file tmp signed)
    #+sbcl (progn (require :sb-posix) (funcall (find-symbol "CHMOD" "SB-POSIX") tmp #o755))
    #-sbcl (funcall (find-symbol "RUN-PROGRAM" "UIOP") (list "/bin/chmod" "755" tmp))
    (rename-file tmp exe)
    exe))

;;; ---- the bundle ------------------------------------------------------------------------------------------------------

(defun sign-bundle (app &key identifier team common-name chain signer (executable "modus") entitlements
                          entitlements-der)
  "APP (a Mac .app, or an iOS bundle -- one with no Contents/) signed: its resources sealed and its executable
   signed anew, written beside it and renamed over it (a running copy keeps its own).  SIGNER NIL: ad hoc."
  (let* ((app (string-right-trim "/" (namestring app)))
         (mac (probe-file (concatenate 'string app "/Contents/")))
         (contents (concatenate 'string app (if mac "/Contents/" "/")))
         (exe-rel (if mac (concatenate 'string "MacOS/" executable) executable))
         (exe (concatenate 'string contents exe-rel))
         (info (read-file (concatenate 'string contents "Info.plist"))))
    (ensure-directories-exist (concatenate 'string contents "_CodeSignature/"))
    (let ((seal (code-resources contents :executable (if mac "MacOS/" executable) :ios (not mac))))
      (write-file (concatenate 'string contents "_CodeSignature/CodeResources") seal)
      (let ((signed (sign-macho (read-file exe) :identifier identifier :team team :common-name common-name
                                                :chain chain :signer signer :info-plist info :resources seal
                                                :entitlements entitlements :entitlements-der entitlements-der))
            (tmp (concatenate 'string exe "-signing")))                 ; no type: RENAME-FILE would merge it in
        (write-file tmp signed)
        #+sbcl (progn (require :sb-posix) (funcall (find-symbol "CHMOD" "SB-POSIX") tmp #o755))
        #-sbcl (funcall (find-symbol "RUN-PROGRAM" "UIOP") (list "/bin/chmod" "755" tmp))
        (rename-file tmp exe)
        exe))))
