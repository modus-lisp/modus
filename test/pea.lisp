;;;; test/pea.lisp -- lib/pea.lisp: the container, the manifest, layer choice
;;;; and loading a library out of a pea through the ASDF interface.
;;;; Run: ./modus --load test/pea.lisp   (from the modus checkout)
;;;; Prints one line per check and ALL PASS or N FAILED last.
;;;;
;;;; The compiled layer here is a stand-in format, "test-text": its payload is
;;;; a different SOURCE for the same file, so a check can tell which layer a
;;;; file came from.  A real format (MVM bytecode) has the same handler shape.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *here* (make-pathname :name nil :type nil :defaults *load-truename*))
(load (merge-pathnames "../lib/pea.lisp" *here*))
(setq *pea-trust* :any)   ; its peas are its own (test/pea-sign.lisp: trust)
(require "asdf")

;; An image built before the per-file hook: take its two forms from this
;; checkout's net/asdf-interface.lisp, so the test runs the code under test.
(unless (find-symbol "*%FILE-LOADER*" "ASDF")
  (with-open-file (s (merge-pathnames "../net/asdf-interface.lisp" *here*))
    ;; read where the image's interface was: MODUS-INT, whose %IT- loader it calls
    (let ((*package* (or (find-package "MODUS-INT") (find-package "COMMON-LISP-USER"))))
      (loop for form = (read s nil s)
            until (eq form s)
            when (and (consp form) (member (first form) '(defvar defun))
                      (symbolp (second form))
                      (member (symbol-name (second form)) '("*%FILE-LOADER*" "%LOAD-SYSTEM-FILES")
                              :test #'string=))
              do (eval form)))))

;; TMPDIR: two runs started in the same second would share the directory
(defvar *tmp* (format nil "~a/pea-test-~d/" (or #-sbcl (modus-int::%cli-getenv "TMPDIR") "/tmp") (get-universal-time)))
(defun tmp (rel) (concatenate 'string *tmp* rel))
(defun put (rel text) (%pea-write-file (tmp rel) (%pea-octets-of-string text)))

;;; A two-file library: a.lisp defines TWICE, b.lisp uses it.
(put "lib/peatest.asd"
     "(defsystem \"peatest\" :pathname \"src/\" :components ((:file \"a\") (:file \"b\" :depends-on (\"a\"))))
")
(put "lib/LICENSE" "MIT
")
(put "lib/src/a.lisp" "(defpackage :peatest (:use :cl) (:export #:twice #:answer #:*b-from*))
(in-package :peatest)
(defun twice (x) (* 2 x))
")
(put "lib/src/b.lisp" "(in-package :peatest)
(defparameter *b-from* :source)
(defun answer () (twice 21))
")
(put "lib/notes/ignored.txt" "not in src/, not packed
")

(defvar *layer-b* "(in-package :peatest)
(defparameter *b-from* :layer)
(defun answer () (twice 21))
")

(defvar *declined* nil)
(pea-define-format "test-text"
  :rank 5
  :accept (lambda (layer) (eql (getf layer :abi) 1))
  :load (lambda (octets path layer)
          (declare (ignore layer))
          (if (search "decline" path)
              (progn (push path *declined*) nil)
              (progn (load (make-string-input-stream (%pea-string-of-octets octets))) t))))

(defun layers ()
  (list (cons '(:kind :bytecode :format "test-text" :abi 1 :root "tt/1/")
              (list (cons "src/b.lisp" (%pea-octets-of-string *layer-b*))))
        (cons '(:kind :bytecode :format "test-text" :abi 99 :root "tt/99/")
              (list (cons "src/b.lisp" (%pea-octets-of-string "(error \"abi 99 ran\")"))))
        (cons '(:kind :native :format "no-such-cpu" :abi 1 :root "native/nope/")
              (list (cons "src/b.lisp" (%pea-octets-of-string "garbage"))))))

(defvar *out* (tmp "peatest.pea"))
(pea-pack *out* (tmp "lib/") :systems '("peatest") :layers (layers))

;;; --- the container --------------------------------------------------------

(let* ((octets (%pea-read-file *out*))
       (entries (pea-decode octets))
       (names (mapcar #'car entries)))
  (check "magic" (equalp (subseq octets 0 8) (%pea-magic)))
  (check "entries sorted, manifest among them"
         (and (member "manifest" names :test #'string=)
              (equal names (sort (copy-list names) #'string<))))
  (check "source layer: .asd, LICENSE and src/, not notes/"
         (equal (remove-if-not (lambda (n) (%pea-prefix-p "source/" n)) names)
                '("source/LICENSE" "source/peatest.asd" "source/src/a.lisp" "source/src/b.lisp")))
  (check "the same files make the same octets"
         (progn (pea-pack (tmp "again.pea") (tmp "lib/") :systems '("peatest") :layers (layers))
                (equalp octets (%pea-read-file (tmp "again.pea")))))
  (check "layer order does not change the octets"
         (progn (pea-pack (tmp "rev.pea") (tmp "lib/") :systems '("peatest")
                          :layers (reverse (layers)))
                ;; the manifest lists layers in the order given; the entries do not move
                (equal (mapcar #'car (pea-decode (%pea-read-file (tmp "rev.pea")))) names)))
  (check "round trip through encode"
         (equalp (pea-encode (reverse entries)) octets))
  (check "bad magic refused"
         (let ((bad (copy-seq octets))) (setf (aref bad 1) 0)
           (null (ignore-errors (pea-decode bad)))))
  (check "truncation refused"
         (null (ignore-errors (pea-decode (subseq octets 0 (- (length octets) 3))))))
  (check "unknown container version refused"
         (let ((bad (copy-seq octets))) (setf (aref bad 8) 3)
           (null (ignore-errors (pea-decode bad)))))
  (check "a duplicate entry name refused"
         (null (ignore-errors (pea-encode (list (cons "x" #()) (cons "x" #()))))))
  (check "a version 1 container (every entry stored) still reads"
         (let* ((v1 (let ((acc (list (%pea-u32-octets (length entries)) (%pea-u32-octets 1) (%pea-magic))))
                      (dolist (e (%pea-sort-entries entries))
                        (let ((nm (%pea-octets-of-string (car e))))
                          (push (%pea-u32-octets (length nm)) acc) (push nm acc)
                          (push (%pea-u32-octets (length (cdr e))) acc) (push (cdr e) acc)))
                      (apply #'concatenate '(vector (unsigned-byte 8)) (nreverse acc)))))
           (equalp (pea-decode v1) entries))))

;;; --- LZ ---------------------------------------------------------------------

(defun octs (list) (coerce list '(vector (unsigned-byte 8))))
(defun lz-round-trip-p (v)
  (let ((z (%pea-lz-compress v)))
    (equalp (%pea-lz-decompress z 0 (length z) (length v)) v)))
(let ((rnd (let ((x 12345)) (octs (loop repeat 3000 collect (progn (setq x (mod (+ (* x 1103) 12345) 65521)) (logand x 255))))))
      (rep (octs (loop for i below 5000 collect (mod (* i i) 7))))
      (run (octs (append (loop repeat 700 collect 65) (loop for i below 300 collect (mod i 256))))))
  (check "LZ round trip: repetitive, random, empty, short, long runs"
         (and (lz-round-trip-p rep) (lz-round-trip-p rnd) (lz-round-trip-p (octs nil))
              (lz-round-trip-p (octs '(1 2 3))) (lz-round-trip-p run)))
  (check "LZ shrinks what repeats" (< (length (%pea-lz-compress rep)) (floor (length rep) 4)))
  (check "LZ: a corrupt block refused"
         ;; a match before the output's start; literals past the end; too short
         (and (null (ignore-errors (%pea-lz-decompress (octs '(#x10 7 5 0 #x10 9)) 0 6 9)))
              (null (ignore-errors (%pea-lz-decompress (octs '(#x50 1 2)) 0 3 5)))
              (null (ignore-errors (%pea-lz-decompress (octs '(#x20 1 2)) 0 3 5)))))
  (check "the pea compresses an entry that shrinks, stores the manifest"
         (let* ((e (list (cons "manifest" rep) (cons "x" rep) (cons "y" rnd)))
                (o (pea-encode e)))
           (and (< (length o) (+ (length rep) (floor (length rep) 2) (length rnd) 200))
                (equalp (pea-decode o) (%pea-sort-entries e))
                (search (subseq rep 0 64) o)))))

;;; --- the manifest ---------------------------------------------------------

(let* ((pea (pea-read *out*)) (m (pea-manifest pea)))
  (check "manifest: name, systems, default"
         (and (equal (getf m :name) "peatest")
              (equal (getf m :systems) '((:name "peatest" :asd "peatest.asd")))
              (equal (getf m :default) '("peatest"))))
  (check "manifest: four layers, source first" (and (= 4 (length (pea-layers pea)))
                                                   (eq :source (getf (first (pea-layers pea)) :kind))))
  (check "manifest: an id" (and (stringp (pea-id pea)) (> (length (pea-id pea)) 8)))
  (check "manifest: no #. at read time"
         (null (ignore-errors (%pea-read-manifest "(:pea 2 :name #.(error \"ran\"))"))))
  (check "manifest: only keywords, strings, integers, lists"
         (null (ignore-errors (%pea-read-manifest "(:pea 2 :name 1.5)"))))
  (check "manifest: unknown keys pass" (%pea-read-manifest "(:pea 2 :name \"x\" :later (:a \"b\"))"))
  (check "manifest: version 1 (FNV ids) refused" (null (ignore-errors (%pea-read-manifest "(:pea 1 :name \"x\")"))))
  (check "manifest: a later version refused" (null (ignore-errors (%pea-read-manifest "(:pea 3)"))))
  (check "usable layers: the abi-1 test-text only"
         (equal (mapcar (lambda (l) (getf l :root)) (pea-usable-layers pea)) '("tt/1/"))))

;;; --- unpacking ------------------------------------------------------------

(check "unpack refuses a path out of the directory"
       (let ((bad (pea-from-octets
                   (pea-build :name "bad" :systems nil
                              :layers (list (cons '(:kind :source)
                                                  (list (cons "../escape.lisp" #()))))))))
         (and (null (ignore-errors (pea-unpack bad (tmp "cache/"))))
              (null (probe-file (tmp "escape.lisp"))))))

;;; --- loading --------------------------------------------------------------

(setq *pea-stats* nil)
(defvar *dir* (pea-load *out* :cache (tmp "cache/")))
(let ((answer (find-symbol "ANSWER" "PEATEST"))
      (from (find-symbol "*B-FROM*" "PEATEST")))
  (check "loaded: (answer) => 42" (and answer (eql (funcall answer) 42)))
  (check "b.lisp came from the test-text layer" (and from (eq (symbol-value from) :layer)))
  (check "one file from the layer, one from source"
         (and (eql (getf *pea-stats* :layer) 1) (eql (getf *pea-stats* :source) 1)))
  (check "unpacked under the cache, named by id"
         (and (search (pea-id (pea-read *out*)) *dir*)
              (probe-file (concatenate 'string *dir* "src/a.lisp"))
              (probe-file (concatenate 'string *dir* ".complete"))))
  (check "ASDF knows the system as loaded"
         (and (asdf:find-system "peatest" nil)
              (eq t (asdf:load-system "peatest"))
              (eql (getf *pea-stats* :layer) 1))))

;;; A handler that declines: the file comes from source.
(put "lib2/declinetest.asd"
     "(defsystem \"declinetest\" :pathname \"src/\" :components ((:file \"decline\")))
")
(put "lib2/src/decline.lisp" "(defvar cl-user::*decline-from* :source)
")
(pea-pack (tmp "decline.pea") (tmp "lib2/") :systems '("declinetest")
          :layers (list (cons '(:kind :bytecode :format "test-text" :abi 1 :root "tt/")
                              (list (cons "src/decline.lisp"
                                          (%pea-octets-of-string "(defvar cl-user::*decline-from* :layer)"))))))
(pea-load (tmp "decline.pea") :cache (tmp "cache/"))
(check "a declined file loads from source"
       (and *declined* (eq (symbol-value (find-symbol "*DECLINE-FROM*" "COMMON-LISP-USER")) :source)))

;;; WHAT IT SAYS IT IS: the :ID covers the manifest and every entry, and is recomputed on read.
(let* ((good (%pea-read-file *out*))
       (p (pea-from-octets good))
       (body (%pea-sort-entries (remove "manifest" (pea-entries p) :key #'car :test #'string=)))
       (src (find-if (lambda (e) (%pea-prefix-p "source/" (car e))) body)))
  (check "the :id is a SHA-256" (= (length (pea-id p)) 64))
  (check "the SHA-256 of \"abc\""
         (string= (%pea-hex (pea-sha256 (%pea-octets-of-string "abc")))
                  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"))
  (flet ((reencode (manifest entries)
           (pea-encode (cons (cons "manifest" (%pea-octets-of-string (%pea-manifest-text manifest))) entries))))
    (let ((flipped (mapcar (lambda (e) (if (eq e src)
                                            (let ((v (copy-seq (cdr e)))) (setf (aref v 0) (logxor (aref v 0) 1)) (cons (car e) v))
                                            e))
                           body)))
      (check "a changed byte is refused" (null (ignore-errors (pea-from-octets (reencode (pea-manifest p) flipped))))))
    (let ((m (copy-list (pea-manifest p))))
      (setf (getf m :depends-on) (list "something-else"))
      (check "a changed manifest is refused" (null (ignore-errors (pea-from-octets (reencode m body))))))
    (let ((m (copy-list (pea-manifest p))))
      (setf (getf m :source-id) (pea-id p))
      (setf (getf m :id) (%pea-id m body))
      (check "a :source-id that is not its source's is refused" (null (ignore-errors (pea-from-octets (reencode m body))))))))

;;; --- a library with its files beside its .asd ------------------------------

(put "flat/flat.asd" "(defsystem \"flat\" :components ((:file \"one\")))")
(put "flat/one.lisp" "(defvar cl-user::*flat* 1)")
(check "a pea that would hold no source file is an error"
       (and (null (ignore-errors (pea-pack (tmp "flat.pea") (tmp "flat/") :systems '("flat"))))
            (null (probe-file (tmp "flat.pea")))))
(pea-pack (tmp "flat.pea") (tmp "flat/") :systems '("flat")
          :layers (list (cons '(:kind :bytecode :format "test-text" :abi 1 :root "tt/1/")
                              (list (cons "one.lisp" (%pea-octets-of-string "(defvar cl-user::*flat* 2)"))
                                    (cons ".bodies" (%pea-octets-of-string "the layer's own"))))))
(check "the source of a compiled layer's file is in the pea"
       (equal (remove-if-not (lambda (n) (%pea-prefix-p "source/" n))
                             (mapcar #'car (pea-decode (%pea-read-file (tmp "flat.pea")))))
              '("source/flat.asd" "source/one.lisp")))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
