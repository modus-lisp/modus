;;;; test/cab-mounts.lisp -- a filesystem mounted at a directory under the *CAB-CALL* root.
;;;;
;;;;   ./modus --script test/cab-mounts.lisp      -> CABMOUNT PASS / FAIL
;;;;
;;;; Two in-memory filesystems speaking the *CAB-CALL* protocol: one is the root, one is mounted
;;;; at /Volumes/Pi.  Through CL's own OPEN / PROBE-FILE / DIRECTORY / RENAME-FILE / DELETE-FILE:
;;;; a file under the mount lands in the mounted filesystem under its own path ("/docs/a.txt",
;;;; not "/Volumes/Pi/docs/a.txt") and never in the root; the root's files stay the root's;
;;;; /Volumes and /Volumes/Pi are directories the root never made, and listing / or /Volumes
;;;; shows the next name down; a rename inside the mount works and one across the two fails;
;;;; after CAB-UNMOUNT the mount's paths are the root's again.  And a file of 5 GB on a filesystem that reads
;;;; PARTS: its length, bytes and lines from anywhere in it, never the whole of it asked for.

(defvar *cm-fail* 0)
(defun cm-check (what got want)
  (format t "~&  ~a ~a~%" (if (equalp got want) "ok  " "FAIL") what)
  (unless (equalp got want)
    (format t "       got  ~s~%       want ~s~%" got want)
    (incf *cm-fail*)))

;;; A filesystem in a hash table: path -> byte vector (a file) or :dir.  Paths absolute, no
;;; trailing slash; "/" is always a directory.
(defun cm-norm (p)
  (let* ((p (if (and (plusp (length p)) (char= (char p 0) #\/)) p (concatenate 'string "/" p)))
         (n (length p)))
    (if (and (> n 1) (char= (char p (1- n)) #\/)) (subseq p 0 (1- n)) p)))

(defun cm-parent (p) (let ((i (position #\/ p :from-end t))) (if (and i (> i 0)) (subseq p 0 i) "/")))

(defun cm-make-fs ()
  "A fresh filesystem function, and its table (for looking behind CL's back)."
  (let ((h (make-hash-table :test 'equal)))
    (setf (gethash "/" h) :dir)
    (labels ((mkdirs (p) (unless (gethash p h) (mkdirs (cm-parent p)) (setf (gethash p h) :dir)))
             (put (p pos seq start end)
               (let* ((old (let ((v (gethash p h))) (if (vectorp v) v (vector))))
                      (top (max (length old) (+ pos (- end start))))
                      (nv (make-array top :element-type '(unsigned-byte 8) :initial-element 0)))
                 (replace nv old)
                 (replace nv seq :start1 pos :start2 start :end2 end)
                 (setf (gethash p h) nv)
                 (- end start))))
      (values
       (lambda (op &rest args)
         (let* ((raw (first args)) (p (and (stringp raw) (cm-norm raw))) (v (and p (gethash p h))))
           (ecase op
             (:exists (and v (or (eq v :dir) (not (char= (char raw (1- (length raw))) #\/))) t))
             (:dir-p (eq v :dir))
             (:size (if (vectorp v) (length v) -1))
             (:read (if (vectorp v) v (make-array 0 :element-type '(unsigned-byte 8))))
             (:create (mkdirs (cm-parent p))
              (setf (gethash p h) (make-array 0 :element-type '(unsigned-byte 8))) 0)
             (:write-byte (put p (second args) (vector (third args)) 0 1))
             (:write-bytes (destructuring-bind (pos seq start end) (rest args) (put p pos seq start end)))
             (:mkdir (mkdirs p) 0)
             (:unlink (if v (progn (remhash p h) 0) -1))
             (:rename (let ((to (cm-norm (second args))))
                        (if v (progn (remhash p h) (setf (gethash to h) v) 0) -1)))
             (:readdir (unless (eq v :dir) (error "not a directory: ~a" p))
              (let ((out nil) (pre (if (string= p "/") "/" (concatenate 'string p "/"))))
                (maphash (lambda (k val) (declare (ignore val))
                           (when (and (> (length k) (length pre)) (string= pre k :end2 (length pre))
                                      (not (find #\/ k :start (length pre))))
                             (push (subseq k (length pre)) out)))
                         h)
                (sort out #'string<)))
             (:mtime 0))))
       h))))

(defun cm-write (path text)
  (with-open-file (s path :direction :output :if-exists :supersede :if-does-not-exist :create)
    (write-string text s))
  path)
(defun cm-read (path)
  (with-open-file (s path) (let ((l (read-line s nil nil))) l)))
(defun cm-names (pattern)
  (sort (mapcar (lambda (p) (let ((n (namestring p)))
                              (string-right-trim "/" (subseq n (1+ (or (position #\/ (string-right-trim "/" n) :from-end t) -1))))))
                (directory pattern))
        #'string<))

(multiple-value-bind (root root-h) (cm-make-fs)
  (multiple-value-bind (share share-h) (cm-make-fs)
    (let ((saved modus-int::*cab-call*))
      (unwind-protect
           (progn
             (setq modus-int::*cab-call* root modus-int::*cab-fds* nil)
             (cm-write "/home/notes.txt" "root notes")
             (cm-check "mounting" (modus-int::cab-mount "/Volumes/Pi/" share) "/Volumes/Pi")
             (cm-check "the mount points" (modus-int::cab-mounts) '("/Volumes/Pi"))
             (cm-write "/Volumes/Pi/docs/a.txt" "on the share")
             (cm-check "a file under the mount is the mounted fs's, by its own path"
                       (map 'string #'code-char (gethash "/docs/a.txt" share-h)) "on the share")
             (cm-check "and not the root's" (gethash "/Volumes/Pi/docs/a.txt" root-h) nil)
             (cm-check "read back through the mount" (cm-read "/Volumes/Pi/docs/a.txt") "on the share")
             (cm-check "the root's file is still the root's" (cm-read "/home/notes.txt") "root notes")
             (cm-check "the mount point is a directory" (and (probe-file "/Volumes/Pi/") t) t)
             (cm-check "so is the directory above it, which the root never made"
                       (and (probe-file "/Volumes/") t) t)
             (cm-check "the root never made it" (gethash "/Volumes" root-h) nil)
             (cm-check "listing / shows Volumes beside the root's own" (cm-names "/*/") '("Volumes" "home"))
             (cm-check "listing /Volumes shows the mount" (cm-names "/Volumes/*/") '("Pi"))
             (cm-check "listing the mount point lists the mounted fs's root" (cm-names "/Volumes/Pi/*/") '("docs"))
             (cm-check "file size through the mount"
                       (with-open-file (s "/Volumes/Pi/docs/a.txt" :element-type '(unsigned-byte 8)) (file-length s))
                       12)
             (rename-file "/Volumes/Pi/docs/a.txt" "/Volumes/Pi/docs/b.txt")
             (cm-check "a rename inside the mount" (list (and (gethash "/docs/b.txt" share-h) t) (gethash "/docs/a.txt" share-h))
                       '(t nil))
             (cm-check "a rename across the two filesystems fails"
                       (handler-case (progn (rename-file "/Volumes/Pi/docs/b.txt" "/home/b.txt") :renamed)
                         (error () :refused))
                       :refused)
             (delete-file "/Volumes/Pi/docs/b.txt")
             (cm-check "a delete through the mount" (gethash "/docs/b.txt" share-h) nil)
             (cm-check "unmounting" (modus-int::cab-unmount "/Volumes/Pi") t)
             (cm-check "the mount's paths are the root's again" (and (probe-file "/Volumes/Pi/") t) nil)
             (cm-check "nothing mounted" (modus-int::cab-mounts) nil))
        (setq modus-int::*cab-mounts* nil modus-int::*cab-call* saved modus-int::*cab-fds* nil)))))

;;; A file of 5000000007 bytes, the byte at K being K mod 251, except that a line of text stands at 4000000000
(defvar *cm-asked* 0)
(defun cm-huge (op &rest args)
  (let ((size 5000000007) (text (format nil "~%a line far out~%")))
    (ecase op
      (:exists t) (:dir-p nil) (:size size) (:parts t) (:mtime 0)
      (:read (error "the whole of it"))
      (:read-part (destructuring-bind (pos n) (cdr args)
                    (incf *cm-asked*)
                    ;; from a little before POS on, as from a block kept; 100000 at most
                    (let* ((n (max 0 (min n 100000 (- size pos)))) (v (make-array (+ n 3) :element-type '(unsigned-byte 8))))
                      (dotimes (i n) (let ((k (+ pos i))) (setf (aref v (+ i 3)) (if (<= 4000000000 k (+ 4000000000 (length text) -1)) (char-code (char text (- k 4000000000))) (mod k 251)))))
                      (list v 3 (+ n 3))))))))

(let ((saved modus-int::*cab-call*))
  (unwind-protect
       (progn
         (setq modus-int::*cab-call* #'cm-huge modus-int::*cab-fds* nil)
         (with-open-file (s "/huge" :element-type '(unsigned-byte 8))
           (cm-check "a huge file's length" (file-length s) 5000000007)
           (cm-check "its first bytes" (loop repeat 4 collect (read-byte s)) '(0 1 2 3))
           (file-position s 3000000000)
           (let* ((v (make-array 250000 :element-type '(unsigned-byte 8))) (n (read-sequence v s)))
             (cm-check "many bytes from far out" (list n (loop for i below n count (/= (aref v i) (mod (+ 3000000000 i) 251)))) '(250000 0)))
           (cm-check "and the byte after them" (read-byte s) (mod 3000250000 251))
           (file-position s 5000000000)
           (cm-check "its end" (list (read-sequence (make-array 100 :element-type '(unsigned-byte 8)) s) (read-byte s nil :eof)) '(7 :eof)))
         (with-open-file (s "/huge" :external-format :latin-1)
           (file-position s 4000000001)
           (cm-check "a line far out" (read-line s) "a line far out"))
         (cm-check "few parts asked for" (< *cm-asked* 20) t)
         (cm-check "nothing kept of closed files" modus-int::*cab-fd-parts* nil))
    (setq modus-int::*cab-call* saved modus-int::*cab-fds* nil)))

(format t "~&CABMOUNT ~a~%" (if (zerop *cm-fail*) "PASS" (format nil "FAIL (~d)" *cm-fail*)))
