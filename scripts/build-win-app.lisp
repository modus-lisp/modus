;;;; build-win-app.lisp -- a Windows app of its own: one .exe holding modus, your saved core,
;;;; and how to start it, with its name, icon and version, and no console window.
;;;;
;;;;   modus-windows-x64.exe --script src\modus\scripts\build-win-app.lisp ^
;;;;       --core hello.core --run "(app)" --name Hello --icon hello.png --out Hello.exe
;;;;
;;;; (or sbcl --script, or modus-linux-x64 --script, with --exe naming the modus-windows-x64.exe
;;;; that saved the core: the output is the same bytes on every host.)  docs/windows-app.md
;;;; has the walk-through.
;;;;
;;;; THE OUTPUT is the executable --exe (default: the one running this script, on Windows),
;;;; with
;;;;   - its subsystem GUI, so Windows starts it with no console (--console keeps one);
;;;;   - a .rsrc section: the manifest (Common Controls 6, so Win32's controls are drawn in
;;;;     the current style; per-monitor DPI; Windows 10 and 11), the icon (--icon), and the
;;;;     version information Explorer and Task Manager show (--name, --version, --company,
;;;;     --description);
;;;;   - two segments after it (scripts/ape-segments.lisp's trailer): core, which the image
;;;;     restores at start-up as if it had been given --core (boot/boot-win64.lisp,
;;;;     %W32-SELF-CORE-HANDLE), and args, a command line that goes ahead of the arguments
;;;;     it is started with (%CLI-COLLECT-ARGV): --run FORM is --eval FORM, --args TEXT any.
;;;;
;;;; A core only loads in the build of modus that saved it, so --exe must be that file.  An
;;;; --exe that already carries segments or resources (a kiln bundle, an earlier app) is
;;;; cut back to its last section first.
;;;;
;;;; Flags:
;;;;   --out FILE          the app (required)
;;;;   --core FILE         the core to start (without one, the app starts as modus does)
;;;;   --run FORM          evaluated at start-up (--eval FORM); repeatable
;;;;   --args TEXT         more start-up arguments, as a command line
;;;;   --exe FILE          the modus-windows-x64.exe to start from
;;;;   --name NAME         the product name (default: --out's name)
;;;;   --description TEXT  what Task Manager and the taskbar call it (default: the name)
;;;;   --version A.B.C.D   default 1.0.0.0
;;;;   --company TEXT
;;;;   --icon FILE         a .ico, or a square .png of at most 256 x 256
;;;;   --console           keep the console subsystem

;; APE-TRAILER: the segments' trailer
(load (merge-pathnames "ape-segments.lisp" (make-pathname :name nil :type nil :defaults *load-truename*)))

(defun die (fmt &rest args)
  (format *error-output* "~&build-win-app: ~?~%" fmt args)
  (finish-output *error-output*)
  (funcall (find-symbol "EXIT" "SB-EXT") :code 1))

(defun script-args ()
  (let* ((s (find-symbol "*POSIX-ARGV*" "SB-EXT"))
         (argv (and s (symbol-value s)))
         (tail (member-if (lambda (a) (search "build-win-app" a)) argv)))
    (if tail (cdr tail) (cdr argv))))

;;; ---- options -------------------------------------------------------------------------------

(defvar *opts* (make-hash-table :test 'equal))
(defvar *runs* nil)

(let ((args (script-args)))
  (loop while args
        do (let ((a (pop args)))
             (cond ((string= a "--console") (setf (gethash "--console" *opts*) t))
                   ((string= a "--run")
                    (unless args (die "--run needs a form"))
                    (push (pop args) *runs*))
                   ((member a '("--out" "--core" "--args" "--exe" "--name" "--description"
                                "--version" "--company" "--icon")
                            :test #'string=)
                    (unless args (die "~a needs a value" a))
                    (setf (gethash a *opts*) (pop args)))
                   (t (die "unknown flag ~a (the file's header lists them)" a))))))

(defun opt (name &optional default) (gethash name *opts* default))

;;; ---- bytes ---------------------------------------------------------------------------------

(defun read-octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8) :if-does-not-exist nil)
    (unless s (die "no file ~a" path))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence b s)
      b)))

(defun u16 (b i) (+ (aref b i) (ash (aref b (+ i 1)) 8)))
(defun u32 (b i) (+ (u16 b i) (ash (u16 b (+ i 2)) 16)))
(defun be32 (b i) (+ (ash (aref b i) 24) (ash (aref b (+ i 1)) 16) (ash (aref b (+ i 2)) 8) (aref b (+ i 3))))
(defun put16 (b i v) (setf (aref b i) (ldb (byte 8 0) v) (aref b (+ i 1)) (ldb (byte 8 8) v)))
(defun put32 (b i v) (put16 b i (ldb (byte 16 0) v)) (put16 b (+ i 2) (ldb (byte 16 16) v)))
(defun align (n a) (* a (ceiling n a)))

(defun octets (&rest parts)
  "One octet vector from PARTS: octet vectors, lists of octets."
  (let* ((n (reduce #'+ parts :key #'length))
         (out (make-array n :element-type '(unsigned-byte 8))) (at 0))
    (dolist (p parts out)
      (replace out (coerce p '(vector (unsigned-byte 8))) :start1 at)
      (incf at (length p)))))

(defun le16 (v) (list (ldb (byte 8 0) v) (ldb (byte 8 8) v)))
(defun le32 (v) (append (le16 (ldb (byte 16 0) v)) (le16 (ldb (byte 16 16) v))))
(defun ascii (s) (map '(vector (unsigned-byte 8)) #'char-code s))
(defun utf16z (s)
  "S as UTF-16LE with a terminating NUL (the characters here are all in the BMP)."
  (let ((out (make-array (* 2 (1+ (length s))) :element-type '(unsigned-byte 8) :initial-element 0)))
    (loop for c across s for i from 0 do (put16 out (* 2 i) (char-code c)))
    out))
(defun pad4 (v) (octets v (make-list (- (align (length v) 4) (length v)) :initial-element 0)))

(defun split (ch s)
  (loop with start = 0
        for p = (position ch s :start start)
        collect (subseq s start p)
        while p do (setq start (1+ p))))

;;; ---- the manifest --------------------------------------------------------------------------

(defun xml-escape (s)
  (with-output-to-string (o)
    (loop for c across s
          do (case c (#\& (write-string "&amp;" o)) (#\< (write-string "&lt;" o))
                     (#\> (write-string "&gt;" o)) (#\" (write-string "&quot;" o))
                     (t (write-char c o))))))

(defun manifest (name version)
  (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?>
<assembly manifestVersion=\"1.0\" xmlns=\"urn:schemas-microsoft-com:asm.v1\">
  <assemblyIdentity type=\"win32\" name=\"~a\" version=\"~a\" processorArchitecture=\"amd64\"/>
  <dependency>
    <dependentAssembly>
      <assemblyIdentity type=\"win32\" name=\"Microsoft.Windows.Common-Controls\" version=\"6.0.0.0\"
        processorArchitecture=\"*\" publicKeyToken=\"6595b64144ccf1df\" language=\"*\"/>
    </dependentAssembly>
  </dependency>
  <compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\">
    <application>
      <supportedOS Id=\"{8e0f7a12-bfb3-4fe8-b9a5-48fd50a15a9a}\"/>
      <maxversiontested Id=\"10.0.22621.0\"/>
    </application>
  </compatibility>
  <application xmlns=\"urn:schemas-microsoft-com:asm.v3\">
    <windowsSettings>
      <dpiAware xmlns=\"http://schemas.microsoft.com/SMI/2005/WindowsSettings\">true/pm</dpiAware>
      <dpiAwareness xmlns=\"http://schemas.microsoft.com/SMI/2016/WindowsSettings\">PerMonitorV2</dpiAwareness>
    </windowsSettings>
  </application>
  <trustInfo xmlns=\"urn:schemas-microsoft-com:asm.v2\">
    <security><requestedPrivileges>
      <requestedExecutionLevel level=\"asInvoker\" uiAccess=\"false\"/>
    </requestedPrivileges></security>
  </trustInfo>
</assembly>
"
          (xml-escape (remove-if-not (lambda (c) (or (alphanumericp c) (find c "._-"))) name))
          version))

;;; ---- the icon ------------------------------------------------------------------------------

(defun icon-images (path)
  "((WIDTH HEIGHT COLORS PLANES BITS . BYTES) ...) from a .ico or a .png."
  (let ((b (read-octets path)))
    (cond ((and (> (length b) 24) (= (aref b 0) #x89) (= (aref b 1) 80) (= (aref b 2) 78) (= (aref b 3) 71))
           (let ((w (be32 b 16)) (h (be32 b 20)))
             (unless (and (= w h) (<= w 256)) (die "~a: a PNG icon must be square, at most 256 x 256 (it is ~a x ~a)" path w h))
             (list (list* w h 0 1 32 b))))
          ((and (> (length b) 6) (= (u16 b 0) 0) (= (u16 b 2) 1))
           (loop for i below (u16 b 4)
                 for e = (+ 6 (* 16 i))
                 collect (let ((w (aref b e)) (h (aref b (+ e 1))))
                           (list* (if (= w 0) 256 w) (if (= h 0) 256 h) (aref b (+ e 2)) (u16 b (+ e 4))
                                  (u16 b (+ e 6))
                                  (subseq b (u32 b (+ e 12)) (+ (u32 b (+ e 12)) (u32 b (+ e 8))))))))
          (t (die "~a is neither a .png nor a .ico" path)))))

(defun group-icon (images)
  (apply #'octets (le16 0) (le16 1) (le16 (length images))
         (loop for (w h colors planes bits . bytes) in images
               for id from 1
               collect (append (list (if (= w 256) 0 w) (if (= h 256) 0 h) colors 0)
                               (le16 planes) (le16 bits) (le32 (length bytes)) (le16 id)))))

;;; ---- version information -------------------------------------------------------------------

(defun vs-node (key value type children &optional (value-length nil))
  "A VS_VERSIONINFO node: wLength, wValueLength, wType, the key, padding, the value,
   padding, the children (each 4-byte aligned)."
  (let* ((head-key (pad4 (octets '(0 0 0 0 0 0) (utf16z key))))
         (val (if value (pad4 value) #()))
         (kids (if children (apply #'octets (mapcar #'pad4 children)) #()))
         (node (octets head-key val kids))
         (vlen (or value-length (if value (length value) 0))))
    (put16 node 0 (length node))
    (put16 node 2 vlen)
    (put16 node 4 type)
    node))

(defun version-info (name description version company)
  (let* ((parts (let ((v (mapcar (lambda (p) (or (parse-integer p :junk-allowed t) 0))
                                 (split #\. version))))
                  (append v (make-list (max 0 (- 4 (length v))) :initial-element 0))))
         (ms (+ (ash (first parts) 16) (second parts)))
         (ls (+ (ash (third parts) 16) (fourth parts)))
         (fixed (octets (le32 #xFEEF04BD) (le32 #x00010000) (le32 ms) (le32 ls) (le32 ms) (le32 ls)
                        (le32 #x3F) (le32 0) (le32 #x40004) (le32 1) (le32 0) (le32 0) (le32 0)))
         (strings (loop for (k v) on (list "CompanyName" company "FileDescription" description
                                           "FileVersion" version "InternalName" name
                                           "OriginalFilename" (concatenate 'string name ".exe")
                                           "ProductName" name "ProductVersion" version)
                                by #'cddr
                        when (and v (plusp (length v)))
                          collect (vs-node k (utf16z v) 1 nil (1+ (length v))))))
    (vs-node "VS_VERSION_INFO" fixed 0
             (list (vs-node "StringFileInfo" nil 1 (list (vs-node "040904B0" nil 1 strings)))
                   (vs-node "VarFileInfo" nil 1
                            (list (vs-node "Translation" (octets (le16 #x0409) (le16 #x04B0)) 0 nil)))))))

;;; ---- the resource section ------------------------------------------------------------------

(defun resource-section (rva resources)
  "The bytes of a .rsrc section at RVA holding RESOURCES, ((TYPE ID . BYTES) ...), every one
   in language 0x409: the type, name and language directories, the data entries, the data."
  (let* ((types (sort (remove-duplicates (mapcar #'first resources)) #'<))
         (by-type (loop for ty in types
                        collect (cons ty (sort (remove-if-not (lambda (r) (= (first r) ty)) resources)
                                               #'< :key #'second))))
         (n-res (length resources))
         ;; directory sizes: a directory is 16 bytes and 8 per entry
         (root-size (+ 16 (* 8 (length types))))
         (name-dirs-size (loop for (nil . rs) in by-type sum (+ 16 (* 8 (length rs)))))
         (lang-dirs-size (* n-res (+ 16 8)))
         (entries-at (+ root-size name-dirs-size lang-dirs-size))
         (data-at (align (+ entries-at (* 16 n-res)) 16))
         (data-offsets nil)
         (end data-at))
    (dolist (r resources)
      (push (cons r end) data-offsets)
      (setq end (align (+ end (length (cddr r))) 8)))
    (let ((out (make-array (align end #x200) :element-type '(unsigned-byte 8) :initial-element 0))
          (name-at root-size)
          (lang-at (+ root-size name-dirs-size))
          (entry-at entries-at))
      (flet ((dir (at n) (put16 out (+ at 14) n))
             (ent (at i id off sub) (put32 out (+ at 16 (* 8 i)) id)
               (put32 out (+ at 20 (* 8 i)) (if sub (logior off #x80000000) off))))
        (dir 0 (length types))
        (loop for (ty . rs) in by-type
              for i from 0
              do (ent 0 i ty name-at t)
                 (dir name-at (length rs))
                 (loop for r in rs
                       for j from 0
                       do (ent name-at j (second r) lang-at t)
                          (dir lang-at 1)
                          (ent lang-at 0 #x409 entry-at nil)
                          (let ((d (cdr (assoc r data-offsets :test #'eq))))
                            (put32 out entry-at (+ rva d))
                            (put32 out (+ entry-at 4) (length (cddr r)))
                            (replace out (cddr r) :start1 d))
                          (incf lang-at 24)
                          (incf entry-at 16))
                 (incf name-at (+ 16 (* 8 (length rs))))))
      (values out end))))

;;; ---- the PE --------------------------------------------------------------------------------

(defun pe-layout (b)
  "(PE OPT SECTIONS N END): the offsets of the PE header, the optional header and the
   section table, the number of sections, and the end of the last section's raw data."
  (unless (and (> (length b) #x400) (= (aref b 0) 77) (= (aref b 1) 90))
    (die "--exe is not a Windows executable"))
  (let* ((pe (u32 b #x3C)) (n (u16 b (+ pe 6))) (opt (+ pe 24))
         (sec (+ opt (u16 b (+ pe 20))))
         (end (loop for i below n
                    maximize (+ (u32 b (+ sec (* 40 i) 20)) (u32 b (+ sec (* 40 i) 16))))))
    (unless (and (= (u16 b pe) #x4550) (= (u16 b opt) #x20B))
      (die "--exe is not a 64-bit Windows executable"))
    (list pe opt sec n end)))

(defun drop-rsrc (b layout)
  "B without a .rsrc section it may have, if that is its last: an earlier app as --exe."
  (destructuring-bind (pe opt sec n end) layout
    (declare (ignore end))
    (let ((last (+ sec (* 40 (1- n)))))
      (if (string= (map 'string #'code-char (subseq b last (+ last 5))) ".rsrc")
          (let ((b (copy-seq b)))
            (put16 b (+ pe 6) (1- n))
            (put32 b (+ opt 56) (u32 b (+ last 12)))            ; SizeOfImage: up to it
            (put32 b (+ opt 112 16) 0) (put32 b (+ opt 112 20) 0)
            (fill b 0 :start last :end (+ last 40))
            (subseq b 0 (u32 b (+ last 20))))
          b))))

(defun build-app ()
  (let* ((out (or (opt "--out") (die "--out FILE is required")))
         (exe (or (opt "--exe")
                  (let ((f (and (find-package "MODUS-INT") (find-symbol "%APE-SELF-PATH" "MODUS-INT"))))
                    (and f (fboundp f) (funcall f)))
                  (die "--exe FILE is required here (the modus-windows-x64.exe that saved the core)")))
         (b0 (read-octets exe))
         (b (drop-rsrc b0 (pe-layout b0)))
         (layout (pe-layout b))
         (leaf (let ((s (substitute #\/ #\\ out)))
                 (subseq s (1+ (or (position #\/ s :from-end t) -1)))))
         (name (or (opt "--name") (subseq leaf 0 (or (position #\. leaf :from-end t) (length leaf)))))
         (version (opt "--version" "1.0.0.0"))
         (images (and (opt "--icon") (icon-images (opt "--icon")))))
    (destructuring-bind (pe opt sec n end) layout
      (when (> (+ sec (* 40 (1+ n))) (u32 b (+ opt 60)))
        (die "--exe has no room for another section header"))
      (let* ((rva (align (u32 b (+ opt 56)) #x1000))          ; after SizeOfImage
             (raw (align end #x200))
             (resources (append (list (list* 24 1 (ascii (manifest name version)))
                                      (list* 16 1 (version-info name (opt "--description" name) version
                                                                (opt "--company"))))
                                (when images
                                  (cons (list* 14 1 (group-icon images))
                                        (loop for img in images for id from 1
                                              collect (list* 3 id (nthcdr 5 img))))))))
        (multiple-value-bind (rsrc used) (resource-section rva resources)
          (let ((pe-bytes (make-array (+ raw (length rsrc)) :element-type '(unsigned-byte 8)
                                                            :initial-element 0))
                (h (+ sec (* 40 n))))
            (replace pe-bytes b :end2 end)
            (replace pe-bytes rsrc :start1 raw)
            (replace pe-bytes (ascii ".rsrc") :start1 h)
            (put32 pe-bytes (+ h 8) used)                     ; VirtualSize
            (put32 pe-bytes (+ h 12) rva)
            (put32 pe-bytes (+ h 16) (length rsrc))           ; SizeOfRawData
            (put32 pe-bytes (+ h 20) raw)
            (put32 pe-bytes (+ h 36) #x40000040)              ; INITIALIZED_DATA | READ
            (put16 pe-bytes (+ pe 6) (1+ n))
            (put32 pe-bytes (+ opt 8) (+ (u32 pe-bytes (+ opt 8)) (length rsrc)))
            (put32 pe-bytes (+ opt 56) (align (+ rva used) #x1000))
            (put32 pe-bytes (+ opt 112 16) rva)               ; DataDirectory[2]: resources
            (put32 pe-bytes (+ opt 112 20) used)
            (unless (opt "--console") (put16 pe-bytes (+ opt 68) 2))
            (let* ((args (format nil "~{--eval ~s~^ ~}~@[ ~a~]"
                                 (reverse *runs*) (opt "--args")))
                   (segments (append (when (plusp (length (string-trim " " args)))
                                       (list (cons "args" (ascii (string-trim " " args)))))
                                     (when (opt "--core")
                                       (list (cons "core" (read-octets (opt "--core")))))))
                   (whole (if segments (ape-trailer pe-bytes segments) pe-bytes)))
              (with-open-file (s out :direction :output :element-type '(unsigned-byte 8)
                                     :if-exists :supersede)
                (write-sequence whole s))
              (format t "~&build-win-app: ~a, ~:d bytes: ~a~@[, core ~:d bytes~]~@[, icon~*~]~:[~;, console~]~@[, starts with ~a~]~%"
                      out (length whole) name
                      (and (opt "--core") (length (cdr (assoc "core" segments :test #'string=))))
                      images (opt "--console")
                      (and (assoc "args" segments :test #'string=) args)))))))))

(build-app)
