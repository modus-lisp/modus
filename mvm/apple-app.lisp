;;;; mvm/apple-app.lisp -- what mvm/build-ios-app.lisp and mvm/build-mac-app.lisp share: the environment's knobs,
;;;; natrium's SHA-256 for the signature, files, and the host's source -- host/macos/shim.lisp with the app's layers
;;;; over it (host/apple/shim-app.lisp, then the platform's), a definition in a later layer replacing an earlier one
;;;; of the same name.  Loaded by them; it builds nothing itself.

(defun app-env (name &optional default)
  (let ((v #+sbcl (sb-ext:posix-getenv name) #-sbcl (uiop:getenv name)))
    (if (and v (plusp (length v))) v default)))

(defparameter *app-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(let ((nat (or (app-env "MODUS_NATRIUM")
               (namestring (merge-pathnames "../natrium/" *app-tree*)))))
  (unless (find-package "NATRIUM")
    (dolist (f '("src/gossamer.lisp" "src/packages.lisp" "src/util.lisp" "src/sha256.lisp"))
      (load (concatenate 'string (string-right-trim "/" nat) "/" f)))))

(load (merge-pathnames "mvm/macho-cc.lisp" *app-tree*))
(load (merge-pathnames "mvm/macho-writer.lisp" *app-tree*))

(defun app-sha256 (octets start end)
  (let ((st (funcall (find-symbol "MAKE-SHA256-STATE" "NATRIUM"))))
    (funcall (find-symbol "SHA256-UPDATE" "NATRIUM") st octets :start start :end end)
    (funcall (find-symbol "SHA256-FINAL-INTO" "NATRIUM") st (make-array 32 :element-type '(unsigned-byte 8)))))

(defun app-read (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8)))) (read-sequence b s) b)))

(defun app-write (path bytes)
  (with-open-file (o path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence bytes o)))

(defun app-copy (from to)
  "FROM (a file, or a directory and all in it) copied to TO."
  (let ((dir (probe-file (concatenate 'string (string-right-trim "/" from) "/"))))
    (if (and dir (null (pathname-name dir)))
        (dolist (f (directory (merge-pathnames "**/*.*" dir)))
          (unless (null (pathname-name f))
            (let ((rel (enough-namestring f dir)))
              (ensure-directories-exist (concatenate 'string to "/" rel))
              (app-copy (namestring f) (concatenate 'string to "/" rel)))))
        (app-write to (app-read from)))))

(defun app-executable (path)
  "PATH marked executable (rwxr-xr-x)."
  #+sbcl (progn (require :sb-posix) (funcall (find-symbol "CHMOD" "SB-POSIX") path #o755))
  #-sbcl (uiop:run-program (list "/bin/chmod" "755" path)))

;;; ---- running in place: the image's segments (host/macos/image-segments.sh's, from Lisp) -----------------------------

(defun app-u (buf at n) (let ((v 0)) (dotimes (i n v) (setf v (logior v (ash (aref buf (+ at i)) (* 8 i)))))))

(defun app-elf-symbol (elf name)
  "The value of the symbol NAME in ELF's symbol table, or NIL."
  (let* ((shoff (app-u elf #x28 8)) (shentsize (app-u elf #x3A 2)) (shnum (app-u elf #x3C 2)))
    (dotimes (i shnum)
      (let ((sh (+ shoff (* i shentsize))))
        (when (= (app-u elf (+ sh 4) 4) 2)                              ; SHT_SYMTAB
          (let* ((off (app-u elf (+ sh 24) 8)) (size (app-u elf (+ sh 32) 8)) (entsize (app-u elf (+ sh 56) 8))
                 (strsh (+ shoff (* (app-u elf (+ sh 40) 4) shentsize))) (stroff (app-u elf (+ strsh 24) 8)))
            (loop for at from off below (+ off size) by entsize
                  do (let* ((n (+ stroff (app-u elf at 4))) (e (position 0 elf :start n)))
                       (when (and (= (- e n) (length name))
                                  (string= name (map 'string #'code-char (subseq elf n e))))
                         (return-from app-elf-symbol (app-u elf (+ at 8) 8)))))))))
    nil))

(defun app-in-place-segments (elf &key core (place 0))
  "ELF's segments for running in place, each (name sect vmaddr vmsize bytes prot label) as BUILD-MACHO's IN-PLACE
   takes them, PLACE above where they were linked; with CORE (a snapshot's octets, lib/save-image.lisp) its compiled
   code as __MODUSC at the arena's base.  A second value: whether there was code to preload."
  (let* ((p 16384) (ph (app-u elf 32 8))
         (vaddr (app-u elf (+ ph 16) 8)) (filesz (app-u elf (+ ph 32) 8)) (memsz (app-u elf (+ ph 40) 8))
         (round (lambda (n) (* p (ceiling n p))))
         (span (funcall round filesz)) (tail (- (funcall round memsz) span))
         (segs (list (list "__MODUSS" "__slot" (+ place (- vaddr p)) p nil 3 'modus-slot)
                     (list "__MODUS" "__image" (+ place vaddr) span (subseq elf 0 filesz) 5 'modus-image)))
         (preloaded nil))
    (when (plusp tail)
      (push (list "__MODUSB" "__bss" (+ place vaddr span) tail nil 3 'modus-bss) segs))
    (when (app-elf-symbol elf "MODUS-LAYOUT-REGION-LO")
      (dolist (part '(("REGION" "__MODUSR" modus-region) ("HEAP" "__MODUSH" modus-heap) ("ARENA" "__MODUSA" modus-arena)))
        (destructuring-bind (name seg label) part
          (let ((lo (app-elf-symbol elf (format nil "MODUS-LAYOUT-~a-LO" name)))
                (hi (app-elf-symbol elf (format nil "MODUS-LAYOUT-~a-HI" name))))
            (unless (and (zerop (mod lo p)) (zerop (mod hi p))) (error "in place: ~a is not 16 KB aligned" name))
            (when (and core (string= name "ARENA"))
              ;; the snapshot's header words are fixnums (value << 1); the saving process ran at some slide: its
              ;; region base (#x10000000 in the image's terms) was CONV, the region's link base 16 MB above REGION-LO
              (flet ((cw (at) (ash (app-u core at 8) -1)))
                (let* ((from (cw 8)) (free (cw 32)) (blen (cw 48)) (alo (cw 64)) (abump (cw 72)) (conv (cw 80))
                       (slide (- conv (app-elf-symbol elf "MODUS-LAYOUT-REGION-LO") #x1000000))
                       (code (- abump alo)))
                  (unless (= alo (+ lo slide)) (error "in place: the core's arena is not this image's"))
                  (when (plusp code)
                    (let* ((off (+ 192 4096 (- free from) (* 2 blen))) (cspan (funcall round code)))
                      (push (list "__MODUSC" "__code" (+ place lo) cspan (subseq core off (+ off code)) 5 'modus-core) segs)
                      (setf preloaded t lo (+ lo cspan)))))))
            (push (list seg "__reserve" (+ place lo) (- hi lo) nil 3 label) segs)))))
    ;; the labels as the host's code names them: in the writer's package
    (dolist (seg segs) (setf (seventh seg) (intern (symbol-name (seventh seg)) "MODUS.MACHO")))
    (values (sort segs #'< :key #'third) preloaded)))

(in-package :modus.macho)

(defun cl-user::app-host-forms (&rest layers)
  "host/macos/shim.lisp with LAYERS (paths in the tree, in order) over it: each layer's definitions (a function, a
   string, a variable; not a macro) replace the same names' before it."
  (let ((forms (read-shim-file (merge-pathnames "host/macos/shim.lisp" cl-user::*app-tree*))))
    (dolist (l layers forms)
      (let* ((new (read-shim-file (merge-pathnames l cl-user::*app-tree*)))
             (replaced (loop for f in new unless (eq (car f) 'defmacro) collect (second f))))
        (setf forms (append (remove-if (lambda (f) (and (not (eq (car f) 'defmacro)) (member (second f) replaced)))
                                       forms)
                            new))))))

(in-package :cl-user)
