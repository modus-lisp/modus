;;;; mvm/build-mac-app.lisp -- a Mac app, made with no Apple tool: its executable, its Info.plist, its icon, its bundle.
;;;;
;;;;   MODUS_MAC_IMAGE=modus.elf MODUS_MAC_APP=Modus.app sbcl --dynamic-space-size 8192 --script mvm/build-mac-app.lisp
;;;;
;;;; What host/macos/build-macos.sh IMAGE APP gui makes with clang, swiftc, ld, sips and iconutil, made here from
;;;; source: host/macos/shim.lisp with host/apple/shim-app.lisp and host/macos/shim-mac.lisp over it (AppKit beside the
;;;; image, the app's delegate, the frame clock, the window's pixels, the speaker, the keychain, the mailbox;
;;;; mvm/apple-app.lisp), compiled by mvm/macho-cc.lisp and written with the image into a Mach-O by
;;;; mvm/macho-writer.lisp, which signs it ad hoc.  The window, its view, the mouse, the keys and the menus are the
;;;; image's own (vessel's mac-host.lisp).  The image is the Mac's layout (build-macos-cli.lisp's five settings), run
;;;; where it is linked.
;;;;
;;;; Knobs:
;;;;   MODUS_MAC_IMAGE      the image (an aarch64 ELF, the Darwin layout)
;;;;   MODUS_MAC_APP        the bundle to make (a directory, made afresh)
;;;;   MODUS_MAC_SLIDE      where the image is placed, hex, from its link address (default 0)
;;;;   MODUS_MAC_NAME       the app's name (default modus): the Dock's, the menu bar's, the window's first title
;;;;   MODUS_MAC_BUNDLE_ID  default org.modus-lisp.modus
;;;;   MODUS_MAC_ICON       a square PNG (1024 x 1024 is best), written into the bundle's AppIcon.icns as it is
;;;;   MODUS_MAC_URL_SCHEME a URL scheme ("modus"): a NAME://... link opens the app, and the image hears it
;;;;   MODUS_MAC_OPENS      what the Finder offers to open with it, as UTIs ("public.audio,public.movie"), as an
;;;;                        alternative, never taking a type over from the app that has it
;;;;   MODUS_MAC_FILES      files and directories copied into Contents/Resources (space-separated): the world, its args
;;;;   MODUS_NATRIUM        natrium's checkout (SHA-256, for the signature)

(load (merge-pathnames "apple-app.lisp" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(defun mac-xml (s)
  (with-output-to-string (o)
    (loop for c across s do (case c (#\& (write-string "&amp;" o)) (#\< (write-string "&lt;" o))
                              (#\> (write-string "&gt;" o)) (t (write-char c o))))))

(defun mac-plist (name bundle-id icon scheme opens)
  (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\"><dict>
  <key>CFBundleName</key><string>~a</string>
  <key>CFBundleDisplayName</key><string>~a</string>
  <key>CFBundleIdentifier</key><string>~a</string>
~:[~;  <key>CFBundleIconFile</key><string>AppIcon</string>
~]~@[  <key>CFBundleURLTypes</key><array><dict><key>CFBundleURLName</key><string>~a</string><key>CFBundleURLSchemes</key><array><string>~a</string></array></dict></array>
~]~@[  <key>CFBundleDocumentTypes</key><array><dict><key>CFBundleTypeName</key><string>Media</string><key>CFBundleTypeRole</key><string>Viewer</string><key>LSHandlerRank</key><string>Alternate</string><key>LSItemContentTypes</key><array>~{<string>~a</string>~}</array></dict></array>
~]  <key>CFBundleExecutable</key><string>modus</string>
  <key>CFBundlePackageType</key><string>APPL</string>
  <key>CFBundleShortVersionString</key><string>1.0</string>
  <key>CFBundleVersion</key><string>1</string>
  <key>LSMinimumSystemVersion</key><string>14.0</string>
  <key>NSPrincipalClass</key><string>NSApplication</string>
  <key>NSHighResolutionCapable</key><true/>
  <key>NSMicrophoneUsageDescription</key><string>Listen: the desk hears what you say.</string>
  <key>NSSpeechRecognitionUsageDescription</key><string>Listen: what you say becomes text.</string>
  <key>NSBluetoothAlwaysUsageDescription</key><string>Chat: messages travel to nearby devices over Bluetooth.</string>
  <key>NSCameraUsageDescription</key><string>Camera: photos and video, taken here.</string>
  <key>NSLocalNetworkUsageDescription</key><string>Finding printers, and the computers you connect to, on your network.</string>
  <key>NSLocationUsageDescription</key><string>Where you are, when you ask: the sun's place in your sky, say.</string>
  <key>NSMotionUsageDescription</key><string>Your head, followed through your headphones, so a sound stays where it is as you turn.</string>
</dict></plist>
" (mac-xml name) (mac-xml name) bundle-id icon
  (and scheme bundle-id) scheme
  (and opens (loop with start = 0 for c = (position #\, opens :start start)
                   collect (subseq opens start c) while c do (setf start (1+ c))))))

(defun mac-icns (png)
  "PNG (its octets) as an .icns: one entry, its type by the picture's side (ic10 1024, ic09 512, ic08 256, ic07 128),
   the PNG as it is -- what iconutil writes for each size, and the system scales the one there is."
  (let* ((w (logior (ash (aref png 16) 24) (ash (aref png 17) 16) (ash (aref png 18) 8) (aref png 19)))
         (type (cond ((>= w 1024) "ic10") ((>= w 512) "ic09") ((>= w 256) "ic08") (t "ic07")))
         (n (+ 16 (length png)))
         (out (make-array n :element-type '(unsigned-byte 8))))
    (flet ((tag (at s) (dotimes (i 4) (setf (aref out (+ at i)) (char-code (char s i)))))
           (be32 (at v) (dotimes (i 4) (setf (aref out (+ at i)) (ldb (byte 8 (* 8 (- 3 i))) v)))))
      (tag 0 "icns") (be32 4 n) (tag 8 type) (be32 12 (+ 8 (length png)))
      (replace out png :start1 16))
    out))

(in-package :modus.macho)

(let* ((image-path (or (cl-user::app-env "MODUS_MAC_IMAGE") (error "build-mac-app: set MODUS_MAC_IMAGE")))
       (app (string-right-trim "/" (or (cl-user::app-env "MODUS_MAC_APP") (error "build-mac-app: set MODUS_MAC_APP"))))
       (slide (parse-integer (cl-user::app-env "MODUS_MAC_SLIDE" "0") :radix 16))
       (name (cl-user::app-env "MODUS_MAC_NAME" "modus"))
       (bundle-id (cl-user::app-env "MODUS_MAC_BUNDLE_ID" "org.modus-lisp.modus"))
       (icon (cl-user::app-env "MODUS_MAC_ICON"))
       (forms (list* (list 'defconst 'default-slide slide) '(defconst in-place 0) '(defconst preloaded 0) '(defconst tv 0) '(defconst watch 0)
                    (cl-user::app-host-forms "host/apple/shim-app.lisp" "host/macos/shim-mac.lisp")))
       (obj (compile-shim forms))
       (elf (cl-user::app-read image-path))
       (sha #'cl-user::app-sha256)
       (contents (concatenate 'string app "/Contents/"))
       (res (concatenate 'string contents "Resources/")))
  #+modus (funcall (find-symbol "JIT-EAGER" "MODUS"))
  (multiple-value-bind (bytes layout)
      (build-macho obj elf :ident "modus" :sha256 sha :platform 1 :minos #x000E0000 :sdk #x001A0000)
    (declare (ignore layout))
    (verify-macho bytes sha :elf elf)
    ;; THE BUNDLE, made afresh: the executable, its Info.plist, its icon, and the files the image is run with
    (when (probe-file (concatenate 'string app "/"))
      #+sbcl (sb-ext:delete-directory (concatenate 'string app "/") :recursive t))
    (ensure-directories-exist (concatenate 'string contents "MacOS/"))
    (ensure-directories-exist res)
    (cl-user::app-write (concatenate 'string contents "MacOS/modus") bytes)
    (cl-user::app-executable (concatenate 'string contents "MacOS/modus"))
    (with-open-file (o (concatenate 'string contents "Info.plist") :direction :output :if-exists :supersede)
      (write-string (cl-user::mac-plist name bundle-id icon (cl-user::app-env "MODUS_MAC_URL_SCHEME")
                                        (cl-user::app-env "MODUS_MAC_OPENS"))
                    o))
    (when icon
      (cl-user::app-write (concatenate 'string res "AppIcon.icns") (cl-user::mac-icns (cl-user::app-read icon))))
    (dolist (f (let ((s (cl-user::app-env "MODUS_MAC_FILES" "")))
                 (loop with start = 0 for sp = (position #\Space s :start start)
                       for w = (subseq s start sp) when (plusp (length w)) collect w
                       while sp do (setf start (1+ sp)))))
      (cl-user::app-copy f (concatenate 'string res (file-namestring (string-right-trim "/" f)))))
    (format t "~&build-mac-app: ~A (~D bytes, host code ~D bytes, ~D imports); verified~%"
            app (length bytes) (* 4 (length (shim-object-text obj))) (length (shim-object-imports obj)))))
