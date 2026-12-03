;;;; mvm/build-ios-app.lisp -- an iPhone app, made with no Apple tool: its executable, its Info.plist, its bundle.
;;;;
;;;;   MODUS_IOS_IMAGE=modus.elf MODUS_IOS_APP=Modus.app sbcl --dynamic-space-size 4096 --script mvm/build-ios-app.lisp
;;;;
;;;; What host/ios/build-ios.sh makes with clang, ld and actool, made here from source: host/macos/shim.lisp with
;;;; host/ios/shim-ios.lisp over it (the iPhone's host: UIKit beside the image, the scene, the frame clock, the
;;;; screen's pixels, the mailbox), compiled by mvm/macho-cc.lisp and written with the image into a Mach-O by
;;;; mvm/macho-writer.lisp, which signs it ad hoc -- all the Simulator asks.  The window, the view and the input are
;;;; the image's own (vessel's darwin-host.lisp).  The image is kiln's iOS layout (MODUS_PCREL=1), placed at a slide
;;;; above the Mac's shared cache, as kiln's Mac runner places it.
;;;;
;;;; Knobs:
;;;;   MODUS_IOS_IMAGE      the image (an aarch64 ELF, the iOS layout)
;;;;   MODUS_IOS_APP        the bundle to make (a directory, made afresh)
;;;;   MODUS_IOS_SLIDE      where the image is placed, hex, from its link address (default 300000000)
;;;;   MODUS_IOS_BUNDLE_ID  default org.modus-lisp.modus;  MODUS_IOS_NAME  default modus
;;;;   MODUS_IOS_FILES      files and directories copied into the bundle (space-separated): the world, its args
;;;;   MODUS_IOS_ROTATES    1: the app turns with the phone
;;;;   MODUS_IOS_ICON       the app's icon, a square PNG (1024 x 1024 is best): loose files the plist names
;;;;                        (CFBundleIcons), which the system scales -- no asset catalog, so no actool
;;;;   MODUS_NATRIUM        natrium's checkout (SHA-256, for the signature)
;;;;
;;;; Not yet: the device (its image runs in place: signed segments of its own), the TV, an icon.

(defun ios-env (name &optional default)
  (let ((v #+sbcl (sb-ext:posix-getenv name) #-sbcl (uiop:getenv name)))
    (if (and v (plusp (length v))) v default)))

(defparameter *ios-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(let ((nat (or (ios-env "MODUS_NATRIUM")
               (namestring (merge-pathnames "../natrium/" *ios-tree*)))))
  (unless (find-package "NATRIUM")
    (dolist (f '("src/gossamer.lisp" "src/packages.lisp" "src/util.lisp" "src/sha256.lisp"))
      (load (concatenate 'string (string-right-trim "/" nat) "/" f)))))

(load (merge-pathnames "mvm/macho-cc.lisp" *ios-tree*))
(load (merge-pathnames "mvm/macho-writer.lisp" *ios-tree*))

(defun ios-sha256 (octets start end)
  (let ((st (funcall (find-symbol "MAKE-SHA256-STATE" "NATRIUM"))))
    (funcall (find-symbol "SHA256-UPDATE" "NATRIUM") st octets :start start :end end)
    (funcall (find-symbol "SHA256-FINAL-INTO" "NATRIUM") st (make-array 32 :element-type '(unsigned-byte 8)))))

(defun ios-read (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8)))) (read-sequence b s) b)))

(defun ios-write (path bytes)
  (with-open-file (o path :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
    (write-sequence bytes o)))

(defun ios-copy (from to)
  "FROM (a file, or a directory and all in it) copied to TO."
  (let ((dir (probe-file (concatenate 'string (string-right-trim "/" from) "/"))))
    (if (and dir (null (pathname-name dir)))
        (dolist (f (directory (merge-pathnames "**/*.*" dir)))
          (unless (null (pathname-name f))
            (let ((rel (enough-namestring f dir)))
              (ensure-directories-exist (concatenate 'string to "/" rel))
              (ios-copy (namestring f) (concatenate 'string to "/" rel)))))
        (ios-write to (ios-read from)))))

(defun ios-executable (path)
  "PATH marked executable (rwxr-xr-x)."
  #+sbcl (progn (require :sb-posix) (funcall (find-symbol "CHMOD" "SB-POSIX") path #o755))
  #-sbcl (uiop:run-program (list "/bin/chmod" "755" path)))

(defun ios-plist (bundle-id name rotates &optional icon)
  (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\"><dict>
  <key>CFBundleIdentifier</key><string>~a</string>
  <key>CFBundleExecutable</key><string>modus</string>
  <key>CFBundleName</key><string>~a</string>
  <key>CFBundleDisplayName</key><string>~a</string>
  <key>CFBundlePackageType</key><string>APPL</string>
  <key>CFBundleVersion</key><string>1</string>
  <key>CFBundleShortVersionString</key><string>0.1</string>
  <key>MinimumOSVersion</key><string>18.0</string>
  <key>LSRequiresIPhoneOS</key><true/>
  <key>NSMicrophoneUsageDescription</key><string>~a listens when you ask it to.</string>
  <key>NSCameraUsageDescription</key><string>~a takes photos and video when you ask it to.</string>
  <key>NSLocationWhenInUseUsageDescription</key><string>~a uses where you are when you ask.</string>
  <key>NSMotionUsageDescription</key><string>~a follows your head through your headphones.</string>
  <key>NSLocalNetworkUsageDescription</key><string>~a connects to computers on your network.</string>
  <key>NSBluetoothAlwaysUsageDescription</key><string>~a talks with phones nearby over Bluetooth.</string>
  <key>NSSpeechRecognitionUsageDescription</key><string>~a turns what you say into text.</string>
~:[~;  <key>UISupportedInterfaceOrientations</key><array><string>UIInterfaceOrientationPortrait</string><string>UIInterfaceOrientationLandscapeLeft</string><string>UIInterfaceOrientationLandscapeRight</string></array>
~]~:[~;  <key>CFBundleIcons</key><dict><key>CFBundlePrimaryIcon</key><dict>
    <key>CFBundleIconFiles</key><array><string>AppIcon60x60</string></array></dict></dict>
  <key>CFBundleIcons~~ipad</key><dict><key>CFBundlePrimaryIcon</key><dict>
    <key>CFBundleIconFiles</key><array><string>AppIcon60x60</string><string>AppIcon76x76</string></array></dict></dict>
~]  <key>UILaunchScreen</key><dict/>
  <key>UIFileSharingEnabled</key><true/>
  <key>LSSupportsOpeningDocumentsInPlace</key><true/>
  <key>UIDeviceFamily</key><array><integer>1</integer><integer>2</integer></array>
  <key>UIApplicationSceneManifest</key><dict>
    <key>UIApplicationSupportsMultipleScenes</key><false/>
    <key>UISceneConfigurations</key><dict>
      <key>UIWindowSceneSessionRoleApplication</key><array><dict>
        <key>UISceneConfigurationName</key><string>Default</string>
        <key>UISceneDelegateClassName</key><string>ModusSceneDelegate</string>
      </dict></array>
    </dict>
  </dict>
  <key>CFBundleSupportedPlatforms</key><array><string>iPhoneSimulator</string></array>
</dict></plist>
" bundle-id name name name name name name name name name rotates icon))

(in-package :modus.macho)

(let* ((image-path (or (cl-user::ios-env "MODUS_IOS_IMAGE") (error "build-ios-app: set MODUS_IOS_IMAGE")))
       (app (string-right-trim "/" (or (cl-user::ios-env "MODUS_IOS_APP") (error "build-ios-app: set MODUS_IOS_APP"))))
       (slide (parse-integer (cl-user::ios-env "MODUS_IOS_SLIDE" "300000000") :radix 16))
       (bundle-id (cl-user::ios-env "MODUS_IOS_BUNDLE_ID" "org.modus-lisp.modus"))
       (name (cl-user::ios-env "MODUS_IOS_NAME" "modus"))
       (base (read-shim-file (merge-pathnames "host/macos/shim.lisp" cl-user::*ios-tree*)))
       (ios (read-shim-file (merge-pathnames "host/ios/shim-ios.lisp" cl-user::*ios-tree*)))
       ;; the iPhone's definitions replace the Mac CLI's of the same names (a function, a string, a variable)
       (replaced (loop for f in ios unless (eq (car f) 'defmacro) collect (second f)))
       (forms (append (remove-if (lambda (f) (and (not (eq (car f) 'defmacro)) (member (second f) replaced))) base)
                      (list (list 'defconst 'default-slide slide))
                      ios))
       (obj (compile-shim forms))
       (elf (cl-user::ios-read image-path))
       (sha #'cl-user::ios-sha256))
  #+modus (funcall (find-symbol "JIT-EAGER" "MODUS"))
  (multiple-value-bind (bytes layout)
      ;; THE SIMULATOR'S ENTITLEMENTS, in a section of the binary as Xcode puts them: without an application
      ;; identifier and its keychain group every keychain write is refused (errSecMissingEntitlement)
      (build-macho obj elf :ident "modus" :sha256 sha :platform 7 :minos #x00120000 :sdk #x001B0200
                           :entitlements (map '(vector (unsigned-byte 8)) #'char-code
                                              (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\"><dict>
  <key>application-identifier</key><string>SIMULATOR.~a</string>
  <key>keychain-access-groups</key><array><string>SIMULATOR.~a</string></array>
</dict></plist>
" bundle-id bundle-id)))
    (declare (ignore layout))
    (verify-macho bytes sha :elf elf)
    ;; THE BUNDLE, made afresh: the executable, its Info.plist, and the files the image is run with
    (when (probe-file (concatenate 'string app "/"))
      #+sbcl (sb-ext:delete-directory (concatenate 'string app "/") :recursive t))
    (ensure-directories-exist (concatenate 'string app "/"))
    (cl-user::ios-write (concatenate 'string app "/modus") bytes)
    (cl-user::ios-executable (concatenate 'string app "/modus"))
    (with-open-file (o (concatenate 'string app "/Info.plist") :direction :output :if-exists :supersede)
      (write-string (cl-user::ios-plist bundle-id name (equal (cl-user::ios-env "MODUS_IOS_ROTATES") "1")
                                        (cl-user::ios-env "MODUS_IOS_ICON"))
                    o))
    ;; THE ICON: the one picture under each name the plist gives, at each scale; the system scales it to fit
    (let ((icon (cl-user::ios-env "MODUS_IOS_ICON")))
      (when icon
        (dolist (f '("AppIcon60x60@2x.png" "AppIcon60x60@3x.png" "AppIcon76x76@2x~ipad.png" "AppIcon60x60@2x~ipad.png"))
          (cl-user::ios-copy icon (concatenate 'string app "/" f)))))
    (dolist (f (let ((s (cl-user::ios-env "MODUS_IOS_FILES" "")))
                 (loop with start = 0 for sp = (position #\Space s :start start)
                       for w = (subseq s start sp) when (plusp (length w)) collect w
                       while sp do (setf start (1+ sp)))))
      (cl-user::ios-copy f (concatenate 'string app "/" (file-namestring (string-right-trim "/" f)))))
    (format t "~&build-ios-app: ~A (~D bytes, host code ~D bytes, ~D imports); verified~%"
            app (length bytes) (* 4 (length (shim-object-text obj))) (length (shim-object-imports obj)))))
