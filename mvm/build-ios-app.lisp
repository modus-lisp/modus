;;;; mvm/build-ios-app.lisp -- an iPhone app, made with no Apple tool: its executable, its Info.plist, its bundle.
;;;;
;;;;   MODUS_IOS_IMAGE=modus.elf MODUS_IOS_APP=Modus.app sbcl --dynamic-space-size 4096 --script mvm/build-ios-app.lisp
;;;;
;;;; What host/ios/build-ios.sh makes with clang, ld and actool, made here from source: host/macos/shim.lisp with
;;;; host/apple/shim-app.lisp and host/ios/shim-ios.lisp over it (the iPhone's host: UIKit beside the image, the scene,
;;;; the frame clock, the screen's pixels, the speaker, the keychain, the mailbox; mvm/apple-app.lisp), compiled by mvm/macho-cc.lisp and written with the image into a Mach-O by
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
;;;;   MODUS_IOS_IN_PLACE   1: the image runs in place, from segments of its own (shim-app.lisp's IN-PLACE), as a
;;;;                        device needs; MODUS_IOS_PLACE (hex) puts them that far above their link addresses (above the
;;;;                        Mac's shared cache, for the Simulator); MODUS_CORE a world whose compiled code they carry
;;;;   MODUS_IOS_DEVICE     1: for an iPhone itself (in place, platform iOS): the bundle is left for macho-sign to
;;;;                        sign, with the provisioning profile's entitlements
;;;;   MODUS_IOS_TV         1: the same app for an Apple TV (tvOS, or its Simulator): the desk driven by the remote
;;;;                        (vessel's darwin-host.lisp), HOME in Library/Caches (shim-ios.lisp).  No icon yet: a TV's is
;;;;                        a layered brand-asset set, which only an asset catalog (Assets.car) carries
;;;;   MODUS_IOS_WATCH      1: for the watch: the same host, on watchOS's own UIKit -- private there
;;;;                        (watchOS's public UI is SwiftUI, which only Swift can drive), but the one SwiftUI runs on.
;;;;                        With MODUS_IOS_DEVICE, a real watch: arm64_32, 32-bit pointers in a 4 GB address space -- the
;;;;                        host compiled and written under *ILP32*, its __TEXT just above a 16 KB __PAGEZERO, and the
;;;;                        image (linked above 4 GB, as every hosted layout is) placed below 2 GB by a negative
;;;;                        MODUS_IOS_PLACE (docs/macos-hosting.md, "On a real watch")

(load (merge-pathnames "apple-app.lisp" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))

(defun ios-plist (bundle-id name rotates &optional icon device tv)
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
~:[  <key>LSRequiresIPhoneOS</key><true/>
~;~]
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
  <key>UIDeviceFamily</key><array>~:[<integer>1</integer><integer>2</integer>~;<integer>3</integer>~]</array>
  <key>UIApplicationSceneManifest</key><dict>
    <key>UIApplicationSupportsMultipleScenes</key><false/>
    <key>UISceneConfigurations</key><dict>
      <key>UIWindowSceneSessionRoleApplication</key><array><dict>
        <key>UISceneConfigurationName</key><string>Default</string>
        <key>UISceneDelegateClassName</key><string>ModusSceneDelegate</string>
      </dict></array>
    </dict>
  </dict>
  <key>CFBundleSupportedPlatforms</key><array><string>~a</string></array>
~:[~;  <key>UIRequiredDeviceCapabilities</key><array><string>arm64</string></array>
~]</dict></plist>
" bundle-id name name tv name name name name name name name (and rotates (not tv)) (and icon (not tv)) tv
  (if tv (if device "AppleTVOS" "AppleTVSimulator") (if device "iPhoneOS" "iPhoneSimulator")) device))

(defun watch-plist (bundle-id name device)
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
  <key>MinimumOSVersion</key><string>10.0</string>
  <key>UIDeviceFamily</key><array><integer>4</integer></array>
  <key>CFBundleSupportedPlatforms</key><array><string>~:[WatchSimulator~;WatchOS~]</string></array>
  <key>WKApplication</key><true/>
  <key>WKWatchOnly</key><true/>
  <key>UIApplicationSceneManifest</key><dict>
    <key>UIApplicationSupportsMultipleScenes</key><false/>
    <key>UISceneConfigurations</key><dict>
      <key>UIWindowSceneSessionRoleApplication</key><array><dict>
        <key>UISceneConfigurationName</key><string>Default</string>
        <key>UISceneDelegateClassName</key><string>ModusSceneDelegate</string>
      </dict></array>
    </dict>
  </dict>
</dict></plist>
" bundle-id name name device))

(in-package :modus.macho)

(let* ((image-path (or (cl-user::app-env "MODUS_IOS_IMAGE") (error "build-ios-app: set MODUS_IOS_IMAGE")))
       (app (string-right-trim "/" (or (cl-user::app-env "MODUS_IOS_APP") (error "build-ios-app: set MODUS_IOS_APP"))))
       (slide (parse-integer (cl-user::app-env "MODUS_IOS_SLIDE" "300000000") :radix 16))
       (bundle-id (cl-user::app-env "MODUS_IOS_BUNDLE_ID" "org.modus-lisp.modus"))
       (name (cl-user::app-env "MODUS_IOS_NAME" "modus"))
       (device (equal (cl-user::app-env "MODUS_IOS_DEVICE") "1"))
       (tv (equal (cl-user::app-env "MODUS_IOS_TV") "1"))
       (watch (equal (cl-user::app-env "MODUS_IOS_WATCH") "1"))
       (in-place (or device (equal (cl-user::app-env "MODUS_IOS_IN_PLACE") "1")))
       (place (parse-integer (cl-user::app-env "MODUS_IOS_PLACE" "0") :radix 16))
       (elf (cl-user::app-read image-path))
       (core (let ((c (cl-user::app-env "MODUS_CORE"))) (and in-place c (cl-user::app-read c))))
       (*ilp32* (and watch device)))
  (multiple-value-bind (segments preloaded) (if in-place (cl-user::app-in-place-segments elf :core core :place place)
                                                (values nil nil))
  (let* ((forms (list* (list 'defconst 'default-slide slide)
                       (list 'defconst 'in-place (if in-place 1 0)) (list 'defconst 'preloaded (if preloaded 1 0))
                       (list 'defconst 'tv (if tv 1 0)) (list 'defconst 'watch (if watch 1 0))
                       (cl-user::app-host-forms "host/apple/shim-app.lisp" "host/ios/shim-ios.lisp")))
         (obj (compile-shim forms))
         (sha #'cl-user::app-sha256))
  #+modus (funcall (find-symbol "JIT-EAGER" "MODUS"))
  (multiple-value-bind (bytes layout)
      ;; THE SIMULATOR'S ENTITLEMENTS, in a section of the binary as Xcode puts them: without an application
      ;; identifier and its keychain group every keychain write is refused (errSecMissingEntitlement)
      (build-macho obj elf :ident "modus" :sha256 sha :platform (cond (watch (if device 4 9)) (tv (if device 3 8)) (t (if device 2 7)))
                           :minos (if watch #x000A0000 #x00120000) :sdk #x001B0200
                           :in-place segments :base (if *ilp32* +page+ (+ #x100000000 place))
                           :entitlements (and (not device) (map '(vector (unsigned-byte 8)) #'char-code
                                              (format nil "<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">
<plist version=\"1.0\"><dict>
  <key>application-identifier</key><string>SIMULATOR.~a</string>
  <key>keychain-access-groups</key><array><string>SIMULATOR.~a</string></array>
</dict></plist>
" bundle-id bundle-id))))
    (declare (ignore layout))
    (verify-macho bytes sha :elf (and (not in-place) elf))
    ;; THE BUNDLE, made afresh: the executable, its Info.plist, and the files the image is run with
    (when (probe-file (concatenate 'string app "/"))
      #+sbcl (sb-ext:delete-directory (concatenate 'string app "/") :recursive t))
    (ensure-directories-exist (concatenate 'string app "/"))
    (cl-user::app-write (concatenate 'string app "/modus") bytes)
    (cl-user::app-executable (concatenate 'string app "/modus"))
    (with-open-file (o (concatenate 'string app "/Info.plist") :direction :output :if-exists :supersede)
      (write-string (if watch
                        (cl-user::watch-plist bundle-id name device)
                        (cl-user::ios-plist bundle-id name (equal (cl-user::app-env "MODUS_IOS_ROTATES") "1")
                                            (cl-user::app-env "MODUS_IOS_ICON") device tv))
                    o))
    ;; THE ICON: the one picture under each name the plist gives, at each scale; the system scales it to fit
    (let ((icon (cl-user::app-env "MODUS_IOS_ICON")))
      (when (and icon (not tv) (not watch))
        (dolist (f '("AppIcon60x60@2x.png" "AppIcon60x60@3x.png" "AppIcon76x76@2x~ipad.png" "AppIcon60x60@2x~ipad.png"))
          (cl-user::app-copy icon (concatenate 'string app "/" f)))))
    (dolist (f (let ((s (cl-user::app-env "MODUS_IOS_FILES" "")))
                 (loop with start = 0 for sp = (position #\Space s :start start)
                       for w = (subseq s start sp) when (plusp (length w)) collect w
                       while sp do (setf start (1+ sp)))))
      (cl-user::app-copy f (concatenate 'string app "/" (file-namestring (string-right-trim "/" f)))))
    (format t "~&build-ios-app: ~A (~D bytes, host code ~D bytes, ~D imports); verified~%"
            app (length bytes) (* 4 (length (shim-object-text obj))) (length (shim-object-imports obj)))))))
