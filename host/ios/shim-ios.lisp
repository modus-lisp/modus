;;;; host/ios/shim-ios.lisp -- the iPhone's own part of an app's host (host/apple/shim-app.lisp has the rest): UIKit's
;;;; frameworks, the app's and the scene's delegates, the log in Documents, and MAIN, which starts the image and then
;;;; UIKit.  A DEFUN here replaces an earlier one of the same name.  mvm/build-ios-app.lisp.

(defstring s-uikit "/System/Library/Frameworks/UIKit.framework/UIKit")
;; a watch's scene comes described by CarouselUIServices' classes, which WatchKit's apps load: here the host does
(defstring s-carousel-ui "/System/Library/PrivateFrameworks/CarouselUIServices.framework/CarouselUIServices")
(defstring s-ui-application-main "UIApplicationMain")
(defstring s-uiresponder "UIResponder")
(defstring s-app-delegate "ModusAppDelegate")
(defstring s-scene-delegate "ModusSceneDelegate")
(defstring s-did-finish "application:didFinishLaunchingWithOptions:")
(defstring s-will-connect "scene:willConnectToSession:options:")
(defstring s-open-urls "scene:openURLContexts:")
(defstring s-window-scene-delegate "UIWindowSceneDelegate")
(defstring s-idle-timer "setIdleTimerDisabled:")
(defstring s-url-contexts "URLContexts")
(defstring s-enc-did-finish "c@:@@")
(defstring s-enc-will-connect "v@:@@@")
(defstring s-enc-open-urls "v@:@@")
(defstring s-documents-log "/Documents/modus.log")
(defstring s-home "HOME")
(defstring s-caches "/Library/Caches")
(defstring s-documents "/Documents")
(defimport c-setenv "_setenv" :i32)
(defstring s-launch "
---- modus launch ----
")
(defstring s-no-ui "modus: UIKit was not found
")

;;; ------------------------------------------------------------- the app's delegates ----
;;; Made at run time, before UIApplicationMain: the application's (the screen kept awake while modus is in front: a
;;; locked phone suspends the app) and the scene's (the scene, and what was opened with the app, handed to the image).

(defun did-finish (self cmd app opts)
  (msg1 app (addr s-idle-timer) 1)
  1)

(defun scene-will-connect (self cmd scene session opts)
  (callptr (ios-fn 10 (addr s-objc-retain)) scene)
  (when opts (keep-opened (msg0 opts (addr s-url-contexts))))
  (st64 (addr g-scene) scene)
  0)

(defun scene-open-urls (self cmd scene contexts) (keep-opened contexts) 0)

(defun make-delegates ()
  (let ((app (make-class (addr s-uiresponder) (addr s-app-delegate))))
    (add-method app (addr s-did-finish) (addr did-finish) (addr s-enc-did-finish))
    (callptr (ios-fn 4 (addr s-register-class-pair)) app))
  (let ((sc (make-class (addr s-uiresponder) (addr s-scene-delegate))))
    (add-method sc (addr s-will-connect) (addr scene-will-connect) (addr s-enc-will-connect))
    (add-method sc (addr s-open-urls) (addr scene-open-urls) (addr s-enc-open-urls))
    ;; UIKit refuses a scene delegate that does not say it is one
    (callptr (ios-fn 6 (addr s-class-add-protocol)) sc
             (callptr (ios-fn 7 (addr s-get-protocol)) (addr s-window-scene-delegate)))
    (callptr (ios-fn 4 (addr s-register-class-pair)) sc))
  (let ((ticker (make-class (addr s-nsobject) (addr s-frame-ticker))))
    (add-method ticker (addr s-tick) (addr tick) (addr s-enc-tick))
    (callptr (ios-fn 4 (addr s-register-class-pair)) ticker)))

;;; --------------------------------------------------------------------- main ----

;; with no terminal (a launch from the home screen), stdout and stderr append to Documents/modus.log -- what the
;; Files app shows -- else every startup message is lost
(defun log-to-documents ()
  (unless (ccall c-isatty 2)
    (let ((home (ccall c-getenv (addr s-home))))
      (when home
        (with-buffers ((path 1024))
          (ccall c-memcpy path home (+ (ccall c-strlen home) 1))
          (ccall c-memcpy (+ path (ccall c-strlen path)) (addr s-documents-log) 21)
          (let ((fd (ccallv c-open 2 path #x209 420)))              ; O_WRONLY|O_CREAT|O_APPEND, 0644
            (when (>= fd 0)
              (ccall c-dup2 fd 1) (ccall c-dup2 fd 2) (ccall c-close fd)
              (say (addr s-launch)))))))))

;; A TV GIVES AN APP NO DOCUMENTS: its container's Documents cannot be written, and only Caches (which the system may
;; clear when space runs low) and tmp can.  So HOME is moved to Library/Caches, with a Documents folder of its own,
;; before anything reads it: the log, and the image's HOME/Documents, land there.
(defun home-in-caches ()
  (let ((home (ccall c-getenv (addr s-home))))
    (when home
      (with-buffers ((path 1100))
        (let ((n (ccall c-strlen home)))
          (when (< n 1000)
            (ccall c-memcpy path home n)
            (ccall c-memcpy (+ path n) (addr s-caches) 16)               ; with its NUL
            (ccall c-mkdirat -2 path 493)                                 ; AT_FDCWD, 0755
            (let ((m (ccall c-strlen path)))
              (ccall c-memcpy (+ path m) (addr s-documents) 11)
              (ccall c-mkdirat -2 path 493)
              (st8 (+ path m) 0))
            (ccall c-setenv (addr s-home) path 1)))))))

;; UIKit's own frameworks, before the delegates are made
(defun ui-frameworks ()
  (when (= (ccall c-dlopen (addr s-uikit) 1) 0) (say (addr s-no-ui)) (ccall c-exit 1))
  (when (= watch 1) (ccall c-dlopen (addr s-carousel-ui) 1)))

(defun main (argc argv envp apple)
  (when (= tv 1)
    (st64 (addr no-altstack) 1)                     ; sigaltstack is prohibited on tvOS
    (home-in-caches))
  (when (ilp32-p)                                   ; a real watch: no sigaltstack, and sigaction on a fatal signal
    (st64 (addr no-altstack) 1)                     ; kills the app ("not supported") -- a fault there ends it
    (st64 (addr no-fatal-signals) 1))
  (log-to-documents)
  (launch argc argv envp)
  (callptr (ios-fn 11 (addr s-ui-application-main)) (ld64 (addr g-argc)) (ld64 (addr g-argv)) 0
           (callptr (ios-fn 12 (addr s-cfstring-create)) 0 (addr s-app-delegate) #x08000100))
  (ccall c-exit 0))
