;;;; host/macos/shim-mac.lisp -- the Mac app's own part of its host (host/apple/shim-app.lisp has the rest): AppKit's
;;;; frameworks, the application's delegate, and MAIN, which starts the image and then AppKit's run loop.  What
;;;; the Mac's old Objective-C host (modus-ui-mac.m) did beyond that -- the window, its view, the mouse and keys, the menus, the display
;;;; link -- the image does itself (vessel's mac-host.lisp).  A DEFUN here replaces an earlier one of the same name.
;;;; mvm/build-mac-app.lisp.

(defstring s-appkit "/System/Library/Frameworks/AppKit.framework/AppKit")
(defstring s-quartzcore "/System/Library/Frameworks/QuartzCore.framework/QuartzCore")
(defstring s-no-ui "modus: AppKit was not found
")
(defstring s-nsapplication "NSApplication")
(defstring s-shared-application "sharedApplication")
(defstring s-set-activation-policy "setActivationPolicy:")
(defstring s-set-delegate "setDelegate:")
(defstring s-activate "activateIgnoringOtherApps:")
(defstring s-run "run")
(defstring s-alloc "alloc")
(defstring s-init "init")
(defstring s-app-delegate "ModusAppDelegate")
(defstring s-did-finish "applicationDidFinishLaunching:")
(defstring s-open-urls "application:openURLs:")
(defstring s-after-last "applicationShouldTerminateAfterLastWindowClosed:")
(defstring s-will-terminate "applicationWillTerminate:")
(defstring s-enc-note "v@:@")
(defstring s-enc-open-urls "v@:@@")
(defstring s-enc-after-last "c@:@")

;;; ------------------------------------------------------------- the app's delegate ----
;;; Made at run time, before the run loop: launching finished (the application handed to the image, 1050), files and
;;; links opened with the app (an NSArray of NSURLs, kept for the image, 1051), the last window closed ending the app,
;;; and its end not waiting for the image's thread (no atexit under it).  A quit the image holds up for is the image's
;;; to add (vessel's mac-host.lisp: applicationShouldTerminate:).

(defun did-finish (self cmd note)
  (st64 (addr g-scene) (msg0 (callptr (ios-fn 2 (addr s-objc-get-class)) (addr s-nsapplication))
                             (addr s-shared-application)))
  0)

(defun app-open-urls (self cmd app urls) (keep-opened urls) 0)
(defun after-last-window (self cmd app) 1)
(defun will-terminate (self cmd note) (ccall c-exit 0) 0)

(defun make-delegates ()
  (let ((d (make-class (addr s-nsobject) (addr s-app-delegate))))
    (add-method d (addr s-did-finish) (addr did-finish) (addr s-enc-note))
    (add-method d (addr s-open-urls) (addr app-open-urls) (addr s-enc-open-urls))
    (add-method d (addr s-after-last) (addr after-last-window) (addr s-enc-after-last))
    (add-method d (addr s-will-terminate) (addr will-terminate) (addr s-enc-note))
    (callptr (ios-fn 4 (addr s-register-class-pair)) d))
  (let ((ticker (make-class (addr s-nsobject) (addr s-frame-ticker))))
    (add-method ticker (addr s-tick) (addr tick) (addr s-enc-tick))
    (callptr (ios-fn 4 (addr s-register-class-pair)) ticker)))

;;; --------------------------------------------------------------------- main ----

(defun ui-frameworks ()
  (when (= (ccall c-dlopen (addr s-appkit) 1) 0) (say (addr s-no-ui)) (ccall c-exit 1))
  (ccall c-dlopen (addr s-quartzcore) 1))

;; the image started (LAUNCH), then AppKit on this thread: a regular app (in the Dock, with a menu bar), its
;; delegate, brought to the front, and the run loop, which does not return -- the app ends with its last window, a
;; quit, or the image's exit
(defun main (argc argv envp apple)
  (launch argc argv envp)
  (let ((app (msg0 (callptr (ios-fn 2 (addr s-objc-get-class)) (addr s-nsapplication)) (addr s-shared-application)))
        (delegate (msg0 (msg0 (callptr (ios-fn 2 (addr s-objc-get-class)) (addr s-app-delegate)) (addr s-alloc))
                        (addr s-init))))
    (msg1 app (addr s-set-activation-policy) 0)                    ; NSApplicationActivationPolicyRegular
    (msg1 app (addr s-set-delegate) delegate)
    (msg1 app (addr s-activate) 1)
    (msg0 app (addr s-run)))
  (ccall c-exit 0))
