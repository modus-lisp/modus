;;;; host/ios/shim-ios.lisp -- the iPhone's host, for mvm/macho-cc.lisp: what host/macos/shim.lisp (the Mac CLI's,
;;;; compiled with it) does not do, for an app built with no Apple tool but codesign (mvm/build-ios-app.lisp).
;;;; A DEFUN here replaces shim.lisp's of the same name.
;;;;
;;;; THE SPLIT.  modus-shim.c and host/ios/modus-ui.m did all the host's work in C and Objective-C.  Here the host
;;;; keeps only what must be native: starting UIKit beside the image (an app must finish launching within 20 s, so the
;;;; image runs on a thread of its own and the main thread is UIKit's), the scene's delegate, the frame clock (1008),
;;;; filling and copying pixels into the screen's surface (1002, 1005) and showing it (1003), and modus's mailbox
;;;; (1043-1045: the main thread waiting while the image answers it).  Everything else modus-ui.m did -- the window,
;;;; the view, touches, keys, the keyboard, the safe area, the pasteboard, files opened with the app -- the image does
;;;; itself, in Lisp, by C-CALL (vessel's darwin-host.lisp), which also makes the surface and hands it over (1052).
;;;; So this code is integer-only, as macho-cc is: UIKit's doubles (points, frames, scales) are the image's to handle.
;;;;
;;;; THE NEW PSEUDO-SYSCALLS (the image's numbers; 1010-1013 are the speaker's, 1030-1032 the keychain's):
;;;;   1050 SCENE            the UIWindowScene once UIKit has connected it, else 0 (an older host: ENOSYS, which is how
;;;;                         the image tells this host from modus-ui.m's)
;;;;   1051 OPENED           the oldest set of UIOpenURLContexts handed to the scene (retained: the image releases it),
;;;;                         or 0
;;;;   1052 SURFACE s b r l  the screen's IOSurface S, its base address B and row length R in pixels, and the layer L
;;;;                         that shows it: what FILL, BLIT and PRESENT draw into and show
;;;;   1053 SIZE w h         the part of the surface the screen shows, in pixels (a turn changes it): FILL and BLIT clip
;;;;                         to it

;;; ---------------------------------------------------------------- imports ----

(defimport c-dlopen "_dlopen")
(defimport c-pthread-mutex-init "_pthread_mutex_init" :i32)
(defimport c-pthread-mutex-lock "_pthread_mutex_lock" :i32)
(defimport c-pthread-mutex-unlock "_pthread_mutex_unlock" :i32)
(defimport c-pthread-cond-init "_pthread_cond_init" :i32)
(defimport c-pthread-cond-wait "_pthread_cond_wait" :i32)
(defimport c-pthread-cond-timedwait "_pthread_cond_timedwait" :i32)
(defimport c-pthread-cond-broadcast "_pthread_cond_broadcast" :i32)
(defimport c-pthread-self "_pthread_self")
(defimport c-pthread-equal "_pthread_equal" :i32)
(defimport c-dispatch-async-f "_dispatch_async_f" :void)
(defimport c-dispatch-semaphore-create "_dispatch_semaphore_create")
(defimport c-dispatch-semaphore-signal "_dispatch_semaphore_signal")
(defimport c-dispatch-semaphore-wait "_dispatch_semaphore_wait")
(defimport c-dispatch-time "_dispatch_time")
(defimport dispatch-main-q "__dispatch_main_q" :data)
(defimport c-open "_open" :i32)
(defimport c-dup2 "_dup2" :i32)
(defimport c-isatty "_isatty" :i32)
(defimport c-ns-get-executable-path "__NSGetExecutablePath" :i32)

;;; ------------------------------------------------------------------ state ----

(defdata mb-lock 64 16)                 ; pthread_mutex_t
(defdata mb-cond 48 16)                 ; pthread_cond_t
(defdata mb-callbacks 8)                ; the callbacks waiting, innermost first (a modus_cb list)
(defdata mb-posts 8)                    ; C calls for the main thread (a post list)
(defdata mb-main-waiting 8)
(defdata mb-image 8)                    ; the image's thread, once it has waited (1044 with SERVE)
(defdata mb-image-known 8)
(defdata mb-handlers 24576)             ; 1024 x (class, selector, handler)
(defdata mb-handler-count 8)
(defdata ios-objc 128)                  ; libobjc's and UIKit's functions, by dlsym (IOS-FN)
(defdata g-scene 8)
(defdata opened 512)                    ; 64 sets of UIOpenURLContexts, a ring
(defdata opened-head 8)
(defdata opened-tail 8)
(defdata fb-surface 8)
(defdata fb-base 8)
(defdata fb-stride 8)
(defdata fb-layer 8)
(defdata fb-w 8)
(defdata fb-h 8)
(defdata present-pending 8)
(defdata frame-tick 8)                  ; a dispatch semaphore, signalled once a refresh
(defdata frame-banked 8)
(defdata exedir 4096)
(defdata image-start 16)                ; the image's initial SP and entry, for its thread

(defstring s-libobjc "/usr/lib/libobjc.A.dylib")
(defstring s-uikit "/System/Library/Frameworks/UIKit.framework/UIKit")
(defstring s-iosurface "/System/Library/Frameworks/IOSurface.framework/IOSurface")
(defstring s-cf "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation")
(defstring s-objc-msgsend "objc_msgSend")
(defstring s-sel-register "sel_registerName")
(defstring s-objc-get-class "objc_getClass")
(defstring s-alloc-class-pair "objc_allocateClassPair")
(defstring s-register-class-pair "objc_registerClassPair")
(defstring s-class-add-method "class_addMethod")
(defstring s-class-add-protocol "class_addProtocol")
(defstring s-get-protocol "objc_getProtocol")
(defstring s-object-get-class "object_getClass")
(defstring s-class-get-superclass "class_getSuperclass")
(defstring s-objc-retain "objc_retain")
(defstring s-ui-application-main "UIApplicationMain")
(defstring s-cfstring-create "CFStringCreateWithCString")
(defstring s-surface-lock "IOSurfaceLock")
(defstring s-surface-unlock "IOSurfaceUnlock")
(defstring s-uiresponder "UIResponder")
(defstring s-nsobject "NSObject")
(defstring s-app-delegate "ModusAppDelegate")
(defstring s-scene-delegate "ModusSceneDelegate")
(defstring s-frame-ticker "ModusFrameTicker")
(defstring s-did-finish "application:didFinishLaunchingWithOptions:")
(defstring s-will-connect "scene:willConnectToSession:options:")
(defstring s-open-urls "scene:openURLContexts:")
(defstring s-tick "tick:")
(defstring s-window-scene-delegate "UIWindowSceneDelegate")
(defstring s-idle-timer "setIdleTimerDisabled:")
(defstring s-url-contexts "URLContexts")
(defstring s-contents-changed "setContentsChanged")
(defstring s-responds "respondsToSelector:")
(defstring s-set-contents "setContents:")
(defstring s-enc-did-finish "c@:@@")
(defstring s-enc-will-connect "v@:@@@")
(defstring s-enc-open-urls "v@:@@")
(defstring s-enc-tick "v@:@")
(defstring s-modus-args "/modus.args")
(defstring s-documents-log "/Documents/modus.log")
(defstring s-home "HOME")
(defstring s-launch "
---- modus launch ----
")
(defstring s-slide "MODUS_SLIDE")
(defstring s-own-thread "modus: a callback on the image's own thread answers 0
")
(defstring s-no-ui "modus: UIKit was not found
")
(defstring s-no-image-thread "modus: could not start the image thread
")
(defstring s-modus-main-sync "modus_main_sync")
(defstring s-modus-callback-waiting "modus_callback_waiting")

;;; ------------------------------------------------------------- objc, by dlsym ----
;;; IOS-FN: the function named NAME in slot I, found once.  0 objc_msgSend, 1 sel_registerName, 2 objc_getClass,
;;; 3 objc_allocateClassPair, 4 objc_registerClassPair, 5 class_addMethod, 6 class_addProtocol, 7 objc_getProtocol,
;;; 8 object_getClass, 9 class_getSuperclass, 10 objc_retain, 11 UIApplicationMain, 12 CFStringCreateWithCString,
;;; 13 IOSurfaceLock, 14 IOSurfaceUnlock.

(defun ios-fn (i name)
  (let ((slot (+ (addr ios-objc) (* 8 i))))
    (when (= (ld64 slot) 0) (st64 slot (ccall c-dlsym -2 name)))
    (ld64 slot)))

(defun sel (name) (callptr (ios-fn 1 (addr s-sel-register)) name))
(defun msg0 (o selname) (callptr (ios-fn 0 (addr s-objc-msgsend)) o (sel selname)))
(defun msg1 (o selname a) (callptr (ios-fn 0 (addr s-objc-msgsend)) o (sel selname) a))

;;; ---------------------------------------------------------------- the mailbox ----
;;; modus-shim.c's, case for case (its comment there is the account): a callback is +0 its handler, +8.. x0..x7,
;;; +72.. d0..d3, +104 the integer answer, +112.. the doubles' (four), +144 taken (u32), +148 done (u32), +152 next.
;;; A post is +0 its function, +8 its context, +16 its done word, +24 next.

(defconst cb-size 160)

(defun mb-acquire () (ccall c-pthread-mutex-lock (addr mb-lock)))
(defun mb-release () (ccall c-pthread-mutex-unlock (addr mb-lock)))
(defun mb-broadcast () (ccall c-pthread-cond-broadcast (addr mb-cond)))

(defun mb-drain-one ()                  ; with the lock held; 1 if one ran
  (let ((post (ld64 (addr mb-posts))))
    (if (= post 0)
        0
        (progn
          (st64 (addr mb-posts) (ld64 post 24))
          (mb-release)
          (callptr (ld64 post 0) (ld64 post 8))
          (mb-acquire)
          (st64 (ld64 post 16) 1)
          (ccall c-free post)
          (mb-broadcast)
          1))))

(defun mb-drain (unused)
  (mb-acquire)
  (while (/= (mb-drain-one) 0))
  (mb-release)
  0)

;; FN(CTX) on the main thread; DONE set when it has run -- by the main queue (a drain dispatched with each post), or by
;; the main thread waiting in a callback (MB-ASK), whichever comes first
(defun mb-post (fn ctx done)
  (let ((post (ccall c-malloc 32)))
    (st64 post fn 0) (st64 post ctx 8) (st64 post done 16) (st64 post 0 24)
    (mb-acquire)
    (let ((tail (addr mb-posts)))
      (while (/= (ld64 tail) 0) (setq tail (+ (ld64 tail) 24)))
      (st64 tail post))
    (mb-broadcast)
    (mb-release)
    (ccall c-dispatch-async-f (import-value dispatch-main-q) 0 (addr mb-drain))
    0))

(defun modus-main-sync (fn ctx)
  (if (/= (ccall c-pthread-main-np) 0)
      (callptr fn ctx)
      (with-buffers ((done 16))
        (st64 done 0)
        (mb-post fn ctx done)
        (mb-acquire)
        (while (= (ld64 done) 0) (ccall c-pthread-cond-wait (addr mb-cond) (addr mb-lock)))
        (mb-release)))
  0)

(defun mailbox-post (record done)       ; 1043: the C-CALL record on the main thread
  (mb-post (addr c-call-main-entry) record done))

;; 1044: wait for DONE, MS milliseconds at most -- answering, if SERVE, a callback that comes meanwhile (its address
;; is returned, for the image to answer and wait again); 0 done, -1 timed out
(defun ios-mailbox-wait (done ms serve)
  (with-buffers ((ts 16))
    (ccall c-clock-gettime 0 ts)                                 ; CLOCK_REALTIME
    (st64 ts (+ (ld64 ts) (sdiv ms 1000)))
    (st64 ts (+ (ld64 ts 8) (* (- ms (* 1000 (sdiv ms 1000))) 1000000)) 8)
    (when (>= (ld64 ts 8) 1000000000)
      (st64 ts (+ (ld64 ts) 1))
      (st64 ts (- (ld64 ts 8) 1000000000) 8))
    (mb-acquire)
    (when (and serve (= (ld64 (addr mb-image-known)) 0))
      (st64 (addr mb-image) (ccall c-pthread-self))
      (st64 (addr mb-image-known) 1))
    (let ((r -1) (go 1))
      (while go
        (cond ((and done (/= (ld64 done) 0)) (setq r 0) (setq go 0))
              ((and serve (/= (ld64 (addr mb-callbacks)) 0) (= (ld32 (ld64 (addr mb-callbacks)) 144) 0))
               (st32 (ld64 (addr mb-callbacks)) 1 144)
               (setq r (ld64 (addr mb-callbacks)))
               (setq go 0))
              ((/= (ccall c-pthread-cond-timedwait (addr mb-cond) (addr mb-lock) ts) 0)
               (when (and done (/= (ld64 done) 0)) (setq r 0))
               (setq go 0))))
      (mb-release)
      r)))

(defun mailbox-answer (cb)              ; 1045
  (mb-acquire)
  (st32 cb 1 148)
  (mb-broadcast)
  (mb-release)
  0)

;; the image asked, from whatever thread calls this: CB (the caller's, filled in but for its links) waits in the
;; mailbox -- the main thread running the posts meanwhile -- until the image answers it
(defun mb-ask (cb)
  (if (and (/= (ld64 (addr mb-image-known)) 0)
           (/= (ccall c-pthread-equal (ccall c-pthread-self) (ld64 (addr mb-image))) 0))
      (progn (say (addr s-own-thread)) 0)
      (let ((main (ccall c-pthread-main-np)))
        (mb-acquire)
        (st64 cb (ld64 (addr mb-callbacks)) 152)
        (st64 (addr mb-callbacks) cb)
        (when main (st64 (addr mb-main-waiting) (+ (ld64 (addr mb-main-waiting)) 1)))
        (mb-broadcast)
        (while (= (ld32 cb 148) 0)
          (unless (and main (/= (mb-drain-one) 0))
            (ccall c-pthread-cond-wait (addr mb-cond) (addr mb-lock))))
        (let ((p (addr mb-callbacks)))                           ; out of the list
          (while (/= (ld64 p) 0)
            (if (= (ld64 p) cb)
                (progn (st64 p (ld64 cb 152)) (break))
                (setq p (+ (ld64 p) 152)))))
        (when main (st64 (addr mb-main-waiting) (- (ld64 (addr mb-main-waiting)) 1)))
        (mb-broadcast)
        (mb-release)
        0)))

(defun callback-waiting ()
  (mb-acquire)
  (let ((cb (ld64 (addr mb-callbacks))))
    (let ((w (if (and cb (= (ld32 cb 144) 0)) 1 0)))
      (mb-release)
      w)))

;; the handlers for a class's selectors, found up the class's superclasses
(defun callback-register (cls sel handler)
  (mb-acquire)
  (let ((n (ld64 (addr mb-handler-count))) (i 0) (base (addr mb-handlers)))
    (while (and (< i n) (not (and (= (ld64 (+ base (* 24 i))) cls) (= (ld64 (+ base (* 24 i)) 8) sel))))
      (setq i (+ i 1)))
    (if (>= i 1024)
        (progn (mb-release) 0)
        (progn
          (st64 (+ base (* 24 i)) cls) (st64 (+ base (* 24 i)) sel 8) (st64 (+ base (* 24 i)) handler 16)
          (when (= i n) (st64 (addr mb-handler-count) (+ n 1)))
          (mb-release)
          1))))

(defun handler-for (self sel)
  (let ((n (ld64 (addr mb-handler-count))) (base (addr mb-handlers))
        (c (callptr (ios-fn 8 (addr s-object-get-class)) self)))
    (while (/= c 0)
      (let ((i 0))
        (while (< i n)
          (when (and (= (ld64 (+ base (* 24 i))) c) (= (ld64 (+ base (* 24 i)) 8) sel))
            (return (ld64 (+ base (* 24 i)) 16)))
          (setq i (+ i 1))))
      (setq c (callptr (ios-fn 9 (addr s-class-get-superclass)) c)))
    0))

;; ARGS: x0..x7 then d0..d3 (the wrapper's frame); KIND 0 a method, 1 a method answering doubles, 2 a block (its
;; handler after the block's 32-byte header); CB the wrapper's callback record, its answer read from there
(defun callback-core (args kind cb)
  (ccall c-memset cb 0 cb-size)
  (let ((h (if (= kind 2)
               (ld64 (ld64 args) 32)
               (if (/= (ld64 args) 0) (handler-for (ld64 args) (ld64 args 8)) 0))))
    (when h
      (st64 cb h)
      (ccall c-memcpy (+ cb 8) args 96)                         ; x0..x7, d0..d3
      (mb-ask cb))
    0))

;; MODUS_CALLBACK_METHOD, _D and MODUS_CALLBACK_BLOCK: an IMP (or a block's invoke) of any arguments up to eight
;; words and four doubles, answering in x0 and d0..d3 from the callback record
(defasm callback-method
  (:stp x29 x30 sp -288 :pre) (:mov x29 sp)
  (:stp x0 x1 sp 16) (:stp x2 x3 sp 32) (:stp x4 x5 sp 48) (:stp x6 x7 sp 64)
  (:strd d0 sp 80) (:strd d1 sp 88) (:strd d2 sp 96) (:strd d3 sp 104)
  (:add x0 sp 16) (:movz x1 0) (:add x2 sp 112)
  (:bl callback-core)
  (:ldr x0 sp 216) (:ldpd d0 d1 sp 224) (:ldpd d2 d3 sp 240)
  (:ldp x29 x30 sp 288 :post) (:ret))
(defasm callback-method-d
  (:stp x29 x30 sp -288 :pre) (:mov x29 sp)
  (:stp x0 x1 sp 16) (:stp x2 x3 sp 32) (:stp x4 x5 sp 48) (:stp x6 x7 sp 64)
  (:strd d0 sp 80) (:strd d1 sp 88) (:strd d2 sp 96) (:strd d3 sp 104)
  (:add x0 sp 16) (:movz x1 1) (:add x2 sp 112)
  (:bl callback-core)
  (:ldr x0 sp 216) (:ldpd d0 d1 sp 224) (:ldpd d2 d3 sp 240)
  (:ldp x29 x30 sp 288 :post) (:ret))
(defasm callback-block
  (:stp x29 x30 sp -288 :pre) (:mov x29 sp)
  (:stp x0 x1 sp 16) (:stp x2 x3 sp 32) (:stp x4 x5 sp 48) (:stp x6 x7 sp 64)
  (:strd d0 sp 80) (:strd d1 sp 88) (:strd d2 sp 96) (:strd d3 sp 104)
  (:add x0 sp 16) (:movz x1 2) (:add x2 sp 112)
  (:bl callback-core)
  (:ldr x0 sp 216) (:ldpd d0 d1 sp 224) (:ldpd d2 d3 sp 240)
  (:ldp x29 x30 sp 288 :post) (:ret))

;;; ----------------------------------------------------------------- the screen ----
;;; The surface the image made (1052), drawn into here: the pixel loops are native, so interpreted Lisp only decides
;;; WHAT to draw.  As modus-ui.m's FILL, BLIT and PRESENT.

(defun surface-lock () (when (ld64 (addr fb-surface)) (callptr (ios-fn 13 (addr s-surface-lock)) (ld64 (addr fb-surface)) 0 0)))
(defun surface-unlock () (when (ld64 (addr fb-surface)) (callptr (ios-fn 14 (addr s-surface-unlock)) (ld64 (addr fb-surface)) 0 0)))

(defun fill (xy wh rgb)
  (let ((x (logand xy #xFFFF)) (y (logand (shr xy 16) #xFFFF)) (w (logand wh #xFFFF)) (h (logand (shr wh 16) #xFFFF))
        (fw (ld64 (addr fb-w))) (fh (ld64 (addr fb-h))) (base (ld64 (addr fb-base))) (stride (ld64 (addr fb-stride)))
        (c (logand rgb #xFFFFFF)))
    (when (or (= base 0) (>= x fw) (>= y fh)) (return 0))
    (when (> (+ x w) fw) (setq w (- fw x)))
    (when (> (+ y h) fh) (setq h (- fh y)))
    (surface-lock)
    (let ((j 0))
      (while (< j h)
        (let ((row (+ base (* 4 (+ (* (+ y j) stride) x)))) (i 0))
          (while (< i w) (st32 (+ row (* 4 i)) c) (setq i (+ i 1))))
        (setq j (+ j 1))))
    (surface-unlock)
    0))

;; SRC: element 0 of a simple-vector of 0xRRGGBB fixnums (one tagged word each), or -- bit 32 of STRIDE -- of packed
;; (unsigned-byte 32) pixels; STRIDE's low half the source's row length (0: W)
(defun blit (src wh xy stride)
  (let ((w (logand wh #xFFFF)) (h (logand (shr wh 16) #xFFFF)) (x (logand xy #xFFFF)) (y (logand (shr xy 16) #xFFFF))
        (fw (ld64 (addr fb-w))) (fh (ld64 (addr fb-h))) (base (ld64 (addr fb-base))) (fs (ld64 (addr fb-stride)))
        (packed (logand (shr stride 32) 1)) (row-px (logand stride #xFFFFFFFF)))
    (when (or (= base 0) (>= x fw) (>= y fh)) (return 0))
    (when (<= row-px 0) (setq row-px w))
    (let ((cw (if (> (+ x w) fw) (- fw x) w)) (ch (if (> (+ y h) fh) (- fh y) h)) (j 0))
      (surface-lock)
      (while (< j ch)
        (let ((row (+ base (* 4 (+ (* (+ y j) fs) x)))) (i 0))
          (if packed
              (let ((in (+ src (* 4 (* j row-px)))))
                (while (< i cw) (st32 (+ row (* 4 i)) (logand (ld32 (+ in (* 4 i))) #xFFFFFF)) (setq i (+ i 1))))
              (let ((in (+ src (* 8 (* j row-px)))))
                (while (< i cw) (st32 (+ row (* 4 i)) (logand (shr (ld64 (+ in (* 8 i))) 1) #xFFFFFF)) (setq i (+ i 1))))))
        (setq j (+ j 1)))
      (surface-unlock))
    0))

;; PRESENT: Core Animation told the surface it shows has changed -- once, on the main thread, however many asks come
(defun present-main (unused)
  (st64 (addr present-pending) 0)
  (let ((l (ld64 (addr fb-layer))))
    (when l
      (if (/= (logand (msg1 l (addr s-responds) (sel (addr s-contents-changed))) 255) 0)
          (msg0 l (addr s-contents-changed))
          (progn (msg1 l (addr s-set-contents) 0) (msg1 l (addr s-set-contents) (ld64 (addr fb-surface)))))))
  0)

(defun present ()
  (unless (ld64 (addr present-pending))
    (st64 (addr present-pending) 1)
    (ccall c-dispatch-async-f (import-value dispatch-main-q) 0 (addr present-main)))
  0)

;; THE FRAME CLOCK: a display link (the image's, its target this ticker) signals once a refresh, at most one banked;
;; WAIT-FRAME waits for it, MS at most -- or, sooner, answers 2 when a callback waits (the main thread is waiting in
;; it, and a frame's wait must not keep it waiting)
(defun tick (self cmd link)
  (when (= (ld64 (addr frame-banked)) 0)
    (st64 (addr frame-banked) 1)
    (ccall c-dispatch-semaphore-signal (ld64 (addr frame-tick))))
  0)

(defun wait-frame (ms)
  (let ((sem (ld64 (addr frame-tick))) (left (if (> ms 0) ms 1)) (r 1))
    (when (= sem 0) (return -38))
    (while (> left 0)
      (when (callback-waiting) (return 2))
      (when (= (ccall c-dispatch-semaphore-wait sem (ccall c-dispatch-time 0 1000000)) 0)
        (setq r 0)
        (break))
      (setq left (- left 1)))
    (st64 (addr frame-banked) 0)
    r))

;;; ------------------------------------------------------------- the app's delegates ----
;;; Made at run time, before UIApplicationMain: the application's (the screen kept awake while modus is in front: a
;;; locked phone suspends the app) and the scene's (the scene, and what was opened with the app, handed to the image).

(defun did-finish (self cmd app opts)
  (msg1 app (addr s-idle-timer) 1)
  1)

(defun keep-opened (contexts)
  (when contexts
    (callptr (ios-fn 10 (addr s-objc-retain)) contexts)
    (mb-acquire)
    (let ((tail (ld64 (addr opened-tail))))
      (if (< (- tail (ld64 (addr opened-head))) 64)
          (progn (st64 (+ (addr opened) (* 8 (logand tail 63))) contexts)
                 (st64 (addr opened-tail) (+ tail 1)))
          0))
    (mb-release))
  0)

(defun take-opened ()
  (mb-acquire)
  (let ((head (ld64 (addr opened-head))) (r 0))
    (when (< head (ld64 (addr opened-tail)))
      (setq r (ld64 (+ (addr opened) (* 8 (logand head 63)))))
      (st64 (addr opened-head) (+ head 1)))
    (mb-release)
    r))

(defun scene-will-connect (self cmd scene session opts)
  (callptr (ios-fn 10 (addr s-objc-retain)) scene)
  (when opts (keep-opened (msg0 opts (addr s-url-contexts))))
  (st64 (addr g-scene) scene)
  0)

(defun scene-open-urls (self cmd scene contexts) (keep-opened contexts) 0)

(defun make-class (super name)
  (callptr (ios-fn 3 (addr s-alloc-class-pair)) (callptr (ios-fn 2 (addr s-objc-get-class)) super) name 0))
(defun add-method (cls selname imp enc)
  (callptr (ios-fn 5 (addr s-class-add-method)) cls (sel selname) imp enc))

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

;;; A FAULT ON UIKit'S THREAD is never the image's (its code runs on its own thread; a callback is answered there): the
;;; host reports it, registers and all, rather than handing it to the image's handler.
(defun ios-on-fault (sig si uc)
  (if (/= (ccall c-pthread-main-np) 0) (report-fault sig si uc) (on-fault sig si uc)))

(defun install-fault-report ()
  (new-altstack)
  (with-buffers ((sa 16))
    (st64 sa (addr ios-on-fault))
    (st32 sa 0 8)
    (st32 sa (logior #x40 #x1 #x10) 12)         ; SA_SIGINFO | SA_ONSTACK | SA_NODEFER
    (ccall c-sigaction 11 sa 0) (ccall c-sigaction 10 sa 0) (ccall c-sigaction 4 sa 0)
    (ccall c-sigaction 5 sa 0) (ccall c-sigaction 8 sa 0))
  0)

;;; ---------------------------------------------------------------- dispatch ----

(defun modus-syscall (a0 a1 a2 a3 a4 a5 nr frame)
  (let ((r (ios-syscall a0 a1 a2 a3 a4 a5 nr frame)))
    (when (ld64 (addr strace-on))                                 ; MODUS_SHIM_STRACE, as shim.lisp's
      (say (addr s-lb)) (say-dec (my-tid)) (say (addr s-sys)) (say-dec nr) (say (addr s-lp))
      (say-hex a0) (say (addr s-comma)) (say-hex a1) (say (addr s-comma)) (say-hex a2)
      (say (addr s-comma)) (say-hex a3) (say (addr s-rp-eq)) (say-dec r) (say (addr s-nl)))
    r))

(defun ios-syscall (a0 a1 a2 a3 a4 a5 nr frame)
  (cond
    ((= nr 1002) (fill a0 a1 a2))
    ((= nr 1003) (present))
    ((= nr 1005) (blit a0 a1 a2 a3))
    ((= nr 1008) (wait-frame a0))
    ((= nr 1043) (mailbox-post a0 a1))
    ((= nr 1044) (ios-mailbox-wait a0 a1 a2))
    ((= nr 1045) (mailbox-answer a0))
    ((= nr 1050) (ld64 (addr g-scene)))
    ((= nr 1051) (take-opened))
    ((= nr 1052) (st64 (addr fb-surface) a0) (st64 (addr fb-base) a1) (st64 (addr fb-stride) a2)
                 (st64 (addr fb-layer) a3) 0)
    ((= nr 1053) (st64 (addr fb-w) a0) (st64 (addr fb-h) a1) 0)
    ((= nr 1042) (cond ((= (ccall c-strcmp a0 (addr s-callback-method)) 0) (addr callback-method))
                       ((= (ccall c-strcmp a0 (addr s-callback-method-d)) 0) (addr callback-method-d))
                       ((= (ccall c-strcmp a0 (addr s-callback-block)) 0) (addr callback-block))
                       ((= (ccall c-strcmp a0 (addr s-callback-register)) 0) (addr callback-register))
                       ((= (ccall c-strcmp a0 (addr s-modus-main-sync)) 0) (addr modus-main-sync))
                       ((= (ccall c-strcmp a0 (addr s-modus-callback-waiting)) 0) (addr callback-waiting))
                       (t (modus-syscall-1 a0 a1 a2 a3 a4 a5 nr frame))))
    (t (modus-syscall-1 a0 a1 a2 a3 a4 a5 nr frame))))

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

(defun parse-hex (s)
  (let ((v 0) (c (ld8 s)))
    (while c
      (setq v (+ (* v 16) (cond ((and (>= c 48) (<= c 57)) (- c 48))
                                ((and (>= c 97) (<= c 102)) (- c 87))
                                ((and (>= c 65) (<= c 70)) (- c 55))
                                (t 0))))
      (setq s (+ s 1))
      (setq c (ld8 s)))
    v))

;; the directory the executable is in, into EXEDIR
(defun find-exedir ()
  (with-buffers ((n 8))
    (st32 n 4000)
    (when (= (ccall c-ns-get-executable-path (addr exedir) n) 0)
      (let ((l (ccall c-strlen (addr exedir))))
        (while (and (> l 0) (/= (ld8 (+ (addr exedir) l)) 47)) (setq l (- l 1)))
        (st8 (+ (addr exedir) l) 0)))))

;; modus.args beside the executable, one argument a line, as argv (an app is launched with none): a calloc'd array,
;; its count into COUNT; "@NAME" names a file in the bundle
(defun read-args (argv0 count)
  (with-buffers ((path 4200))
    (ccall c-memcpy path (addr exedir) (+ (ccall c-strlen (addr exedir)) 1))
    (ccall c-memcpy (+ path (ccall c-strlen path)) (addr s-modus-args) 12)
    (let ((fd (ccallv c-openat 3 darwin-at-fdcwd path 0)))
      (when (< fd 0) (return 0))
      (let* ((buf (ccall c-calloc 1 65536)) (n (ccall c-read fd buf 65535)) (nv (ccall c-calloc 64 8)) (nc 1) (i 0) (start 0))
        (ccall c-close fd)
        (st64 nv argv0)
        (while (and (< i n) (< nc 63))
          (when (or (= (ld8 (+ buf i)) 10) (= (ld8 (+ buf i)) 13))
            (st8 (+ buf i) 0)
            (when (> i start) (st64 (+ nv (* 8 nc)) (resolve-at (+ buf start))) (setq nc (+ nc 1)))
            (setq start (+ i 1)))
          (setq i (+ i 1)))
        (when (and (> n start) (< nc 63)) (st64 (+ nv (* 8 nc)) (resolve-at (+ buf start))) (setq nc (+ nc 1)))
        (st64 count nc)
        nv))))

(defun resolve-at (s)
  (if (/= (ld8 s) 64)                                            ; "@"
      s
      (let* ((dl (ccall c-strlen (addr exedir))) (sl (ccall c-strlen s)) (out (ccall c-malloc (+ dl sl 2))))
        (ccall c-memcpy out (addr exedir) dl)
        (st8 (+ out dl) 47)
        (ccall c-memcpy (+ out dl 1) (+ s 1) sl)
        out)))

(defun image-thread (unused)
  (let ((ss (ccall c-calloc 1 24)))                              ; sigaltstack is per thread
    (st64 ss (ccall c-malloc 65536)) (st64 ss 65536 8)
    (ccall c-sigaltstack ss 0))
  (ccall c-pthread-setspecific (ld64 (addr tstate-key)) (ccall c-calloc 1 32))
  (modus-enter (ld64 (addr image-start)) (ld64 (addr image-start) 8))
  0)

(defun main (argc argv envp apple)
  (log-to-documents)
  (find-exedir)
  (ccall c-pthread-mutex-init (addr mb-lock) 0)
  (ccall c-pthread-cond-init (addr mb-cond) 0)
  (let* ((img (addr modus-image))
         (task (ld32 (import-value mach-task-self)))
         (env-slide (ccall c-getenv (addr s-slide)))
         (slide (if env-slide (parse-hex env-slide) default-slide)))
    (when (or (/= (ld32 img) #x464C457F) (/= (ld16 img 18) 183)) (die (addr s-not-elf) 0))
    (with-buffers ((count 8))
      (when (= argc 1)
        (let ((nv (read-args (ld64 argv) count)))
          (when nv (setq argv nv) (setq argc (ld64 count))))))
    (let* ((ph (+ img (ld64 img 32)))
           (vaddr (+ (ld64 ph 16) slide)) (filesz (ld64 ph 32)) (memsz (ld64 ph 40))
           (span (logand (+ filesz (- page16k 1)) (- 0 page16k)))
           (slot (- vaddr page16k)))
      (when (or (/= (ld32 ph) 1) (/= (ld64 ph 8) 0)) (die (addr s-bad-phdr) (ld32 ph)))
      ;; 1. the code: our own signed pages remapped to the link address (slid)
      (with-buffers ((cell 8) (cur 8) (mx 8))
        (st64 cell vaddr)
        (let ((kr (ccall c-mach-vm-remap task cell span 0 0 task img 0 cur mx 2)))
          (when (or (/= kr 0) (/= (ld64 cell) vaddr)) (die (addr s-remap) kr)))
        (when (u> memsz span)
          (st64 cell (+ vaddr span))
          (let ((kr (ccall c-mach-vm-allocate task cell
                           (logand (+ (- memsz span) (- page16k 1)) (- 0 page16k)) 0)))
            (when (/= kr 0) (die (addr s-bss) kr))))
        ;; 2. the syscall slot, one 16 KB page below the code base
        (st64 cell slot)
        (let ((kr (ccall c-mach-vm-allocate task cell page16k 0)))
          (when (/= kr 0) (die (addr s-slot) kr))))
      (st64 slot (addr syscall-stub))
      (st64 (addr g-code-lo) vaddr)
      (st64 (addr g-code-hi) (+ vaddr memsz))
      (st64 (addr strace-on) (if (ccall c-getenv (addr s-env-strace)) 1 0))
      ;; 3. a Linux initial stack, every string in a 16-byte-aligned home
      (let* ((stack-size #x4000000)
             (stack (ccall c-mmap 0 stack-size 3 #x1002 -1 0))
             (envc 0) (total 0) (i 0))
        (when (= stack -1) (die (addr s-stack) (errno)))
        (while (ld64 (+ envp (* 8 envc))) (setq envc (+ envc 1)))
        (while (< i (+ argc envc))
          (let ((s (if (< i argc) (ld64 (+ argv (* 8 i))) (ld64 (+ envp (* 8 (- i argc)))))))
            (setq total (+ total (logand (+ (ccall c-strlen s) 1 15) -16))))
          (setq i (+ i 1)))
        (let* ((strs (ccall c-mmap 0 (+ total 16) 3 #x1002 -1 0))
               (words (+ 1 argc 1 envc 1 2))
               (sp (logand (- (+ stack stack-size) (logand (+ (* 8 words) 15) -16) 64) -16))
               (k 0) (at strs))
          (when (= strs -1) (die (addr s-stack) (errno)))
          (st64 sp argc) (setq k 1)
          (setq i 0)
          (while (< i (+ argc envc))
            (when (= i argc) (st64 (+ sp (* 8 k)) 0) (setq k (+ k 1)))
            (let* ((s (if (< i argc) (ld64 (+ argv (* 8 i))) (ld64 (+ envp (* 8 (- i argc))))))
                   (n (+ (ccall c-strlen s) 1)))
              (ccall c-memcpy at s n)
              (st64 (+ sp (* 8 k)) at)
              (setq k (+ k 1))
              (setq at (+ at (logand (+ n 15) -16))))
            (setq i (+ i 1)))
          (when (= envc 0) (st64 (+ sp (* 8 k)) 0) (setq k (+ k 1)))
          (st64 (+ sp (* 8 k)) 0) (setq k (+ k 1))
          (st64 (+ sp (* 8 k)) 0) (st64 (+ sp (* 8 k)) 0 8)
          (reserve-delta-key)
          (install-fault-report)
          ;; 4. UIKit on this, the main thread; the image on a thread of its own
          (ccall c-dlopen (addr s-libobjc) 1)
          (ccall c-dlopen (addr s-cf) 1)
          (ccall c-dlopen (addr s-iosurface) 1)
          (when (= (ccall c-dlopen (addr s-uikit) 1) 0) (say (addr s-no-ui)) (ccall c-exit 1))
          (st64 (addr frame-tick) (ccall c-dispatch-semaphore-create 0))
          (make-delegates)
          (st64 (addr image-start) sp)
          (st64 (addr image-start) (+ (ld64 img 24) slide) 8)
          (with-buffers ((attr 64) (th 8))
            (ccall c-pthread-attr-init attr)
            (ccall c-pthread-attr-setdetachstate attr 2)               ; PTHREAD_CREATE_DETACHED
            (ccall c-pthread-attr-setstacksize attr #x800000)
            (when (/= (ccall c-pthread-create th attr (addr image-thread) 0) 0)
              (say (addr s-no-image-thread)) (ccall c-exit 1)))
          (callptr (ios-fn 11 (addr s-ui-application-main)) argc argv 0
                   (callptr (ios-fn 12 (addr s-cfstring-create)) 0 (addr s-app-delegate) #x08000100))
          (ccall c-exit 0))))))
