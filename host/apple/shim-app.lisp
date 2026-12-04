;;;; host/apple/shim-app.lisp -- an Apple app's host, for mvm/macho-cc.lisp: what host/macos/shim.lisp (the Mac CLI's,
;;;; compiled with it) does not do, for an app built with no Apple tool but codesign.  The platform's own file comes
;;;; after it -- host/ios/shim-ios.lisp (UIKit) or host/macos/shim-mac.lisp (AppKit) -- with the delegates, MAIN and
;;;; UI-FRAMEWORKS; a DEFUN in a later file replaces an earlier one of the same name.  mvm/build-ios-app.lisp and
;;;; mvm/build-mac-app.lisp put them together.
;;;;
;;;; THE SPLIT.  modus-shim.c, host/ios/modus-ui.m and the Mac's old AppKit host did all the host's work in C and
;;;; Objective-C.  Here the host keeps only what must be native: starting the UI beside the image (the main thread is
;;;; UIKit's or AppKit's, so the image runs on a thread of its own), the app's delegate, the frame clock (1008),
;;;; filling and copying pixels into the screen's surface (1002, 1005) and showing it (1003), the speaker (1010-1013),
;;;; the keychain (1030-1032), and modus's mailbox (1043-1045: the main thread waiting while the image answers it).
;;;; Everything else -- the window, the view, touches, the mouse, keys, the safe area, the pasteboard, files opened
;;;; with the app -- the image does itself, in Lisp, by C-CALL (vessel's darwin-host.lisp, mac-host.lisp), which also
;;;; makes the surface and hands it over (1052).  So this code is integer-only, as macho-cc is: the UI's doubles
;;;; (points, frames, scales) are the image's to handle.
;;;;
;;;; THE NEW PSEUDO-SYSCALLS:
;;;;   1050 SCENE            the phone's UIWindowScene once UIKit has connected it, the Mac's NSApplication once it has
;;;;                         finished launching; else 0 (an older host: ENOSYS, which is how the image tells this host
;;;;                         from modus-ui.m's)
;;;;   1051 OPENED           the oldest set of what was opened with the app -- UIOpenURLContexts, or an NSArray of
;;;;                         NSURLs -- retained (the image releases it), or 0
;;;;   1052 SURFACE s b r l  the screen's IOSurface S, its base address B and row length R in pixels, and the layer L
;;;;                         that shows it: what FILL, BLIT and PRESENT draw into and show
;;;;   1053 SIZE w h         the part of the surface the screen shows, in pixels (a turn or a resize changes it): FILL
;;;;                         and BLIT clip to it

;;; ---------------------------------------------------------------- imports ----

(defimport c-dlopen "_dlopen" :ptr)
(defimport c-pthread-mutex-init "_pthread_mutex_init" :i32)
(defimport c-pthread-mutex-lock "_pthread_mutex_lock" :i32)
(defimport c-pthread-mutex-unlock "_pthread_mutex_unlock" :i32)
(defimport c-pthread-cond-init "_pthread_cond_init" :i32)
(defimport c-pthread-cond-wait "_pthread_cond_wait" :i32)
(defimport c-pthread-cond-timedwait "_pthread_cond_timedwait" :i32)
(defimport c-pthread-cond-broadcast "_pthread_cond_broadcast" :i32)
(defimport c-pthread-self "_pthread_self" :ptr)
(defimport c-pthread-equal "_pthread_equal" :i32)
(defimport c-dispatch-async-f "_dispatch_async_f" :void)
(defimport c-dispatch-semaphore-create "_dispatch_semaphore_create" :ptr)
(defimport c-dispatch-semaphore-signal "_dispatch_semaphore_signal" :long)
(defimport c-dispatch-semaphore-wait "_dispatch_semaphore_wait" :long)
(defimport c-dispatch-time "_dispatch_time" :i64)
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
(defdata image-start 16)
(defdata g-argc 8) (defdata g-argv 8)                ; the image's initial SP and entry, for its thread

(defstring s-libobjc "/usr/lib/libobjc.A.dylib")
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
(defstring s-cfstring-create "CFStringCreateWithCString")
(defstring s-surface-lock "IOSurfaceLock")
(defstring s-surface-unlock "IOSurfaceUnlock")
(defstring s-nsobject "NSObject")
(defstring s-frame-ticker "ModusFrameTicker")
(defstring s-tick "tick:")
(defstring s-contents-changed "setContentsChanged")
(defstring s-responds "respondsToSelector:")
(defstring s-set-contents "setContents:")
(defstring s-enc-tick "v@:@")
(defstring s-modus-args "/modus.args")
(defstring s-resources-args "/../Resources/modus.args")
(defstring s-own-thread "modus: a callback on the image's own thread answers 0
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
  (with-buffers ((ts 16))                                       ; a Darwin timespec: two longs (4 bytes on a watch)
    (ccall c-clock-gettime 0 ts)                                 ; CLOCK_REALTIME
    (st-ptr ts (+ (ld-long ts) (sdiv ms 1000)))
    (st-ptr ts (+ (ld-long ts (ptr-bytes)) (* (- ms (* 1000 (sdiv ms 1000))) 1000000)) (ptr-bytes))
    (when (>= (ld-long ts (ptr-bytes)) 1000000000)
      (st-ptr ts (+ (ld-long ts) 1))
      (st-ptr ts (- (ld-long ts (ptr-bytes)) 1000000000) (ptr-bytes)))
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
               (ld64 (c-ptr (ld64 args)) 32)
               (if (/= (c-ptr (ld64 args)) 0) (handler-for (c-ptr (ld64 args)) (c-ptr (ld64 args 8))) 0))))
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
        (c (logior (logand rgb #xFFFFFF) #xFF000000)))                 ; opaque: a 0 alpha is see-through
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
                (while (< i cw) (st32 (+ row (* 4 i)) (logior (ld32 (+ in (* 4 i))) #xFF000000)) (setq i (+ i 1))))
              (let ((in (+ src (* 8 (* j row-px)))))
                (while (< i cw) (st32 (+ row (* 4 i)) (logior (logand (shr (ld64 (+ in (* 8 i))) 1) #xFFFFFF) #xFF000000))
                  (setq i (+ i 1))))))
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

;;; ------------------------------------------------------- what was opened with the app ----
;;; A ring of sets (the delegate's, retained), which the image takes one at a time (1051).  And the classes the
;;; platform's delegates are made with.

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

(defun make-class (super name)
  (callptr (ios-fn 3 (addr s-alloc-class-pair)) (callptr (ios-fn 2 (addr s-objc-get-class)) super) name 0))
(defun add-method (cls selname imp enc)
  (callptr (ios-fn 5 (addr s-class-add-method)) cls (sel selname) imp enc))

;;; ---------------------------------------------------------------- the speaker ----
;;; host/macos/modus-audio.c's, case for case (its comment is the account): 1010 open, 1011 write, 1012 queued, 1013
;;; underruns.  The image keeps a ring fed; an AudioQueue on its own thread drains it every 40 ms, and plays silence
;;; when it runs dry -- nothing here ever waits on the image.  The output runs only while there is something to hear:
;;; started by the first sound, paused after 2 s of silence, the ring drained by the wall clock meanwhile.

(defconst audio-ring 192000)            ; samples: 4 s at 48 kHz
(defdata a-ring 384000 16)
(defdata a-rd 8) (defdata a-wr 8) (defdata a-underruns 8)
(defdata a-lock 8)                      ; os_unfair_lock
(defdata a-queue 8) (defdata a-running 8) (defdata a-last-sound 8) (defdata a-drained 8)
(defdata a-rate 8) (defdata a-channels 8)
(defdata audio-fns 128)                 ; AudioToolbox's, by dlsym (AUDIO-FN)

(defimport c-clock-gettime-nsec "_clock_gettime_nsec_np" :i64)

(defstring s-audiotoolbox "/System/Library/Frameworks/AudioToolbox.framework/AudioToolbox")
(defstring s-avfaudio "/System/Library/Frameworks/AVFAudio.framework/AVFAudio")
(defstring s-aq-new "AudioQueueNewOutput")
(defstring s-aq-alloc "AudioQueueAllocateBuffer")
(defstring s-aq-enqueue "AudioQueueEnqueueBuffer")
(defstring s-aq-start "AudioQueueStart")
(defstring s-aq-pause "AudioQueuePause")
(defstring s-av-session "AVAudioSession")
(defstring s-shared-instance "sharedInstance")
(defstring s-set-category "setCategory:withOptions:error:")
(defstring s-set-active "setActive:error:")
(defstring s-category-playback "AVAudioSessionCategoryPlayback")

(defun audio-fn (i name)
  (let ((slot (+ (addr audio-fns) (* 8 i))))
    (when (= (ld64 slot) 0) (st64 slot (ccall c-dlsym -2 name)))
    (ld64 slot)))

(defun now-ns () (ccall c-clock-gettime-nsec 8))                ; CLOCK_UPTIME_RAW

(defun audio-acquire () (ccall c-unfair-lock (addr a-lock)))
(defun audio-release () (ccall c-unfair-unlock (addr a-lock)))

;; paused: what the device would have played since the last look, taken from the ring (lock held)
(defun drain-by-clock ()
  (let* ((t1 (now-ns))
         (n (* (udiv (* (- t1 (ld64 (addr a-drained))) (ld64 (addr a-rate))) 1000000000) (ld64 (addr a-channels)))))
    (when n
      (let ((avail (- (ld64 (addr a-wr)) (ld64 (addr a-rd)))))
        (st64 (addr a-rd) (+ (ld64 (addr a-rd)) (if (u< n avail) n avail)))
        (st64 (addr a-drained) t1)))))

;; AudioQueueBuffer: +0 mAudioDataBytesCapacity (u32), +8 mAudioData, +16 mAudioDataByteSize (u32); on a watch, whose
;; pointers are 4 bytes, mAudioData +4 and mAudioDataByteSize +8
(defun refill (u aq b)
  (let* ((out (ld-ptr b (ptr-bytes))) (n (shr (ld32 b) 1)) (take 0))
    (audio-acquire)
    (let ((avail (- (ld64 (addr a-wr)) (ld64 (addr a-rd)))) (i 0) (rd (ld64 (addr a-rd))))
      (setq take (if (u< avail n) avail n))
      (while (< i take)
        (st16 (+ out (* 2 i)) (ld16 (+ (addr a-ring) (* 2 (urem (+ rd i) audio-ring)))))
        (setq i (+ i 1)))
      (st64 (addr a-rd) (+ rd take))
      (when (and (u< take n) (/= (ld64 (addr a-wr)) 0)) (st64 (addr a-underruns) (+ (ld64 (addr a-underruns)) 1))))
    (audio-release)
    (ccall c-memset (+ out (* 2 take)) 0 (* 2 (- n take)))       ; dry: silence for the rest
    (st32 b (* 2 n) (* 2 (ptr-bytes)))
    (callptr (audio-fn 2 (addr s-aq-enqueue)) aq b 0 0)
    0))

;; RATE as a double's bits (macho-cc has no floating point): an integer below 2^52 is exact
(defun double-bits (n)
  (let ((e 0))
    (while (u> (shr n e) 1) (setq e (+ e 1)))
    (logior (shl (+ 1023 e) 52) (logand (shl n (- 52 e)) #xFFFFFFFFFFFFF))))

;; PLAYBACK, mixed with others: a media player is heard with the silent switch on, and opening the output does not
;; take the phone's audio from whatever was playing
(defun audio-session ()
  (ccall c-dlopen (addr s-avfaudio) 1)
  (let ((cls (callptr (ios-fn 2 (addr s-objc-get-class)) (addr s-av-session)))
        (cat (ccall c-dlsym -2 (addr s-category-playback))))
    (when (and cls cat)
      (let ((session (msg0 cls (addr s-shared-instance))))
        (callptr (ios-fn 0 (addr s-objc-msgsend)) session (sel (addr s-set-category)) (ld-ptr cat) 1 0)
        (callptr (ios-fn 0 (addr s-objc-msgsend)) session (sel (addr s-set-active)) 1 0)))))

(defun audio-open (rate channels)
  (when (ld64 (addr a-queue)) (return 0))
  (when (or (< rate 8000) (> rate 192000)) (return -22))
  (when (< channels 1) (setq channels 1))
  (when (> channels 2) (return -22))
  (ccall c-dlopen (addr s-audiotoolbox) 1)
  (audio-session)
  (with-buffers ((f 48) (qcell 8) (bcell 8))
    (ccall c-memset f 0 48)
    (st64 f (double-bits rate))                                   ; mSampleRate
    (st32 f #x6C70636D 8)                                         ; mFormatID 'lpcm'
    (st32 f 12 12)                                                ; signed integer, packed
    (st32 f (* 2 channels) 16) (st32 f 1 20) (st32 f (* 2 channels) 24)
    (st32 f channels 28) (st32 f 16 32)
    (when (/= (callptr (audio-fn 0 (addr s-aq-new)) f (addr refill) 0 0 0 0 qcell) 0) (return -5))
    (st64 (addr a-queue) (ld-ptr qcell))
    ;; 40 ms a buffer: an iPhone takes ~1024 frames a cycle, and 10 ms buffers ran dry whenever a callback was late
    (let ((bytes (* (udiv rate 25) 2 channels)) (i 0))
      (while (< i 3)
        (when (/= (callptr (audio-fn 1 (addr s-aq-alloc)) (ld-ptr qcell) bytes bcell) 0) (return -12))
        (refill 0 (ld-ptr qcell) (ld-ptr bcell))
        (setq i (+ i 1)))))
  (st64 (addr a-rate) rate) (st64 (addr a-channels) channels)
  (st64 (addr a-running) 0)
  (st64 (addr a-drained) (now-ns))
  0)

;; N samples from SRC, the address of element 0 of a (signed-byte 16) array as modus stores it (value<<1 a word)
(defun audio-write (src n)
  (when (or (= (ld64 (addr a-queue)) 0) (<= n 0)) (return 0))
  (let ((sound 0) (i 0) (t1 (now-ns)))
    (while (and (< i n) (= sound 0))
      (when (/= (sar (ld64 (+ src (* 8 i))) 1) 0) (setq sound 1))
      (setq i (+ i 1)))
    (when sound (st64 (addr a-last-sound) t1))
    (cond ((and sound (= (ld64 (addr a-running)) 0))
           ;; the silence banked while paused is dropped: the sound plays now, not behind it
           (audio-acquire) (st64 (addr a-rd) (ld64 (addr a-wr))) (audio-release)
           (when (= (callptr (audio-fn 3 (addr s-aq-start)) (ld64 (addr a-queue)) 0) 0) (st64 (addr a-running) 1)))
          ((and (= sound 0) (ld64 (addr a-running)) (u> (- t1 (ld64 (addr a-last-sound))) 2000000000))
           (callptr (audio-fn 4 (addr s-aq-pause)) (ld64 (addr a-queue)))
           (st64 (addr a-running) 0)
           (st64 (addr a-drained) t1)))
    (audio-acquire)
    (when (= (ld64 (addr a-running)) 0) (drain-by-clock))
    (let* ((wr (ld64 (addr a-wr))) (room (- audio-ring (- wr (ld64 (addr a-rd)))))
           (take (if (u< n room) n room)) (j 0))
      (while (< j take)
        (let ((v (sar (ld64 (+ src (* 8 j))) 1)))
          (st16 (+ (addr a-ring) (* 2 (urem (+ wr j) audio-ring))) (if (> v 32767) 32767 (if (< v -32768) -32768 v))))
        (setq j (+ j 1)))
      (st64 (addr a-wr) (+ wr take))
      (audio-release)
      take)))

(defun audio-queued ()
  (audio-acquire)
  (when (and (ld64 (addr a-queue)) (= (ld64 (addr a-running)) 0)) (drain-by-clock))
  (let ((n (- (ld64 (addr a-wr)) (ld64 (addr a-rd))))) (audio-release) n))

;;; ---------------------------------------------------------------- the keychain ----
;;; host/macos/modus-keychain.m's: the SSH identity and the known hosts (vessel's ios-ssh.lisp), as generic passwords
;;; of the service org.modus-lisp.modus -- 1030 get (name, buf, cap), 1031 put (name, buf, len), 1032 random bytes.
;;; No negative answers: one reads in the image as -errno.

(defdata kc-fns 256)
(defstring s-security "/System/Library/Frameworks/Security.framework/Security")
(defstring s-cf-dict-create "CFDictionaryCreate")
(defstring s-cf-data-create "CFDataCreate")
(defstring s-cf-data-length "CFDataGetLength")
(defstring s-cf-data-bytes "CFDataGetBytePtr")
(defstring s-cf-release "CFRelease")
(defstring s-sec-copy-matching "SecItemCopyMatching")
(defstring s-sec-delete "SecItemDelete")
(defstring s-sec-add "SecItemAdd")
(defstring s-sec-random "SecRandomCopyBytes")
(defstring s-key-callbacks "kCFTypeDictionaryKeyCallBacks")
(defstring s-value-callbacks "kCFTypeDictionaryValueCallBacks")
(defstring s-k-class "kSecClass")
(defstring s-k-generic "kSecClassGenericPassword")
(defstring s-k-service "kSecAttrService")
(defstring s-k-account "kSecAttrAccount")
(defstring s-k-return-data "kSecReturnData")
(defstring s-k-true "kCFBooleanTrue")
(defstring s-k-match-limit "kSecMatchLimit")
(defstring s-k-match-one "kSecMatchLimitOne")
(defstring s-k-value-data "kSecValueData")
(defstring s-k-accessible "kSecAttrAccessible")
(defstring s-k-after-unlock "kSecAttrAccessibleAfterFirstUnlock")
(defstring s-service "org.modus-lisp.modus")

(defun kc-fn (i name)
  (let ((slot (+ (addr kc-fns) (* 8 i))))
    (when (= (ld64 slot) 0) (ccall c-dlopen (addr s-security) 1) (st64 slot (ccall c-dlsym -2 name)))
    (ld64 slot)))
(defun kc-const (name) (ld-ptr (ccall c-dlsym -2 name)))         ; a CFStringRef (or other) the framework exports

(defun cfstr (s) (callptr (ios-fn 12 (addr s-cfstring-create)) 0 s #x08000100))

;; the query: N pairs (key value) at KV, the first three the item's class, service and account
(defun kc-dict (kv n)
  (with-buffers ((keys 64) (values 64))
    (let ((i 0))
      (while (< i n)                                           ; C arrays of pointers (4 bytes each on a watch)
        (st-ptr (+ keys (* (ptr-bytes) i)) (ld64 (+ kv (* 16 i)))) (st-ptr (+ values (* (ptr-bytes) i)) (ld64 (+ kv (* 16 i)) 8))
        (setq i (+ i 1))))
    (callptr (kc-fn 0 (addr s-cf-dict-create)) 0 keys values n
             (ccall c-dlsym -2 (addr s-key-callbacks)) (ccall c-dlsym -2 (addr s-value-callbacks)))))

(defun kc-base (kv service account)
  (st64 kv (kc-const (addr s-k-class))) (st64 kv (kc-const (addr s-k-generic)) 8)
  (st64 kv (kc-const (addr s-k-service)) 16) (st64 kv service 24)
  (st64 kv (kc-const (addr s-k-account)) 32) (st64 kv account 40))

(defun kc-get (name buf cap)
  (with-buffers ((kv 128) (out 8))
    (let ((service (cfstr (addr s-service))) (account (cfstr name)) (r 0))
      (kc-base kv service account)
      (st64 kv (kc-const (addr s-k-return-data)) 48) (st64 kv (kc-const (addr s-k-true)) 56)
      (st64 kv (kc-const (addr s-k-match-limit)) 64) (st64 kv (kc-const (addr s-k-match-one)) 72)
      (let ((q (kc-dict kv 5)))
        (st64 out 0)
        (when (and (= (callptr (kc-fn 4 (addr s-sec-copy-matching)) q out) 0) (ld-ptr out))
          (let ((n (callptr (kc-fn 2 (addr s-cf-data-length)) (ld-ptr out))))
            (when (<= n cap)
              (ccall c-memcpy buf (callptr (kc-fn 3 (addr s-cf-data-bytes)) (ld-ptr out)) n)
              (setq r n)))
          (callptr (kc-fn 8 (addr s-cf-release)) (ld-ptr out)))
        (callptr (kc-fn 8 (addr s-cf-release)) q))
      (callptr (kc-fn 8 (addr s-cf-release)) service)
      (callptr (kc-fn 8 (addr s-cf-release)) account)
      r)))

(defun kc-put (name buf len)
  (with-buffers ((kv 128))
    (let* ((service (cfstr (addr s-service))) (account (cfstr name))
           (data (callptr (kc-fn 1 (addr s-cf-data-create)) 0 buf len)) (r 0))
      (kc-base kv service account)
      (let ((q (kc-dict kv 3)))
        (callptr (kc-fn 5 (addr s-sec-delete)) q)
        (callptr (kc-fn 8 (addr s-cf-release)) q))
      (st64 kv (kc-const (addr s-k-value-data)) 48) (st64 kv data 56)
      (st64 kv (kc-const (addr s-k-accessible)) 64) (st64 kv (kc-const (addr s-k-after-unlock)) 72)
      (let ((a (kc-dict kv 5)))
        (setq r (if (= (logand (callptr (kc-fn 6 (addr s-sec-add)) a 0) #xFFFFFFFF) 0) 1 0))
        (callptr (kc-fn 8 (addr s-cf-release)) a))
      (callptr (kc-fn 8 (addr s-cf-release)) data)
      (callptr (kc-fn 8 (addr s-cf-release)) service)
      (callptr (kc-fn 8 (addr s-cf-release)) account)
      r)))

(defun kc-random (buf len)
  (if (= (logand (callptr (kc-fn 7 (addr s-sec-random)) 0 len buf) #xFFFFFFFF) 0) 1 0))

;;; A FAULT ON UIKit'S THREAD is never the image's (its code runs on its own thread; a callback is answered there): the
;;; host reports it, registers and all, rather than handing it to the image's handler.
(defun ios-on-fault (sig si uc)
  (if (/= (ccall c-pthread-main-np) 0) (report-fault sig si uc) (on-fault sig si uc)))

(defun install-fault-report ()
  (new-altstack)
  (when (ld64 (addr no-fatal-signals)) (return 0))   ; a real watch: a fault ends the app, with a crash report
  (with-buffers ((sa 16))
    (st-ptr sa (addr ios-on-fault))
    (st32 sa 0 (ptr-bytes))
    (st32 sa (logior #x40 #x1 #x10) (+ (ptr-bytes) 4))   ; SA_SIGINFO | SA_ONSTACK | SA_NODEFER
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
    ((= nr 1010) (audio-open a0 a1))
    ((= nr 1011) (audio-write a0 a1))
    ((= nr 1012) (audio-queued))
    ((= nr 1013) (ld64 (addr a-underruns)))
    ((= nr 1030) (kc-get a0 a1 a2))
    ((= nr 1031) (kc-put a0 a1 a2))
    ((= nr 1032) (kc-random a0 a1))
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

;; the directory the executable is in, into EXEDIR
(defun find-exedir ()
  (with-buffers ((n 8))
    (st32 n 4000)
    (when (= (ccall c-ns-get-executable-path (addr exedir) n) 0)
      (let ((l (ccall c-strlen (addr exedir))))
        (while (and (> l 0) (/= (ld8 (+ (addr exedir) l)) 47)) (setq l (- l 1)))
        (st8 (+ (addr exedir) l) 0)))))

;; modus.args beside the executable (a Mac app's in its Resources), one argument a line, as argv (an app is launched with none): a calloc'd array,
;; its count into COUNT; "@NAME" names a file in the bundle
(defun read-args (argv0 count)
  (with-buffers ((path 4200))
    (ccall c-memcpy path (addr exedir) (+ (ccall c-strlen (addr exedir)) 1))
    (ccall c-memcpy (+ path (ccall c-strlen path)) (addr s-modus-args) 12)
    (let ((fd (ccallv c-openat 3 darwin-at-fdcwd path 0)))
      (when (< fd 0)                                              ; a Mac app's: Contents/MacOS holds only code
        (ccall c-memcpy path (addr exedir) (+ (ccall c-strlen (addr exedir)) 1))
        (ccall c-memcpy (+ path (ccall c-strlen path)) (addr s-resources-args) 25)
        (setq fd (ccallv c-openat 3 darwin-at-fdcwd path 0)))
      (when (< fd 0) (return 0))
      (let* ((buf (ccall c-calloc 1 65536)) (n (ccall c-read fd buf 65535)) (nv (ccall c-calloc 64 8)) (nc 1) (i 0) (start 0))
        (ccall c-close fd)
        (st-ptr nv argv0)                                        ; a C argv: pointers (4 bytes on a watch)
        (while (and (< i n) (< nc 63))
          (when (or (= (ld8 (+ buf i)) 10) (= (ld8 (+ buf i)) 13))
            (st8 (+ buf i) 0)
            (when (> i start) (st-ptr (+ nv (* (ptr-bytes) nc)) (resolve-at (+ buf start))) (setq nc (+ nc 1)))
            (setq start (+ i 1)))
          (setq i (+ i 1)))
        (when (and (> n start) (< nc 63)) (st-ptr (+ nv (* (ptr-bytes) nc)) (resolve-at (+ buf start))) (setq nc (+ nc 1)))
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
  (new-altstack)                                                 ; sigaltstack is per thread
  (ccall c-pthread-setspecific (ld64 (addr tstate-key)) (ccall c-calloc 1 32))
  (modus-enter (ld64 (addr image-start)) (ld64 (addr image-start) 8))
  0)

;; THE IMAGE STARTED: mapped at its slide, a Linux stack made for it (from modus.args when the app was launched with no
;; arguments), faults reported, the UI's frameworks loaded and its delegates made, and the image running on a thread of
;; its own.  The arguments it was given are left in G-ARGC and G-ARGV, for the platform's UI to be started with.
;;; ------------------------------------------------------------------ in place ----
;;; RUNNING IN PLACE (modus-shim.c's, docs/macos-hosting.md): a device never lets an app map code it did not sign, so
;;; there the image is not remapped from __TEXT -- mvm/build-ios-app.lisp lays it out as segments of its own
;;; (IN-PLACE 1): __MODUS the code at its link address, __MODUSS the syscall slot a page below, __MODUSB the BSS tail,
;;; and the runtime-data region, the heap and the JIT arena RESERVED as zero-fill (__MODUSR, __MODUSH, __MODUSA), which
;;; the image's boot stub maps over in place.  The loader slides them all with the executable.  A world saved on the
;;; Mac brings its compiled code as __MODUSC, signed and read-only at the arena's base (PRELOADED 1): asked for, the
;;; arena is already there, and the image is told to compile nothing more (MODUS_NO_RUNTIME_JIT).

(defextern modus-region) (defextern modus-region-end)
(defextern modus-heap) (defextern modus-heap-end)
(defextern modus-arena) (defextern modus-arena-end)
(defextern modus-core)
(defdata reserved 64)                   ; up to 4 (lo hi) pairs
(defdata n-reserved 8)
(defdata preloaded-lo 8)
(defstring s-no-runtime-jit "MODUS_NO_RUNTIME_JIT=1")

(defun note-reserved (lo hi)
  (let ((n (ld64 (addr n-reserved))))
    (when (and (u< lo hi) (< n 4))
      (st64 (+ (addr reserved) (* 16 n)) lo) (st64 (+ (addr reserved) (* 16 n)) hi 8)
      (st64 (addr n-reserved) (+ n 1)))))

(defun in-reserved (a len)
  (let ((i 0) (n (ld64 (addr n-reserved))) (hit 0))
    (while (< i n)
      (when (and (u>= a (ld64 (+ (addr reserved) (* 16 i)))) (u<= (+ a len) (ld64 (+ (addr reserved) (* 16 i)) 8)))
        (setq hit 1) (break))
      (setq i (+ i 1)))
    hit))

;;; mmap, as shim.lisp's, and: the preloaded arena answered where it is; a fixed (or JIT) request inside a reservation
;;; mapped over it in place -- JIT memory cannot be MAP_FIXED, so the range is let go and asked for again as MAP_JIT at
;;; that address (where there is no JIT, a phone without the entitlement, it becomes plain RW data)
(defun dx-mmap (addr len prot flags fd off)
  (let ((f (logand flags 3))
        (noreplace (logtest flags #x100000))
        (jit (and (logtest prot 4) (logtest flags #x20))))
    (when (logtest flags #x20) (set-or f #x1000))
    (when (and (ld64 (addr preloaded-lo)) (= addr (ld64 (addr preloaded-lo)))) (return addr))
    (when (and addr (or (logtest flags #x10) noreplace jit) (in-reserved addr len))
      (when jit
        (ccall c-munmap addr len)
        (let ((p (ccall c-mmap addr len prot (logior f #x800) fd off)))
          (when (= p addr)
            (note-jit p (+ p (jit-split p len)))
            (jit-wp 1)
            (return p))
          (when (/= p -1) (ccall c-munmap p len))
          (setq prot (logand prot 3))))
      (let ((p (ccall c-mmap addr len prot (logior f #x10) fd off)))
        (return (if (= p -1) (neg-errno) p))))
    (if jit
        (set-or f #x800)
        (when (and (logtest flags #x10) (not noreplace)) (set-or f #x10)))
    (let ((p (ccall c-mmap addr len prot f fd off)))
      (when (and (/= p -1) jit)
        (when (and noreplace (/= p addr)) (ccall c-munmap p len) (return -17))
        (let ((jl (jit-split p len)))
          (note-jit p (+ p jl))
          (jit-wp 1)
          (return p)))
      (when (and (= p -1) (logtest prot 4) (logtest prot 2) (= addr 0))
        (setq p (ccall c-mmap 0 len (logand prot 3) f fd off)))
      (when (= p -1) (return (neg-errno)))
      (when (and noreplace (/= p addr)) (ccall c-munmap p len) (return -17))
      p)))

;; ENVP with NAME=VALUE (a string's address) added: a calloc'd array
(defun env-with (envp s)
  (let ((n 0))
    (while (ld-ptr (+ envp (* (ptr-bytes) n))) (setq n (+ n 1)))
    (let ((ne (ccall c-calloc (+ n 2) 8)) (i 0))
      (while (< i n) (st-ptr (+ ne (* (ptr-bytes) i)) (ld-ptr (+ envp (* (ptr-bytes) i)))) (setq i (+ i 1)))
      (st-ptr (+ ne (* (ptr-bytes) n)) s)
      ne)))

(defun launch (argc argv envp)
  (find-exedir)
  (ccall c-pthread-mutex-init (addr mb-lock) 0)
  (ccall c-pthread-cond-init (addr mb-cond) 0)
  (let* ((img (addr modus-image))
         (task (ld32 (import-value mach-task-self)))
         (env-slide (ccall c-getenv (addr s-slide)))
         (slide (if in-place
                    (- img (ld64 (+ img (ld64 img 32)) 16))   ; where the loader put it, from where it was linked
                    (if env-slide (parse-hex env-slide) default-slide))))
    (when (or (/= (ld32 img) #x464C457F) (/= (ld16 img 18) 183)) (die (addr s-not-elf) 0))
    (when preloaded
      (st64 (addr preloaded-lo) (addr modus-core))
      (setq envp (env-with envp (addr s-no-runtime-jit))))
    (when in-place
      (note-reserved (addr modus-region) (addr modus-region-end))
      (note-reserved (addr modus-heap) (addr modus-heap-end))
      (note-reserved (addr modus-arena) (addr modus-arena-end)))
    (with-buffers ((count 8))
      (when (= argc 1)
        (let ((nv (read-args (ld-ptr argv) count)))
          (when nv (setq argv nv) (setq argc (ld64 count))))))
    (let* ((ph (+ img (ld64 img 32)))
           (vaddr (+ (ld64 ph 16) slide)) (filesz (ld64 ph 32)) (memsz (ld64 ph 40))
           (span (logand (+ filesz (- page16k 1)) (- 0 page16k)))
           (slot (- vaddr page16k)))
      (when (or (/= (ld32 ph) 1) (/= (ld64 ph 8) 0)) (die (addr s-bad-phdr) (ld32 ph)))
      ;; 1. the code: our own signed pages remapped to the link address (slid) -- unless the loader put them there
      (unless in-place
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
          (when (/= kr 0) (die (addr s-slot) kr)))))
      (st64 slot (addr syscall-stub))
      (st64 (addr g-code-lo) vaddr)
      (st64 (addr g-code-hi) (+ vaddr memsz))
      (st64 (addr strace-on) (if (ccall c-getenv (addr s-env-strace)) 1 0))
      ;; 3. a Linux initial stack, every string in a 16-byte-aligned home
      (let* ((stack-size #x4000000)
             (stack (ccall c-mmap 0 stack-size 3 #x1002 -1 0))
             (envc 0) (total 0) (i 0))
        (when (= stack -1) (die (addr s-stack) (errno)))
        (while (ld-ptr (+ envp (* (ptr-bytes) envc))) (setq envc (+ envc 1)))
        (while (< i (+ argc envc))
          (let ((s (if (< i argc) (ld-ptr (+ argv (* (ptr-bytes) i))) (ld-ptr (+ envp (* (ptr-bytes) (- i argc)))))))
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
            (let* ((s (if (< i argc) (ld-ptr (+ argv (* (ptr-bytes) i))) (ld-ptr (+ envp (* (ptr-bytes) (- i argc))))))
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
          ;; 4. the UI's frameworks and delegates on this, the main thread (the platform's: UI-FRAMEWORKS,
          ;; MAKE-DELEGATES); the image on a thread of its own
          (ccall c-dlopen (addr s-libobjc) 1)
          (ccall c-dlopen (addr s-cf) 1)
          (ccall c-dlopen (addr s-iosurface) 1)
          (ui-frameworks)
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
          (st64 (addr g-argc) argc)
          (st64 (addr g-argv) argv)
          0)))))
