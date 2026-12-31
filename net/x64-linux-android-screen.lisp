;;;; x64-linux-android-screen.lisp -- the screen of an Android environment.
;;;;
;;;; Android draws into buffers that an allocator gives out, and hands the finished picture to a composer, which
;;;; puts it on a display.  Modus is both, as services on binder (AN-OFFER): a buffer is a file in memory, seen by
;;;; Android's programs through net/android/mapper.c, and a picture is a call of the environment's SHOW.
;;;; The numbers of the calls are the order of the methods in Android's interface files (AIDL): IAllocator,
;;;; version 2, and composer3's IComposer and IComposerClient, version 3.

(defstruct (droid (:conc-name dr-)) top (wide 0) (high 0) (dpi 160) (fine 1) show (layers nil) (made 0) (slots nil) (picture nil) (back nil) (vsync nil) (next 0) (on nil) (shown 0) (pads nil)     ; SLOTS: (slot files numbers) each; PADS: what a hand does
  (id 0) (port 0) (mode 0) (main-of nil) (more nil))
;; One is a screen.  An environment's first, screen 0, is always there; MORE of it are those plugged in since (ANDROID-PLUG), whose MAIN-OF
;; it is.  PORT is the socket it is in, by which Android knows it and its PADS again; MODE counts its sizes.
(defvar *droids* nil "The DROID of each environment with a screen.")
(defun dr-main (d) (or (dr-main-of d) d))
(defun dr-screen (d id)
  "The screen ID of D's environment; one that is seen by nobody if it was unplugged."
  (let ((d (dr-main d))) (if (= id 0) d (or (find id (dr-more d) :key #'dr-id) (make-droid :top (dr-top d) :main-of d :id id :wide 16 :high 16)))))
(defun dr-of (top) (find top *droids* :key #'dr-top))

(defun an-versioned (n hash serve)
  "SERVE, and the answers to which version N of the interface it is."
  (list 'an-versioned-serve n hash serve))
(defun an-versioned-serve (code in out call n hash serve)
  (case code (#xFFFFFF (pl+32 out 0 n) t) (#xFFFFFE (pl+32 out 0) (pl+string out hash) t) (t (lx-do serve code in out call))))
(defun an-refuse (out code) "The answer that a call went wrong in the service's own way CODE." (pl+32 out -8) (pl+string out "") (pl+32 out 0 code) t)

;;; ---- buffers ----
(defun dr-bytes (format) "Bytes of a pixel of FORMAT; NIL: planes of brightness and colour."
  (case format ((1 2 5 #x22 #x2B #x31 #x32 #x33 #x3A) 4) (3 3) ((4 #x30 #x39) 2) ((#x16 #x34 #x3B) 8) ((#x21 #x35 #x38) 1) ((#x11 #x23 #x32315659) nil) (t :none)))
(defun dr-buffer (top name w h layers format usage spare)
  "A new buffer: its file, and the numbers that go with it, whose meaning mapper.c knows."
  (let* ((px (dr-bytes format)) (up (lambda (n k) (* k (ceiling n k)))) (stride (cond ((null px) (funcall up w 16)) ((= format #x21) w) (t (funcall up w 16))))
         (size (* layers (if px (* stride h px) (+ (* stride h) (* 2 (funcall up (floor stride 2) 16) (ceiling h 2)))))) (page (funcall up size 4096)) (all (+ page 4096 (funcall up spare 4096))) (id (setq *an-made* (+ 1 *an-made*)))
         (n (lx-new-node :mode #o100777 :data (vector) :seals 0)))
    (unless (and (< all #x10000000) (lx-node-share top n)) (error "android: no memory for a buffer"))
    (lx-resize top n all)
    (an-poke top n (+ page 8) (concatenate 'vector (lx-ascii (subseq name 0 (min 127 (length name)))) #(0)))
    (values (make-lxfile :path (format nil "/memfd:~A (deleted)" name) :node n :flags 2)
            (list #x5355444D w h layers format (logand usage #xFFFFFFFF) (ash usage -32) stride (logand size #xFFFFFFFF) (ash size -32) (logand id #xFFFFFFFF) (ash id -32) (logand spare #xFFFFFFFF) (ash spare -32)) stride)))
(defun pl-described (in)
  "A BufferDescriptorInfo: name, width, height, layers, format, usage, bytes to spare."
  (pl-maybe in (lambda (in) (pl-struct in (lambda (in)
    (let* ((n (pl-32 in)) (at (pl-at in)) (name (map 'string #'code-char (let ((b (subseq (pl-data in) at (+ at n)))) (subseq b 0 (or (position 0 b) n)))))) (pl-skip in n)
      (list name (pl-32 in) (pl-32 in) (pl-32 in) (pl-32 in) (pl-64 in) (pl-64 in)))))))) 
(defun pl+handle (out files ints)
  "A NativeHandle."
  (pl+32 out 1) (pl+struct out (lambda (out) (pl+list out files (lambda (out f) (pl+32 out 1 0) (pl+file out f))) (pl+list out ints #'pl+32))))
(defun pl-handle (in)
  "A NativeHandle, or NIL: its files and its numbers.  The files are the reader's."
  (pl-maybe in (lambda (in) (pl-struct in (lambda (in) (list (remove nil (pl-list in (lambda (in) (pl-fd in)))) (pl-list in #'pl-32)))))))
(defun pl-fd (in) "A ParcelFileDescriptor, or NIL." (pl-maybe in (lambda (in) (if (zerop (pl-32 in)) (pl-file in) (prog1 (pl-file in) (pl-file in))))))
(defun an-allocator (top)
  (an-offer top "android.hardware.graphics.allocator.IAllocator/default" "android.hardware.graphics.allocator.IAllocator"
            (an-versioned 2 "modus" (list 'an-allocator-serve top))))
(defun an-allocator-serve (code in out call top) (declare (ignore call)) (pl-token in)
              (progn
                (case code
                  (2 (let* ((d (pl-described in)) (k (pl-32 in)))
                       (if (or (null d) (not (< 0 k 65)) (notevery #'plusp (subseq d 1 4)) (some (lambda (n) (> n 16384)) (subseq d 1 3)) (eq :none (dr-bytes (fifth d)))) (an-refuse out 3)
                           (let ((made (handler-case (loop repeat k collect (multiple-value-list (dr-buffer top (first d) (second d) (third d) (fourth d) (fifth d) (sixth d) (max 0 (seventh d))))) (error () nil))))
                             (if (null made) (an-refuse out 2)
                                 (progn (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out (third (first made))) (pl+list out made (lambda (out m) (pl+handle out (list (first m)) (second m)))))) t))))))
                  (3 (let ((d (pl-described in))) (pl+32 out 0 (if (and d (not (eq :none (dr-bytes (fifth d))))) 1 0)) t))
                  (4 (pl+32 out 0) (pl+string out "modus") t)
                  (t (an-refuse out 3)))))

;;; ---- the composer ----
(defconstant +dr-period+ 16666667)
(defconstant +dr-ports+ 24)
(defun dr-tell (d within code &rest numbers)
  "Android's callback object hears CODE about the screen D: (:64 n) or n each.  WITHIN is AN-CALL's."
  (let ((back (dr-back (dr-main d))))
    (when (and back (not (bp-gone (bn-proc back))))
      (let ((w (make-parcel :proc (an-house (dr-top d))))) (pl+token w "android.hardware.graphics.composer3.IComposerCallback") (pl+64 w (dr-id d)) (dolist (n numbers) (if (consp n) (pl+64 w (second n)) (pl+32 w n)))
        (an-call back code w :one-way (null within) :within within)))))
(defun dr-tick (now)
  "The pictures' beat."
  (dolist (m *droids*) (dr-beat m now) (dolist (d (dr-more m)) (dr-beat d now))))
(defun dr-beat (d now)
    (when (and (dr-vsync d) (>= now (dr-next d))) (let ((at (if (> (- now (dr-next d)) (* 4 +dr-period+)) now (dr-next d)))) (setf (dr-next d) (+ at +dr-period+)) (dr-tell d nil 4 (list :64 at) +dr-period+))))
(defun dr-buffer-read (d in)
  "A Buffer that the picture is in: remembered under its slot."
  (pl-struct in (lambda (in)
    (let* ((slot (pl-32 in)) (h (pl-handle in)) (fence (pl-fd in)))
      (when fence (lx-release (dr-top d) (list fence)))
      (when h (let ((old (assoc slot (dr-slots d)))) (when old (lx-release (dr-top d) (cadr old)) (setf (dr-slots d) (remove old (dr-slots d))))) (push (cons slot h) (dr-slots d)))
      (cdr (assoc slot (dr-slots d)))))))
(defun dr-skip (in) (pl-maybe in (lambda (in) (pl-struct in (lambda (in) (declare (ignore in)) nil)))))
(defun dr-layer (d in)
  "What a LayerCommand says of who is to compose the layer."
  (pl-32 in) (pl-struct in (lambda (in)
    (let ((id (pl-64 in)) (how nil))
      (dr-skip in) (dr-skip in) (pl-list in #'dr-skip) (dr-skip in) (dr-skip in)
      (setq how (pl-maybe in (lambda (in) (pl-struct in #'pl-32))))
      (when how (let ((l (assoc id (dr-layers d)))) (when l (setf (cdr l) how))))))))
(defun dr-command (d in)
  "One DisplayCommand; the answers to it, functions that write a CommandResultPayload each."
  (pl-32 in) (pl-struct in (lambda (in)
    (let* ((answers nil) (target nil) (id (pl-64 in)) (d (dr-screen d id)))
      (pl-list in (lambda (in) (dr-layer d in))) (pl-list in #'pl-32) (dr-skip in)
      (setq target (pl-maybe in (lambda (in) (pl-struct in (lambda (in) (pl-32 in) (dr-buffer-read d in))))))
      (when target (setf (dr-picture d) target))
      (dr-skip in) (dr-skip in)
      (let* ((check (pl-32 in)) (accept (pl-32 in)) (present (pl-32 in)) (either (pl-32 in)) (all (loop for l in (dr-layers d) unless (= 1 (cdr l)) collect l)))
        (declare (ignore accept))
        (when (plusp either) (push (lambda (out) (pl+32 out 5 1) (pl+struct out (lambda (out) (pl+64 out id) (pl+32 out 0)))) answers))
        (when (or (plusp check) (plusp either))                         ; Android draws every layer itself, into the picture
          (push (lambda (out) (pl+32 out 1 1) (pl+struct out (lambda (out) (pl+64 out id) (pl+list out all (lambda (out l) (pl+32 out 1) (pl+struct out (lambda (out) (pl+64 out (car l)) (pl+32 out 1)))))))) answers)
          (dolist (l all) (setf (cdr l) 1)))
        (when (and (plusp present) (dr-picture d)) (setf (dr-shown d) (+ 1 (dr-shown d))) (when (dr-show d) (funcall (dr-show d) d (car (first (dr-picture d))) (second (dr-picture d))))))
      (nreverse answers)))))
(defun dr-client (d) (an-object (dr-top d) "android.hardware.graphics.composer3.IComposerClient" (an-versioned 3 "modus" (list 'dr-client-serve d))))
(defun dr-client-serve (code in out call d)
  (let ((top (dr-top d)))
      (progn
        (progn (pl-token in)
          (flet ((none () (pl+32 out 0) t) (no () (an-refuse out 8)) (numbers (&rest l) (pl+32 out 0) (pl+list out l #'pl+32) t))
            (case code
              (1 (let* ((s (dr-screen d (pl-64 in))) (id (setf (dr-made d) (+ 1 (dr-made d))))) (push (cons id 0) (dr-layers s)) (pl+32 out 0) (pl+64 out id) t))
              (3 (let ((s (dr-screen d (pl-64 in))) (id (pl-64 in))) (setf (dr-layers s) (remove id (dr-layers s) :key #'car))) (none))
              (5 (let ((answers (apply #'append (pl-list in (lambda (in) (dr-command d in)))))) (pl+32 out 0) (pl+list out answers (lambda (out f) (pl+32 out 1) (funcall f out))) t))
              (6 (pl+32 out 0 (dr-mode (dr-screen d (pl-64 in)))) t) ((7) (numbers 0)) (8 (pl+32 out 0 16) (dotimes (i 16) (pl+32 out (if (zerop (mod i 5)) #x3F800000 0))) t)
              (9 (let* ((s (dr-screen d (pl-64 in))) (v (progn (pl-32 in) (case (pl-32 in) (1 (dr-wide s)) (2 (dr-high s)) (3 +dr-period+) ((4 5) (* 1000 (dr-dpi s))) (7 0) (t nil))))) (if v (progn (pl+32 out 0 v) t) (an-refuse out 4))))
              (10 (numbers)) (11 (numbers (dr-mode (dr-screen d (pl-64 in))))) (12 (pl+32 out 0 (if (zerop (pl-64 in)) 0 1)) t)
              (13 (let ((s (dr-screen d (pl-64 in)))) (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out (dr-port s) 128) (pl+bytes out (dr-edid s))))) t)
              (14 (pl+32 out 0) (pl+string out "Modus") t) (15 (pl+32 out 0 +dr-period+) t) (18 (pl+32 out 0 0) t)
              (19 (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out 0 0 0 0))) t) (20 (pl+32 out 0 0) t) (21 (numbers)) (24 (numbers 0)) (25 (numbers)) (26 (pl+32 out 0 0) t)
              (27 (let ((o (pl-object in))) (when (dr-back d) (an-let-go (dr-back d))) (setf (dr-back d) (an-hold o)) (dr-tell d call 1 1) (dolist (s (dr-more d)) (dr-tell s call 1 1))) (none))
              (28 (none)) (32 (pl+32 out 0 0) t) ((34 35 36) (none)) (38 (let ((s (dr-screen d (pl-64 in)))) (setf (dr-on s) (= 2 (pl-32 in)))) (none))
              (40 (let ((s (dr-screen d (pl-64 in)))) (setf (dr-vsync s) (= 1 (pl-32 in)) (dr-next s) (lx-ns top))) (none)) (41 (none)) (47 (none))
              (29 (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+64 out (lx-ns top)) (pl+32 out 0) (pl+64 out 0))) t)
              (42 (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out 0 0))) t) (43 (numbers))
              (46 (let ((s (dr-screen d (pl-64 in))))
                    (pl+32 out 0 1 1) (pl+struct out (lambda (out) (pl+32 out (dr-mode s) (dr-wide s) (dr-high s) 1) (pl+struct out (lambda (out) (let ((f (dr-float (dr-dpi s)))) (pl+32 out f f)))) (pl+32 out 0 +dr-period+ 0)))) t)
              (t (no))))))))
(defun dr-edid (d)
  "What a monitor says of itself: who made it, its number, and its name."
  (let ((v (make-array 128 :element-type '(unsigned-byte 8) :initial-element 0)))
    (replace v '(0 255 255 255 255 255 255 0 #x35 #xE4))                      ; MOD
    (setf (aref v 10) (+ 1 (dr-port d)) (aref v 12) (+ 1 (dr-port d)) (aref v 16) 1 (aref v 17) 36 (aref v 18) 1 (aref v 19) 4 (aref v 20) #x80)
    (replace v (concatenate 'vector '(0 0 0 #xFC 0) (lx-ascii (format nil "Modus ~D" (dr-port d))) '(10 32 32 32 32 32)) :start1 54 :end1 72)
    (setf (aref v 127) (logand 255 (- (reduce #'+ v))))
    v))
(defun android-plug (d wide high &key (dpi (dr-dpi (dr-main d))) (fine 1))
  "One more screen, WIDE by HIGH, for D's environment: the applications that are started on it have it for themselves.  NIL: there are too many.
   FINE: 2 has it drawn twice as large, and shown at half that size, with smoother signs and lines."
  (let* ((d (dr-main d)) (port (loop for i from 1 to +dr-ports+ unless (find i (dr-more d) :key #'dr-port) return i)))
    (when port
      (let ((s (make-droid :top (dr-top d) :main-of d :id (setf (dr-made d) (+ 1 (dr-made d))) :port port :mode 1 :wide (* fine wide) :high (* fine high) :dpi (* fine dpi) :fine fine :on t)))
        (setf (dr-more d) (append (dr-more d) (list s)))
        (dr-hands s) (dr-tell s nil 1 1)
        s))))
(defun android-size (s wide high)
  "The screen S, a plugged one, is WIDE by HIGH from now on."
  (unless (android-size-p s wide high)
    (setf (dr-wide s) (* (dr-fine s) wide) (dr-high s) (* (dr-fine s) high) (dr-mode s) (+ 1 (dr-mode s)))
    (dr-tell s nil 1 1)))
(defun android-size-p (s wide high) (and (= (* (dr-fine s) wide) (dr-wide s)) (= (* (dr-fine s) high) (dr-high s))))
(defun android-unplug (s)
  (let ((d (dr-main s)))
    (when (member s (dr-more d))
      (setf (dr-more d) (remove s (dr-more d)))
      (dr-tell s nil 1 0)
      (dolist (x (dr-slots s)) (lx-release (dr-top d) (cadr x))) (setf (dr-slots s) nil (dr-picture s) nil)
      (dr-hands s nil)
      (setq *dr-views* (remove s *dr-views* :key #'dv-droid)))
    nil))
(defun dr-float (n) "The bits of the whole number N, not 0, as a float." (let ((e (- (integer-length n) 1))) (logior (ash (+ e 127) 23) (logand #x7FFFFF (ash n (- 23 e))))))
(defun android-screen (top wide high &key (dpi 160) show)
  "TOP gets a display of WIDE by HIGH.  (SHOW droid node numbers) is called for each picture: NODE has its pixels, NUMBERS as DR-BUFFER's."
  (let ((d (make-droid :top top :wide wide :high high :dpi dpi :show show)))
    (setq *droids* (cons d (remove-if-not (lambda (x) (and (not (eq top (dr-top x))) (member (dr-top x) *lx-tops*))) *droids*)))
    (pushnew 'dr-tick *lx-tickers*)
    (an-allocator top)
    (dr-hands d)
    (an-offer top "android.hardware.graphics.composer3.IComposer/default" "android.hardware.graphics.composer3.IComposer"
              (an-versioned 3 "modus" (list 'dr-composer-serve d)))
    d))
(defun dr-composer-serve (code in out call d) (declare (ignore call)) (pl-token in)
  (case code (1 (pl+32 out 0) (pl+object out (dr-client d) 63) t) (2 (pl+32 out 0) (pl+list out '(3) #'pl+32) t) (t nil)))
(defun android-screen-files (mapper)
  "What the tree needs for it: MAPPER, the bytes of mapper.modus.so, and what Android is told of it."
  (list (cons "/vendor/lib64/hw/mapper.modus.so" mapper)
        (cons "/vendor/etc/vintf/manifest/modus.xml"
              (lx-ascii "<manifest version=\"8.0\" type=\"device\"><hal format=\"aidl\"><name>android.hardware.graphics.allocator</name><version>2</version><fqname>IAllocator/default</fqname></hal><hal format=\"aidl\"><name>android.hardware.graphics.composer3</name><version>3</version><fqname>IComposer/default</fqname></hal><hal format=\"native\"><name>mapper</name><version>5.0</version><interface><instance>modus</instance></interface></hal></manifest>
"))))

(defun android-again (top)
  "TOP was thawed (LINUX-THAW), maybe on a machine that had no Android yet: its screen, or NIL."
  (setq *an-order* 'in-order *an-changed* 'in-changed)
  (dolist (f '(an-do-soon at-tick dr-tick)) (pushnew f *lx-tickers*))
  (dr-of top))
(defun android-calm-p (top)
  "Whether TOP is all started, and nothing of it is with Modus: a time to freeze it."
  (let ((in (find top *in-all* :key #'in-top)))
    (and in (equal "1" (android-get top "sys.boot_completed")) (null *an-soon*) (null (in-run in)) (null (in-wait in)) (null (in-events in))
         (let ((s (gethash "modus-awake" (in-services in)))) (or (null s) (and (plusp (sv-began s)) (or (null (sv-lx s)) (lx-dead (sv-lx s)))))))))

(defun android-ports ()
  "What Android is told of whose hand is at which screen."
  (let ((text (lx-ascii (format nil "<ports>~%~{~A~}</ports>~%" (loop for i from 0 to +dr-ports+ collect (format nil "<port display=\"~D\" input=\"modus/~D/glass\" /><port display=\"~D\" input=\"modus/~D/keys\" />~%" i i i i))))))
    (list (cons "/vendor/etc/input-port-associations.xml" (lx-new-node :mode #o100444 :data text :size (length text))))))

;;; ---- what a hand does ----
;;; Two of Linux's input devices, as Android looks for them in /dev/input: a glass that is touched, the size of the
;;; display, and a keyboard.  An event is 24 bytes: the time, a type, a code, a value; one of type 0 ends what belongs together.
(defstruct (drp (:conc-name drp-)) name droid (kind nil) (files nil) (finger 0) (down nil))
(defconstant +drp-most+ 1024)                      ; events that wait for a program that does not read them
(defun drp-bits (codes &optional (bytes 96)) (let ((v (make-array bytes :initial-element 0))) (dolist (c codes v) (setf (aref v (ash c -3)) (logior (aref v (ash c -3)) (ash 1 (logand c 7)))))))
(defconstant +dr-back+ 158) (defconstant +dr-home+ 172) (defconstant +dr-power+ 116)             ; the keys of Android's own that every telephone has
(defun drp-ioctl (lx f n va)
  "What the program asks of a device.  The glass of a screen whose size may change is always as fine: 32768 by 32768."
  (let* ((p (lxn-target (lxf-node f))) (d (drp-droid p)) (what (logand n #xFF)) (size (logand (ash n -16) #x3FFF)) (glass (eq (drp-kind p) :glass)))
    (flet ((give (bytes) (let ((k (min size (length bytes)))) (if (lx-put lx va bytes 0 k) k -14))) (bits (&rest codes) (drp-bits codes)))
      (cond ((/= (logand (ash n -8) #xFF) #x45) -25)
            ((= what 1) (give (lx-words (cons 32 #x10001))) 0)
            ((= what 2) (give (vector 6 0 #x4D 0 (if glass 1 2) 0 1 0)) 0)
            ((= what 6) (give (concatenate 'vector (lx-ascii (drp-name p)) '(0))))
            ((= what 7) (give (concatenate 'vector (lx-ascii (format nil "modus/~D/~A" (dr-port d) (if glass "glass" "keys"))) '(0)))) ((= what 8) -2)
            ((= what 9) (give (if glass (bits 1) (bits))))                                           ; what is touched is what is seen
            ((<= #x18 what #x1B) (give (if (and glass (= what #x18) (drp-down p)) (bits #x14A) (bits))))
            ((= what #x20) (give (if glass (bits 0 1 3) (bits 0 1))))
            ((= what #x21) (give (if glass (bits #x14A) (drp-bits (append (loop for i from 1 to 127 collect i) (list +dr-back+ +dr-home+))))))
            ((= what #x23) (give (if glass (bits #x2F #x35 #x36 #x39) (bits))))
            ((<= #x20 what #x3F) (give (bits)))
            ((<= #x40 what #x7F)
             (let ((most (case (- what #x40) (#x2F 0) (#x35 (if (dr-main-of d) 32767 (- (dr-wide d) 1))) (#x36 (if (dr-main-of d) 32767 (- (dr-high d) 1))) (#x39 65535))))
               (if (and glass most) (progn (give (lx-words (cons 32 0) (cons 32 0) (cons 32 most) (cons 32 0) (cons 32 0) (cons 32 0))) 0) -22)))
            ((member what '(3 #x90 #xA0)) 0)
            (t -22)))))
(lx-driver :pad
  :open (lambda (lx f) (setf (lxf-data f) nil) (push f (drp-files (lxn-target (lxf-node f)))))
  :drop (lambda (lx f) (let ((p (lxn-target (lxf-node f)))) (setf (drp-files p) (remove f (drp-files p)))))
  :ioctl 'drp-ioctl
  :ready (lambda (f) (if (lxf-data f) 5 4))
  :write (lambda (lx f va n) n)
  :read (lambda (lx f va n)
          (cond ((< n 24) -22) ((null (lxf-data f)) -11)
                (t (let ((k 0)) (loop while (and (lxf-data f) (<= (+ k 24) n)) do (if (lx-put lx (+ va k) (pop (lxf-data f))) (setq k (+ k 24)) (return (setq k -14)))) k)))))
(defun drp-say (p &rest events)
  "Those that read P get the EVENTS, (type code value) each."
  (multiple-value-bind (s ns) (floor (lx-ns (dr-top (drp-droid p))) 1000000000)
    (let ((l (mapcar (lambda (e) (lx-words s (floor ns 1000) (cons 16 (first e)) (cons 16 (second e)) (cons 32 (logand #xFFFFFFFF (third e))))) (append events '((0 0 0))))))
      (dolist (f (drp-files p)) (unless (nthcdr +drp-most+ (lxf-data f)) (setf (lxf-data f) (append (lxf-data f) l) (lxf-gen f) (lx-stamp))))
      (length (drp-files p)))))
(defun android-touch (d x y down)
  "A finger is at X, Y of the droid D's display, or no longer."
  (let ((p (first (dr-pads d))) (x (max 0 (min x (- (dr-wide d) 1)))) (y (max 0 (min y (- (dr-high d) 1)))))
    (when (dr-main-of d) (setq x (floor (* 16384 (+ 1 (* 2 x))) (dr-wide d)) y (floor (* 16384 (+ 1 (* 2 y))) (dr-high d))))
    (cond ((and down (drp-down p)) (drp-say p (list 3 #x35 x) (list 3 #x36 y)))
          (down (setf (drp-down p) t (drp-finger p) (logand #xFFFF (+ 1 (drp-finger p)))) (drp-say p '(3 #x2F 0) (list 3 #x39 (drp-finger p)) '(1 #x14A 1) (list 3 #x35 x) (list 3 #x36 y)))
          ((drp-down p) (setf (drp-down p) nil) (drp-say p '(3 #x2F 0) '(3 #x39 -1) '(1 #x14A 0))))))
(defun android-key (d code down) "The key with Linux's number CODE goes DOWN, or up." (when (or (<= 1 code 127) (= code +dr-back+) (= code +dr-home+)) (drp-say (second (dr-pads d)) (list 1 code (if down 1 0)))))
(defun dr-hands (d &optional (there t))
  "The screen D can be touched, and has a keyboard; or, not THERE, no longer."
  (let* ((top (dr-top d)) (at (linux-directory (lx-root top) "/dev/input" #o755)) (dir (lxn-kids at)))
    (when there (setf (dr-pads d) (list (make-drp :name (if (dr-main-of d) (format nil "Modus glass ~D" (dr-port d)) "Modus glass") :droid d :kind :glass) (make-drp :name (if (dr-main-of d) (format nil "Modus keyboard ~D" (dr-port d)) "Modus keyboard") :droid d :kind :keys))))
    (loop for p in (dr-pads d) for i from (* 2 (dr-port d))
          do (let* ((name (format nil "event~D" i)) (n (if there (lx-new-node :kind :pad :mode #o20660 :target p) (gethash name dir))))
               (if there (setf (gethash name dir) n) (remhash name dir))
               (when (and n (dr-main-of d)) (lx-notice top (if there #x100 #x200) n at name))))))

;;; ---- its window ----
;;; A desk shows the display in a window of its own.  The window's thread only leaves word (ANDROID-TELL) and takes what
;;; is new (ANDROID-DRAW); the environment's thread copies the pictures and is the hand.
(defstruct (drview (:conc-name dv-)) droid (wide 0) (high 0) (px nil) (lock (sb-thread:make-mutex :name "droid")) (fresh nil) (seen t) (news nil) (later nil) (shift nil) (at nil) (full nil))
;; WIDE, HIGH: how large PX is; FRESH: a picture that PX has not; SEEN: the window has what PX has; NEWS: the window's words, the newest first; LATER: (ns function) each, the hand's next moves; AT: where a button is held; FULL: the picture before it is halved
(defvar *dr-views* nil)
(defun android-view (d)
  "A window's side of the droid D."
  (let ((v (make-drview :droid d :px (make-array 0 :element-type '(unsigned-byte 32)))))
    (setf (dr-show d) (lambda (d node numbers) (declare (ignore d node numbers)) (setf (dv-fresh v) t)))
    (setq *dr-views* (cons v (remove-if-not (lambda (x) (member (dr-top (dv-droid x)) *lx-tops*)) *dr-views*)))
    (pushnew 'dv-tick *lx-tickers*)
    v))
(defun android-tell (v &rest news)
  "The window's word, from any thread: (:KEY down keysym), (:POINTER mask x y), (:LOOK), to have the picture again."
  (sb-thread:with-mutex ((dv-lock v)) (push news (dv-news v))))
(defun android-news-p () (dolist (v *dr-views* nil) (when (dv-news v) (return t))))
(defun dv-swap (px from to)
  "Red first, as Android has it, to blue first."
  (declare (type (simple-array (unsigned-byte 32) (*)) px) (type fixnum from to))
  (loop for i fixnum from from below to
        do (let ((p (aref px i))) (declare (type fixnum p))
             (setf (aref px i) (logior (logand p #xFF00) (ash (logand p #xFF) 16) (logand (ash p -16) #xFF))))))
(defun dv-half (from px w h)
  "W x H pixels of FROM as a quarter as many in PX, each the mean of four, and blue first where it was red."
  (declare (type (simple-array (unsigned-byte 32) (*)) from px) (type fixnum w h))
  (let ((n (ash w -1)))
    (declare (type fixnum n))
    (dotimes (y (ash h -1))
      (let ((i (* 2 y w)) (o (* y n)))
        (declare (type fixnum i o))
        (dotimes (x n)
          (let* ((a (aref from i)) (b (aref from (+ i 1))) (c (aref from (+ i w))) (d (aref from (+ i w 1)))
                 (g (+ (logand a #xFF00) (logand b #xFF00) (logand c #xFF00) (logand d #xFF00)))
                 (m (ash (+ (logand a #xFF00FF) (logand b #xFF00FF) (logand c #xFF00FF) (logand d #xFF00FF) #x20002) -2)))
            (declare (type fixnum a b c d g m))
            (setf (aref px o) (logior (logand (ash (+ g #x200) -2) #xFF00) (ash (logand m #xFF) 16) (logand (ash m -16) #xFF)))
            (setq i (+ i 2) o (+ o 1))))))))
(defun dv-copy (v)
  "What Android showed last to V: true, if it is a picture of the size V's screen has now."
  (let* ((d (dv-droid v)) (p (dr-picture d)) (w (dr-wide d)) (h (dr-high d)) (fine (dr-fine d)) (vw (floor w fine)) (vh (floor h fine)))
    (when p
      (let* ((node (lxf-node (car (first p)))) (i (second p)) (stride (nth 7 i)) (px (dv-px v)) (red (not (eql 5 (fifth i)))))
        (flet ((room (n) (make-array n :element-type '(unsigned-byte 32) :initial-element 0)))
          (when (and (= (second i) w) (= (third i) h) (eql 4 (dr-bytes (fifth i))))
            (unless (and (= vw (dv-wide v)) (= vh (dv-high v))) (setq px (room (* vw vh))) (setf (dv-px v) px (dv-wide v) vw (dv-high v) vh))
            (let ((to (cond ((= fine 1) px) ((eql (length (dv-full v)) (* w h)) (dv-full v)) (t (setf (dv-full v) (room (* w h)))))))
              (if (= stride w) (wl-node-words node 0 to 0 (* w h)) (dotimes (y h) (wl-node-words node (* 4 y stride) to (* y w) w)))
              (unless (= fine 1) (dv-half to px w h))
              (unless (eq red (> fine 1)) (dv-swap px 0 (* vw vh))))
            t))))))
(defun android-draw (v dst dw dh)
  "What V has, if it is new, into DST, DW x DH pixels, on its thread: whether it was."
  (unless (dv-seen v)
    (sb-thread:with-mutex ((dv-lock v))
      (let* ((w (dv-wide v)) (k (min w dw)) (px (dv-px v)))
        (dotimes (y (min dh (dv-high v))) (replace dst px :start1 (* y dw) :start2 (* y w) :end2 (+ (* y w) k))))
      (setf (dv-seen v) t))
    t))
(defun dv-wheel (v x y way now)
  "A finger that pulls what is at X, Y a little, and rests before it lets go, or all would fly on."
  (unless (or (dv-at v) (nthcdr 24 (dv-later v)))
    (let* ((d (dv-droid v)) (at (if (dv-later v) (first (car (last (dv-later v)))) now)) (most (- (dr-high d) 1)) (y0 (max 1 (min (- most 1) y))) (l nil))
      (flet ((then (ms y down) (setq at (+ at (* ms 1000000))) (push (list at (lambda () (android-touch d x (max 0 (min most y)) down))) l)))
        (then 1 y0 t) (let ((way (* way (dr-fine d)))) (loop for i from 1 to 5 do (then 8 (+ y0 (* way i 18)) t)) (then 30 (+ y0 (* way 91)) t) (then 8 (+ y0 (* way 91)) nil)))
      (setf (dv-later v) (append (dv-later v) (nreverse l))))))
(defun dv-hear (v x now)
  (let ((d (dv-droid v)))
    (ecase (first x)
      (:look (setf (dv-fresh v) t))
      (:pointer (destructuring-bind (mask x y) (rest x)
        (let ((left (logtest mask 1)) (x (* x (dr-fine d))) (y (* y (dr-fine d))))
          (cond ((and (logtest mask 5) (not (dr-on d)) (null (dr-main-of d)))                                ; asleep: this press wakes it, and is no more
                 (unless (eq :woke (dv-at v)) (setf (dv-at v) :woke) (android-key d +dr-power+ t) (android-key d +dr-power+ nil)))
                ((eq :woke (dv-at v)) (when (zerop mask) (setf (dv-at v) nil)))
                (left (setf (dv-later v) nil (dv-at v) t) (android-touch d x y t))
                ((dv-at v) (setf (dv-at v) nil) (android-touch d x y nil))
                ((logtest mask 8) (dv-wheel v x y 1 now)) ((logtest mask 16) (dv-wheel v x y -1 now)))
          (when (and (logtest mask 4) (not left) (not (eq :woke (dv-at v)))) (android-key d +dr-back+ t) (android-key d +dr-back+ nil)))))
      (:key (destructuring-bind (down sym) (rest x)
        (multiple-value-bind (code shift) (wl-key-of sym)
          (cond ((null code))
                ((= code 1) (android-key d +dr-back+ down)) ((= code 125) (android-key d +dr-home+ down))
                (t (when (member code '(42 54)) (setf (dv-shift v) down))
                   ;; a sign that wants shift, or none, whatever is held: a phone's keyboard, or another country's
                   (let ((wrong (and down (not (eq shift :either)) (not (eq (and shift t) (and (dv-shift v) t))))))
                     (when wrong (android-key d 42 (and shift t))) (android-key d code down) (when wrong (android-key d 42 (not shift))))))))))))
(defun dv-tick (now)
  (dolist (v *dr-views*)
    (when (dv-news v) (dolist (x (reverse (sb-thread:with-mutex ((dv-lock v)) (shiftf (dv-news v) nil)))) (dv-hear v x now)))
    (loop while (and (dv-later v) (>= now (first (first (dv-later v))))) do (funcall (second (pop (dv-later v)))))
    (when (and (dv-fresh v) (dv-seen v))
      (setf (dv-fresh v) nil) (when (sb-thread:with-mutex ((dv-lock v)) (dv-copy v)) (setf (dv-seen v) nil)))))

;;; ---- the applications ----
(defun android-do (top command then &optional (uid 2000))
  "The shell of the environment TOP does COMMAND; at its end THEN, a function of what it wrote, is called."
  (let* ((said nil)
         (p (linux-add top "/system/bin/sh" (list "-c" command)
                       :env '("PATH=/system/bin" "ANDROID_ROOT=/system" "ANDROID_DATA=/data" "ANDROID_ART_ROOT=/apex/com.android.art" "ANDROID_I18N_ROOT=/apex/com.android.i18n" "ANDROID_TZDATA_ROOT=/apex/com.android.tzdata")
                       :out (lambda (b) (push (map 'string #'code-char b) said) (length b)))))
    (setf (lx-uid p) uid (lx-gid p) uid (lx-over p) (lambda (p) (declare (ignore p)) (when then (handler-case (funcall then (apply #'concatenate 'string (reverse said))) (error (e) (format t "space/android: after ~A: ~A~%" command e)))) t))
    p))
(defun an-stored (node name)
  "The bytes of the file NAME in the package NODE, if it is there and not packed: a vector, or NIL."
  (let* ((n (lxn-size node)) (k (min n 65600)) (b (lx-node-bytes node (- n k) k)) (e (loop for i from (- k 22) downto 0 when (and (= #x50 (aref b i)) (= #x4B (aref b (+ i 1))) (= 5 (aref b (+ i 2))) (= 6 (aref b (+ i 3)))) return i)))
    (flet ((n2 (v i) (logior (aref v i) (ash (aref v (+ i 1)) 8))) (n4 (v i) (logior (aref v i) (ash (aref v (+ i 1)) 8) (ash (aref v (+ i 2)) 16) (ash (aref v (+ i 3)) 24))))
      (when e
        (let* ((size (n4 b (+ e 12))) (d (lx-node-bytes node (n4 b (+ e 16)) size)) (at 0) (want (lx-ascii name)))
          (loop while (< (+ at 46) size)
                do (let ((l (n2 d (+ at 28))))
                     (when (and (= l (length want)) (not (mismatch want d :start2 (+ at 46) :end2 (+ at 46 l))))
                       (return (if (plusp (n2 d (+ at 10))) nil
                                   (let* ((o (n4 d (+ at 42))) (h (lx-node-bytes node o 30))) (lx-node-bytes node (+ o 30 (n2 h 26) (n2 h 28)) (n4 d (+ at 24)))))))
                     (setq at (+ at 46 l (n2 d (+ at 30)) (n2 d (+ at 32)))))))))))
(defun an-resource (b id &optional (deep 4))
  "The string with the number ID in B, a package's table of resources, as it is in no language in particular; or NIL."
  (labels ((n2 (i) (logior (aref b i) (ash (aref b (+ i 1)) 8))) (n4 (i) (logior (n2 i) (ash (n2 (+ i 2)) 16)))
           (pooled (at k)                             ; string K of the pool AT
             (let* ((wide (not (logtest 256 (n4 (+ at 16))))) (o (+ at (n4 (+ at 20)) (n4 (+ at 28 (* 4 k))))))
               (if wide (let ((n (n2 o))) (map 'string (lambda (i) (code-char (n2 (+ o 2 (* 2 i))))) (loop for i from 0 below n collect i)))
                   (progn (setq o (+ o (if (logtest 128 (aref b o)) 2 1)))
                          (let ((n (aref b o))) (if (logtest 128 n) (setq n (logior (ash (logand n 127) 8) (aref b (+ o 1))) o (+ o 2)) (setq o (+ o 1))) (an-utf8 (subseq b o (+ o n)))))))))
    (let ((at (n2 2)) (end (length b)) (pool nil) (inside nil) (best nil))
      (loop while (< (+ at 8) end)
            do (let ((kind (n2 at)) (head (n2 (+ at 2))) (size (n4 (+ at 4))))
                 (cond ((and (= kind 1) (null pool)) (setq pool at))
                       ((= kind #x200) (setq inside (= (n4 (+ at 8)) (ash id -24)) size head))
                       ((and (= kind #x201) inside (= (aref b (+ at 8)) (logand 255 (ash id -16))) (null best) (loop for i from (+ at 24) below (+ at 20 (n4 (+ at 20))) always (zerop (aref b i))))
                        (let* ((flags (aref b (+ at 9))) (many (n4 (+ at 12))) (start (+ at (n4 (+ at 16)))) (want (logand id #xFFFF)) (e nil))
                          (cond ((logtest flags 1) (dotimes (i many) (when (= want (n2 (+ at head (* 4 i)))) (setq e (* 4 (n2 (+ at head (* 4 i) 2)))))))
                                ((>= want many)) ((logtest flags 2) (let ((o (n2 (+ at head (* 2 want))))) (unless (= o #xFFFF) (setq e (* 4 o)))))
                                (t (let ((o (n4 (+ at head (* 4 want))))) (unless (= o #xFFFFFFFF) (setq e o)))))
                          (when e
                            (let* ((e (+ start e)) (f (n2 (+ e 2))))
                              (cond ((logtest f 8) (setq best (cons (ash f -8) (n4 (+ e 4))))) ((logtest f 1)) (t (setq best (cons (aref b (+ e 11)) (n4 (+ e 12)))))))))))
                 (setq at (+ at (max 8 size)))))
      (case (car best) (3 (and pool (pooled pool (cdr best)))) (1 (if (plusp deep) (an-resource b (cdr best) (- deep 1)) nil)) (t nil)))))
(defun an-utf8 (b)
  (let ((l nil) (i 0) (n (length b)))
    (loop while (< i n)
          do (let* ((c (aref b i)) (k (cond ((< c #x80) 0) ((< c #xE0) 1) ((< c #xF0) 2) (t 3))) (x (if (= k 0) c (logand c (ash #x3F (- k))))))
               (dotimes (j k) (setq x (logior (ash x 6) (if (< (+ i j 1) n) (logand #x3F (aref b (+ i j 1))) 0))))
               (push (code-char x) l) (setq i (+ i k 1))))
    (coerce (nreverse l) 'string)))
(defun android-applications (top then)
  "THEN is called with what can be started in TOP, (component name) each, by name."
  (android-ask top "package" '("query-activities" "-a" "android.intent.action.MAIN" "-c" "android.intent.category.LAUNCHER")
    (lambda (said &aux (said (or said "")))
      (let ((l nil) (class nil) (label nil) (package nil) (from 0))
        (flet ((after (line key) (let ((p (search key line))) (when p (let ((a (+ p (length key)))) (subseq line a (or (position #\Space line :start a) (length line))))))))
          (loop
            (let* ((end (or (position #\Newline said :start from) (length said))) (line (subseq said from end)))
              (let ((x (string-trim " " line)))
                (cond ((search "ActivityInfo:" x) (setq class nil package nil label nil))
                      ((and (null class) (eql 0 (search "name=" x))) (setq class (after x "name=")))
                      ((and (null package) (eql 0 (search "packageName=" x))) (setq package (after x "packageName=")))
                      ((and (null label) (eql 0 (search "labelRes=" x))) (setq label (after x "labelRes=")))
                      ((and class (eql 0 (search "sourceDir=" x)))
                       (let* ((node (lx-lookup top (after x "sourceDir="))) (id (and label (> (length label) 2) (parse-integer label :start 2 :radix 16 :junk-allowed t)))
                              (name (and node id (plusp id) (ignore-errors (let ((b (an-stored node "resources.arsc"))) (and b (an-resource b id)))))))
                         (push (list (concatenate 'string package "/" class) (or name (string-capitalize (subseq package (+ 1 (or (position #\. package :from-end t) -1)))))) l) (setq class nil package nil label nil)))))
              (when (>= end (length said)) (return)) (setq from (+ end 1)))))
        (funcall then (sort l #'string-lessp :key #'second))))))
;;; What Android's own `cmd' does, without a program that has to be started for it: a service is given words, and files to
;;; write to.  Here these are one that Lisp hears.
(lx-driver :heard :write (lambda (lx f va n) (let ((b (lx-get lx va (min n 65536)))) (if b (progn (push b (car (lxf-data f))) (length b)) -14))) :read (lambda (lx f va n) 0) :ready (lambda (f) 5))
(defun android-ask (top service words then &optional in)
  "The service SERVICE of the environment TOP does what the strings WORDS say; THEN gets what it wrote, or NIL when it is not there.
   IN: the file it reads from."
  (let ((m (cdr (assoc (cons top "binder") *bn-managers* :test #'equal))) (w (make-parcel :proc (an-house top))) (said (list nil)))
    (flet ((over (ok)
             (handler-case (funcall then (and ok (map 'string #'code-char (apply #'concatenate 'vector (reverse (car said))))))
               (error (e) (format t "~&space/android: after ~A ~A: ~A~%" service (first words) (handler-case (princ-to-string e) (error () (type-of e))))))))
      (if (null m) (over nil)
          (progn
            (pl+token w "android.os.IServiceManager") (pl+string w service)
            (an-call m 2 w :then                                          ; checkService
              (lambda (found)
                (let ((n (and found (zerop (pl-32 found)) (pl-object found))) (w (make-parcel :proc (an-house top))))
                  (if (null n) (over nil)
                      (progn
                        (dotimes (i 3) (pl+file w (if (and in (= i 0)) in (make-lxfile :path "pipe:[1]" :kind :heard :flags (if (= i 0) 0 1) :data said))))
                        (pl+list w words #'pl+string) (pl+object w nil) (pl+object w nil)     ; nobody to open files for it, or to hear of the result
                        (an-call n #x5F434D44 w :then (lambda (done) (over done)))))))))))))
(defvar *an-later* nil "(when . function) each, what is to be done then.")
(defun an-do-later (at &aux (now (get-internal-real-time)))
  (declare (ignore at))
  (dolist (x *an-later*) (when (<= (car x) now) (setq *an-later* (remove x *an-later*)) (funcall (cdr x)))))
(defun an-again (ms f) (pushnew 'an-do-later *lx-tickers*) (push (cons (+ (get-internal-real-time) (floor (* ms internal-time-units-per-second) 1000)) f) *an-later*) (lx-stamp) nil)
(defun an-find (screen then)
  "THEN gets the number that Android has for SCREEN, a string, as soon as it has one; NIL if it does not take it."
  (let ((mark (format nil "port=~D" (dr-port screen))) (until (+ (get-internal-real-time) (* 20 internal-time-units-per-second))))
    (labels ((look ()
               (android-ask (dr-top screen) "display" '("get-displays")
                 (lambda (said)
                   (let ((id nil) (from 0))
                     (loop while (and said (null id) from)
                           do (let* ((at (search "Display id " said :start2 from)) (end (and at (or (search "Display id " said :start2 (+ at 11)) (length said)))) (p (and at (search mark said :start2 at :end2 end))))
                                (when (and p (< (+ p (length mark)) end) (not (digit-char-p (char said (+ p (length mark)))))) (setq id (subseq said (+ at 11) (position #\: said :start at))))
                                (setq from (and at (< end (length said)) end))))
                     (if (or id (>= (get-internal-real-time) until)) (funcall then id) (an-again 10 #'look)))))))
      (look))))
(defun android-open (screen component then)
  "The application COMPONENT starts on SCREEN, one of ANDROID-PLUG's, which is its alone; THEN hears what Android says to that."
  (an-find screen
    (lambda (id)
      (if (null id) (when then (funcall then "Error: the screen was not taken"))
          ;; how fine a screen is, Android takes from ro.sf.lcd_density for all of them, unless it is told
          (android-ask (dr-top screen) "window" (list "density" (format nil "~D" (dr-dpi screen)) "-d" id)
            (lambda (said) (declare (ignore said))
            (android-ask (dr-top screen) "activity" (list "start-activity" "-W" "--display" id "-a" "android.intent.action.MAIN" "-c" "android.intent.category.LAUNCHER" "-n" component) (or then #'list))))))))
(defun android-packages-of (applications) "The packages that have APPLICATIONS, as ANDROID-APPLICATIONS gives them." (remove-duplicates (mapcar (lambda (x) (subseq (first x) 0 (position #\/ (first x)))) applications) :test #'string=))
(defun android-compile (top packages then)
  "The programs of PACKAGES are made the machine's own, those that are not yet; else each start of theirs begins with an interpreter."
  (if (null packages) (funcall then "")
      (android-ask top "package" (list "compile" "-m" "speed" (first packages)) (lambda (said) (declare (ignore said)) (android-compile top (rest packages) then)))))
;;; What of it changes when an application comes or goes, or is allowed something.
(defun android-changed (top)
  "Something that is EQUAL to what it was as long as TOP has the same applications."
  (mapcar (lambda (p) (let ((n (lx-lookup top p))) (and n (list (lxn-size n) (lxn-mtime n)))))
          '("/data/system/packages.xml" "/data/misc_de/0/apexdata/com.android.permission/runtime-permissions.xml")))
(defun android-install (top bytes then)
  "The application whose package BYTES are, a vector.  THEN hears what Android says to it, which has \"Success\" in it or why not."
  (let ((n (length bytes)))
    (android-ask top "package" (list "install" "-r" "-S" (format nil "~D" n)) then
                 (make-lxfile :path "/install.apk" :kind :file :node (lx-new-node :mode #o100444 :data bytes :size n) :flags 0))))
(defun an-tasks (screen then)
  "THEN gets the numbers of what is on SCREEN, strings."
  (an-find screen
    (lambda (id)
      (android-ask (dr-top screen) "activity" '("stack" "list")
        (lambda (said)
          (let ((l nil) (from 0) (mark (format nil "displayId=~A" id)))
            (loop while (and id said from)
                  do (let* ((end (or (position #\Newline said :start from) (length said))) (at (+ from 12)) (p (search mark said :start2 from :end2 end)))
                       (when (and p (> end at) (string= "RootTask id=" (subseq said from at)) (or (= end (+ p (length mark))) (not (digit-char-p (char said (+ p (length mark)))))))
                         (push (subseq said at (position-if-not #'digit-char-p said :start at)) l))
                       (setq from (and (< end (length said)) (+ end 1)))))
            (funcall then l)))))))
(defun android-left (screen then)
  "THEN hears whether any application is on SCREEN."
  (an-tasks screen (lambda (l) (funcall then (and l t)))))
(defun android-close (screen then)
  "What is on SCREEN ends, as when somebody puts it away; then the screen is unplugged."
  (an-tasks screen
    (lambda (l)
      (labels ((next (l said) (if l (android-ask (dr-top screen) "activity" (list "stack" "remove" (first l)) (lambda (said) (next (rest l) said))) (progn (android-unplug screen) (when then (funcall then said))))))
        (next l "")))))
