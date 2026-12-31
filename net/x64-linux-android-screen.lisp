;;;; x64-linux-android-screen.lisp -- the screen of an Android environment.
;;;;
;;;; Android draws into buffers that an allocator gives out, and hands the finished picture to a composer, which
;;;; puts it on a display.  Modus is both, as services on binder (AN-OFFER): a buffer is a file in memory, seen by
;;;; Android's programs through net/android/mapper.c, and a picture is a call of the environment's SHOW.
;;;; The numbers of the calls are the order of the methods in Android's interface files (AIDL): IAllocator,
;;;; version 2, and composer3's IComposer and IComposerClient, version 3.

(defstruct (droid (:conc-name dr-)) top (wide 0) (high 0) (dpi 160) show (layers nil) (made 0) (slots nil) (picture nil) (back nil) (vsync nil) (next 0) (on nil) (shown 0))     ; SLOTS: (slot . file), what the pictures lie in; BACK: Android's object that is told
(defvar *droids* nil "The DROID of each environment with a screen.")
(defun dr-of (top) (find top *droids* :key #'dr-top))

(defun an-versioned (n hash serve)
  "SERVE, and the answers to which version N of the interface it is."
  (lambda (code in out call) (case code (#xFFFFFF (pl+32 out 0 n) t) (#xFFFFFE (pl+32 out 0) (pl+string out hash) t) (t (funcall serve code in out call)))))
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
            (an-versioned 2 "modus"
              (lambda (code in out call) (declare (ignore call)) (pl-token in)
                (case code
                  (2 (let* ((d (pl-described in)) (k (pl-32 in)))
                       (if (or (null d) (not (< 0 k 65)) (notevery #'plusp (subseq d 1 4)) (some (lambda (n) (> n 16384)) (subseq d 1 3)) (eq :none (dr-bytes (fifth d)))) (an-refuse out 3)
                           (let ((made (handler-case (loop repeat k collect (multiple-value-list (dr-buffer top (first d) (second d) (third d) (fourth d) (fifth d) (sixth d) (max 0 (seventh d))))) (error () nil))))
                             (if (null made) (an-refuse out 2)
                                 (progn (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out (third (first made))) (pl+list out made (lambda (out m) (pl+handle out (list (first m)) (second m)))))) t))))))
                  (3 (let ((d (pl-described in))) (pl+32 out 0 (if (and d (not (eq :none (dr-bytes (fifth d))))) 1 0)) t))
                  (4 (pl+32 out 0) (pl+string out "modus") t)
                  (t (an-refuse out 3)))))))

;;; ---- the composer ----
(defconstant +dr-period+ 16666667)
(defun dr-tell (d within code &rest numbers)
  "Android's callback object hears CODE about the display 0: (:64 n) or n each.  WITHIN is AN-CALL's."
  (when (and (dr-back d) (not (bp-gone (bn-proc (dr-back d)))))
    (let ((w (make-parcel :proc (an-house (dr-top d))))) (pl+token w "android.hardware.graphics.composer3.IComposerCallback") (pl+64 w 0) (dolist (n numbers) (if (consp n) (pl+64 w (second n)) (pl+32 w n)))
      (an-call (dr-back d) code w :one-way (null within) :within within))))
(defun dr-tick (now)
  "The pictures' beat."
  (dolist (d *droids*)
    (when (and (dr-vsync d) (>= now (dr-next d))) (let ((at (if (> (- now (dr-next d)) (* 4 +dr-period+)) now (dr-next d)))) (setf (dr-next d) (+ at +dr-period+)) (dr-tell d nil 4 (list :64 at) +dr-period+)))))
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
    (let ((answers nil) (target nil))
      (pl-64 in) (pl-list in (lambda (in) (dr-layer d in))) (pl-list in #'pl-32) (dr-skip in)
      (setq target (pl-maybe in (lambda (in) (pl-struct in (lambda (in) (pl-32 in) (dr-buffer-read d in))))))
      (when target (setf (dr-picture d) target))
      (dr-skip in) (dr-skip in)
      (let* ((check (pl-32 in)) (accept (pl-32 in)) (present (pl-32 in)) (either (pl-32 in)) (all (loop for l in (dr-layers d) unless (= 1 (cdr l)) collect l)))
        (declare (ignore accept))
        (when (plusp either) (push (lambda (out) (pl+32 out 5 1) (pl+struct out (lambda (out) (pl+64 out 0) (pl+32 out 0)))) answers))
        (when (or (plusp check) (plusp either))                         ; Android draws every layer itself, into the picture
          (push (lambda (out) (pl+32 out 1 1) (pl+struct out (lambda (out) (pl+64 out 0) (pl+list out all (lambda (out l) (pl+32 out 1) (pl+struct out (lambda (out) (pl+64 out (car l)) (pl+32 out 1)))))))) answers)
          (dolist (l all) (setf (cdr l) 1)))
        (when (and (plusp present) (dr-picture d)) (setf (dr-shown d) (+ 1 (dr-shown d))) (when (dr-show d) (funcall (dr-show d) d (car (first (dr-picture d))) (second (dr-picture d))))))
      (nreverse answers)))))
(defun dr-client (d)
  (let ((top (dr-top d)))
    (an-object top "android.hardware.graphics.composer3.IComposerClient"
      (an-versioned 3 "modus"
        (lambda (code in out call) (pl-token in)
          (flet ((none () (pl+32 out 0) t) (no () (an-refuse out 8)) (numbers (&rest l) (pl+32 out 0) (pl+list out l #'pl+32) t))
            (case code
              (1 (let ((id (setf (dr-made d) (+ 1 (dr-made d))))) (push (cons id 0) (dr-layers d)) (pl+32 out 0) (pl+64 out id) t))
              (3 (pl-64 in) (let ((id (pl-64 in))) (setf (dr-layers d) (remove id (dr-layers d) :key #'car))) (none))
              (5 (let ((answers (apply #'append (pl-list in (lambda (in) (dr-command d in)))))) (pl+32 out 0) (pl+list out answers (lambda (out f) (pl+32 out 1) (funcall f out))) t))
              (6 (pl+32 out 0 0) t) ((7) (numbers 0)) (8 (pl+32 out 0 16) (dotimes (i 16) (pl+32 out (if (zerop (mod i 5)) #x3F800000 0))) t)
              (9 (pl-64 in) (pl-32 in) (let ((v (case (pl-32 in) (1 (dr-wide d)) (2 (dr-high d)) (3 +dr-period+) ((4 5) (* 1000 (dr-dpi d))) (7 0) (t nil)))) (if v (progn (pl+32 out 0 v) t) (an-refuse out 4))))
              (10 (numbers)) (11 (numbers 0)) (12 (pl+32 out 0 0) t) (14 (pl+32 out 0) (pl+string out "Modus") t) (15 (pl+32 out 0 +dr-period+) t) (18 (pl+32 out 0 0) t)
              (19 (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out 0 0 0 0))) t) (20 (pl+32 out 0 0) t) (21 (numbers)) (24 (numbers 0)) (25 (numbers)) (26 (pl+32 out 0 0) t)
              (27 (let ((o (pl-object in))) (when (dr-back d) (an-let-go (dr-back d))) (setf (dr-back d) (an-hold o)) (dr-tell d call 1 1)) (none))
              (28 (none)) (32 (pl+32 out 0 0) t) ((34 35 36) (none)) (38 (pl-64 in) (setf (dr-on d) (= 2 (pl-32 in))) (none))
              (40 (pl-64 in) (setf (dr-vsync d) (= 1 (pl-32 in)) (dr-next d) (lx-ns top)) (none)) (41 (none)) (47 (none))
              (29 (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+64 out (lx-ns top)) (pl+32 out 0) (pl+64 out 0))) t)
              (42 (pl+32 out 0 1) (pl+struct out (lambda (out) (pl+32 out 0 0))) t) (43 (numbers))
              (46 (pl+32 out 0 1 1) (pl+struct out (lambda (out) (pl+32 out 0 (dr-wide d) (dr-high d) 1) (pl+struct out (lambda (out) (let ((f (dr-float (dr-dpi d)))) (pl+32 out f f)))) (pl+32 out 0 +dr-period+ 0))) t)
              (t (no)))))))))
(defun dr-float (n) "The bits of the whole number N, not 0, as a float." (let ((e (- (integer-length n) 1))) (logior (ash (+ e 127) 23) (logand #x7FFFFF (ash n (- 23 e))))))
(defun android-screen (top wide high &key (dpi 160) show)
  "TOP gets a display of WIDE by HIGH.  (SHOW droid node numbers) is called for each picture: NODE has its pixels, NUMBERS as DR-BUFFER's."
  (let ((d (make-droid :top top :wide wide :high high :dpi dpi :show show)) (client nil))
    (setq *droids* (cons d (remove-if-not (lambda (x) (and (not (eq top (dr-top x))) (member (dr-top x) *lx-tops*))) *droids*)))
    (pushnew 'dr-tick *lx-tickers*)
    (an-allocator top)
    (an-offer top "android.hardware.graphics.composer3.IComposer/default" "android.hardware.graphics.composer3.IComposer"
              (an-versioned 3 "modus" (lambda (code in out call) (declare (ignore call)) (pl-token in)
                (case code (1 (setq client (dr-client d)) (pl+32 out 0) (pl+object out client 63) t) (2 (pl+32 out 0) (pl+list out '(3) #'pl+32) t) (t nil)))))
    d))
(defun android-screen-files (mapper)
  "What the tree needs for it: MAPPER, the bytes of mapper.modus.so, and what Android is told of it."
  (list (cons "/vendor/lib64/hw/mapper.modus.so" mapper)
        (cons "/vendor/etc/vintf/manifest/modus.xml"
              (lx-ascii "<manifest version=\"8.0\" type=\"device\"><hal format=\"aidl\"><name>android.hardware.graphics.allocator</name><version>2</version><fqname>IAllocator/default</fqname></hal><hal format=\"native\"><name>mapper</name><version>5.0</version><interface><instance>modus</instance></interface></hal></manifest>
"))))
