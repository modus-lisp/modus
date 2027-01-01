;;;; x64-linux-wayland.lisp -- Linux programs' windows: a Wayland server without a screen (docs/spaces.md).
;;;;
;;;; A program that connects to *WL-PATH* talks to this file and not to another process.  What it draws, in
;;;; memory it shares, is copied into Lisp vectors, one for each surface; a toplevel with its popups and
;;;; subsurfaces is a WLWIN, which is all the host sees.  The host, *WL-HOST*, opens a window for it, shows
;;;; its layers (WL-DRAW), and says what happened to it (WL-TELL).  Nothing a program says is believed:
;;;; a number out of range, an object that is not there, or too much of anything ends its connection.
;;;;
;;;; All here runs on the thread of the programs, but for WL-DRAW and WL-TELL, which any thread may call.

(defvar *wl-path* "/run/modus/wayland-0" "Where programs find the server.")
(defvar *wl-host* nil "A function of (what window): :OPEN, :CLOSE, :SIZE (the program changed WLW-W and -H), :TITLE, :HOLD (WLWIN-HELD changed), :MOVE or (:PULL edge) (the button held down in it is to do that), :FULL, :UNFULL.  NIL: no server.")
(defvar *wl-screen* '(1280 . 800) "The size of the host's screen.")
(defvar *wl-clients* nil "The connections.")
(defvar *wl-clip* nil "The host's text, as bytes of UTF-8; NIL for none.")
(defvar *wl-clip-new* nil "The host has another text, which no program was told of.")
(defvar *wl-clip-host* nil "A function of (top bytes), called when a program of the environment TOP has copied a text.")
(defvar *wl-pick* nil "The programs' selection: (CLIENT . WLSRC).")
(defvar *wl-pulls* nil "Texts that are being taken: (CLIENT PIPE BYTES SINCE WLSRC) each.")
(defvar *wl-log* nil "Why connections were ended, the latest first.")
(defun wl-most () "Pixels all programs' surfaces may have together: 128 MB of them, or a sixth of a smaller heap." (min 33554432 (floor (sp-r64 #x10000050) 24)))
(defconstant +wl-objects+ 16384)

(defstruct (wlc) file top (objs (make-hash-table)) (serial 1) (out nil) (rest nil) (files nil) (dead nil)
  (pixels 0) (wins nil) (frames nil) (frame-at 0) (held 0) (sent -1) (down nil) (keys nil) (at nil) (atx 0) (aty 0) (mask 0) (grab nil)
  (hold nil) (freed nil) (beyond nil)                                     ; the active WLHOLD; the host ended the last one, and no press since; the last place was of a held pointer
  (pressed 0))                                                            ; when a key or a button last was
(defstruct (wlo) (id 0) (kind nil) (ver 1))
(defstruct (wlpool (:include wlo)) file (size 0) (users 0) (gone nil))
(defstruct (wlbuf (:include wlo)) pool (off 0) (w 0) (h 0) (stride 0) (solid nil))
(defstruct (wlsurf (:include wlo)) (px nil) (w 0) (h 0) (solid nil)
  (new :none) (damage nil) (frames nil) (scale 1)                         ; what the next commit brings
  (role nil) (parent nil) (kids '(:self)) (x 0) (y 0) (xs nil) (deaf nil) (deaf-next :none)
  (port nil) (view '(nil nil)) (view-next nil) (seen nil))                 ; a viewport's (source size), and (pixels w h) through it
(defstruct (wlxs (:include wlo)) surf (geo nil) (geo-next nil) role (asked nil) (pops nil))
(defstruct (wltop (:include wlo)) xs win (title "") (parent nil))
(defstruct (wlpop (:include wlo)) xs parent (x 0) (y 0) (w 1) (h 1) (grab nil))
(defstruct (wlpos (:include wlo)) (w 0) (h 0) (ax 0) (ay 0) (aw 0) (ah 0) (anchor 0) (gravity 0) (adjust 0) (ox 0) (oy 0))
(defstruct (wlreg (:include wlo)) (some nil))
(defstruct (wlhold (:include wlo)) surf (how :lock) (once nil) (win nil) (spent nil))
(defstruct (wlrel (:include wlo)) pointer)
(defstruct (wlwin) client top (w 0) (h 0) (title "") (layers nil) (dirty nil) (news nil)
  (lock (sb-thread:make-mutex :name "wl")) (shown-w 0) (shown-h 0) (asked-at 0) (answer nil) (pulled nil) (full nil) (full-as 1) (full-at 0) (host nil)
  ;; ANSWER: the serial of the size asked for last; T once the program said that it has seen it; NIL when it has drawn since
  (held nil))                                                             ; what the program does with the pointer: :LOCK, :CONFINE or NIL

;;; ---- what goes out ----

(defun wl-u32 (n) (logand n #xFFFFFFFF))
(defun wl-message (id op args)
  "The bytes of an event.  ARGS: a number, an object, a string, or a vector of bytes."
  (let ((n 8) (args (mapcar (lambda (a) (if (wlo-p a) (wlo-id a) a)) args)))
    (dolist (a args) (setq n (+ n (cond ((integerp a) 4) ((stringp a) (+ 4 (logand -4 (+ 4 (length a))))) (t (+ 4 (logand -4 (+ 3 (length a)))))))))
    (let ((v (make-array n :element-type '(unsigned-byte 8) :initial-element 0)) (at 0))
      (flet ((word (x) (dotimes (i 4) (setf (aref v (+ at i)) (logand 255 (ash x (* -8 i))))) (setq at (+ at 4))))
        (word id) (word (logior op (ash n 16)))
        (dolist (a args v)
          (cond ((integerp a) (word (wl-u32 a)))
                (t (let ((k (length a)) (s (stringp a)))
                     (word (if s (+ k 1) k))
                     (dotimes (i k) (setf (aref v (+ at i)) (if s (logand 127 (char-code (char a i))) (aref a i))))
                     (setq at (+ at (logand -4 (+ k (if s 4 3)))))))))))))
(defun wl-say (c o op &rest args) "The event OP of the object O, or of the id O." (push (wl-message (if (integerp o) o (wlo-id o)) op args) (wlc-out c)))
(defun wl-flush (c)
  (let ((l (nreverse (shiftf (wlc-out c) nil))) (f (wlc-file c)))
    (when (and l (not (wlc-dead c)))
      (let* ((n (let ((n 0)) (dolist (m l n) (setq n (+ n (length m)))))) (v (make-array n :element-type '(unsigned-byte 8))) (at 0))
        (dolist (m l) (replace v m :start1 at) (setq at (+ at (length m))))
        (if (> (let ((n 0)) (dolist (m (lxf-data f) n) (setq n (+ n (length (lx-said m)))))) 4194304)
            (wl-end c "it does not read")
            (lx-give f v))))))
(defun wl-say-file (c o op bytes &rest args)
  "The same with a file that holds BYTES."
  (wl-flush c)
  (let ((x (make-lxfile :path "/memfd:wayland (deleted)" :node (lx-new-node :mode #o100444 :data bytes :size (length bytes)) :flags 0)))
    (setf (lx-flying (wlc-top c)) (cons x (lx-flying (wlc-top c))))
    (lx-give (wlc-file c) (list (list x) (wl-message (wlo-id o) op args) nil '(0 0 0)))))
(defun wl-serial (c) (setf (wlc-serial c) (logand #x7FFFFFFF (+ 1 (wlc-serial c)))))
(defun wl-ms (c) (logand #xFFFFFFFF (floor (lx-ns (wlc-top c)) 1000000)))

(defun wl-end (c why)
  "C's connection is over."
  (unless (wlc-dead c)
    (setf (wlc-dead c) t)
    (push why *wl-log*) (when (nthcdr 50 *wl-log*) (setf (cdr (nthcdr 49 *wl-log*)) nil))
    (setq *wl-clients* (remove c *wl-clients*))
    (setq *wl-pulls* (remove c *wl-pulls* :key #'car))
    (when (eq c (car *wl-pick*)) (setq *wl-pick* nil *wl-clip-new* t))     ; its text stays
    (dolist (w (wlc-wins c)) (wl-host :close w))
    (setf (wlc-wins c) nil (wlc-frames c) nil (wlc-at c) nil (wlc-grab c) nil (wlc-keys c) nil (wlc-hold c) nil (wlc-pixels c) 0)
    (let ((l (wlc-files c)))
      (loop for o being the hash-values of (wlc-objs c) do (when (and (wlpool-p o) (wlpool-file o)) (push (shiftf (wlpool-file o) nil) l))
                                                          (when (and (wlbuf-p o) (wlpool-file (wlbuf-pool o))) (push (shiftf (wlpool-file (wlbuf-pool o)) nil) l)))
      (setf (wlc-files c) nil) (clrhash (wlc-objs c))
      (lx-release (wlc-top c) l))
    (lx-hang-up (wlc-file c))))
(defun wl-host (what w) (when *wl-host* (funcall *wl-host* what w)))
(defun wl-wrong (c o code text)
  "The program broke a rule: tell it, and end the connection."
  (wl-say c 1 0 (if (wlo-p o) (wlo-id o) 1) code text) (wl-flush c) (wl-end c text) (throw 'wl-over nil))

;;; ---- objects ----

(defun wl-add (c id o kind ver)
  (when (or (not (< 0 id #xFF000000)) (gethash id (wlc-objs c))) (wl-wrong c nil 0 "a new object with a bad id"))
  (when (>= (hash-table-count (wlc-objs c)) +wl-objects+) (wl-wrong c nil 2 "too many objects"))
  (setf (wlo-id o) id (wlo-kind o) kind (wlo-ver o) ver (gethash id (wlc-objs c)) o))
(defun wl-gone (c o) (remhash (wlo-id o) (wlc-objs c)) (wl-say c 1 1 (wlo-id o)))
(defun wl-each (c kind fn) (loop for o being the hash-values of (wlc-objs c) when (eq (wlo-kind o) kind) collect o into l finally (mapc fn l)))

(defvar *wl-ops* (make-hash-table) "Kind -> a vector of (signature . function), one for each request.")
(defun wl-def (kind op sig fn)
  (let ((v (or (gethash kind *wl-ops*) (setf (gethash kind *wl-ops*) (make-array 16 :initial-element nil)))))
    (setf (aref v op) (cons sig fn))))
(defun wl-bye (kind op) (wl-def kind op "" (lambda (c o) (wl-gone c o))))

(defun wl-get32 (b i) (logior (aref b i) (ash (aref b (+ i 1)) 8) (ash (aref b (+ i 2)) 16) (ash (aref b (+ i 3)) 24)))
(defun wl-args (c o sig b at end)
  "The arguments that lie in B from AT to END: a list."
  (let ((l nil))
    (flet ((word () (when (> (+ at 4) end) (wl-wrong c o 1 "a request that is too short")) (prog1 (wl-get32 b at) (setq at (+ at 4)))))
      (loop for s across sig
            do (push (case s
                       ((#\i #\f) (lx-int (word)))
                       ((#\u #\n) (word))
                       (#\o (let ((id (word))) (if (zerop id) nil (or (gethash id (wlc-objs c)) (wl-wrong c nil 0 "no such object")))))
                       (#\s (let ((n (word)))
                              (cond ((zerop n) nil)
                                    ((> (+ at n) end) (wl-wrong c o 1 "a string that is too long"))
                                    (t (prog1 (let ((s (make-string (- n 1)))) (dotimes (i (- n 1) s) (setf (char s i) (code-char (aref b (+ at i))))))
                                         (setq at (+ at (logand -4 (+ n 3)))))))))
                       (#\h (or (pop (wlc-files c)) (wl-wrong c o 1 "a request without its file"))))
                     l)))
    (nreverse l)))
(defun wl-heard (c b)
  "The bytes B came from C's program."
  (let* ((b (if (wlc-rest c) (concatenate '(simple-array (unsigned-byte 8) (*)) (shiftf (wlc-rest c) nil) b) b)) (n (length b)) (at 0))
    (loop
      (when (< (- n at) 8) (return))
      (let* ((id (wl-get32 b at)) (w (wl-get32 b (+ at 4))) (size (ash w -16)) (op (logand w #xFFFF)))
        (when (or (< size 8) (logtest size 3)) (wl-wrong c nil 1 "a request of a bad size"))
        (when (> size (- n at)) (return))
        (let* ((o (or (gethash id (wlc-objs c)) (wl-wrong c nil 0 "no such object"))) (v (gethash (wlo-kind o) *wl-ops*)) (d (and v (< op 16) (aref v op))))
          (unless d (wl-wrong c o 1 "no such request"))
          (apply (cdr d) c o (wl-args c o (car d) b (+ at 8) (+ at size))))
        (setq at (+ at size))))
    (when (< at n) (setf (wlc-rest c) (subseq b at)))))

(defun wl-minding (c fn)
  "Do FN; a Lisp error in it, a mistake of ours, ends C's connection and nothing else."
  (catch 'wl-over (handler-case (funcall fn) (error (e) (wl-end c (list :bug (handler-case (princ-to-string e) (error () "?"))))))))
(defun wl-door (lx x)
  "X, a socket of LX's program, connects to the server: what its other end is."
  (when (and *wl-host* (= 1 (lxf-type x)) (< (length *wl-clients*) 32))
    (let ((c (make-wlc :file x :top (lx-top lx))))
      (setf (gethash 1 (wlc-objs c)) (make-wlo :id 1 :kind :display))
      (push c *wl-clients*)
      (lambda (f what m)
        (case what
          (:send (if (wlc-dead c) -32
                     (progn
                       (when (consp m) (setf (wlc-files c) (append (wlc-files c) (first m))))
                       (wl-minding c (lambda ()
                         (when (nthcdr 64 (wlc-files c)) (wl-wrong c nil 1 "too many files"))
                         (wl-heard c (lx-said m))))
                       (wl-flush c)
                       (length (lx-said m)))))
          (:poll (unless (wlc-dead c) (wl-minding c (lambda () (wl-news c))) (wl-flush c)) t)
          (:close (wl-end c "closed")))))))

;;; ---- the first objects ----

(defparameter *wl-globals*
  '(("wl_compositor" 5 :compositor) ("wl_subcompositor" 1 :subcompositor) ("wl_shm" 1 :shm) ("wl_output" 3 :output) ("wl_seat" 5 :seat)
    ("wl_data_device_manager" 3 :data-manager) ("xdg_wm_base" 3 :wm-base) ("zxdg_decoration_manager_v1" 1 :deco-manager)
    ("wp_viewporter" 1 :viewporter) ("zwp_pointer_constraints_v1" 1 :holds) ("zwp_relative_pointer_manager_v1" 1 :relatives) ("zxdg_output_manager_v1" 3 :outputs)
    ("org_kde_kwin_server_decoration_manager" 1 :kde-frames)))
(wl-def :display 0 "n" (lambda (c o id) (wl-say c id 0 0) (wl-say c 1 1 id)))        ; sync: the callback is done and gone
(wl-def :display 1 "n" (lambda (c o id)
  (wl-add c id (make-wlo) :registry 1)
  (loop for (name ver) in *wl-globals* for i from 1 do (wl-say c id 0 i name ver))))
(wl-def :registry 0 "usun" (lambda (c o i name ver id)
  (let ((g (and (< 0 i 100) (nth (- i 1) *wl-globals*))))
    (unless (and g (equal name (first g)) (<= 1 ver (second g))) (wl-wrong c o 0 "no such global"))
    (let ((x (wl-add c id (make-wlo) (third g) ver)))
      (case (third g)
        (:shm (wl-say c x 0 0) (wl-say c x 0 1))
        (:kde-frames (wl-say c x 0 2))
        (:seat (wl-say c x 0 3) (when (>= ver 2) (wl-say c x 1 "seat0")))
        (:output (let ((w (car *wl-screen*)) (h (cdr *wl-screen*)))
                   (wl-say c x 0 0 0 (floor (* w 254) 960) (floor (* h 254) 960) 0 "Modus" "desk" 0)
                   (wl-say c x 1 3 w h 60000)
                   (when (>= ver 2) (wl-say c x 3 1) (wl-say c x 2)))))))))
(wl-bye :output 0) (wl-bye :seat 3) (wl-bye :pointer 1) (wl-bye :keyboard 0) (wl-bye :touch 0)
(wl-def :compositor 0 "n" (lambda (c o id) (wl-add c id (make-wlsurf) :surface (wlo-ver o))))
(wl-def :compositor 1 "n" (lambda (c o id) (wl-add c id (make-wlreg) :region 1)))
(wl-bye :region 0)
(wl-def :region 1 "iiii" (lambda (c o x y w h) (setf (wlreg-some o) t)))
(wl-def :region 2 "iiii" (lambda (c o x y w h) nil))

;;; ---- memory ----

(defun wl-pool-done (c p)
  (when (and (wlpool-gone p) (zerop (wlpool-users p)) (wlpool-file p)) (lx-release (wlc-top c) (list (shiftf (wlpool-file p) nil)))))
(wl-def :shm 0 "nhi" (lambda (c o id file size)
  (unless (and (eq (lxf-kind file) :file) (lxf-node file) (< 0 size #x40000000))
    (lx-release (wlc-top c) (list file)) (wl-wrong c o 2 "a pool of no size or no file"))
  (wl-add c id (make-wlpool :file file :size size) :pool 1)))
(wl-def :pool 0 "niiiiu" (lambda (c o id off w h stride format)
  (unless (<= 0 format 1) (wl-wrong c o 0 "a format that was not offered"))
  (unless (and (<= 0 off) (< 0 w 16385) (< 0 h 16385) (<= (* 4 w) stride 1048576) (<= (+ off (* stride h)) (wlpool-size o))) (wl-wrong c o 1 "a buffer outside its pool"))
  (setf (wlpool-users o) (+ 1 (wlpool-users o)))
  (wl-add c id (make-wlbuf :pool o :off off :w w :h h :stride stride :solid (= format 1)) :buffer 1)))
(wl-def :pool 1 "" (lambda (c o) (setf (wlpool-gone o) t) (wl-gone c o) (wl-pool-done c o)))
(wl-def :pool 2 "i" (lambda (c o size) (if (<= (wlpool-size o) size #x40000000) (setf (wlpool-size o) size) (wl-wrong c o 1 "a pool only grows"))))
(wl-def :buffer 0 "" (lambda (c o)
  (let ((p (wlbuf-pool o))) (setf (wlpool-users p) (- (wlpool-users p) 1)) (wl-gone c o) (wl-pool-done c p))))

(defun wl-packed-p (v) "A plain vector of 32-bit words, its data where a byte vector's is." (and v (not (consp v)) (not (%mda-p v)) (eq (obj-subtag v) #x17)))
(defun wl-peek32 (address v at n)
  "N 32-bit words at ADDRESS into V, a packed vector of such, from its word AT on."
  (sp-fair address (* 4 n) nil)
  (unless (and (wl-packed-p v) (<= 0 at (+ at n) (length v))) (error "wayland: ~D words do not fit" n))
  (loop for i from (if (> n 8) (ash (sp-vector-copy v (* 4 at) address (* 4 n) nil) -2) 0) below n
        do (setf (aref v (+ at i)) (mem-ref (+ address (* 4 i)) :u32)))
  v)
(defun wl-node-words (node pos v at n)
  "N words of the file NODE from its byte POS on into V; zeroes where it has none.  POS need not be even."
  (cond ((and (lxn-pages node) (zerop (logand pos 3)))
         (loop while (> n 0)
               do (let* ((k (min n (ash (- 4096 (logand pos 4095)) -2))) (f (and (< pos (lxn-size node)) (lxn-page node (ash pos -12)))))
                    (if f (wl-peek32 (+ f (logand pos 4095)) v at k) (fill v 0 :start at :end (+ at k)))
                    (setq pos (+ pos (* 4 k)) at (+ at k) n (- n k)))))
        (t (let* ((have (max 0 (min (* 4 n) (- (lxn-size node) pos)))) (b (if (plusp have) (lx-node-bytes node pos have) (vector))))
             (flet ((byte (i) (if (< i have) (aref b i) 0)))
               (dotimes (i n) (let ((j (* 4 i))) (setf (aref v (+ at i)) (logior (byte j) (ash (byte (+ j 1)) 8) (ash (byte (+ j 2)) 16) (ash (byte (+ j 3)) 24))))))))))

;;; ---- surfaces ----

(wl-def :surface 0 "" (lambda (c o)
  (wl-unsee c o) (when (wlsurf-port o) (setf (wlxs-surf (wlsurf-port o)) nil))
  (when (wlsurf-xs o) (let ((x (wlsurf-xs o))) (when (wlxs-role x) (wl-role-gone c (wlxs-role x))) (setf (wlxs-surf x) nil)))
  (let ((h (wlc-hold c))) (when (and h (eq o (wlhold-surf h))) (wl-hold-end c)))
  (when (wlsurf-parent o) (wl-unhook o))
  (dolist (k (wlsurf-kids o)) (when (wlsurf-p k) (setf (wlsurf-parent k) nil)))
  (when (eq (wlc-at c) o) (setf (wlc-at c) nil)) (when (eq (wlc-grab c) o) (setf (wlc-grab c) nil)) (when (eq (wlc-keys c) o) (setf (wlc-keys c) nil))
  (setf (wlc-pixels c) (- (wlc-pixels c) (* (wlsurf-w o) (wlsurf-h o))) (wlsurf-px o) nil (wlc-frames c) (remove o (wlc-frames c) :key #'car))
  (wl-gone c o)))
(wl-def :surface 1 "oii" (lambda (c o b x y) (unless (or (null b) (wlbuf-p b)) (wl-wrong c o 1 "that is no buffer")) (setf (wlsurf-new o) b)))
(defun wl-damage (o x y w h)
  (when (and (> w 0) (> h 0))
    (let ((d (wlsurf-damage o)) (x1 (+ x w)) (y1 (+ y h)))
      (setf (wlsurf-damage o) (if d (list (min x (first d)) (min y (second d)) (max x1 (third d)) (max y1 (fourth d))) (list x y x1 y1))))))
(wl-def :surface 2 "iiii" (lambda (c o x y w h) (let ((k (wlsurf-scale o))) (wl-damage o (* k x) (* k y) (* k w) (* k h)))))
(wl-def :surface 3 "n" (lambda (c o id)
  (when (nthcdr 64 (wlsurf-frames o)) (wl-wrong c o 2 "too many frame callbacks"))
  (push (wlo-id (wl-add c id (make-wlo) :callback 1)) (wlsurf-frames o))))
(wl-def :surface 4 "o" (lambda (c o r) nil))
(wl-def :surface 5 "o" (lambda (c o r) (unless (or (null r) (wlreg-p r)) (wl-wrong c o 1 "that is no region")) (setf (wlsurf-deaf-next o) (and r (not (wlreg-some r))))))   ; an empty one: the pointer goes through it
(wl-def :surface 7 "i" (lambda (c o n) (unless (zerop n) (wl-wrong c o 1 "a transform nobody asked for"))))
(wl-def :surface 8 "i" (lambda (c o n) (unless (= n 1) (wl-wrong c o 0 "a scale nobody asked for"))))
(wl-def :surface 9 "iiii" (lambda (c o x y w h) (wl-damage o x y w h)))
(wl-def :surface 10 "ii" (lambda (c o x y) nil))

(defun wl-take (c o b)
  "The buffer B is what the surface O shows: copy what changed, and give B back.  The box that did."
  (let* ((w (wlbuf-w b)) (h (wlbuf-h b)) (same (and (wlsurf-px o) (= w (wlsurf-w o)) (= h (wlsurf-h o)))) (d (if same (or (wlsurf-damage o) '(0 0 0 0)) (list 0 0 w h))))
    (unless same
      (let ((n (+ (- (wlc-pixels c) (* (wlsurf-w o) (wlsurf-h o))) (* w h))))
        (when (> (+ n (let ((others 0)) (dolist (x *wl-clients* others) (unless (eq x c) (setq others (+ others (wlc-pixels x))))))) (wl-most)) (wl-wrong c o 2 "too many pixels"))
        (setf (wlc-pixels c) n (wlsurf-px o) (make-array (* w h) :element-type '(unsigned-byte 32) :initial-element 0) (wlsurf-w o) w (wlsurf-h o) h)))
    (setf (wlsurf-solid o) (wlbuf-solid b))
    (let* ((x0 (max 0 (first d))) (y0 (max 0 (second d))) (x1 (min w (third d))) (y1 (min h (fourth d)))
           (file (wlpool-file (wlbuf-pool b))) (node (and file (lxf-node file))) (px (wlsurf-px o)) (stride (wlbuf-stride b)) (off (wlbuf-off b)))
      (when (and node (< x0 x1) (< y0 y1))
        (if (and (= stride (* 4 w)) (= x0 0) (= x1 w))
            (wl-node-words node (+ off (* y0 stride)) px (* y0 w) (* w (- y1 y0)))
            (loop for y from y0 below y1 do (wl-node-words node (+ off (* y stride) (* 4 x0)) px (+ (* y w) x0) (- x1 x0)))))
      (wl-say c b 0)
      (list x0 y0 (max x0 x1) (max y0 y1)))))
;; wp_viewporter: a part of a surface's buffer, a rectangle in 256ths, shown at a size of its own
(defun wl-wide (s) (if (wlsurf-seen s) (second (wlsurf-seen s)) (wlsurf-w s)))
(defun wl-high (s) (if (wlsurf-seen s) (third (wlsurf-seen s)) (wlsurf-h s)))
(defun wl-unsee (c o)
  (let ((old (shiftf (wlsurf-seen o) nil))) (when old (setf (wlc-pixels c) (- (wlc-pixels c) (* (second old) (third old)))))))
(defun wl-look (c o)
  "Make what O shows through its viewport, when that is not just its buffer.  Whether there is such."
  (let* ((bw (wlsurf-w o)) (bh (wlsurf-h o)) (v (wlsurf-view o)) (from (or (first v) (list 0 0 (* 256 bw) (* 256 bh)))) (size (second v)) (old (wlsurf-seen o)))
    (destructuring-bind (x0 y0 w h) from
      (cond
        ((null (wlsurf-px o)) (wl-unsee c o) nil)
        ((or (> (+ x0 w) (* 256 bw)) (> (+ y0 h) (* 256 bh))) (wl-wrong c (or (wlsurf-port o) o) 2 "a source outside the buffer"))
        ((and (null size) (logtest 255 (logior w h))) (wl-wrong c (or (wlsurf-port o) o) 1 "a source of no whole size"))
        (t (let* ((dw (if size (first size) (ash w -8))) (dh (if size (second size) (ash h -8))) (px (wlsurf-px o)) (n (* dw dh)))
             (cond
               ((and (= dw bw) (= dh bh) (= x0 y0 0) (= w (* 256 bw)) (= h (* 256 bh))) (wl-unsee c o) nil)
               (t (unless (and old (= dw (second old)) (= dh (third old)))
                    (wl-unsee c o) (setf (wlc-pixels c) (+ (wlc-pixels c) n))
                    (when (> (let ((all 0)) (dolist (x *wl-clients* all) (setq all (+ all (wlc-pixels x))))) (wl-most)) (setf (wlc-pixels c) (- (wlc-pixels c) n)) (wl-wrong c o 2 "too many pixels"))
                    (setf (wlsurf-seen o) (list (make-array n :element-type '(unsigned-byte 32) :initial-element 0) dw dh)))
                  (let ((to (first (wlsurf-seen o))) (col (make-array dw)) (even (and (= w (* 256 dw)) (zerop (logand x0 255)))) (last -1))
                    (dotimes (x dw) (setf (aref col x) (min (- bw 1) (ash (+ x0 (floor (* w (+ x x 1)) (* 2 dw))) -8))))
                    (dotimes (y dh)
                      (let ((row (* bw (min (- bh 1) (ash (+ y0 (floor (* h (+ y y 1)) (* 2 dh))) -8)))) (at (* y dw)))
                        (cond (even (let ((a (+ row (ash x0 -8)))) (replace to px :start1 at :start2 a :end2 (+ a dw))))
                              ((= row last) (replace to to :start1 at :start2 (- at dw) :end2 at))
                              (t (loop for x fixnum from 0 below dw do (setf (aref to (+ at x)) (aref px (+ row (aref col x)))))))
                        (setq last row))))
                  t))))))))
(wl-bye :viewporter 0)
(wl-def :viewporter 1 "no" (lambda (c o id s)
  (unless (wlsurf-p s) (wl-wrong c o 1 "that is no surface")) (when (wlsurf-port s) (wl-wrong c o 0 "it has a viewport"))
  (setf (wlsurf-port s) (wl-add c id (make-wlxs :surf s) :viewport 1))))
(defun wl-view (c o part value)
  "The source (0) or size (1) of what the viewport O shows, from the next commit on."
  (let ((s (wlxs-surf o))) (unless s (wl-wrong c o 3 "its surface is gone"))
    (let ((v (copy-list (or (wlsurf-view-next s) (wlsurf-view s))))) (setf (nth part v) value (wlsurf-view-next s) v))))
(wl-def :viewport 0 "" (lambda (c o) (let ((s (wlxs-surf o))) (when s (setf (wlsurf-port s) nil (wlsurf-view-next s) (list nil nil)))) (wl-gone c o)))
(wl-def :viewport 1 "ffff" (lambda (c o x y w h)
  (wl-view c o 0 (cond ((= x y w h -256) nil) ((and (>= x 0) (>= y 0) (> w 0) (> h 0)) (list x y w h)) (t (wl-wrong c o 0 "no such source"))))))
(wl-def :viewport 2 "ii" (lambda (c o w h)
  (wl-view c o 1 (cond ((= w h -1) nil) ((and (< 0 w 16385) (< 0 h 16385)) (list w h)) (t (wl-wrong c o 0 "no such size"))))))

(wl-def :surface 6 "" (lambda (c o)                                     ; commit
  (let* ((new (shiftf (wlsurf-new o) :none)) (xs (wlsurf-xs o)) (box nil) (moved nil) (w (wl-wide o)) (h (wl-high o)) (through (wlsurf-seen o)) (view (shiftf (wlsurf-view-next o) nil)))
    (unless (eq :none (wlsurf-deaf-next o)) (setf (wlsurf-deaf o) (shiftf (wlsurf-deaf-next o) :none)))
    (when (and xs (wlxs-geo-next xs)) (unless (equal (wlxs-geo xs) (wlxs-geo-next xs)) (setq moved t)) (setf (wlxs-geo xs) (shiftf (wlxs-geo-next xs) nil)))
    (cond ((eq new :none))
          ((and (wlbuf-p new) (eq new (gethash (wlo-id new) (wlc-objs c))))
           (when (and xs (not (wlxs-asked xs))) (wl-wrong c xs 3 "a buffer before the first configure"))
           (let ((px (wlsurf-px o))) (setq box (wl-take c o new)) (unless (eq px (wlsurf-px o)) (setq moved t))))
          (t (setf (wlc-pixels c) (- (wlc-pixels c) (* (wlsurf-w o) (wlsurf-h o))) (wlsurf-px o) nil (wlsurf-w o) 0 (wlsurf-h o) 0) (setq moved t)))
    (when view (setf (wlsurf-view o) view))
    (when (or view (and (or box moved) (or through (first (wlsurf-view o)) (second (wlsurf-view o)))))
      (wl-look c o)
      (cond ((not (and (eq through (wlsurf-seen o)) (= w (wl-wide o)) (= h (wl-high o)))) (setq moved t))
            ((wlsurf-seen o) (setq box (list 0 0 w h)))))
    (setf (wlsurf-damage o) nil)
    (dolist (id (reverse (shiftf (wlsurf-frames o) nil))) (push (cons o id) (wlc-frames c)))
    (when (and xs (wlxs-role xs))
      (cond ((not (wlxs-asked xs)) (wl-configure c (wlxs-role xs)))
            ((wltop-p (wlxs-role xs)) (wl-show c (wlxs-role xs)))))
    (when (or box moved) (wl-changed c o box moved)))))

(defun wl-root (o)
  "The window O is in and where in it its corner is: three values; or NIL."
  (let ((x 0) (y 0))
    (loop
      (cond ((null o) (return nil))
            ((eq (wlsurf-role o) :sub) (setq x (+ x (wlsurf-x o)) y (+ y (wlsurf-y o)) o (wlsurf-parent o)))
            (t (let* ((xs (wlsurf-xs o)) (r (and xs (wlxs-role xs))) (g (and xs (wl-geo xs))))
                 (cond ((null r) (return nil))
                       ((wltop-p r) (return (and (wltop-win r) (values (wltop-win r) (- x (first g)) (- y (second g))))))
                       (t (let* ((p (wlpop-parent r)) (pg (and p (wlxs-surf p) (wl-geo p))))
                            (unless pg (return nil))
                            (setq x (+ x (- (wlpop-x r) (first g)) (first pg)) y (+ y (- (wlpop-y r) (second g)) (second pg)) o (wlxs-surf p)))))))))))
(defun wl-geo (xs) (let ((s (wlxs-surf xs))) (or (wlxs-geo xs) (list 0 0 (if s (wl-wide s) 0) (if s (wl-high s) 0)))))
(defun wl-layers (win)
  "What WIN shows, from the bottom up: (surface x y)."
  (let ((l nil))
    (labels ((tree (s x y) (dolist (k (wlsurf-kids s)) (if (eq k :self) (when (wlsurf-px s) (push (list s x y) l)) (when (wlsurf-px s) (tree k (+ x (wlsurf-x k)) (+ y (wlsurf-y k)))))))
             (shell (xs x y)                                              ; X, Y: where its geometry begins
               (let ((g (wl-geo xs)) (s (wlxs-surf xs)))
                 (when s (tree s (- x (first g)) (- y (second g))) (dolist (p (wlxs-pops xs)) (shell (wlpop-xs p) (+ x (wlpop-x p)) (+ y (wlpop-y p))))))))
      (shell (wltop-xs (wlwin-top win)) 0 0))
    (nreverse l)))
(defun wl-dirty (win x0 y0 x1 y1)
  (let ((x0 (max 0 x0)) (y0 (max 0 y0)))
    (when (and (< x0 x1) (< y0 y1))
      (sb-thread:with-mutex ((wlwin-lock win))
        (let ((d (wlwin-dirty win)))
          (setf (wlwin-dirty win) (if d (list (min x0 (first d)) (min y0 (second d)) (max x1 (third d)) (max y1 (fourth d))) (list x0 y0 x1 y1))))))))
(defun wl-relayer (win)
  "Surfaces came, went or moved: all of WIN is to be shown again."
  (let ((l (mapcar (lambda (x) (let ((s (first x))) (list (or (first (wlsurf-seen s)) (wlsurf-px s)) (wl-wide s) (wl-high s) (wlsurf-solid s) (second x) (third x)))) (wl-layers win))))
    (sb-thread:with-mutex ((wlwin-lock win)) (setf (wlwin-layers win) l (wlwin-dirty win) (list 0 0 100000 100000)))))
(defun wl-relayer-later (win) "From any thread: show all of WIN again." (sb-thread:with-mutex ((wlwin-lock win)) (setf (wlwin-dirty win) (list 0 0 100000 100000))))
(defun wl-changed (c o box moved)
  (multiple-value-bind (win x y) (wl-root o)
    (when win
      (if moved (wl-relayer win) (wl-dirty win (+ x (first box)) (+ y (second box)) (+ x (third box)) (+ y (fourth box)))))))

;;; ---- subsurfaces ----

(wl-bye :subcompositor 0)
(wl-def :subcompositor 1 "noo" (lambda (c o id s parent)
  (unless (and (wlsurf-p s) (wlsurf-p parent) (null (wlsurf-role s)) (null (wlsurf-parent s))
               (loop for p = parent then (wlsurf-parent p) for n from 0 while p never (or (eq p s) (> n 16))))
    (wl-wrong c o 0 "that cannot be a subsurface"))
  (when (nthcdr 256 (wlsurf-kids parent)) (wl-wrong c o 0 "too many subsurfaces"))
  (let ((x (wl-add c id (make-wlxs :surf s) :subsurface 1)))
    (setf (wlsurf-role s) :sub (wlsurf-parent s) parent (wlsurf-kids parent) (append (wlsurf-kids parent) (list s)))
    x)))
(defun wl-unhook (s)
  (let ((p (wlsurf-parent s)) (win (wl-root s)))
    (when p (setf (wlsurf-kids p) (remove s (wlsurf-kids p)) (wlsurf-parent s) nil))
    (when win (wl-relayer win))))
(wl-def :subsurface 0 "" (lambda (c o) (let ((s (wlxs-surf o))) (when s (wl-unhook s) (setf (wlsurf-role s) nil))) (wl-gone c o)))
(wl-def :subsurface 1 "ii" (lambda (c o x y)
  (let ((s (wlxs-surf o))) (when (and s (< (abs x) 65536) (< (abs y) 65536)) (setf (wlsurf-x s) x (wlsurf-y s) y) (let ((win (wl-root s))) (when win (wl-relayer win)))))))
(defun wl-restack (c o other above)
  (let* ((s (wlxs-surf o)) (p (and s (wlsurf-parent s))) (mark (if (eq other p) :self other)))
    (when p
      (unless (and (not (eq mark s)) (member mark (wlsurf-kids p))) (wl-wrong c o 0 "that is no sibling"))
      (setf (wlsurf-kids p) (loop for k in (remove s (wlsurf-kids p)) if (eq k mark) append (if above (list k s) (list s k)) else collect k))
      (let ((win (wl-root s))) (when win (wl-relayer win))))))
(wl-def :subsurface 2 "o" (lambda (c o x) (wl-restack c o x t)))
(wl-def :subsurface 3 "o" (lambda (c o x) (wl-restack c o x nil)))
(wl-def :subsurface 4 "" (lambda (c o) nil))
(wl-def :subsurface 5 "" (lambda (c o) nil))

;;; ---- windows ----

(wl-bye :wm-base 0)
(wl-def :wm-base 1 "n" (lambda (c o id) (wl-add c id (make-wlpos) :positioner (wlo-ver o))))
(wl-def :wm-base 2 "no" (lambda (c o id s)
  (unless (and (wlsurf-p s) (null (wlsurf-role s)) (null (wlsurf-xs s))) (wl-wrong c o 0 "that surface has a role"))
  (setf (wlsurf-xs s) (wl-add c id (make-wlxs :surf s) :xdg-surface (wlo-ver o)) (wlsurf-role s) :xdg)))
(wl-def :wm-base 3 "u" (lambda (c o n) nil))
(wl-def :xdg-surface 0 "" (lambda (c o)
  (when (wlxs-role o) (wl-wrong c o 0 "its role is still there"))
  (when (wlxs-surf o) (setf (wlsurf-xs (wlxs-surf o)) nil (wlsurf-role (wlxs-surf o)) nil)) (wl-gone c o)))
(defun wl-roleless (c o) (when (or (wlxs-role o) (null (wlxs-surf o))) (wl-wrong c o 2 "it has a role")))
(wl-def :xdg-surface 1 "n" (lambda (c o id) (wl-roleless c o) (setf (wlxs-role o) (wl-add c id (make-wltop :xs o) :toplevel (wlo-ver o)))))
(wl-def :xdg-surface 2 "noo" (lambda (c o id parent pos)
  (wl-roleless c o)
  (unless (and (wlxs-p parent) (wlpos-p pos) (plusp (wlpos-w pos)) (plusp (wlpos-h pos))
               (loop for p = parent then (and (wlpop-p (wlxs-role p)) (wlpop-parent (wlxs-role p))) for n from 0 while p never (or (eq p o) (> n 32))))
    (wl-wrong c o 3 "a popup of nothing"))
  (let ((p (wl-add c id (make-wlpop :xs o :parent parent) :popup (wlo-ver o))))
    (wl-place p pos)
    (setf (wlxs-role o) p (wlxs-pops parent) (append (wlxs-pops parent) (list p))))))
(wl-def :xdg-surface 3 "iiii" (lambda (c o x y w h)
  (unless (and (< 0 w 16385) (< 0 h 16385) (< (abs x) 16385) (< (abs y) 16385)) (wl-wrong c o 1 "a window of no size"))
  (setf (wlxs-geo-next o) (list x y w h))))
(wl-def :xdg-surface 4 "u" (lambda (c o n)
  (let* ((r (wlxs-role o)) (win (and (wltop-p r) (wltop-win r)))) (when (and win (eql n (wlwin-answer win))) (setf (wlwin-answer win) t)))))

(wl-bye :positioner 0)
(wl-def :positioner 1 "ii" (lambda (c o w h) (unless (and (< 0 w 16385) (< 0 h 16385)) (wl-wrong c o 0 "a popup of no size")) (setf (wlpos-w o) w (wlpos-h o) h)))
(wl-def :positioner 2 "iiii" (lambda (c o x y w h) (unless (and (<= 0 w 65536) (<= 0 h 65536) (< (abs x) 65536) (< (abs y) 65536)) (wl-wrong c o 0 "a bad anchor")) (setf (wlpos-ax o) x (wlpos-ay o) y (wlpos-aw o) w (wlpos-ah o) h)))
(wl-def :positioner 3 "u" (lambda (c o n) (setf (wlpos-anchor o) n)))
(wl-def :positioner 4 "u" (lambda (c o n) (setf (wlpos-gravity o) n)))
(wl-def :positioner 5 "u" (lambda (c o n) (setf (wlpos-adjust o) n)))
(wl-def :positioner 6 "ii" (lambda (c o x y) (when (and (< (abs x) 65536) (< (abs y) 65536)) (setf (wlpos-ox o) x (wlpos-oy o) y))))
(wl-def :positioner 7 "" (lambda (c o) nil))
(wl-def :positioner 8 "ii" (lambda (c o w h) nil))
(wl-def :positioner 9 "u" (lambda (c o n) nil))
(defun wl-along (at size start end off want room lo-anchor hi-anchor lo-grav hi-grav flip)
  "One dimension of a popup's place: START and END of its anchor's edge, WANT its size, [AT, AT+ROOM) where there is room."
  (declare (ignore size))
  (flet ((try (la ha lg hg off)
           (let ((p (+ off (cond (la start) (ha end) (t (floor (+ start end) 2)))))) (cond (lg (- p want)) (hg p) (t (- p (floor want 2)))))))
    (let ((p (try lo-anchor hi-anchor lo-grav hi-grav off)))
      (flet ((fits (p) (and (>= p at) (<= (+ p want) (+ at room)))))
        (cond ((fits p) p)
              ((and flip (let ((q (try hi-anchor lo-anchor hi-grav lo-grav (- off)))) (and (fits q) q))))
              (t (max at (min p (- (+ at room) want)))))))))
(defun wl-place (p pos)
  "Where P goes, by the rules POS: always inside its window, which is all there is to draw on."
  (let ((win nil) (x 0) (y 0) (xs (wlpop-parent p)))
    (when (wlxs-surf xs) (multiple-value-setq (win x y) (wl-root (wlxs-surf xs))) (when win (setq x (+ x (first (wl-geo xs))) y (+ y (second (wl-geo xs))))))
    (let* ((a (wlpos-anchor pos)) (g (wlpos-gravity pos)) (w (wlpos-w pos)) (h (wlpos-h pos)) (ww (if win (wlwin-shown-w win) 16384)) (wh (if win (wlwin-shown-h win) 16384)))
      (when (and (logtest 32 (wlpos-adjust pos)) (> h wh)) (setq h wh))
      (when (and (logtest 16 (wlpos-adjust pos)) (> w ww)) (setq w ww))
      (setf (wlpop-w p) w (wlpop-h p) h
            (wlpop-x p) (wl-along (- x) 0 (wlpos-ax pos) (+ (wlpos-ax pos) (wlpos-aw pos)) (wlpos-ox pos) w ww (member a '(3 5 6)) (member a '(4 7 8)) (member g '(3 5 6)) (member g '(4 7 8)) (logtest 4 (wlpos-adjust pos)))
            (wlpop-y p) (wl-along (- y) 0 (wlpos-ay pos) (+ (wlpos-ay pos) (wlpos-ah pos)) (wlpos-oy pos) h wh (member a '(1 5 7)) (member a '(2 6 8)) (member g '(1 5 7)) (member g '(2 6 8)) (logtest 8 (wlpos-adjust pos)))))))

(defun wl-configure (c r &optional (w 0) (h 0) pulled)
  "Say to the role R how big it is to be; 0: as it likes.  PULLED: because someone pulls at the window.  Wine takes a size
only then: without that word a window of Windows' stays as big as its program made it."
  (let* ((xs (if (wltop-p r) (wltop-xs r) (wlpop-xs r))) (win (and (wltop-p r) (wltop-win r)))
         (full (and win (wlwin-full win) (list (wlwin-full-as win) 0 0 0))) (serial (wl-serial c)))
    (setf (wlxs-asked xs) t)
    (if (wltop-p r) (wl-say c r 0 w h (coerce (append full (and pulled '(3 0 0 0)) '(4 0 0 0)) 'vector)) (wl-say c r 0 (wlpop-x r) (wlpop-y r) (wlpop-w r) (wlpop-h r)))
    (when win (setf (wlwin-answer win) serial))
    (wl-say c xs 0 serial)))
(defun wl-title (s)
  "S, a program's words, as a title: short, and nothing in it that is no letter."
  (let ((s (handler-case (lx-text (map 'vector #'char-code (or s ""))) (error () "?")))) (remove-if-not (lambda (ch) (and (>= (char-code ch) 32) (/= 127 (char-code ch)))) (subseq s 0 (min 120 (length s))))))
(defun lx-text (b)
  "The bytes B, UTF-8, as a string; what is not gives ?."
  (let ((l nil) (i 0) (n (length b)))
    (loop while (< i n)
          do (let* ((x (aref b i)) (k (cond ((< x #x80) 0) ((<= #xC2 x #xDF) 1) ((<= #xE0 x #xEF) 2) ((<= #xF0 x #xF4) 3) (t -1))) (v (case k (0 x) (1 (logand x 31)) (2 (logand x 15)) (3 (logand x 7)) (t 63))))
               (setq i (+ i 1))
               (dotimes (j (max k 0)) (if (and (< i n) (= #x80 (logand #xC0 (aref b i)))) (setq v (logior (ash v 6) (logand 63 (aref b i))) i (+ i 1)) (progn (setq v 63) (return))))
               (push (code-char (if (or (<= #xD800 v #xDFFF) (> v #x10FFFF)) 63 v)) l)))
    (coerce (nreverse l) 'string)))
(defun wl-show (c r)
  "R's surface was committed: its window opens, closes, or has another size."
  (let* ((s (wlxs-surf (wltop-xs r))) (win (wltop-win r)) (g (wl-geo (wltop-xs r))) (w (min 16384 (third g))) (h (min 16384 (fourth g))))
    (cond ((and s (null (wlsurf-px s))) (when win (wl-shut c r)))
          ((null s))
          ((null win)
           (when (nthcdr 15 (wlc-wins c)) (wl-wrong c r 0 "too many windows"))
           (setq win (make-wlwin :client c :top r :w w :h h :shown-w w :shown-h h :title (wltop-title r)))
           (setf (wltop-win r) win) (push win (wlc-wins c))
           (wl-host :open win) (wl-relayer win)
           (wl-each c :output (lambda (x) (wl-say c s 0 x)))
           (wl-keys-to c s))
          (t (setf (wlwin-w win) w (wlwin-h win) h) (when (eq t (wlwin-answer win)) (setf (wlwin-answer win) nil))))))
(defun wl-slow-p (c win)
  "Whether WIN's program has not drawn yet since it was asked for a size: what it drew before is no answer.  Three seconds are enough."
  (and (wlwin-answer win) (< (- (lx-ns (wlc-top c)) (wlwin-asked-at win)) 3000000000)))
(defun wl-shut (c r)
  (let ((win (wltop-win r)))
    (when (and win (wlc-hold c) (eq win (wlhold-win (wlc-hold c)))) (wl-hold-end c))
    (when win (setf (wltop-win r) nil (wlc-wins c) (remove win (wlc-wins c))) (wl-host :close win))
    (setf (wlxs-asked (wltop-xs r)) nil)))
(defun wl-role-gone (c r)
  "The toplevel or popup R is no more."
  (let ((xs (if (wltop-p r) (wltop-xs r) (wlpop-xs r))))
    (if (wltop-p r) (wl-shut c r)
        (let* ((p (wlpop-parent r)) (win (and (wlxs-surf p) (wl-root (wlxs-surf p)))))
          (setf (wlxs-pops p) (remove r (wlxs-pops p)))
          (when win (wl-relayer win))))
    (setf (wlxs-role xs) nil (wlxs-asked xs) nil)))
(wl-def :toplevel 0 "" (lambda (c o) (when (eq o (wlxs-role (wltop-xs o))) (wl-role-gone c o)) (wl-gone c o)))
(wl-def :toplevel 1 "o" (lambda (c o p) nil))
(wl-def :toplevel 2 "s" (lambda (c o s) (setf (wltop-title o) (wl-title s)) (when (wltop-win o) (setf (wlwin-title (wltop-win o)) (wltop-title o)) (wl-host :title (wltop-win o)))))
(wl-def :toplevel 3 "s" (lambda (c o s) (when (equal "" (wltop-title o)) (setf (wltop-title o) (wl-title s)))))
(wl-def :toplevel 4 "ouii" (lambda (c o seat n x y) nil))
;; a program with a frame of its own (all of Windows' are) asks for these when someone takes hold of it
(wl-def :toplevel 5 "ou" (lambda (c o seat n) (when (wltop-win o) (wl-host :move (wltop-win o)))))
(wl-def :toplevel 6 "ouu" (lambda (c o seat n edge) (when (and (wltop-win o) (member edge '(1 2 4 5 6 8 9 10))) (wl-host (list :pull edge) (wltop-win o)))))
(wl-def :toplevel 7 "ii" (lambda (c o w h) nil))
(wl-def :toplevel 8 "ii" (lambda (c o w h) nil))
(defun wl-as-it-is (c o &rest r)                                          ; the desk sizes windows: say what it is already
  (when (wlxs-asked (wltop-xs o)) (let ((w (wltop-win o))) (wl-configure c o (if w (wlwin-shown-w w) 0) (if w (wlwin-shown-h w) 0)))))
;; as big as the screen, or no longer: the host may do it (:FULL, :UNFULL), and says a size then; its frame stays in both cases
(defun wl-full (c o as)
  "The program asks that O be maximized (AS 1), fill the screen (2), or neither (NIL)."
  (let ((w (wltop-win o)) (now (lx-ns (wlc-top c))))
    (when (and w (if as (not (wlwin-full w)) (wlwin-full w)) (> (- now (wlwin-full-at w)) 200000000))
      (setf (wlwin-full-at w) now) (when as (setf (wlwin-full-as w) as))
      (wl-host (if as :full :unfull) w))
    (unless (and w (find :size (wlwin-news w) :key #'car)) (wl-as-it-is c o))))
(wl-def :toplevel 9 "" (lambda (c o) (wl-full c o 1))) (wl-def :toplevel 10 "" (lambda (c o) (wl-full c o nil)))
(wl-def :toplevel 11 "o" (lambda (c o out) (wl-full c o 2))) (wl-def :toplevel 12 "" (lambda (c o) (wl-full c o nil)))
(wl-def :toplevel 13 "" (lambda (c o) nil))
(wl-def :popup 0 "" (lambda (c o) (when (eq o (wlxs-role (wlpop-xs o))) (wl-role-gone c o)) (wl-gone c o)))
(wl-def :popup 1 "ou" (lambda (c o seat n) (setf (wlpop-grab o) t)))
(wl-def :popup 2 "ou" (lambda (c o pos token)
  (unless (wlpos-p pos) (wl-wrong c o 1 "that is no positioner"))
  (wl-place o pos) (wl-say c o 2 token) (wl-configure c o)
  (let ((win (and (wlxs-surf (wlpop-xs o)) (wl-root (wlxs-surf (wlpop-xs o)))))) (when win (wl-relayer win)))))
(wl-bye :deco-manager 0)
(wl-def :deco-manager 1 "no" (lambda (c o id top) (unless (wltop-p top) (wl-wrong c o 1 "that is no toplevel")) (wl-say c (wl-add c id (make-wlo) :deco 1) 0 2)))    ; the desk draws the frame
(wl-bye :deco 0)
(wl-def :deco 1 "u" (lambda (c o n) (wl-say c o 0 2)))
(wl-def :deco 2 "" (lambda (c o) (wl-say c o 0 2)))
;; the same in KDE's words, the only ones GTK 3 knows
(wl-def :kde-frames 0 "no" (lambda (c o id s) (unless (wlsurf-p s) (wl-wrong c o 0 "that is no surface")) (wl-say c (wl-add c id (make-wlo) :kde-frame 1) 0 2)))
(wl-bye :kde-frame 0)
(wl-def :kde-frame 1 "u" (lambda (c o n) (wl-say c o 0 2)))

;;; ---- drag and clipboard: accepted, and nothing comes of them yet ----

;;; The clipboard.  There is one text the host knows, *WL-CLIP*, and there may be a selection of a program's: while
;;; it lives, programs of the same environment get what they want of it from that program, pictures too.  Its text
;;; is taken at once and given to the host, so it outlives the program.  Text from anywhere else is offered to the
;;; client that has the keys, as Wayland has it, but given only if a key or a button went to it a moment ago: a
;;; program cannot listen to what is copied elsewhere.

(defparameter *wl-texts* '("text/plain;charset=utf-8" "UTF8_STRING" "text/plain") "What a text is called, the best name first.")
(defconstant +wl-clip-most+ 4194304)
(defstruct (wlsrc (:include wlo)) (kinds nil))
(defstruct (wloffer (:include wlo)) (from nil))                           ; the selection it offers, or NIL: the host's text

(defun wl-pick-of (c) "The programs' selection, if it is of C's environment." (and *wl-pick* (eq (wlc-top c) (wlc-top (car *wl-pick*))) *wl-pick*))
(defun wl-offer (c)
  "Tell C, which has the keys, what there is to paste.  Our objects' numbers have no gaps: libwayland insists."
  (wl-each c :data-device
    (lambda (d)
      (let* ((pick (wl-pick-of c)) (kinds (cond (pick (wlsrc-kinds (cdr pick))) (*wl-clip* *wl-texts*))))
        (if (or (null kinds) (>= (hash-table-count (wlc-objs c)) +wl-objects+)) (wl-say c d 5 0)
            (let* ((id (loop for i from #xFF000000 unless (gethash i (wlc-objs c)) return i)) (o (make-wloffer :id id :kind :data-offer :ver (wlo-ver d) :from pick)))
              (setf (gethash id (wlc-objs c)) o)
              (wl-say c d 0 id) (dolist (k kinds) (wl-say c o 0 k)) (wl-say c d 5 id)))))))
(defun wl-offer-all () (dolist (c *wl-clients*) (when (wlc-keys c) (wl-offer c) (wl-flush c))))
(defun wl-unpick ()
  "The programs' selection is one no more."
  (let ((pick (shiftf *wl-pick* nil))) (when (and pick (not (wlc-dead (car pick)))) (when (gethash (wlo-id (cdr pick)) (wlc-objs (car pick))) (wl-say (car pick) (cdr pick) 2)) (wl-flush (car pick)))))
(defun wl-send-file (c o op file &rest args)
  "The event OP of O, with FILE, which is on its way already."
  (wl-flush c) (lx-give (wlc-file c) (list (list file) (wl-message (wlo-id o) op args) nil '(0 0 0))))
(defun wl-pull (c source)
  "Take the text of C's SOURCE, for the host."
  (let ((kind (find-if (lambda (k) (member k (wlsrc-kinds source) :test #'string=)) *wl-texts*)))
    (when (and kind *wl-clip-host*)
      (let* ((r (make-lxfile :path "pipe:[1]" :kind :pipe-r)) (w (make-lxfile :path "pipe:[1]" :kind :pipe-w :link r :flags 1)))
        (push w (lx-flying (wlc-top c)))
        (wl-send-file c source 1 w kind)
        (push (list c r nil (lx-ns (wlc-top c)) source) *wl-pulls*)))))
(defun wl-pulled ()
  "What came of the texts that are being taken."
  (dolist (p *wl-pulls*)
    (destructuring-bind (c r bytes since source) p
      (let ((l (shiftf (lxf-data r) nil)))
        (when l (setq bytes (append (reverse l) bytes)) (setf (third p) bytes) (lx-stamp)))
      (let ((n (let ((n 0)) (dolist (b bytes n) (setq n (+ n (length b)))))))
        (cond ((lxf-eof r)
               (setq *wl-pulls* (remove p *wl-pulls*))
               (when (and (plusp n) (eq source (cdr *wl-pick*)))           ; not overtaken by another
                 (let ((v (make-array n :element-type '(unsigned-byte 8))) (at 0))
                   (dolist (b (reverse bytes)) (replace v b :start1 at) (setq at (+ at (length b))))
                   (setq *wl-clip* v)
                   (funcall *wl-clip-host* (wlc-top c) v))))
              ((or (> n +wl-clip-most+) (> (- (lx-ns (wlc-top c)) since) 5000000000)) (setq *wl-pulls* (remove p *wl-pulls*)) (lx-hang-up r)))))))
(defun wl-clip (bytes)
  "The host's word, from any thread: BYTES, or nothing if NIL, were copied, and not by a program in here."
  (setq *wl-clip* bytes *wl-clip-new* t))

(wl-def :data-manager 0 "n" (lambda (c o id) (wl-add c id (make-wlsrc) :data-source (wlo-ver o))))
(wl-def :data-manager 1 "no" (lambda (c o id seat) (wl-add c id (make-wlo) :data-device (wlo-ver o)) (when (wlc-keys c) (wl-offer c))))
(wl-def :data-source 0 "s" (lambda (c o s) (when (and s (< (length s) 200) (not (nthcdr 64 (wlsrc-kinds o)))) (setf (wlsrc-kinds o) (append (wlsrc-kinds o) (list s))))))
(wl-def :data-source 1 "" (lambda (c o) (wl-gone c o) (when (eq o (cdr *wl-pick*)) (setq *wl-pick* nil) (wl-offer-all))))
(wl-def :data-source 2 "u" (lambda (c o n) nil))
(wl-def :data-device 0 "ooou" (lambda (c o source from icon n) (when source (wl-say c source 2))))        ; nothing is dragged yet
(wl-def :data-device 1 "ou" (lambda (c o source n)
  (cond ((not (or (null source) (wlsrc-p source))) (wl-wrong c o 0 "that is no source"))
        ((null (wlc-keys c)) (when source (wl-say c source 2)))            ; only who has the keys copies
        ((null source) (when (eq c (car *wl-pick*)) (setq *wl-pick* nil) (wl-offer-all)))
        ((eq source (cdr *wl-pick*)))
        (t (wl-unpick) (setq *wl-pick* (cons c source) *wl-clip-new* nil) (wl-pull c source) (wl-offer-all)))))
(wl-bye :data-device 2)
(wl-def :data-offer 0 "us" (lambda (c o n s) nil))
(wl-def :data-offer 1 "sh" (lambda (c o kind file)
  (let* ((from (wloffer-from o)) (text (and (null from) (member kind *wl-texts* :test #'equal) *wl-clip*)))
    (cond ((and from (eq from *wl-pick*) (not (wlc-dead (car from))) (member kind (wlsrc-kinds (cdr from)) :test #'equal))
           (wl-send-file (car from) (cdr from) 1 file kind))
          (t (when (and text (eq :pipe-w (lxf-kind file)) (wlc-keys c) (< (- (lx-ns (wlc-top c)) (wlc-pressed c)) 3000000000)) (lx-give (lxf-link file) text))
             (lx-release (wlc-top c) (list file)))))))
(wl-def :data-offer 2 "" (lambda (c o) (remhash (wlo-id o) (wlc-objs c))))
(wl-def :data-offer 3 "" (lambda (c o) nil)) (wl-def :data-offer 4 "uu" (lambda (c o a b) nil))

;;; ---- keyboard ----

(defparameter *wl-keys*
  ;; evdev's code, its keysym without and with shift
  (let ((l nil))
    (flet ((row (code plain shifted) (loop for a across plain for b across shifted for k from code do (push (list k (char-code a) (char-code b)) l))))
      (row 2 "1234567890-=" "!@#$%^&*()_+") (row 16 "qwertyuiop[]" "QWERTYUIOP{}") (row 30 "asdfghjkl;'`" "ASDFGHJKL:\"~") (row 43 "\\zxcvbnm,./" "|ZXCVBNM<>?") (row 57 " " " "))
    (append (nreverse l)
            (loop for (k s) in '((1 #xFF1B) (14 #xFF08) (28 #xFF0D) (29 #xFFE3) (42 #xFFE1) (54 #xFFE2) (56 #xFFE9) (58 #xFFE5) (87 #xFFC8) (88 #xFFC9) (97 #xFFE4) (100 #xFFEA) (102 #xFF50)
                                 (103 #xFF52) (104 #xFF55) (105 #xFF51) (106 #xFF53) (107 #xFF57) (108 #xFF54) (109 #xFF56) (110 #xFF63) (111 #xFFFF) (125 #xFFEB) (127 #xFF67)) collect (list k s s))
            (list (list 15 #xFF09 #xFE20))
            (loop for i below 10 collect (list (+ 59 i) (+ #xFFBE i) (+ #xFFBE i)))
            (loop for i from #xA1 to #xFF collect (list (+ 130 (- i #xA0)) i i))))
  "A US keyboard, and keys no keyboard has for the rest of Latin-1.")
(defvar *wl-keymap* nil "The same as XKB has it, bytes.")
(defun wl-keymap ()
  (or *wl-keymap*
      (setq *wl-keymap*
            (concatenate '(simple-array (unsigned-byte 8) (*))
              (map 'vector #'char-code
                (with-output-to-string (o)
                  (format o "xkb_keymap {~%xkb_keycodes \"modus\" {~%minimum = 8;~%maximum = 255;~%")
                  (dolist (k *wl-keys*) (format o "<K~D> = ~D;~%" (first k) (+ 8 (first k))))
                  (format o "};~%xkb_types \"modus\" {~%virtual_modifiers Alt,Super;~%type \"ONE_LEVEL\" { modifiers = none; level_name[Level1] = \"Any\"; };~%type \"TWO_LEVEL\" { modifiers = Shift; map[Shift] = Level2; level_name[Level1] = \"Base\"; level_name[Level2] = \"Shift\"; };~%")
                  (format o "type \"ALPHABETIC\" { modifiers = Shift+Lock; map[Shift] = Level2; map[Lock] = Level2; level_name[Level1] = \"Base\"; level_name[Level2] = \"Caps\"; };~%};~%")
                  (format o "xkb_compatibility \"modus\" {~%virtual_modifiers Alt,Super;~%interpret Alt_L+AnyOf(all) { virtualModifier = Alt; action = SetMods(modifiers=modMapMods); };~%interpret Super_L+AnyOf(all) { virtualModifier = Super; action = SetMods(modifiers=modMapMods); };~%};~%")
                  (format o "xkb_symbols \"modus\" {~%name[group1] = \"English (US)\";~%")
                  (dolist (k *wl-keys*)
                    (if (= (second k) (third k)) (format o "key <K~D> { type = \"ONE_LEVEL\", [ 0x~(~X~) ] };~%" (first k) (second k))
                        (format o "key <K~D> { type = \"~A\", [ 0x~(~X~), 0x~(~X~) ] };~%" (first k) (if (<= 97 (second k) 122) "ALPHABETIC" "TWO_LEVEL") (second k) (third k))))
                  (format o "modifier_map Shift { <K42>, <K54> };~%modifier_map Lock { <K58> };~%modifier_map Control { <K29>, <K97> };~%modifier_map Mod1 { <K56>, <K100> };~%modifier_map Mod4 { <K125> };~%};~%};~%")))
              (vector 0)))))
(defun wl-key-of (sym)
  "The key that gives the keysym SYM, and whether with shift: T, NIL, or :EITHER."
  (let ((sym (cond ((<= #xFFB0 sym #xFFB9) (- sym #xFF80)) (t (case sym (#xFF8D #xFF0D) (#xFFAB 43) (#xFFAD 45) (#xFFAA 42) (#xFFAF 47) (#xFFAE 46) ((#xFFE7 #xFFE8 #xFFEC) #xFFEB) (t sym))))))
    (dolist (k *wl-keys* nil)
      (cond ((and (= sym (second k)) (= sym (third k))) (return (values (first k) :either)))
            ((= sym (second k)) (return (values (first k) nil))) ((= sym (third k)) (return (values (first k) t)))))))
(wl-def :seat 0 "n" (lambda (c o id) (wl-add c id (make-wlo) :pointer (wlo-ver o))))
(wl-def :seat 1 "n" (lambda (c o id)
  (let ((k (wl-add c id (make-wlo) :keyboard (wlo-ver o))) (map (wl-keymap)))
    (wl-say-file c k 0 map 1 (length map))
    (when (>= (wlo-ver o) 4) (wl-say c k 5 0 0))                         ; the desk repeats keys itself
    (when (wlc-keys c) (wl-enter-keys c k (wlc-keys c))))))
(wl-def :seat 2 "n" (lambda (c o id) (wl-add c id (make-wlo) :touch (wlo-ver o))))
(wl-def :pointer 0 "uoii" (lambda (c o n s x y) (when (wlsurf-p s) (setf (wlsurf-role s) (or (wlsurf-role s) :cursor)))))       ; the desk has its own
(defun wl-enter-keys (c k s) (wl-say c k 1 (wl-serial c) s (vector)) (wl-say c k 4 (wl-serial c) 0 0 0 0) (setf (wlc-sent c) 0))
(defun wl-keys-to (c s)
  "Keys go to the surface S from now on, or to none.  There is one keyboard: another program that had it hears that it
   has not any more.  (Windows' programs are one each, and the last that heard of the keyboard is the one that Wine gives the keys.)"
  (when s (dolist (o *wl-clients*) (unless (or (eq o c) (null (wlc-keys o))) (wl-keys-to o nil) (wl-flush o))))
  (unless (eq s (wlc-keys c))
    (let ((was (wlc-keys c)))
      (setf (wlc-keys c) s (wlc-down c) nil (wlc-held c) 0)
      (when (wlc-hold c) (wl-hold-end c))
      (wl-each c :keyboard (lambda (k) (when was (wl-say c k 2 (wl-serial c) was)) (when s (wl-enter-keys c k s))))
      (when s (wl-offer c)))))
(defun wl-key (c down sym)
  (let* ((control (and (< 0 sym 27) (not (member sym '(8 9 13))))) (sym (cond (control (+ 96 sym)) ((= sym 8) #xFF08) ((= sym 9) #xFF09) ((= sym 13) #xFF0D) ((= sym 27) #xFF1B) (t sym))))
    (multiple-value-bind (code shift) (wl-key-of sym)
      (when down (setf (wlc-pressed c) (lx-ns (wlc-top c))))
      (when code
        (let ((bit (case code ((42 54) 1) ((29 97) 4) ((56 100) 8) (125 64))) (now (wl-ms c)))
          (when bit (setf (wlc-held c) (if down (logior bit (wlc-held c)) (logandc2 (wlc-held c) bit))))
          (let ((mods (logior (wlc-held c) (if control 4 0))) (again (and down (member code (wlc-down c)))))
            (when (eq shift t) (setq mods (logior mods 1)))      ; a letter with shift held is said as the key is, small
            ;; The desk may say just the letter, and some programs (Wine) go by the keys and not by what is said of
            ;; modifiers: shift or control that nobody holds is pressed for this key.
            (let* ((lent (if (and down (not bit)) (logandc2 mods (wlc-held c)) 0)) (after (logandc2 mods lent)))
              (wl-each c :keyboard
                (lambda (k)
                  (flet ((lend (how) (dolist (x '((1 . 42) (4 . 29))) (when (logtest (car x) lent) (wl-say c k 3 (wl-serial c) now (cdr x) how)))))
                    (when again (wl-say c k 3 (wl-serial c) now code 0))
                    (lend 1)
                    (when (and down (not bit) (/= mods (wlc-sent c))) (wl-say c k 4 (wl-serial c) mods 0 0 0))
                    (wl-say c k 3 (wl-serial c) now code (if down 1 0))
                    (lend 0)
                    (when (or bit (/= after mods)) (wl-say c k 4 (wl-serial c) after 0 0 0)))))
              (when (or down bit) (setf (wlc-sent c) after)))
            (setf (wlc-down c) (if down (adjoin code (wlc-down c)) (remove code (wlc-down c))))))))))

;;; ---- the pointer held ----
;;; A program may ask that the pointer be locked to its window: it does not move, and the program is told how far the
;;; mouse went (games); or kept inside it.  It gets that only while its window has the keys, and just after a key or a
;;; button went to it; the host can take the pointer back at any time (:LET-GO), and then only a press in the window
;;; gives it away again.

(defun wl-hold-end (c)
  (let* ((h (wlc-hold c)) (win (wlhold-win h)))
    (setf (wlc-hold c) nil (wlhold-win h) nil (wlhold-spent h) (wlhold-once h) (wlwin-held win) nil)
    (wl-say c h 1) (wl-host :hold win)))
(defun wl-hold-try (c)
  "Give a waiting lock of the window with the keys what it asked for, if a key or a button went there just now."
  (unless (or (wlc-hold c) (wlc-freed c) (null (wlc-keys c)) (> (- (lx-ns (wlc-top c)) (wlc-pressed c)) 3000000000))
    (wl-each c :hold
      (lambda (h)
        (unless (or (wlc-hold c) (wlhold-spent h) (null (wlhold-surf h)))
          (let ((win (wl-root (wlhold-surf h))))
            (when (and win (eq (wlc-keys c) (wlxs-surf (wltop-xs (wlwin-top win)))))
              (setf (wlc-hold c) h (wlhold-win h) win (wlwin-held win) (wlhold-how h))
              (wl-say c h 0) (wl-host :hold win))))))))
(flet ((asks (how)
         (lambda (c o id s p region life)
           (unless (and (wlsurf-p s) p (eq (wlo-kind p) :pointer)) (wl-wrong c o 1 "no surface or no pointer"))
           (wl-each c :hold (lambda (h) (when (and (eq s (wlhold-surf h)) (not (wlhold-spent h))) (wl-wrong c o 1 "the surface has the pointer"))))
           (wl-add c id (make-wlhold :surf s :how how :once (= life 1)) :hold 1)
           (wl-hold-try c))))
  (wl-def :holds 1 "nooou" (asks :lock)) (wl-def :holds 2 "nooou" (asks :confine)))
(wl-bye :holds 0) (wl-bye :relatives 0) (wl-bye :relative 0)
(wl-def :hold 0 "" (lambda (c o) (when (eq o (wlc-hold c)) (wl-hold-end c)) (wl-gone c o)))
;; 1: a place for the pointer when it is let go (locked), or a region (confined); 2: a region.  Ours is always the window.
(wl-def :hold 1 "" (lambda (c o) nil)) (wl-def :hold 2 "" (lambda (c o) nil))
(wl-def :relatives 1 "no" (lambda (c o id p)
  (unless (and p (eq (wlo-kind p) :pointer)) (wl-wrong c o 1 "that is no pointer"))
  (wl-add c id (make-wlrel :pointer p) :relative 1)))

;;; ---- the screen, as X servers want it ----
(wl-bye :outputs 0) (wl-bye :xoutput 0)
(wl-def :outputs 1 "no" (lambda (c o id out)
  (unless (and out (eq (wlo-kind out) :output)) (wl-wrong c o 1 "that is no output"))
  (let ((x (wl-add c id (make-wlo) :xoutput (wlo-ver o))))
    (wl-say c x 0 0 0) (wl-say c x 1 (car *wl-screen*) (cdr *wl-screen*))
    (when (>= (wlo-ver o) 2) (wl-say c x 3 "desk"))
    (if (>= (wlo-ver o) 3) (when (>= (wlo-ver out) 2) (wl-say c out 2)) (wl-say c x 2)))))

;;; ---- pointer ----

(defun wl-under (win x y)
  "The topmost surface at X, Y of WIN that wants the pointer, and where in it that is."
  (dolist (l (reverse (wl-layers win)) nil)
    (destructuring-bind (s sx sy) l
      (when (and (not (wlsurf-deaf s)) (<= sx x (+ sx (wl-wide s) -1)) (<= sy y (+ sy (wl-high s) -1))) (return (values s (- x sx) (- y sy)))))))
(defun wl-where (win s)
  (dolist (l (wl-layers win) nil) (when (eq s (first l)) (return (values (second l) (third l))))))
(defun wl-shell (s) (loop while (and s (eq (wlsurf-role s) :sub)) do (setq s (wlsurf-parent s))) (and s (wlsurf-xs s)))
(defun wl-pops-off (c s)
  "A button went down on S: popups that S is not in or before go, the innermost first."
  (let ((keep (loop for x = (and s (wl-shell s)) then (and (wlpop-p (wlxs-role x)) (wlpop-parent (wlxs-role x))) while x collect x)) (l nil))
    (wl-each c :popup (lambda (p) (when (and (wlpop-grab p) (eq p (wlxs-role (wlpop-xs p))) (not (member (wlpop-xs p) keep))) (push p l))))
    (dolist (p (sort l #'> :key #'wlo-id)) (setf (wlpop-grab p) nil) (wl-say c p 1))
    l))
(defun wl-pointer (c win mask x y &optional beyond)
  "The pointer is at X, Y of WIN.  BEYOND: the host holds it, and that is where it would be if there were no edges."
  (let* ((hold (wlc-hold c)) (hold (and hold (eq win (wlhold-win hold)) (eq :lock (wlhold-how hold)) hold)) (late (and beyond (null hold)))      ; LATE: the program let it go, and the host did not know yet
         (still (or late (and (wlc-beyond c) (not beyond)))))                  ; back from there is no movement of the mouse
    (if late (setq x (wlc-atx c) y (wlc-aty c)) (setf (wlc-beyond c) beyond))
    (multiple-value-bind (s sx sy) (cond (hold (let ((s (wlhold-surf hold)))
                                                 (multiple-value-bind (ox oy) (wl-where win s)
                                                   (values s (max 0 (min (- (wl-wide s) 1) (- x (or ox 0)))) (max 0 (min (- (wl-high s) 1) (- y (or oy 0))))))))
                                         (late (let ((s (wlc-at c))) (values s 0 0)))
                                         ((wlc-grab c)
                                          (multiple-value-bind (ox oy) (wl-where win (wlc-grab c)) (if ox (values (wlc-grab c) (- x ox) (- y oy)) (progn (setf (wlc-grab c) nil) (wl-under win x y)))))
                                         (t (wl-under win x y)))
      (let* ((now (wl-ms c)) (us (floor (lx-ns (wlc-top c)) 1000)) (was (wlc-at c)) (old (wlc-mask c)) (new (logand mask 7)) (wheel (logandc2 (logand mask #x78) old))
             (dx (- x (wlc-atx c))) (dy (- y (wlc-aty c))) (moved (not (and (zerop dx) (zerop dy)))) (press (and (/= new 0) (zerop (logand old 7)))))
        (setf (wlc-at c) s (wlc-atx c) x (wlc-aty c) y (wlc-mask c) mask)
        (when press
          (setf (wlc-grab c) s (wlc-pressed c) (lx-ns (wlc-top c)) (wlc-freed c) nil)
          (wl-pops-off c s)
          (let ((top (wlxs-surf (wltop-xs (wlwin-top win))))) (when top (wl-keys-to c top))))
        (when (zerop new) (setf (wlc-grab c) nil))
        (wl-each c :pointer
          (lambda (p)
            (let ((any nil))
              (flet ((say (&rest l) (setq any t) (apply #'wl-say c p l)))
                (unless (eq s was) (when was (say 1 (wl-serial c) was)) (when s (say 0 (wl-serial c) s (ash sx 8) (ash sy 8))))
                (when s
                  (when (and moved (eq s was))
                    (unless still
                      (wl-each c :relative (lambda (r) (when (eq p (wlrel-pointer r))
                                                         (setq any t) (wl-say c r 0 (ash us -32) us (ash dx 8) (ash dy 8) (ash dx 8) (ash dy 8))))))
                    (unless hold (say 2 now (ash sx 8) (ash sy 8))))
                  (loop for bit in '(1 2 4) for code in '(#x110 #x112 #x111)
                        do (when (logtest bit (logxor new old)) (say 3 (wl-serial c) now code (if (logtest bit new) 1 0))))
                  (loop for bit in '(8 16 32 64) for axis in '(0 0 1 1) for way in '(-1 1 -1 1)
                        do (when (logtest bit wheel)
                             (when (>= (wlo-ver p) 5) (say 6 0) (say 8 axis way))
                             (say 4 now axis (* way 15 256))))))
              (when (and any (>= (wlo-ver p) 5)) (wl-say c p 5)))))
        (when press (wl-hold-try c))))))

;;; ---- between the host and the program ----

(defun wl-tell (win &rest news)
  "The host's word, from any thread: (:KEY down keysym), (:POINTER mask x y [held]), (:SIZE w h [full]), (:CLOSE), (:LET-GO)."
  (sb-thread:with-mutex ((wlwin-lock win))
    (let ((last (car (wlwin-news win))))
      (cond ((nthcdr 1000 (wlwin-news win)))
            ((and last (eq (car news) (car last)) (or (eq (car news) :size) (and (eq (car news) :pointer) (eql (second news) (second last)) (eq (fifth news) (fifth last))))) (setf (car (wlwin-news win)) news))
            (t (push news (wlwin-news win)))))))
(defun wl-news-p () "Whether the host said something that no program has heard." (when *wl-clip-new* (return-from wl-news-p t)) (dolist (c *wl-clients* nil) (dolist (w (wlc-wins c)) (when (wlwin-news w) (return-from wl-news-p t)))))
(defun wl-news (c)
  "Pass on what the host said; let the program draw its next picture when it is time."
  (when *wl-pulls* (wl-pulled))
  (when (shiftf *wl-clip-new* nil) (when *wl-pick* (wl-unpick)) (wl-offer-all))
  (dolist (win (wlc-wins c))
    (when (wlwin-news win)
      (dolist (x (nreverse (sb-thread:with-mutex ((wlwin-lock win)) (shiftf (wlwin-news win) nil))))
        (when (wltop-win (wlwin-top win))
          (case (car x)
            (:key (let ((s (wlxs-surf (wltop-xs (wlwin-top win))))) (when s (wl-keys-to c s) (wl-key c (second x) (third x)))))
            (:pointer (wl-pointer c win (second x) (third x) (fourth x) (fifth x)))
            (:let-go (let ((h (wlc-hold c))) (when (and h (eq win (wlhold-win h))) (setf (wlc-freed c) t) (wl-hold-end c))))
            (:size (setf (wlwin-full win) (fourth x) (wlwin-shown-w win) (second x) (wlwin-shown-h win) (third x) (wlwin-asked-at win) (lx-ns (wlc-top c))
                         (wlwin-pulled win) (or (/= (second x) (wlwin-w win)) (/= (third x) (wlwin-h win))))
                   (wl-configure c (wlwin-top win) (second x) (third x) (wlwin-pulled win)))
            (:close (wl-say c (wlwin-top win) 1))))))
    ;; nobody pulls any more: the size it has by now is the one
    (when (and (wlwin-pulled win) (not (wl-slow-p c win)) (> (- (lx-ns (wlc-top c)) (wlwin-asked-at win)) 300000000))
      (setf (wlwin-pulled win) nil)
      (when (wltop-win (wlwin-top win)) (wl-configure c (wlwin-top win) (wlwin-w win) (wlwin-h win))))
    ;; the program has the last word on its size, but not while someone pulls at the window
    (when (and (or (/= (wlwin-w win) (wlwin-shown-w win)) (/= (wlwin-h win) (wlwin-shown-h win))) (not (wl-slow-p c win)) (> (- (lx-ns (wlc-top c)) (wlwin-asked-at win)) 400000000))
      (setf (wlwin-shown-w win) (wlwin-w win) (wlwin-shown-h win) (wlwin-h win))
      (wl-host :size win)))
  (when (and (wlc-frames c) (> (- (lx-ns (wlc-top c)) (wlc-frame-at c)) 15000000))
    (setf (wlc-frame-at c) (lx-ns (wlc-top c)))
    (let ((now (wl-ms c)))
      (dolist (x (reverse (shiftf (wlc-frames c) nil)))
        (let ((o (gethash (cdr x) (wlc-objs c)))) (when (and o (eq (wlo-kind o) :callback)) (wl-say c o 0 now) (wl-gone c o)))))))

(defun wl-blend (dst d src s n)
  "N of SRC's pixels, colours already times alpha, over DST's."
  (declare (type fixnum d s n))
  (dotimes (i n)
    (let* ((p (aref src (+ s i))) (a (ash p -24)))
      (cond ((= a 255) (setf (aref dst (+ d i)) p))
            ((= a 0))
            (t (let* ((q (aref dst (+ d i))) (k (- 256 a)) (rb (ash (* k (logand q #xFF00FF)) -8)) (g (ash (* k (logand q #xFF00)) -8)))
                 (setf (aref dst (+ d i)) (logior (+ (logand p #xFF00FF) (logand rb #xFF00FF)) (+ (logand p #xFF00) (logand g #xFF00))))))))))
(defun wl-draw (win dst dw dh)
  "What changed in WIN since the last time, into DST, DW x DH pixels: the box (x y w h) of it, or NIL."
  (multiple-value-bind (d layers) (sb-thread:with-mutex ((wlwin-lock win)) (values (shiftf (wlwin-dirty win) nil) (wlwin-layers win)))
    (when d
      (let ((x0 (min dw (first d))) (y0 (min dh (second d))) (x1 (min dw (third d))) (y1 (min dh (fourth d))) (first t))
        (when (and (< x0 x1) (< y0 y1))
          (dolist (l layers)
            (destructuring-bind (px w h solid x y) l
              (when (and first (or (> x x0) (> y y0) (< (+ x w) x1) (< (+ y h) y1)))
                (loop for r from y0 below y1 do (fill dst #x202020 :start (+ (* r dw) x0) :end (+ (* r dw) x1))))
              (let ((a (max x0 x)) (b (min x1 (+ x w))))
                (when (< a b)
                  (loop for r from (max y0 y) below (min y1 (+ y h))
                        do (let ((to (+ (* r dw) a)) (from (+ (* (- r y) w) (- a x))))
                             (if (or solid first) (replace dst px :start1 to :end1 (+ to (- b a)) :start2 from) (wl-blend dst to px from (- b a)))))))
              (setq first nil)))
          (list x0 y0 (- x1 x0) (- y1 y0)))))))
(setq *lx-doors* (cons (cons *wl-path* 'wl-door) (remove *wl-path* *lx-doors* :key #'car :test #'equal)))
