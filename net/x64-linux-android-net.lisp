;;;; x64-linux-android-net.lisp -- what Android asks of Linux's kernel about its network: bpf's tables, and netlink.
;;;;
;;;; ---- bpf ----
;;;; Android counts and sorts its network traffic with small programs that it loads into Linux's kernel, and does not
;;;; start without them.  Here they are taken and never run: there is no traffic of the kind they see, what a space may
;;;; reach being settled elsewhere.  The tables that they share with Android's services are real: those read and write them.
;;;; Android's own loader makes both and gives them names under /sys/fs/bpf, where the services find them.

(defstruct (bpf (:conc-name bf-))
  (kind :map) (id 0) (type 0) (key 0) (value 0) (most 0) (flags 0) (name nil)      ; NAME: the bytes it was given as
  (all nil) (order nil) (end nil) (held nil) (node nil))                 ; a map's: key as a string -> its cell of ORDER, the (key . value) in the order they came; the last cell;
                                                   ; HELD: (environment . bytes), what all tables of its environment hold; NODE: the file all its descriptors are, by which it is locked
(defvar *bpf-ids* 0)
(defvar *bpf-attached* nil "((environment . type) object ...): which programs were put where.")
(defconstant +bpf-bytes+ #x1000000)                ; what the tables of an environment may hold together
(defvar *bpf-held* nil "(environment . bytes) each.")
(defun bf-array-p (m) (member (bf-type m) '(2 6)))
(defun bf-room (m) "The bytes of one value as a program gets it: the kinds with one for each processor are rounded up." (if (member (bf-type m) '(5 6 10)) (logand (+ (bf-value m) 7) (lognot 7)) (bf-value m)))
(defun bf-string (bytes) (map 'string #'code-char bytes))
(defun bf-index (bytes) (let ((v 0)) (dotimes (i 4 v) (setq v (logior v (ash (aref bytes i) (* 8 i)))))))
(defun bf-of (lx fd &optional (kind :map))
  (let ((f (lx-fd lx fd))) (cond ((null f) (lx-fail -9)) ((and (eq (lxf-kind f) :bpf) (or (null kind) (eq kind (bf-kind (lxf-data f))))) (lxf-data f)) (t (lx-fail -22)))))
(defun bf-bytes (lx va n) (or (lx-get lx va n) (lx-fail -14)))
(defun bf-say (lx va bytes) (if (lx-put lx va bytes) 0 -14))
(defun bf-lookup (m key)
  (cond ((gethash (bf-string key) (bf-all m)) (cdr (car (gethash (bf-string key) (bf-all m)))))
        ((and (bf-array-p m) (< (bf-index key) (bf-most m))) (make-array (bf-room m) :initial-element 0))))
(defun bf-update (m key value how)
  (let* ((s (bf-string key)) (cell (gethash s (bf-all m))) (weight (+ 64 (* 8 (+ (bf-key m) (bf-room m))))))
    (cond ((> how 2) -22)
          ((and (bf-array-p m) (>= (bf-index key) (bf-most m))) -7)
          ((and (= how 1) (or cell (bf-array-p m))) -17)
          ((and (= how 2) (null cell) (not (bf-array-p m))) -2)
          (cell (setf (cdr (car cell)) value) 0)
          ((>= (hash-table-count (bf-all m)) (bf-most m)) (if (= (bf-type m) 9) (progn (bf-delete m (car (car (bf-order m)))) (bf-update m key value how)) -7))     ; 9 forgets the oldest
          ((> (+ (cdr (bf-held m)) weight) +bpf-bytes+) -12)
          (t (let ((new (list (cons key value))))
               (if (bf-end m) (setf (cdr (bf-end m)) new) (setf (bf-order m) new))
               (setf (bf-end m) new (gethash s (bf-all m)) new (cdr (bf-held m)) (+ (cdr (bf-held m)) weight)) 0)))))
(defun bf-delete (m key)
  (let* ((s (bf-string key)) (cell (gethash s (bf-all m))))
    (cond ((bf-array-p m) -22) ((null cell) -2)
          (t (remhash s (bf-all m)) (setf (cdr (bf-held m)) (- (cdr (bf-held m)) (+ 64 (* 8 (+ (bf-key m) (bf-room m))))))
             (setf (bf-order m) (delete (car cell) (bf-order m) :test #'eq) (bf-end m) (last (bf-order m))) 0))))
(defun bf-next (m key)
  "The key after KEY, or the first, or NIL after the last."
  (if (bf-array-p m)
      (let ((i (if (and key (< (bf-index key) (bf-most m))) (+ 1 (bf-index key)) 0))) (and (< i (bf-most m)) (lx-words (cons 32 i))))
      (let ((cell (and key (gethash (bf-string key) (bf-all m))))) (car (car (if cell (cdr cell) (bf-order m)))))))
(defun bf-file (lx o) (lx-new-fd lx (make-lxfile :path (if (eq (bf-kind o) :map) "anon_inode:bpf-map" "anon_inode:bpf-prog") :kind :bpf :flags 2 :data o :node (bf-node o)) t))
(defun bf-held-by (top)
  (setq *bpf-held* (remove-if-not (lambda (h) (member (car h) *lx-tops*)) *bpf-held*))
  (or (assoc top *bpf-held*) (car (push (cons top 0) *bpf-held*))))
(defun bf-new (&rest keys) (apply #'make-bpf :node (lx-new-node :kind :bpf :mode #o100600) :id (setq *bpf-ids* (+ 1 *bpf-ids*)) keys))
(defun bf-label (path)
  "What SELinux would call a file by its directory, one of those Android has under /sys/fs/bpf, or that itself."
  (let* ((l (nthcdr 3 (lx-parts path))) (d (first l)))
    (concatenate 'string "u:object_r:fs_bpf" (if (member d '("tethering" "net_private" "net_shared" "netd_readonly" "netd_shared" "loader" "vendor" "uprobestats") :test #'equal) (concatenate 'string "_" d) "") ":s0")))
(defun bf-about (o)
  (if (eq (bf-kind o) :map)
      (concatenate 'vector (lx-words (cons 32 (bf-type o)) (cons 32 (bf-id o)) (cons 32 (bf-key o)) (cons 32 (bf-value o)) (cons 32 (bf-most o)) (cons 32 (bf-flags o))) (bf-name o) (make-array 48 :initial-element 0))
      (concatenate 'vector (lx-words (cons 32 (bf-type o)) (cons 32 (bf-id o)) (bf-id o)) (make-array 48 :initial-element 0) (bf-name o) (make-array 152 :initial-element 0))))
(defun bpf-call (lx what va size)
  (let* ((n (min size 144)) (given (bf-bytes lx va n)) (a (concatenate 'vector given (make-array (- 144 n) :initial-element 0))))
    (labels ((w (at) (logior (aref a at) (ash (aref a (+ at 1)) 8) (ash (aref a (+ at 2)) 16) (ash (aref a (+ at 3)) 24))) (q (at) (logior (w at) (ash (w (+ at 4)) 32)))
             (key (m) (bf-bytes lx (q 8) (bf-key m))) (name (at) (subseq a at (+ at 16))) (place (type) (list (lx-top lx) type)))
      (case what
        (0 (let ((type (w 0)) (key (w 4)) (value (w 8)) (most (w 12)))
             (when (>= (incf (cdr (bf-held-by (lx-top lx))) 1024) +bpf-bytes+) (lx-fail -12))
             (cond ((or (> key 512) (> value #x10000) (> most #x1000000) (zerop most) (and (member type '(2 6)) (/= key 4))) -22)
                   (t (bf-file lx (bf-new :type type :key key :value value :most most :flags (logior (w 16) (if (member type '(14 25)) #x80 0)) :name (name 28) :all (make-hash-table :test 'equal) :held (bf-held-by (lx-top lx))))))))
        (1 (let* ((m (bf-of lx (w 0))) (v (bf-lookup m (key m)))) (if v (bf-say lx (q 16) v) -2)))
        (2 (let* ((m (bf-of lx (w 0))) (k (key m))) (bf-update m k (bf-bytes lx (q 16) (bf-room m)) (q 24))))
        (3 (let ((m (bf-of lx (w 0)))) (bf-delete m (key m))))
        (4 (let* ((m (bf-of lx (w 0))) (k (bf-next m (if (zerop (q 8)) nil (key m))))) (if k (bf-say lx (q 16) k) -2)))
        (5 (bf-file lx (bf-new :kind :program :type (w 0) :name (name 48))))
        (6 (let* ((o (bf-of lx (w 8) nil)) (path (lx-path lx -100 (q 0))) (node (lx-new-node :kind :bpf :mode #o100600 :target o)))
             (setf (lxn-notes node) (list (cons "security.selinux" (concatenate 'vector (lx-ascii (bf-label path)) '(0)))))
             (lx-make lx path (lx-made-by lx node))))
        (7 (let ((n (lx-lookup lx (lx-path lx -100 (q 0))))) (cond ((null n) -2) ((eq (lxn-kind n) :bpf) (bf-file lx (lxn-target n))) (t -22))))
        ((8 9) (let* ((at (place (w 8))) (o (if (= what 8) (bf-of lx (w 4) :program) nil)) (now (assoc at *bpf-attached* :test #'equal)))        ; a program is put somewhere, or taken away
                 (setq *bpf-attached* (remove-if-not (lambda (x) (member (first (car x)) *lx-tops*)) (remove now *bpf-attached*)))
                 (cond (o (push (list at o) *bpf-attached*) 0) (now 0) (t -2))))
        (15 (let* ((o (bf-of lx (w 0) nil)) (b (bf-about o)) (k (min (w 4) (length b)))) (if (and (lx-put lx (q 8) b 0 k) (lx-put lx (+ va 4) (lx-words (cons 32 k)))) 0 -14)))
        (16 (let ((o (second (assoc (place (w 4)) *bpf-attached* :test #'equal))))                          ; who is there?
              (cond ((and o (plusp (w 24)) (plusp (q 16)) (not (lx-put lx (q 16) (lx-words (cons 32 (bf-id o)))))) -14)
                    (t (bf-say lx (+ va 24) (lx-words (cons 32 (if o 1 0))))))))
        (t -22)))))
(let ((old (gethash 321 *lx-calls*)))
  (lx-def 321 (lambda (lx a b c d e f) (if (android-p lx) (bpf-call lx (logand a #xFFFFFFFF) b (logand c #xFFFFFFFF)) (if old (funcall old lx a b c d e f) -38)))))
(lx-driver :bpf :open (lambda (lx f) (lx-fail -1)) :ready (lambda (f) 0) :read (lambda (lx f va n) -22) :write (lambda (lx f va n) -22))
(setq *lx-magic* (cons '("/sys/fs/bpf" . #xCAFE4A11) (remove "/sys/fs/bpf" *lx-magic* :key #'car :test #'string=)))
(defun android-bpf-files ()
  (cons (cons "/sys/fs/bpf/." nil) (mapcar (lambda (p) (cons p (lx-new-node :mode #o100644 :data (vector)))) '("/proc/sys/kernel/unprivileged_bpf_disabled" "/proc/sys/net/core/bpf_jit_enable" "/proc/sys/net/core/bpf_jit_kallsyms"))))

;;; ---- netlink ----
;;; Sockets to the kernel itself: who asks it hears of the two interfaces there are, the way back and the way out, and
;;; that nothing else is there.  What would be news (a device is plugged in, an address changes) never comes.
(defconstant +nl-route+ 0)
(defun nl-attribute (type bytes) (let ((n (length bytes))) (concatenate 'vector (lx-words (cons 16 (+ 4 n)) (cons 16 type)) bytes (make-array (logand (- n) 3) :initial-element 0))))
(defun nl-message (type flags seq pid &rest parts)
  (let ((b (apply #'concatenate 'vector parts))) (concatenate 'vector (lx-words (cons 32 (+ 16 (length b))) (cons 16 type) (cons 16 flags) (cons 32 seq) (cons 32 pid)) b)))
(defun nl-name (s) (concatenate 'vector (lx-ascii s) '(0)))
(defun nl-links (seq pid)
  (flet ((one (kind index flags mtu name address) (nl-message 16 2 seq pid (lx-words (cons 16 0) (cons 16 kind) (cons 32 index) (cons 32 flags) (cons 32 0)) (nl-attribute 3 (nl-name name)) (nl-attribute 4 (lx-words (cons 32 mtu))) (nl-attribute 1 address))))
    (list (one 772 1 #x10049 65536 "lo" (vector 0 0 0 0 0 0)) (one 1 2 #x11043 1500 "eth0" (vector 82 84 0 18 52 86)))))
(defun nl-addresses (seq pid)
  (flet ((one (bits scope index name ip) (nl-message 20 2 seq pid (vector 2 bits 128 scope) (lx-words (cons 32 index)) (nl-attribute 1 ip) (nl-attribute 2 ip) (nl-attribute 3 (nl-name name)))))
    (list (one 8 254 1 "lo" (vector 127 0 0 1)) (one 24 0 2 "eth0" (vector 10 0 2 15)))))
(defun nl-end (protocol pid) "The kernel's end of a socket, as the function that is its LINK." (list 'nl-say protocol pid))
(defun nl-say (f what m protocol pid)
  (progn
    (case what
      (:send
       (let* ((b (lx-said m)) (n (length b)) (at 0))
         (flet ((w (o k) (let ((v 0)) (dotimes (i k v) (setq v (logior v (ash (aref b (+ at o i)) (* 8 i)))))))
                (tell (bytes) (lx-give f (list nil bytes (vector 16 0 0 0 0 0 0 0 0 0 0 0) (list 0 0 0)))))
           (loop
             (when (> (+ at 16) n) (return n))
             (let ((long (w 0 4)) (type (w 4 2)) (flags (w 6 2)) (seq (w 8 4)))
               (when (or (< long 16) (> (+ at long) n)) (return n))
               (cond ((lx-full-p f) nil)
                     ((or (= protocol 15) (zerop (logand flags 1))) nil)      ; the news of devices; or no question
                     ((and (= #x300 (logand flags #x300)) (member (logand type 3) '(0 2)))
                      (when (= protocol +nl-route+) (case type (18 (mapc #'tell (nl-links seq pid))) (22 (mapc #'tell (nl-addresses seq pid)))))
                      (tell (nl-message 3 2 seq pid (lx-words (cons 32 0)))))
                     ((or (logtest flags 4) (and (= protocol +nl-route+) (= 2 (logand type 3))) (= protocol 16))
                      (tell (nl-message 2 0 seq pid (lx-words (cons 32 (cond ((and (= protocol +nl-route+) (= 2 (logand type 3))) (- #x100000000 19)) ((= protocol 16) (- #x100000000 2)) (t 0)))) (subseq b at (+ at 16))))))
               (setq at (+ at (logand (+ long 3) (lognot 3)))))))))
      (:poll t))))
(let ((socket (gethash 41 *lx-calls*)) (bind (gethash 49 *lx-calls*)) (connect (gethash 42 *lx-calls*)))
  (flet ((netlink (lx a) (let ((x (lx-fd lx a))) (and x (eq (lxf-kind x) :sock) (member (lxf-family x) '(15 16)) x))))
    (lx-def 41 (lambda (lx a b c d e f)
      (let ((family (logand a #xFFFFFFFF)))
        (if (and (member family '(15 16)) (android-p lx))                ; 15, the keys of IPsec: none
            (lx-new-fd lx (make-lxfile :path "socket:[1]" :kind :sock :family family :type 2 :dgram t :flags (logior 2 (logand b #x800)) :local (lx-words (cons 32 family) (cons 32 (lx-pid lx)) (cons 32 0))
                                       :link (nl-end (if (= family 16) (logand c #xFFFFFFFF) 15) (lx-pid lx))) (logtest b #x80000))
            (funcall socket lx a b c d e f)))))
    (lx-def 49 (lambda (lx a b c d e f)
      (let ((x (netlink lx a)))
        (if x (let ((v (or (lx-get lx b (min c 12)) (lx-fail -14)))) (when (and (= (length v) 12) (notevery #'zerop (subseq v 4 8))) (setf (lxf-local x) v)) 0) (funcall bind lx a b c d e f)))))
    (lx-def 42 (lambda (lx a b c d e f) (if (netlink lx a) 0 (funcall connect lx a b c d e f))))))
