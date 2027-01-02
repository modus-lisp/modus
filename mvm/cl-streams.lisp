;;;; cl-streams.lisp — Stream type system
;;;; Part of the Modus CL runtime.

(in-package :modus.runtime)

;;; ============================================================
;;; String stream / printer support
;;; ============================================================

;;; ============================================================
;;; Stream type system
;;; ============================================================
;;;
;;; Stream = (cons 7770001 (cons type data))
;;; Types: 1=string-input, 2=string-output, 3=echo, 4=two-way,
;;;        5=broadcast, 6=concatenated, 7=synonym, 8=serial-io
;;;
;;; String-input data:  (cons string (cons position unread-char-or-nil))
;;; String-output data: (cons buffer element-flag), buffer NIL or (VEC . FILL) -- see %SOS-ADD
;;; Echo data:          (cons input-stream output-stream)
;;; Two-way data:       (cons input-stream output-stream)
;;; Broadcast data:     list-of-streams
;;; Concatenated data:  (cons stream-list nil)
;;; Synonym data:       symbol-name-hash
;;; Serial-io data:     nil (for bare-metal serial)

(defun %stream-tag () (%marker :stream))

(defun %make-stream (type data)
  (cons (%marker :stream) (cons type data)))

(defun streamp (obj)
  (if (consp obj)
      (if (eq (car obj) (%marker :stream)) t nil)
      nil))

;;; THE RUNTIME'S OWN STREAMS, and only those.  STREAMP answers T for a Gray stream too once
;;; net/sb-gray-shim.lisp has wrapped it, and a Gray stream is a CLOS instance with no
;;; (TAG TYPE . DATA) under it -- so a predicate that asks STREAMP and then %STREAM-TYPE took
;;; the CAR of an instance: (typep a-gray-stream 'file-stream) signalled "not of type LIST".
;;; The subtype predicates below ask this instead; none of them is ever true of a Gray stream.
;; Asked of every character a reader takes; each is a load or two.
(declaim (inline %native-stream-p %stream-type %stream-data))
(defun %native-stream-p (obj)
  (if (consp obj) (if (eq (car obj) (%marker :stream)) t nil) nil))

(defun %stream-type (s)
  (car (cdr s)))

;;; STRING-OUTPUT BUFFER.  A string-output stream's data is (BUFFER . FLAG): BUFFER
;;; is NIL until something is written, then (VEC FILL DONE . CHUNKS): VEC holds
;;; character CODES -- a 32-bit string on a 64-bit build that makes those (no write
;;; barrier, block copies in and out, half the memory), else a simple-vector --
;;; filled to FILL, CHUNKS the full vectors before it, newest first, holding DONE
;;; codes.  A full VEC joins CHUNKS and a new one twice its size takes over, so
;;; nothing is copied until the string is made (once, %SOS-TAKE-STRING).  It was
;;; a list, one cons per character newest first: 16 bytes of garbage a character,
;;; so FORMAT NIL, PRINC-TO-STRING and every WITH-OUTPUT-TO-STRING paid an
;;; allocation per character (cl-bench STRING-CONCAT: 210 ns a 9-character
;;; WRITE-SEQUENCE, SBCL 28).  Every reader of the buffer goes through these.
(declaim (inline %sos-ref %sos-set %sos-add))
(defun %sos-ref (v i) (if (%prim-string32-p v) (%c32-ref v i) (%word-aref v i)))
(defun %sos-set (v i code) (if (%prim-string32-p v) (%c32-set v i code) (%word-aset v i code)))
(defun %sos-vec (n)
  (if (and (= +fixnum-bits+ 62) (%string32-strings-p)) (%make-string32 n) (make-array n)))
(defun %sos-add (data code)
  "Append the character CODE to string-output DATA."
  (let ((b (car data)))
    (if b
        (let ((r (cdr b)))
          (if (< (car r) (%prim-array-length (car b)))
              (progn (%sos-set (car b) (car r) code)
                     (set-car r (+ (car r) 1)))
              (%sos-add-slow data code)))
        (%sos-add-slow data code))))
(defun %sos-room (data)
  "DATA's buffer with at least one free slot in its VEC."
  (let ((b (car data)))
    (cond ((null b)
           (let ((nb (list* (%sos-vec 32) 0 0 nil)))
             (set-car data nb)
             nb))
          ((< (car (cdr b)) (%prim-array-length (car b))) b)
          (t
           ;; the full VEC joins the chunks; a fresh one twice its size
           (let* ((v (car b)) (r (cdr b)) (n (car r)) (r2 (cdr r)))
             (set-cdr r2 (cons v (cdr r2)))
             (set-car r2 (+ (car r2) n))
             (set-car r 0)
             (set-car b (%sos-vec (* 2 (%prim-array-length v))))
             b)))))
(defun %sos-add-slow (data code)
  (let* ((b (%sos-room data)) (r (cdr b)) (n (car r)))
    (%sos-set (car b) n code)
    (set-car r (+ n 1))))
(defun %sos-count (data)
  "How many characters string-output DATA holds."
  (let ((b (car data))) (if b (+ (car (cdr b)) (car (cdr (cdr b)))) 0)))
(defun %sos-last (data)
  "The code of the last character written to DATA, or NIL."
  (let ((b (car data)))
    (cond ((null b) nil)
          ((> (car (cdr b)) 0) (%sos-ref (car b) (- (car (cdr b)) 1)))
          ((cdr (cdr (cdr b)))                    ; the newest full chunk's last
           (let ((c (car (cdr (cdr (cdr b)))))) (%sos-ref c (- (%prim-array-length c) 1))))
          (t nil))))
(defun %sos-pop-last (data)
  "Drop the last character written to DATA (an echo stream's PEEK-CHAR)."
  (let ((b (car data)))
    (when b
      (let ((r (cdr b)))
        (cond ((> (car r) 0) (set-car r (- (car r) 1)))
              ((cdr (cdr r))
               ;; VEC is empty: the newest chunk becomes VEC again, less its last
               (let* ((r2 (cdr r)) (c (car (cdr r2))) (len (%prim-array-length c)))
                 (set-car b c)
                 (set-car r (- len 1))
                 (set-car r2 (- (car r2) len))
                 (set-cdr r2 (cdr (cdr r2))))))))))
(defun %sos-column (data)
  "Characters written to DATA since its last newline."
  (let ((b (car data)))
    (if (null b)
        0
        (let ((col 0) (v (car b)) (i (- (car (cdr b)) 1)) (chunks (cdr (cdr (cdr b)))))
          (loop
            (cond ((>= i 0)
                   (when (eql (%sos-ref v i) 10) (return col))
                   (setq col (+ col 1))
                   (setq i (- i 1)))
                  ((null chunks) (return col))
                  (t (setq v (car chunks))
                     (setq chunks (cdr chunks))
                     (setq i (- (%prim-array-length v) 1)))))))))
(defun %sos-take-string (data)
  "A fresh string of string-output DATA's characters; DATA is left empty (its
   newest vector kept for the next ones)."
  (let* ((b (car data)) (len (%sos-count data)))
    (if (= len 0)
        (if (eq (cdr data) :nil-element)
            (make-array 0 :element-type nil)
            (%make-string-array 0))
        (let* ((s (%make-string-array len)) (r (cdr b)) (fill (car r)) (chunks (cdr (cdr r))))
          (if (null chunks)
              (%sos-copy-out s 0 (car b) fill)
              (let ((pos 0))
                (dolist (c (reverse chunks))
                  (%sos-copy-out s pos c (%prim-array-length c))
                  (setq pos (+ pos (%prim-array-length c))))
                (%sos-copy-out s pos (car b) fill)
                (set-cdr (cdr r) nil)))
          ;; empty again: the newest (largest) vector is kept
          (set-car r 0)
          (set-car (cdr r) 0)
          s))))
(defun %sos-copy-out (s pos v n)
  "The first N codes of the buffer vector V into the fresh string S from POS."
  (declare (type fixnum pos n))
  (cond ((%prim-string32-p v)
         (if (%prim-string32-p s)
             (%string-bulk-copy s pos v 0 n)
             (dotimes (i n) (setf (char s (+ pos i)) (code-char (%c32-ref v i))))))
        ((%prim-string32-p s)
         (let ((i 0)) (declare (type fixnum i))
           (loop (when (>= i n) (return nil)) (%c32-set s (+ pos i) (%word-aref v i)) (setq i (+ i 1)))))
        ((%prim-base-string-p s)
         (let ((i 0)) (declare (type fixnum i))
           (loop (when (>= i n) (return nil)) (%base-string-set s (+ pos i) (%word-aref v i)) (setq i (+ i 1)))))
        ;; codes into a wide string's words: the same words (one block move where the target has it)
        (t (%bulk-copy s pos v 0 n))))

;; INLINE, as the file stream's slot accessors built on it (cl-fileio.lisp): a
;; stream is a list, and every accessor was a call walking it -- a dozen calls a
;; character written to a file (cl-bench FPRINT).  Honoured by the image build
;; (*AOT-INLINE*); a caller compiled before this definition keeps its call.
(declaim (inline %stream-data))
(defun %stream-data (s)
  (cdr (cdr s)))

(defun input-stream-p (s)
  (if (streamp s)
      (let ((ty (%stream-type s)))
        (cond
          ((= ty 1) t)   ;; string-input
          ((= ty 2) nil) ;; string-output
          ((= ty 3) t)   ;; echo (input+output)
          ((= ty 4) t)   ;; two-way (input+output)
          ((= ty 5) nil) ;; broadcast (output only)
          ((= ty 6) t)   ;; concatenated (input)
          ;; synonym: delegate to the symbol-value target stream.
          ((= ty 7)
           (let ((target (symbol-value (%stream-data s))))
             (if (streamp target) (input-stream-p target) nil)))
          ((= ty 8) t)   ;; serial-io (both)
          ((= ty 9)      ;; file stream: input or io direction
           ;; The direction is stored as 0 / 1 / 2 (in / out / io); this
           ;; compared it with :OUTPUT and so called every file stream an
           ;; input stream (upstream INPUT-STREAM-P.4).
           (let ((d (%fs-dir s)))
             (if (or (eql d 1) (eq d :output)) nil t)))
          (t nil)))
      (%check-stream s)))

(defun output-stream-p (s)
  (if (streamp s)
      (let ((ty (%stream-type s)))
        (cond
          ((= ty 1) nil) ;; string-input
          ((= ty 2) t)   ;; string-output
          ((= ty 3) t)   ;; echo (input+output)
          ((= ty 4) t)   ;; two-way (input+output)
          ((= ty 5) t)   ;; broadcast (output)
          ((= ty 6) nil) ;; concatenated (input only)
          ;; synonym: delegate to the symbol-value target stream.
          ((= ty 7)
           (let ((target (symbol-value (%stream-data s))))
             (if (streamp target) (output-stream-p target) nil)))
          ((= ty 8) t)   ;; serial-io (both)
          ((= ty 9)      ;; file stream: output or io direction
           (let ((d (%fs-dir s)))
             (if (or (eql d 0) (eq d :input)) nil t)))
          (t nil)))
      (%check-stream s)))


(defun stream-element-type (s)
  ;; For file streams (type 9) report the :element-type the stream was
  ;; opened with (CHARACTER vs a byte type like (UNSIGNED-BYTE 8)).  All
  ;; other stream types are character streams.  %fs-element-type lives in
  ;; cl-fileio.lisp and is resolved at runtime via the symbol-function
  ;; table (same as %fs-fd above).
  (if (streamp s)
      (if (= (%stream-type s) 9)
          (let ((et (%fs-element-type s)))
            ;; :ELEMENT-TYPE :DEFAULT opens a character stream
            ;; (STREAM-ELEMENT-TYPE.6)
            (if (and et (not (eq et :default))) et (quote character)))
          (if (and (= (%stream-type s) 2)
                   (eq (cdr (%stream-data s)) :nil-element))
              nil
              (quote character)))
      (progn (%check-stream s) (quote character))))
(defun stream-external-format (s)
  ;; :LATIN-1 for a file stream made so (cl-fileio %FS-EXTERNAL-FORMAT); every
  ;; other stream is UTF-8, which has always been reported as :DEFAULT here.
  (if (and (%native-stream-p s) (= (%stream-type s) 9) (eq (%fs-external-format s) :latin-1))
      :latin-1
      :default))
(defun interactive-stream-p (s) (%check-stream s) nil)


;;; --- Stream subtype predicates ---
;;; Used by typep dispatch (and directly callable from CL code) to
;;; identify particular stream "shapes".  Each is parameterized on the
;;; type-id stored at (cadr stream): 1=string-input, 2=string-output,
;;; 3=echo, 4=two-way, 5=broadcast, 6=concatenated, 7=synonym,
;;; 8=serial-io, 9=file.

(defun string-stream-p (s)
  "Return t if S is a string stream (input or output)."
  (if (%native-stream-p s)
      (let ((ty (%stream-type s)))
        (if (= ty 1) t (if (= ty 2) t nil)))
      nil))

(defun broadcast-stream-p (s)
  "Return t if S is a broadcast stream."
  (if (%native-stream-p s)
      (if (= (%stream-type s) 5) t nil)
      nil))

(defun concatenated-stream-p (s)
  "Return t if S is a concatenated stream."
  (if (%native-stream-p s)
      (if (= (%stream-type s) 6) t nil)
      nil))

(defun echo-stream-p (s)
  "Return t if S is an echo stream."
  (if (%native-stream-p s)
      (if (= (%stream-type s) 3) t nil)
      nil))

(defun synonym-stream-p (s)
  "Return t if S is a synonym stream."
  (if (%native-stream-p s)
      (if (= (%stream-type s) 7) t nil)
      nil))

(defun two-way-stream-p (s)
  "Return t if S is a two-way stream."
  (if (%native-stream-p s)
      (if (= (%stream-type s) 4) t nil)
      nil))

;;; --- Standard stream variables ---
;;; These are defvar'd as nil above (before stream system exists).
;;; %init-streams creates actual stream objects and sets them.

(defvar *error-output* nil)
(defvar *debug-io* nil)
(defvar *query-io* nil)
(defvar *trace-output* nil)

(defun %init-streams ()
  "Initialize standard stream variables to serial-io stream objects."
  (let ((serial-in (%make-stream 8 nil))
        (serial-out (%make-stream 8 nil)))
    (setq *standard-input* serial-in)
    (setq *standard-output* serial-out)
    (setq *terminal-io* (%make-stream 4 (cons serial-in serial-out)))
    ;; WS5 #203 gap 1: *ERROR-OUTPUT* is a REAL fd-2 stream, not the stdout
    ;; stream object.  It used to be `serial-out' itself, so everything CLHS
    ;; routes to *error-output* — WARN, the compiler's implicit-global
    ;; diagnostics, a program's own (format *error-output* ...) — landed on fd
    ;; 1, interleaved into the program's real output.  SBCL sends all of it to
    ;; fd 2, and the differential table flagged the divergence.
    ;;
    ;; A type-9 file stream is the right vehicle: %fs-write-char issues ONE
    ;; write(2) per char with no buffering, so diagnostics still appear
    ;; immediately and cannot be lost by an exit that skips a flush.  It reads
    ;; *io-buf-addr*, which kernel-main sets AFTER this init — harmless, since
    ;; nothing writes to stderr during stream initialisation itself.
    (setq *error-output* (%make-file-stream-full 2 1))
    (setq *debug-io* (%make-stream 4 (cons serial-in serial-out)))
    (setq *query-io* (%make-stream 4 (cons serial-in serial-out)))
    (setq *trace-output* serial-out)))

;;; --- Stream constructors ---

(defun make-string-output-stream (&rest args)
  "Create a string-output stream.  Per CLHS, accepts &key element-type;
   we ignore the actual value (all stream output is character-based).
   Validate the kwarg shape — odd-length / unknown keys (without
   :allow-other-keys T) signal program-error per CLHS 3.4.1.4."
  (let ((allow-other nil))
    (let ((scan args))
      (loop (when (or (null scan) (null (cdr scan))) (return))
        (when (and (eq (car scan) :allow-other-keys) (cadr scan))
          (setq allow-other t))
        (setq scan (cddr scan))))
    (let ((vp args))
      (loop
        (when (null vp) (return))
        (when (null (cdr vp)) (%signal-program-error) (return))
        (let ((k (car vp)))
          (unless (or (eq k :element-type)
                      (eq k :allow-other-keys)
                      allow-other)
            (%signal-program-error)
            (return)))
        (setq vp (cddr vp)))))
  ;; :ELEMENT-TYPE NIL is remembered in the (otherwise unused) cdr of the
  ;; data cell: GET-OUTPUT-STREAM-STRING then returns a (VECTOR NIL)
  ;; (MAKE-STRING-OUTPUT-STREAM.12).  Every other element type is CHARACTER.
  (let ((et-nil nil) (vp args))
    (loop
      (when (or (null vp) (null (cdr vp))) (return))
      (when (eq (car vp) :element-type)
        (setq et-nil (null (cadr vp)))
        (return))
      (setq vp (cddr vp)))
    (%make-stream 2 (cons nil (if et-nil :nil-element nil)))))

(defun get-output-stream-string (stream)
  (let ((data (if (streamp stream) (%stream-data stream) stream)))
    (when (or (null (car data)) (not (fixnump (car (car data)))))
      (return-from get-output-stream-string (%sos-take-string data)))
    ;; A LEGACY char-list (a bare cons WRITE-CHAR-TO-STREAM pushed onto, not a
    ;; stream): the codes are newest first: fill the string from its end
    ;; rather than NREVERSE the list and walk it again.
    (let ((chars (car data)))
      (set-car data nil)
      (let ((len (list-length chars)))
        (if (null chars)
            (if (eq (cdr data) :nil-element)
                (make-array 0 :element-type nil)
                (%make-string-array 0))
          (let ((s (%make-string-array len))
                (cur chars)
                (i (- len 1)))
            ;; The codes into the fresh plain string's words (ASET dispatched
            ;; on the array type per character).
            ;; a narrow-strings build makes 32-bit (#x15) strings: a u32 a code
            (cond ((%prim-string32-p s)
                   (loop
                     (when (null cur) (return s))
                     (%c32-set s i (car cur))
                     (setq cur (cdr cur))
                     (setq i (- i 1))))
                  ;; a narrow string (*BASE-STRINGS-ONLY*): a checked byte store
                  ((%prim-base-string-p s)
                   (loop
                     (when (null cur) (return s))
                     (%base-string-set s i (car cur))
                     (setq cur (cdr cur))
                     (setq i (- i 1))))
                  (t
                   (loop
                     (when (null cur) (return s))
                     (%word-aset s i (car cur))
                     (setq cur (cdr cur))
                     (setq i (- i 1)))))))))))

(defun %sis-normalize-string (str)
  "Coerce STR (which may be a fill-pointer / displaced / adjustable MDA
   string) into a fresh SIMPLE string of its logical length.  The
   string-input read path uses %prim-aref for speed, which only works on a
   real string object.  Simple strings pass through unchanged."
  ;; (Not SIMPLE-STRING-P: it answers T for these.  An ordinary string
  ;; is subtag #x31; the fill-pointer/adjustable/displaced one is the
  ;; #x34 MDA header.)
  (if (and (stringp str) (not (consp str))
           ;; the simple ones: wide (#x31), narrow (#x13), 32-bit (#x15)
           (not (= (obj-subtag str) #x31)) (not (= (obj-subtag str) #x13))
           (not (= (obj-subtag str) #x15)))
      ;; Any OTHER non-simple string (the MDA representation that
      ;; fill-pointer / adjustable / displaced MAKE-ARRAY now builds)
      ;; went through untouched and %PRIM-AREF read its header as
      ;; characters: every READ-FROM-STRING of one was a READER-ERROR.
      ;; Copy it through the public accessors.
      (let* ((n (length str))
             (s (%make-string-array n))
             (i 0))
        (loop
          (when (>= i n) (return s))
          (%prim-aset s i (char-code (char str i)))
          (setq i (+ i 1))))
      str))

(defun make-string-input-stream (str &rest args)
  ;; CLHS: (make-string-input-stream string &optional start end).
  ;; A 4th positional argument is a program-error.
  (when (cddr args) (%signal-program-error))
  (let ((str (%sis-normalize-string str)))
    (let ((start (if args (car args) 0))
          (end (if (cdr args) (cadr args) nil)))
      (let ((actual-str (if (or (> start 0) end)
                            (%substring str start (if end end (length str)))
                            str)))
        (%make-stream 1 (cons actual-str (cons 0 nil)))))))

(defun %string-input-stream-pos (stream)
  "Return the current read position of a string-input stream.  Used by
   WITH-INPUT-FROM-STRING's :index option (CLHS) to setf the user's
   place to the final position when the body returns normally."
  (if (streamp stream)
      (let ((data (%stream-data stream)))
        ;; data = (cons actual-str (cons pos nil)) — pos is cadr.
        (car (cdr data)))
      0))

(defun %check-stream (x)
  "NIL, or a TYPE-ERROR when X is not a stream (the stream functions'
   argument check, CLHS INPUT-STREAM-P &c.)."
  (if (streamp x) nil (error 'type-error :datum x :expected-type 'stream)))

(defun %check-input-stream (x)
  (unless (and (streamp x) (input-stream-p x))
    (error 'type-error :datum x :expected-type '(and stream (satisfies input-stream-p)))))

(defun %check-output-stream (x)
  (unless (and (streamp x) (output-stream-p x))
    (error 'type-error :datum x :expected-type '(and stream (satisfies output-stream-p)))))

(defun %check-stream-designator (x)
  "An output/input stream designator: a stream, T or NIL (CLHS 21.1.1.1)."
  (unless (or (null x) (eq x t) (streamp x))
    (error 'type-error :datum x :expected-type '(or stream boolean))))

(defun make-echo-stream (in out)
  (%check-input-stream in)
  (%check-output-stream out)
  (%make-stream 3 (cons in out)))

(defun make-two-way-stream (in out)
  (%check-input-stream in)
  (%check-output-stream out)
  (%make-stream 4 (cons in out)))

(defun make-broadcast-stream (&rest streams)
  (dolist (s streams) (%check-output-stream s))
  (%make-stream 5 streams))

(defun make-concatenated-stream (&rest streams)
  (dolist (s streams) (%check-input-stream s))
  (%make-stream 6 (cons streams nil)))

(defun make-synonym-stream (sym)
  (unless (symbolp sym) (error 'type-error :datum sym :expected-type 'symbol))
  (%make-stream 7 sym))


;;; ============================================================
;;; CL Constants
;;; ============================================================
(defvar *terminal-io* nil)

(defvar *standard-input* nil)

(defvar *standard-output* nil)

;;; FORCE-OUTPUT — check for too many args (accepts 0 or 1)
(defun force-output (&rest args)
  (when args (%check-stream-designator (car args)))
  (if (cdr args)
      (%program-error "force-output requires 0 or 1 arguments")
      (progn (%flush-output-arg (car args)) nil)))

;;; FINISH-OUTPUT — check for too many args
(defun finish-output (&rest args)
  (when args (%check-stream-designator (car args)))
  (if (cdr args)
      (%program-error "finish-output requires 0 or 1 arguments")
      (progn (%flush-output-arg (car args)) nil)))

;;; READ-CHAR — strict at most 4 args
(defun read-char (&optional stream (eof-error-p t) eof-value recursive-p &rest more)
  "CLHS READ-CHAR.  A stream goes to %RD-CHAR, whose fast paths take a file
   stream's buffered ASCII byte and a string-input stream's next character in
   one call -- the reader's own route.  Through %RESOLVE-INPUT-STREAM and
   %READ-CHAR-FROM-STREAM, after consing its arguments into a &REST list, a
   character cost five calls, each re-walking the stream's state list: 10% of
   the time cortez spends reading TI Explorer's sources, whose own reader
   macros call READ-CHAR.  The stream is resolved first when it is a
   designator (NIL, T); what resolves to no stream object goes the old way."
  (declare (ignore recursive-p))
  (when more (%program-error "read-char requires at most 4 arguments"))
  (when (%native-stream-p stream)
    (return-from read-char (%rd-char stream eof-error-p eof-value)))
  (let ((s (if (and stream (not (eq stream t)) (streamp stream))
               stream
               (%resolve-input-stream stream))))
    (if (and s (not (eq s t)) (streamp s))
        (%rd-char s eof-error-p eof-value)
        (%read-char-from-stream s eof-error-p eof-value))))
