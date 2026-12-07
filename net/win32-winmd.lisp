;;;; net/win32-winmd.lisp -- reading Windows' WinRT metadata (.winmd): every interface's IID and
;;;; methods in vtable order, every runtime class's interfaces, statics and factories.
;;;;
;;;; What objc_getClass and method signatures are to the macOS bridge, this is to the Windows one:
;;;; C:\Windows\System32\WinMetadata\*.winmd describes the whole Windows Runtime -- XAML's controls,
;;;; the shell, devices -- in ECMA-335 metadata (the tables .NET assemblies carry).  With it a call
;;;; can be made by name: "Windows.UI.Xaml.Controls.IButtonBase" "add_Click" resolves to slot 14,
;;;; one RoutedEventHandler in, an EventRegistrationToken out.  Plain Common Lisp: it reads the
;;;; files' bytes and nothing of Windows, so it also loads in SBCL (to test it on another machine).
;;;;
;;;;   (winmd-type NAME)             the type "Namespace.Name" (a WINMD-TYPE), from the metadata file
;;;;                                 Windows would use (WINMD-FILE-FOR), or NIL
;;;;   (winmd-type-kind TYPE)        :interface :class :struct :enum :delegate
;;;;   (winmd-guid TYPE)             an interface's or delegate's IID, "8-4-4-4-12"
;;;;   (winmd-methods TYPE)          its methods in vtable order: WINMD-METHODs (name, slot from 6,
;;;;                                 the parameters' types and directions, the result type)
;;;;   (winmd-method TYPE NAME)      one of them by name (the first, for an overloaded name)
;;;;   (winmd-interfaces TYPE)       a class's interfaces: (NAME . DEFAULT-P), NAME as written --
;;;;                                 "Windows.Foundation.Collections.IVector`1<...>" for an instance
;;;;   (winmd-statics TYPE)          the names of a class's statics interfaces
;;;;   (winmd-factories TYPE)        (NAME . :activatable|:composable) for its factory interfaces;
;;;;                                 (NIL . :activatable) means a default constructor (RoActivateInstance)
;;;;   (winmd-enum-value TYPE NAME)  an enum member's value
;;;;   (winmd-struct-fields TYPE)    a struct's fields: (NAME . TYPE-SPEC), in order
;;;;
;;;; A type spec is a keyword for the primitives (:bool :char16 :i8 :u8 :i16 :u16 :i32 :u32 :i64
;;;; :u64 :f32 :f64 :string :object :guid), (:ref "N.Name") for a named type, (:array SPEC) for an
;;;; array, (:inst "N.Name`k" SPEC...) for a generic instance, (:var I) for a type parameter.
;;;;
;;;; *WINMD-DIRECTORY* is where the files are (WinMetadata, by default); WINMD-OPEN reads one file.

(in-package "MODUS-INT")

(defvar *winmd-directory* "C:/Windows/System32/WinMetadata/")
(defvar *winmd-files* nil "(PATH . WINMD) for every file read")

;;; ---- the file ---------------------------------------------------------------------------------

(defstruct (winmd (:constructor %make-winmd))
  bytes            ; the whole file
  strings blob guid-heap ; heap offsets
  str4 guid4 blob4  ; heap index widths are 4 (else 2)
  rows              ; vector of 64 row counts
  table-at          ; vector of 64 table offsets
  row-size          ; vector of 64 row sizes
  cols              ; vector of 64: each a vector of (OFFSET . WIDTH) per column
  types             ; hash "Namespace.Name" -> TypeDef row
  attrs)            ; hash (TABLE . ROW) -> its custom attributes, made when first asked

(defun %u8 (b i) (aref b i))
(defun %u16 (b i) (+ (aref b i) (ash (aref b (+ i 1)) 8)))
(defun %u32 (b i) (+ (%u16 b i) (ash (%u16 b (+ i 2)) 16)))

(defun %winmd-read-octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8) :if-does-not-exist nil)
    (when s
      (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8))))
        (read-sequence b s)
        b))))

(defun %pe-file-offset (b rva)
  "The file offset of RVA in the PE image B."
  (let* ((pe (%u32 b #x3C)) (nsec (%u16 b (+ pe 6))) (optsize (%u16 b (+ pe 20)))
         (sec (+ pe 24 optsize)))
    (dotimes (i nsec (error "winmd: RVA ~x is in no section" rva))
      (let* ((s (+ sec (* 40 i))) (va (%u32 b (+ s 12))) (vsize (%u32 b (+ s 8)))
             (raw (%u32 b (+ s 20))))
        (when (and (<= va rva) (< rva (+ va (max vsize (%u32 b (+ s 16))))))
          (return (+ raw (- rva va))))))))

;; The tables' columns.  A column is a width keyword, or (:idx TABLE), or (:coded NAME).
(defparameter *winmd-coded*
  ;; name -> (tag-bits . tables), NIL for an unused tag
  '((:type-def-or-ref 2 2 1 27) (:has-constant 2 4 8 23)
    (:has-custom-attribute 5 6 4 1 2 8 9 10 0 14 23 20 17 26 27 32 35 38 39 40 42 44 43)
    (:has-field-marshal 1 4 8) (:has-decl-security 2 2 6 32) (:member-ref-parent 3 2 1 26 6 27)
    (:has-semantics 1 20 23) (:method-def-or-ref 1 6 10) (:member-forwarded 1 4 6)
    (:implementation 2 38 35 39) (:custom-attribute-type 3 nil nil 6 10 nil)
    (:resolution-scope 2 0 26 35 1) (:type-or-method-def 1 2 6)))

(defparameter *winmd-schema*
  '((0 :u16 :str :guid :guid :guid)                              ; Module
    (1 (:coded :resolution-scope) :str :str)                      ; TypeRef
    (2 :u32 :str :str (:coded :type-def-or-ref) (:idx 4) (:idx 6)); TypeDef
    (3 (:idx 4)) (4 :u16 :str :blob) (5 (:idx 6))                 ; FieldPtr Field MethodPtr
    (6 :u32 :u16 :u16 :str :blob (:idx 8)) (7 (:idx 8))           ; MethodDef ParamPtr
    (8 :u16 :u16 :str)                                            ; Param
    (9 (:idx 2) (:coded :type-def-or-ref))                        ; InterfaceImpl
    (10 (:coded :member-ref-parent) :str :blob)                   ; MemberRef
    (11 :u16 (:coded :has-constant) :blob)                        ; Constant
    (12 (:coded :has-custom-attribute) (:coded :custom-attribute-type) :blob)
    (13 (:coded :has-field-marshal) :blob) (14 :u16 (:coded :has-decl-security) :blob)
    (15 :u16 :u32 (:idx 2)) (16 :u32 (:idx 4)) (17 :blob)
    (18 (:idx 2) (:idx 20)) (19 (:idx 20)) (20 :u16 :str (:coded :type-def-or-ref))
    (21 (:idx 2) (:idx 23)) (22 (:idx 23)) (23 :u16 :str :blob)
    (24 :u16 (:idx 6) (:coded :has-semantics))
    (25 (:idx 2) (:coded :method-def-or-ref) (:coded :method-def-or-ref))
    (26 :str) (27 :blob) (28 :u16 (:coded :member-forwarded) :str (:idx 26)) (29 :u32 (:idx 4))
    (30 :u32 :u32) (31 :u32) (32 :u32 :u16 :u16 :u16 :u16 :u32 :blob :str :str)
    (33 :u32) (34 :u32 :u32 :u32) (35 :u16 :u16 :u16 :u16 :u32 :blob :str :str :blob)
    (36 :u32 (:idx 35)) (37 :u32 :u32 :u32 (:idx 35)) (38 :u32 :str :blob)
    (39 :u32 :u32 :str :str (:coded :implementation)) (40 :u32 :u32 :str (:coded :implementation))
    (41 (:idx 2) (:idx 2)) (42 :u16 :u16 (:coded :type-or-method-def) :str)
    (43 (:coded :method-def-or-ref) :blob) (44 (:idx 42) (:coded :type-def-or-ref))))

(defun %winmd-col-width (m col)
  (let ((rows (winmd-rows m)))
    (cond ((eq col :u16) 2) ((eq col :u32) 4)
          ((eq col :str) (if (winmd-str4 m) 4 2))
          ((eq col :guid) (if (winmd-guid4 m) 4 2))
          ((eq col :blob) (if (winmd-blob4 m) 4 2))
          ((eq (first col) :idx) (if (> (aref rows (second col)) #xFFFF) 4 2))
          (t (let* ((c (cdr (assoc (second col) *winmd-coded*)))
                    (bits (first c))
                    (most (reduce #'max (mapcar (lambda (tb) (if tb (aref rows tb) 0)) (rest c)))))
               (if (< most (ash 1 (- 16 bits))) 2 4))))))

(defun %col (m table row col)
  "Column COL of ROW (from 1) of TABLE."
  (let* ((c (aref (aref (winmd-cols m) table) col))
         (at (+ (aref (winmd-table-at m) table) (* (- row 1) (aref (winmd-row-size m) table)) (car c))))
    (if (= (cdr c) 2) (%u16 (winmd-bytes m) at) (%u32 (winmd-bytes m) at))))

(defun %coded (m kind v)
  "The coded index V of KIND: (TABLE . ROW)."
  (declare (ignore m))
  (let* ((c (cdr (assoc kind *winmd-coded*))) (bits (first c)))
    (cons (nth (logand v (- (ash 1 bits) 1)) (rest c)) (ash v (- bits)))))

(defun %str (m i)
  (let ((b (winmd-bytes m)) (at (+ (winmd-strings m) i)))
    (let ((end (position 0 b :start at)))
      ;; UTF-8; the names here are ASCII
      (map 'string #'code-char (subseq b at end)))))

(defun %winmd-full-name (m ns name)
  (let ((n (%str m ns)))
    (if (string= n "") (%str m name) (concatenate 'string n "." (%str m name)))))

(defun %typeref-name (m table row)
  "The name of the TypeDef or TypeRef (TABLE ROW)."
  (if (= table 2)
      (%winmd-full-name m (%col m 2 row 2) (%col m 2 row 1))
      (%winmd-full-name m (%col m 1 row 2) (%col m 1 row 1))))

(defun %blob (m i)
  "Blob I: (START . LENGTH) in the file's bytes."
  (let* ((b (winmd-bytes m)) (at (+ (winmd-blob m) i)) (x (%u8 b at)))
    (cond ((< x #x80) (cons (+ at 1) x))
          ((< x #xC0) (cons (+ at 2) (+ (ash (logand x #x3F) 8) (%u8 b (+ at 1)))))
          (t (cons (+ at 4) (+ (ash (logand x #x1F) 24) (ash (%u8 b (+ at 1)) 16)
                               (ash (%u8 b (+ at 2)) 8) (%u8 b (+ at 3))))))))

;;; ---- signatures -------------------------------------------------------------------------------

(defun %sig-uint (b at)
  "A compressed unsigned integer at AT: (VALUE . NEXT)."
  (let ((x (%u8 b at)))
    (cond ((< x #x80) (cons x (+ at 1)))
          ((< x #xC0) (cons (+ (ash (logand x #x3F) 8) (%u8 b (+ at 1))) (+ at 2)))
          (t (cons (+ (ash (logand x #x1F) 24) (ash (%u8 b (+ at 1)) 16)
                      (ash (%u8 b (+ at 2)) 8) (%u8 b (+ at 3)))
                   (+ at 4))))))

(defun %sig-type (m at)
  "The type at AT in a signature: (SPEC . NEXT); a by-reference type is (:byref SPEC)."
  (let* ((b (winmd-bytes m)) (e (%u8 b at)) (next (+ at 1)))
    (flet ((named ()
             (let* ((v (%sig-uint b next)) (c (%coded m :type-def-or-ref (car v))))
               (setq next (cdr v))
               (let ((n (%typeref-name m (car c) (cdr c))))
                 (if (string= n "System.Guid") :guid (list :ref n))))))
      (let ((spec
              (case e
                (#x01 :void) (#x02 :bool) (#x03 :char16) (#x04 :i8) (#x05 :u8) (#x06 :i16)
                (#x07 :u16) (#x08 :i32) (#x09 :u32) (#x0A :i64) (#x0B :u64) (#x0C :f32)
                (#x0D :f64) (#x0E :string) (#x1C :object) (#x18 :isize) (#x19 :usize)
                ((#x11 #x12) (named))
                (#x10 (let ((r (%sig-type m next))) (setq next (cdr r)) (list :byref (car r))))
                (#x1D (let ((r (%sig-type m next))) (setq next (cdr r)) (list :array (car r))))
                (#x13 (let ((v (%sig-uint b next))) (setq next (cdr v)) (list :var (car v))))
                ((#x1F #x20)            ; a modifier (IsConst, IsImplicitlyByRef): skip it
                 (let ((v (%sig-uint b next)))
                   (let ((r (%sig-type m (cdr v)))) (setq next (cdr r)) (car r))))
                (#x15 (let* ((g (%sig-type m next)) (n (%sig-uint b (cdr g))) (args nil))
                        (setq next (cdr n))
                        (dotimes (i (car n))
                          (let ((r (%sig-type m next))) (push (car r) args) (setq next (cdr r))))
                        (list* :inst (second (car g)) (nreverse args))))
                (t (error "winmd: signature element ~x" e)))))
        (cons spec next)))))

(defun winmd-open (path)
  "The metadata in the .winmd file PATH (a WINMD), or NIL if there is no such file."
  (let ((b (%winmd-read-octets path)))
    (when b
      (let* ((pe (%u32 b #x3C))
             (opt (+ pe 24))
             (dirs (+ opt (if (= (%u16 b opt) #x20B) 112 96)))
             (cli (%pe-file-offset b (%u32 b (+ dirs (* 8 14)))))
             (root (%pe-file-offset b (%u32 b (+ cli 8))))
             (vlen (%u32 b (+ root 12)))
             (nstreams (%u16 b (+ root 16 vlen 2)))
             (p (+ root 16 vlen 4))
             (m (%make-winmd :bytes b :rows (make-array 64 :initial-element 0)
                             :table-at (make-array 64 :initial-element 0)
                             :row-size (make-array 64 :initial-element 0)
                             :cols (make-array 64 :initial-element nil)
                             :types (make-hash-table :test 'equal)))
             (tables 0))
        (unless (= (%u32 b root) #x424A5342) (error "winmd: ~a has no metadata" path))
        (dotimes (i nstreams)
          (let* ((off (+ root (%u32 b p))) (q (+ p 8))
                 (name (with-output-to-string (o)
                         (loop until (= (%u8 b q) 0) do (write-char (code-char (%u8 b q)) o) (incf q)))))
            (cond ((or (string= name "#~") (string= name "#-")) (setq tables off))
                  ((string= name "#Strings") (setf (winmd-strings m) off))
                  ((string= name "#Blob") (setf (winmd-blob m) off))
                  ((string= name "#GUID") (setf (winmd-guid-heap m) off)))
            (setq p (+ p 8 (* 4 (ceiling (+ (- q (+ p 8)) 1) 4))))))
        (let* ((heaps (%u8 b (+ tables 6)))
               (valid-lo (%u32 b (+ tables 8))) (valid-hi (%u32 b (+ tables 12)))
               (q (+ tables 24)))
          (setf (winmd-str4 m) (logbitp 0 heaps) (winmd-guid4 m) (logbitp 1 heaps)
                (winmd-blob4 m) (logbitp 2 heaps))
          (dotimes (tb 64)
            (when (if (< tb 32) (logbitp tb valid-lo) (logbitp (- tb 32) valid-hi))
              (setf (aref (winmd-rows m) tb) (%u32 b q))
              (incf q 4)))
          ;; row layouts, then where each table starts
          (dolist (entry *winmd-schema*)
            (let ((at 0) (cols nil))
              (dolist (col (rest entry))
                (let ((w (%winmd-col-width m col)))
                  (push (cons at w) cols)
                  (incf at w)))
              (setf (aref (winmd-cols m) (first entry)) (coerce (nreverse cols) 'vector)
                    (aref (winmd-row-size m) (first entry)) at)))
          (dotimes (tb 64)
            (setf (aref (winmd-table-at m) tb) q)
            (incf q (* (aref (winmd-rows m) tb) (aref (winmd-row-size m) tb)))))
        ;; the type names
        (loop for r from 1 to (aref (winmd-rows m) 2)
              do (setf (gethash (%winmd-full-name m (%col m 2 r 2) (%col m 2 r 1)) (winmd-types m)) r))
        m))))

;;; ---- finding a type, in the right file -----------------------------------------------------

(defstruct (winmd-type (:constructor %make-winmd-type (md row name)))
  md row name)

(defun winmd-file-for (name)
  "The files Windows looks in for the type NAME, most specific first: for A.B.C.D, A.B.C.winmd,
   A.B.winmd, A.winmd."
  (let ((parts nil) (start 0))
    (loop for p = (position #\. name :start start)
          while p do (push (subseq name 0 p) parts) (setq start (1+ p)))
    (mapcar (lambda (ns) (concatenate 'string *winmd-directory* ns ".winmd")) parts)))

(defun %winmd-file (path)
  (let ((hit (assoc path *winmd-files* :test #'string=)))
    (if hit (cdr hit)
        (let ((m (ignore-errors (winmd-open path))))
          (push (cons path m) *winmd-files*)
          m))))

(defun winmd-type (name)
  "The type NAME (\"Windows.UI.Xaml.Controls.Button\"), or NIL."
  (let ((name (let ((lt (position #\< name))) (if lt (subseq name 0 lt) name))))
    (dolist (path (winmd-file-for name) nil)
      (let ((m (%winmd-file path)))
        (when m
          (let ((r (gethash name (winmd-types m))))
            (when r (return (%make-winmd-type m r name)))))))))

(defun winmd-type-kind (type)
  (let* ((m (winmd-type-md type)) (r (winmd-type-row type))
         (flags (%col m 2 r 0)) (ext (%coded m :type-def-or-ref (%col m 2 r 3))))
    (cond ((logbitp 5 flags) :interface)
          ((= (cdr ext) 0) :class)
          (t (let ((base (%typeref-name m (car ext) (cdr ext))))
               (cond ((string= base "System.Enum") :enum)
                     ((string= base "System.ValueType") :struct)
                     ((string= base "System.MulticastDelegate") :delegate)
                     (t :class)))))))

(defun %range (m table row first-col list-table)
  "The rows of LIST-TABLE that ROW of TABLE owns (its column FIRST-COL to the next row's)."
  (let ((start (%col m table row first-col))
        (end (if (< row (aref (winmd-rows m) table))
                 (%col m table (+ row 1) first-col)
                 (+ 1 (aref (winmd-rows m) list-table)))))
    (loop for i from start below end collect i)))

;;; ---- custom attributes ----------------------------------------------------------------------

(defun %attributes (m table row)
  "The custom attributes on (TABLE ROW): (NAME BLOB-START BLOB-LENGTH FIRST-ARG-SPEC), FIRST-ARG-SPEC
   the type of the attribute constructor's first parameter (NIL if none)."
  (unless (winmd-attrs m)
    (let ((h (make-hash-table :test 'equal)))
      (loop for i from (aref (winmd-rows m) 12) downto 1
            do (let ((parent (%coded m :has-custom-attribute (%col m 12 i 0))))
                 (push i (gethash (cons (car parent) (cdr parent)) h))))
      (setf (winmd-attrs m) h)))
  (mapcar (lambda (i)
            (let* ((ctor (%coded m :custom-attribute-type (%col m 12 i 1)))
                   (b (winmd-bytes m))
                   (name "?") (arg nil))
              (when (= (car ctor) 10)
                (let ((p (%coded m :member-ref-parent (%col m 10 (cdr ctor) 0)))
                      (sig (car (%blob m (%col m 10 (cdr ctor) 2)))))
                  (setq name (%typeref-name m (car p) (cdr p)))
                  (let* ((n (%sig-uint b (+ sig 1))) (ret (%sig-type m (cdr n))))
                    (when (> (car n) 0) (setq arg (car (%sig-type m (cdr ret))))))))
              (let ((blob (%blob m (%col m 12 i 2))))
                (list name (car blob) (cdr blob) arg))))
          (gethash (cons table row) (winmd-attrs m))))

(defun %attr-string (b at)
  "A SerString at AT: (TEXT . NEXT), TEXT NIL for a null string."
  (let ((x (%u8 b at)))
    (if (= x #xFF) (cons nil (+ at 1))
        (multiple-value-bind (len skip)
            (cond ((< x #x80) (values x 1))
                  ((< x #xC0) (values (+ (ash (logand x #x3F) 8) (%u8 b (+ at 1))) 2))
                  (t (values (+ (ash (logand x #x1F) 24) (ash (%u8 b (+ at 1)) 16)
                                (ash (%u8 b (+ at 2)) 8) (%u8 b (+ at 3))) 4)))
          (cons (map 'string #'code-char (subseq b (+ at skip) (+ at skip len)))
                (+ at skip len))))))

(defun %hex (v digits)
  (let ((s (make-string digits)))
    (dotimes (i digits s)
      (setf (char s (- digits 1 i)) (char "0123456789abcdef" (ldb (byte 4 (* 4 i)) v))))))

(defun winmd-guid (type)
  "The IID of the interface or delegate TYPE, \"xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx\"."
  (let* ((m (winmd-type-md type)) (b (winmd-bytes m))
         (a (find "Windows.Foundation.Metadata.GuidAttribute"
                  (%attributes m 2 (winmd-type-row type)) :key #'first :test #'string=)))
    (when a
      (let ((at (+ (second a) 2)))
        (format nil "~a-~a-~a-~a-~a" (%hex (%u32 b at) 8) (%hex (%u16 b (+ at 4)) 4)
                (%hex (%u16 b (+ at 6)) 4)
                (%hex (+ (ash (%u8 b (+ at 8)) 8) (%u8 b (+ at 9))) 4)
                (apply #'concatenate 'string
                       (loop for k from 10 below 16 collect (%hex (%u8 b (+ at k)) 2))))))))

(defstruct (winmd-method (:constructor %make-winmd-method (name slot params result)))
  name    ; "add_Click"
  slot    ; its place in the vtable (IInspectable's six come first)
  params  ; (NAME DIRECTION SPEC): DIRECTION :in or :out (%PARAM-ENTRY: arrays)
  result) ; the spec of what it returns (:void for none); in the ABI, the last :out parameter (an array: the
          ; last two, its length and its address, as a :receive parameter's)

(defun %param-entry (name out spec)
  "A parameter's (NAME DIRECTION SPEC).  Arrays take WinRT's three forms: an input array (:array X) is passed in
   (its length, then its address); an output array the caller makes, (:fill X), is an input here -- how many it
   holds -- and comes back filled; an array by reference, (:receive X), is made by the callee and comes back."
  (let ((byref (and (consp spec) (eq (first spec) :byref))))
    (when byref (setq spec (second spec)))
    (cond ((not (and (consp spec) (eq (first spec) :array))) (list name (if out :out :in) spec))
          (byref (list name :out (list :receive (second spec))))
          (out (list name :in (list :fill (second spec))))
          (t (list name :in spec)))))

(defun %method-def (m row slot)
  (let* ((b (winmd-bytes m)) (blob (%blob m (%col m 6 row 4)))
         (at (+ (car blob) 1))
         (n (%sig-uint b at)) (ret (%sig-type m (cdr n))) (next (cdr ret))
         (types nil) (params nil))
    (dotimes (i (car n))
      (let ((r (%sig-type m next))) (push (car r) types) (setq next (cdr r))))
    (setq types (nreverse types))
    ;; Param rows: sequence 0 is the result's, if present
    (let ((rows (%range m 6 row 5 8)))
      (dolist (p rows)
        (let ((seq (%col m 8 p 1)))
          (when (> seq 0)
            (let ((spec (nth (- seq 1) types)) (flags (%col m 8 p 0)))
              (push (%param-entry (%str m (%col m 8 p 2)) (logbitp 1 flags) spec) params))))))
    (%make-winmd-method (%str m (%col m 6 row 3)) slot (nreverse params) (car ret))))

(defun winmd-methods (type)
  "TYPE's methods, in vtable order (an interface's from slot 6; a delegate's Invoke at slot 3)."
  (let* ((m (winmd-type-md type)) (r (winmd-type-row type))
         (rows (%range m 2 r 5 6))
         (delegate (eq (winmd-type-kind type) :delegate))
         (slot (if delegate 3 6)) (out nil))
    (dolist (row rows (nreverse out))
      (let ((name (%str m (%col m 6 row 3))))
        (unless (and delegate (string/= name "Invoke"))
          (push (%method-def m row slot) out)
          (incf slot))))))

(defun winmd-method (type name)
  (find name (winmd-methods type) :key #'winmd-method-name :test #'string=))

;;; ---- classes ---------------------------------------------------------------------------------

(defun %spec-name (spec)
  "A type spec as written: N.Name, or N.Name`k<A,B>."
  (cond ((keywordp spec) (string-downcase (symbol-name spec)))
        ((eq (first spec) :ref) (second spec))
        ((eq (first spec) :inst)
         (format nil "~a<~{~a~^, ~}>" (second spec) (mapcar #'%spec-name (cddr spec))))
        (t (format nil "~s" spec))))

(defun winmd-interfaces (type)
  "The interfaces TYPE (a class) implements: (NAME . DEFAULT-P)."
  (let* ((m (winmd-type-md type)) (r (winmd-type-row type)) (out nil))
    (loop for i from 1 to (aref (winmd-rows m) 9)
          do (when (= (%col m 9 i 0) r)
               (let* ((c (%coded m :type-def-or-ref (%col m 9 i 1)))
                      (name (if (= (car c) 27)
                                (%spec-name (car (%sig-type m (car (%blob m (%col m 27 (cdr c) 0))))))
                                (%typeref-name m (car c) (cdr c))))
                      (default (find "Windows.Foundation.Metadata.DefaultAttribute"
                                     (%attributes m 9 i) :key #'first :test #'string=)))
                 (push (cons name (and default t)) out))))
    (nreverse out)))

(defun %attr-type-args (m type attr)
  "For each of TYPE's attributes ATTR: the type it names (its first argument, when that is a
   System.Type), or NIL."
  (loop for a in (%attributes m 2 (winmd-type-row type))
        when (string= (first a) attr)
          collect (and (equal (fourth a) '(:ref "System.Type"))
                       (car (%attr-string (winmd-bytes m) (+ (second a) 2))))))

(defun winmd-statics (type)
  (remove nil (%attr-type-args (winmd-type-md type) type "Windows.Foundation.Metadata.StaticAttribute")))

(defun winmd-factories (type)
  (let ((m (winmd-type-md type)))
    (append (mapcar (lambda (n) (cons n :activatable))
                    (%attr-type-args m type "Windows.Foundation.Metadata.ActivatableAttribute"))
            (mapcar (lambda (n) (cons n :composable))
                    (remove nil (%attr-type-args m type "Windows.Foundation.Metadata.ComposableAttribute"))))))

(defun winmd-default-interface (type)
  (car (find-if #'cdr (winmd-interfaces type))))

(defun %constant-of (m table row)
  (loop for i from 1 to (aref (winmd-rows m) 11)
        do (let ((p (%coded m :has-constant (%col m 11 i 1))))
             (when (and (eql (car p) table) (= (cdr p) row))
               (let* ((b (winmd-bytes m)) (blob (%blob m (%col m 11 i 2))) (at (car blob)))
                 (return (case (logand (%col m 11 i 0) #xFF)
                           (#x08 (let ((v (%u32 b at))) (if (logbitp 31 v) (- v (ash 1 32)) v)))
                           (#x09 (%u32 b at))
                           (t (%u32 b at)))))))))

(defun winmd-enum-value (type name)
  (let* ((m (winmd-type-md type)))
    (dolist (f (%range m 2 (winmd-type-row type) 4 4))
      (when (string= (%str m (%col m 4 f 1)) name)
        (return (%constant-of m 4 f))))))

(defun winmd-struct-fields (type)
  (let ((m (winmd-type-md type)))
    (loop for f in (%range m 2 (winmd-type-row type) 4 4)
          unless (logbitp 4 (%col m 4 f 0))          ; static (an enum's value__ is not)
            collect (let ((blob (%blob m (%col m 4 f 2))))
                      (cons (%str m (%col m 4 f 1)) (car (%sig-type m (+ (car blob) 1))))))))

(defun winmd-base (type)
  "The name of the class TYPE derives from, or NIL (System.Object)."
  (let* ((m (winmd-type-md type)) (r (winmd-type-row type))
         (ext (%coded m :type-def-or-ref (%col m 2 r 3))))
    (unless (= (cdr ext) 0)
      (let ((n (%typeref-name m (car ext) (cdr ext))))
        (unless (member n '("System.Object" "System.Enum" "System.ValueType" "System.MulticastDelegate")
                        :test #'string=)
          n)))))
