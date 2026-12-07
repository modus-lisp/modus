;;;; net/win32-winrt-bridge.lisp -- any Windows Runtime class, called by name.
;;;;
;;;; The macOS bridge sends a selector to an object and the Objective-C runtime finds the
;;;; method.  WinRT has no such runtime: a method is a slot in one of the object's interfaces,
;;;; and which interface, which slot and what the arguments are is written in the metadata
;;;; (net/win32-winmd.lisp).  So WRT-SEND asks the object its class (IInspectable's
;;;; GetRuntimeClassName), looks the method up in that class and its bases, takes the
;;;; interface it is in (QueryInterface), turns each Lisp argument into what the signature
;;;; says, makes the call, and turns the result back.  Some objects name a class that does
;;;; not say what they are (a MenuFlyout's Items says Windows.UI.Xaml.DependencyObject); an
;;;; object the bridge returned as an interface is looked up in that interface too.
;;;;
;;;;   (wrt-ui-open)                     this thread in a single-threaded apartment (what XAML
;;;;                                     needs), and the context events arrive through; once
;;;;   (wrt-new CLASS ARG...)            a new CLASS: its default constructor, a factory method
;;;;                                     taking ARGS, or a composable class's CreateInstance
;;;;   (wrt-send OBJ METHOD ARG...)      OBJ's METHOD ("Focus", "put_Content", ...)
;;;;   (wrt-get OBJ PROP) / (wrt-set OBJ PROP VALUE)   get_PROP / put_PROP
;;;;   (wrt-static CLASS METHOD ARG...)  a static method (one of CLASS's statics interfaces)
;;;;   (wrt-on OBJ EVENT ID)             a handler on OBJ's EVENT ("Click"); each time it fires,
;;;;                                     (ID SENDER ARGS) comes from (WRT-UI-EVENTS); the token.
;;;;                                     Any number of objects: one native handler serves every
;;;;                                     object's EVENT, told apart by the sender
;;;;   (wrt-ui-events)                   the events since the last call (SENDER and ARGS are
;;;;                                     references the caller lets go of, or ignores)
;;;;   (wrt-class-name OBJ)              OBJ's runtime class
;;;;   (wrt-as OBJ INTERFACE)            OBJ as INTERFACE (a name), a new reference, or 0
;;;;   (wrt-iid NAME)                    the IID of an interface, delegate, class's default
;;;;                                     interface or generic instance ("...IVector`1<Windows.UI.Xaml.UIElement>")
;;;;   (wrt-unref OBJ)
;;;;
;;;; Arguments: strings for HSTRINGs, T/NIL for booleans, numbers, an enum's member name as a
;;;; keyword or string (:collapsed or "Collapsed") or its value, a struct as a list of its
;;;; fields in order ('(8 8 8 8) for a Thickness), an object as its pointer (any interface of
;;;; it: the bridge asks it for the one the parameter wants).  Results the same way back:
;;;; objects are pointers the caller owns (WRT-UNREF).  Arrays are not done yet.
;;;;
;;;; A failing call signals an error naming the class, method and HRESULT, with Windows' own
;;;; description of it (GetRestrictedErrorInfo), which for XAML usually says what was wrong.

(in-package "MODUS-INT")

(defvar *wrt* nil "The context of WRT-UI-OPEN.")

(defun wrt-ui-open ()
  "This thread in a single-threaded apartment, and the bridge's context; the context."
  (or *wrt*
      (progn
        ;; RO_INIT_SINGLETHREADED, before WRT-OPEN asks for the multithreaded apartment (which
        ;; then answers RPC_E_CHANGED_MODE and is ignored)
        (w32-call* :s32 "combase.dll!RoInitialize" 0)
        (setq *wrt* (or (wrt-open) (error "modus: no Windows Runtime here"))))))

(defvar *wrt-handlers* (make-hash-table :test 'equal)
  "(EVENT . HANDLER-IID) -> the number of the one native handler made for it.  There are 64 of
   those, made once each, so a handler is shared by every object with that event: which object's
   it was is the call's sender.")

(defvar *wrt-handler-ids* (make-hash-table :test 'equal)
  "(HANDLER-NUMBER . OBJECT-IDENTITY) -> the ID WRT-ON was given.")

(defparameter +wrt-iid-iunknown+ "00000000-0000-0000-c000-000000000046")

(defun %wrt-identity (obj)
  "OBJ's COM identity: its IUnknown's address, the same whichever interface OBJ is."
  (let ((u (w32-com-query obj +wrt-iid-iunknown+)))
    (unless (eql u 0) (w32-com-release u))
    u))

(defun wrt-ui-events ()
  "The handlers' calls since the last call, as (ID SENDER ARGS); a call whose sender has no ID
   (its object is gone) is dropped."
  (let ((out nil))
    (dolist (e (wrt-events (wrt-ui-open)) (nreverse out))
      (destructuring-bind (n sender args) e
        (let ((id (gethash (cons n (%wrt-identity sender)) *wrt-handler-ids* :none)))
          (if (eq id :none)
              (progn (wrt-unref sender) (wrt-unref args))
              (push (list id sender args) out)))))))

;;; ---- SHA-1, for generic interfaces' IIDs ----------------------------------------------------

(defun %sha1 (octets)
  (let* ((n (length octets))
         (total (* 64 (ceiling (+ n 9) 64)))
         (msg (make-array total :element-type '(unsigned-byte 8) :initial-element 0))
         (h (list #x67452301 #xEFCDAB89 #x98BADCFE #x10325476 #xC3D2E1F0))
         (w (make-array 80)))
    (replace msg octets)
    (setf (aref msg n) #x80)
    (let ((bits (* 8 n)))
      (dotimes (i 8) (setf (aref msg (- total 1 i)) (ldb (byte 8 (* 8 i)) bits))))
    (flet ((rotl (x k) (logand #xFFFFFFFF (logior (ash x k) (ash x (- k 32))))))
      (loop for chunk from 0 below total by 64
            do (dotimes (i 16)
                 (setf (aref w i) (logior (ash (aref msg (+ chunk (* 4 i))) 24)
                                          (ash (aref msg (+ chunk (* 4 i) 1)) 16)
                                          (ash (aref msg (+ chunk (* 4 i) 2)) 8)
                                          (aref msg (+ chunk (* 4 i) 3)))))
               (loop for i from 16 below 80
                     do (setf (aref w i) (rotl (logxor (aref w (- i 3)) (aref w (- i 8))
                                                       (aref w (- i 14)) (aref w (- i 16)))
                                               1)))
               (destructuring-bind (a b c d e) h
                 (dotimes (i 80)
                   (multiple-value-bind (f k)
                       (cond ((< i 20) (values (logior (logand b c) (logand (logxor b #xFFFFFFFF) d)) #x5A827999))
                             ((< i 40) (values (logxor b c d) #x6ED9EBA1))
                             ((< i 60) (values (logior (logand b c) (logand b d) (logand c d)) #x8F1BBCDC))
                             (t (values (logxor b c d) #xCA62C1D6)))
                     (let ((tmp (logand #xFFFFFFFF (+ (rotl a 5) f e k (aref w i)))))
                       (setq e d d c c (rotl b 30) b a a tmp))))
                 (setq h (mapcar (lambda (x y) (logand #xFFFFFFFF (+ x y))) h (list a b c d e))))))
    (let ((out (make-array 20 :element-type '(unsigned-byte 8))))
      (loop for x in h for i from 0
            do (dotimes (j 4) (setf (aref out (+ (* 4 i) j)) (ldb (byte 8 (* 8 (- 3 j))) x))))
      out)))

;;; ---- type signatures and IIDs ---------------------------------------------------------------

(defun %wrt-parse-name (text)
  "\"N.A`2<N.B, N.C>\" as a spec: (:inst \"N.A`2\" (:ref \"N.B\") (:ref \"N.C\")), or (:ref ...)."
  (let ((lt (position #\< text)))
    (if (null lt)
        (let ((s (string-trim " " text)))
          (cond ((string= s "string") :string) ((string= s "object") :object)
                ((member s '("bool" "char16" "i8" "u8" "i16" "u16" "i32" "u32" "i64" "u64" "f32" "f64" "guid")
                         :test #'string=)
                 (intern (string-upcase s) "KEYWORD"))
                (t (list :ref s))))
        (let ((args nil) (depth 0) (start (+ lt 1)))
          (loop for i from start below (- (length text) 1)
                do (let ((c (char text i)))
                     (cond ((char= c #\<) (incf depth))
                           ((char= c #\>) (decf depth))
                           ((and (char= c #\,) (= depth 0))
                            (push (subseq text start i) args) (setq start (+ i 1))))))
          (push (subseq text start (position #\> text :from-end t)) args)
          (list* :inst (string-trim " " (subseq text 0 lt))
                 (mapcar #'%wrt-parse-name (nreverse args)))))))

(defun %wrt-type (name)
  (or (winmd-type name) (error "modus: no Windows Runtime type ~a" name)))

(defun %wrt-signature (spec)
  "The signature WinRT hashes for a generic instance's IID."
  (cond ((keywordp spec)
         (ecase spec
           (:bool "b1") (:char16 "c2") (:u8 "u1") (:i16 "i2") (:u16 "u2") (:i32 "i4") (:u32 "u4")
           (:i64 "i8") (:u64 "u8") (:f32 "f4") (:f64 "f8") (:string "string") (:guid "g16")
           (:object "cinterface(IInspectable)")))
        ((eq (first spec) :inst)
         (format nil "pinterface({~a}~{;~a~})" (winmd-guid (%wrt-type (second spec)))
                 (mapcar #'%wrt-signature (cddr spec))))
        (t (let* ((ty (%wrt-type (second spec))) (name (second spec)))
             (ecase (winmd-type-kind ty)
               (:interface (format nil "{~a}" (winmd-guid ty)))
               (:delegate (format nil "delegate({~a})" (winmd-guid ty)))
               (:class (format nil "rc(~a;~a)" name
                               (%wrt-signature (%wrt-parse-name (winmd-default-interface ty)))))
               (:enum (format nil "enum(~a;~a)" name
                              (if (find "System.FlagsAttribute"
                                        (%attributes (winmd-type-md ty) 2 (winmd-type-row ty))
                                        :key #'first :test #'string=)
                                  "u4" "i4")))
               (:struct (format nil "struct(~a~{;~a~})" name
                                (mapcar (lambda (f) (%wrt-signature (cdr f)))
                                        (winmd-struct-fields ty)))))))))

(defun %wrt-guid-text (b)
  (format nil "~{~2,'0x~}-~{~2,'0x~}-~{~2,'0x~}-~{~2,'0x~}-~{~2,'0x~}"
          (coerce (subseq b 0 4) 'list) (coerce (subseq b 4 6) 'list) (coerce (subseq b 6 8) 'list)
          (coerce (subseq b 8 10) 'list) (coerce (subseq b 10 16) 'list)))

(defvar *wrt-iids* (make-hash-table :test 'equal))

(defun %wrt-spec-key (spec) (if (keywordp spec) (symbol-name spec) (format nil "~s" spec)))

(defun %wrt-spec-iid (spec)
  "The IID of the interface, delegate, class (its default interface) or generic instance SPEC."
  (let ((key (%wrt-spec-key spec)))
    (or (gethash key *wrt-iids*)
        (setf (gethash key *wrt-iids*)
              (cond ((eq (first spec) :inst)
                     ;; a version 5 UUID: SHA-1 of WinRT's namespace and the signature
                     (let* ((ns '(#x11 #xf4 #x7a #xd5 #x7b #x73 #x42 #xc0 #xab #xae #x87 #x8b #x1e #x16 #xad #xee))
                            (sig (map 'list #'char-code (%wrt-signature spec)))
                            (d (%sha1 (coerce (append ns sig) '(vector (unsigned-byte 8))))))
                       (setf (aref d 6) (logior (logand (aref d 6) #x0F) #x50)
                             (aref d 8) (logior (logand (aref d 8) #x3F) #x80))
                       (%wrt-guid-text d)))
                    (t (let ((ty (%wrt-type (second spec))))
                         (if (eq (winmd-type-kind ty) :class)
                             (%wrt-spec-iid (%wrt-parse-name (winmd-default-interface ty)))
                             (winmd-guid ty)))))))))

(defun wrt-iid (name) (%wrt-spec-iid (%wrt-parse-name name)))

;;; ---- generic instances: an interface's methods with its type arguments put in -----------------

(defun %wrt-subst (spec args)
  (cond ((keywordp spec) spec)
        ((eq (first spec) :var) (nth (second spec) args))
        ((eq (first spec) :inst) (list* :inst (second spec) (mapcar (lambda (s) (%wrt-subst s args)) (cddr spec))))
        ((member (first spec) '(:array :fill :receive)) (list (first spec) (%wrt-subst (second spec) args)))
        (t spec)))

(defun %wrt-interface-methods (spec)
  "SPEC's methods: (NAME SLOT PARAMS RESULT), PARAMS ((NAME DIR SPEC) ...)."
  (let* ((generic (eq (first spec) :inst))
         (ty (%wrt-type (second spec))) (args (and generic (cddr spec))))
    (mapcar (lambda (m)
              (list (winmd-method-name m) (winmd-method-slot m)
                    (mapcar (lambda (p) (list (first p) (second p) (%wrt-subst (third p) args)))
                            (winmd-method-params m))
                    (%wrt-subst (winmd-method-result m) args)))
            (winmd-methods ty))))

;;; ---- finding a method -------------------------------------------------------------------------

(defvar *wrt-lookups* (make-hash-table :test 'equal))

(defun %wrt-class-interfaces (class)
  "The interfaces of CLASS and its bases, most derived first, default interfaces first."
  (let ((out nil))
    (loop for name = class then (winmd-base ty)
          for ty = (and name (winmd-type name))
          while ty
          do (let ((is (winmd-interfaces ty)))
               (dolist (i (append (remove-if-not #'cdr is) (remove-if #'cdr is)))
                 (push (%wrt-parse-name (car i)) out))))
    (nreverse out)))

(defun %wrt-find (interfaces method nargs)
  "The first of INTERFACES (specs) with METHOD taking NARGS inputs: (SPEC . METHOD-ENTRY)."
  (dolist (spec interfaces nil)
    (let ((hit (find-if (lambda (m) (and (string= (first m) method)
                                         (= nargs (count :in (third m) :key #'second))))
                        (%wrt-interface-methods spec))))
      (when hit (return (cons spec hit))))))

(defun %wrt-lookup (class method nargs)
  (let ((key (list class method nargs)))
    (or (gethash key *wrt-lookups*)
        (setf (gethash key *wrt-lookups*)
              (or (%wrt-find (%wrt-class-interfaces class) method nargs)
                  (error "modus: ~a has no ~a taking ~d argument~:p" class method nargs))))))

;;; ---- marshalling ------------------------------------------------------------------------------

(defun %wrt-prim-size (spec)
  (case spec ((:bool :u8 :i8) 1) ((:char16 :i16 :u16) 2) ((:i32 :u32 :f32) 4) (:guid 16) (t 8)))

(defun %wrt-layout (spec)
  "SPEC's size and alignment in memory, and for a struct its fields' (OFFSET . SPEC)."
  (cond ((keywordp spec) (let ((n (%wrt-prim-size spec))) (values n (min n 8) nil)))
        ((eq (first spec) :ref)
         (let ((ty (%wrt-type (second spec))))
           (case (winmd-type-kind ty)
             (:enum (values 4 4 nil))
             (:struct (let ((at 0) (align 1) (fields nil))
                        (dolist (f (winmd-struct-fields ty))
                          (multiple-value-bind (n a) (%wrt-layout (cdr f))
                            (setq at (* a (ceiling at a)) align (max align a))
                            (push (cons at (cdr f)) fields)
                            (incf at n)))
                        (values (* align (ceiling at align)) align (nreverse fields))))
             (t (values 8 8 nil)))))
        (t (values 8 8 nil))))

(defun %wrt-kind (spec)
  (cond ((keywordp spec) spec)
        ((eq (first spec) :ref) (let ((k (winmd-type-kind (%wrt-type (second spec)))))
                                  (if (member k '(:enum :struct)) k :object)))
        ((eq (first spec) :inst) :object)
        (t (first spec))))

(defun %wrt-enum-value (spec v)
  (cond ((integerp v) v)
        ((or (stringp v) (symbolp v))
         (let* ((ty (%wrt-type (second spec)))
                (want (if (stringp v) v (symbol-name v))))
           (or (dolist (f (%range (winmd-type-md ty) 2 (winmd-type-row ty) 4 4))
                 (let ((n (%str (winmd-type-md ty) (%col (winmd-type-md ty) 4 f 1))))
                   (when (string-equal n (remove #\- want))
                       (return (winmd-enum-value ty n)))))
               (error "modus: ~a has no member ~a" (second spec) v))))
        (t (error "modus: ~s is not a ~a" v (second spec)))))

(defun %wrt-put (addr spec v)
  "V, of type SPEC, into memory at ADDR."
  (case (%wrt-kind spec)
    (:bool (setf (mem-ref addr :u8) (if v 1 0)))
    ((:u8 :i8) (setf (mem-ref addr :u8) (logand v #xFF)))
    ((:char16 :i16 :u16) (%ww-put16 addr (logand (if (characterp v) (char-code v) v) #xFFFF)))
    ((:i32 :u32) (%ww-put32 addr (logand v #xFFFFFFFF)))
    (:enum (%ww-put32 addr (logand (%wrt-enum-value spec v) #xFFFFFFFF)))
    (:f32 (%ww-put32 addr (%w32-float-bits v)))
    (:f64 (%ww-put64 addr (%w32-double-bits v)))
    (:struct (multiple-value-bind (n a fields) (%wrt-layout spec)
               (declare (ignore n a))
               (loop for (off . fs) in fields for x in v do (%wrt-put (+ addr off) fs x))))
    (t (%ww-put64 addr (or v 0)))))

(defun %wrt-peek (addr spec)
  (case (%wrt-kind spec)
    (:bool (/= 0 (mem-ref addr :u8)))
    (:u8 (mem-ref addr :u8))
    (:i8 (let ((x (mem-ref addr :u8))) (if (> x 127) (- x 256) x)))
    ((:char16 :u16) (logand (%ww-get32 addr) #xFFFF))
    (:i16 (let ((x (logand (%ww-get32 addr) #xFFFF))) (if (> x 32767) (- x 65536) x)))
    (:u32 (%ww-get32 addr))
    ((:i32 :enum) (%ww-s32 (%ww-get32 addr)))
    (:f32 (%w32-bits-float (%ww-get32 addr)))
    (:f64 (%w32-bits-double (%ww-get64 addr)))
    (:i64 (let ((x (%ww-get64 addr))) (if (logbitp 63 x) (- x (ash 1 64)) x)))
    (:string (let ((h (%ww-get64 addr))) (wrt-hstring-text (wrt-ui-open) h)))
    (:struct (multiple-value-bind (n a fields) (%wrt-layout spec)
               (declare (ignore n a))
               (mapcar (lambda (f) (%wrt-peek (+ addr (car f)) (cdr f))) fields)))
    (t (%ww-get64 addr))))

(defvar *wrt-declared* (make-hash-table)
  "An object the bridge returned where the signature said an interface -> that interface's spec.")

(defun wrt-unref (obj)
  "Let go of OBJ (a pointer the bridge gave back); NIL."
  (when (and (integerp obj) (/= obj 0))
    (when (zerop (w32-com-call* :u32 obj 2)) (remhash obj *wrt-declared*)))
  nil)

(defun wrt-as (obj interface)
  "OBJ as INTERFACE (a name or spec): a new reference, or 0."
  (if (or (null obj) (eql obj 0)) 0
      (values (w32-com-query obj (if (stringp interface) (wrt-iid interface) (%wrt-spec-iid interface))))))

(defun wrt-class-name (obj)
  (multiple-value-bind (hr err h) (w32-com-call obj 4 '(:out :ptr))
    (declare (ignore err))
    (if (w32-succeeded-p hr) (wrt-hstring-text (wrt-ui-open) h) nil)))

(defun %wrt-hstring-of (text)
  "A new HSTRING of TEXT (any characters: its length in UTF-16 units, a character past U+FFFF two)."
  (multiple-value-bind (hr err h) (w32-call* :hresult "combase.dll!WindowsCreateString"
                                             text (%w32-utf16-units text) '(:out :ptr))
    (declare (ignore err))
    (unless (w32-succeeded-p hr) (error "modus: no HSTRING (~x)" hr))
    h))

(defun %wrt-why ()
  "Windows' description of the last failure on this thread (GetRestrictedErrorInfo), or NIL."
  (multiple-value-bind (hr err ei) (w32-call* :hresult "combase.dll!GetRestrictedErrorInfo" '(:out :ptr))
    (declare (ignore err))
    (when (and (w32-succeeded-p hr) (/= ei 0))
      (multiple-value-bind (hr2 err2 desc code restricted)
          (w32-com-call ei 3 '(:out :ptr) '(:out :u32) '(:out :ptr) '(:out :ptr))
        (declare (ignore hr2 err2 code))
        (prog1 (let ((r (if (/= restricted 0) restricted desc)))
                 (and (/= r 0) (w32-wstr r 2048)))
          (w32-com-release ei))))))

;;; Arrays: an input array is its length and the address of its elements, laid out as SPEC's; a :fill array is
;;; the same, made here, filled by the callee and read back; a :receive array (and an array result) is a length
;;; and an address the callee gives, read here and handed back to CoTaskMemFree.  Strings in an array are
;;; HSTRINGs, objects interface pointers.  What comes back is a vector -- of octets, for :u8.

(defun %wrt-box (v)
  "V for an object parameter: a pointer as it is; a string, number or T as a boxed IPropertyValue (owned)."
  (let ((pv "Windows.Foundation.PropertyValue"))
    (cond ((stringp v) (wrt-static pv "CreateString" v))
          ((eq v t) (wrt-static pv "CreateBoolean" t))
          ((floatp v) (wrt-static pv "CreateDouble" (coerce v 'double-float)))
          ((rationalp v) (wrt-static pv "CreateDouble" (coerce v 'double-float)))
          (t (error "modus: ~s is not an object" v)))))

(defun %wrt-object-arg (v spec where name cleanup)
  "V as the pointer an object parameter of SPEC takes; what is to be let go of afterwards pushed on CLEANUP (a
   cons whose car is the list)."
  (cond ((or (null v) (eql v 0)) 0)
        ((integerp v)
         (if (eq spec :object)
             v
             (let ((q (wrt-as v spec)))
               (when (eql q 0) (error "modus: ~a's ~a: the argument is not a ~a" where name (%spec-name spec)))
               (push (lambda () (wrt-unref q)) (car cleanup))
               q)))
        (t (let ((boxed (%wrt-box v)))
             (push (lambda () (wrt-unref boxed)) (car cleanup))
             (if (eq spec :object)
                 boxed
                 (let ((q (wrt-as boxed spec)))
                   (when (eql q 0) (error "modus: ~a's ~a: ~s is not a ~a" where name v (%spec-name spec)))
                   (push (lambda () (wrt-unref q)) (car cleanup))
                   q))))))

(defun %wrt-element-put (addr spec v where name cleanup)
  (case (%wrt-kind spec)
    (:string (let ((h (%wrt-hstring-of (or v ""))))
               (push (lambda () (w32-call* :hresult "combase.dll!WindowsDeleteString" h)) (car cleanup))
               (%ww-put64 addr h)))
    (:object (%ww-put64 addr (%wrt-object-arg v spec where name cleanup)))
    (t (%wrt-put addr spec v))))

(defun %wrt-array-read (addr n spec)
  "The N elements of SPEC at ADDR, as a vector (of octets for :u8)."
  (let ((size (%wrt-layout spec)))
    (if (eq spec :u8)
        (let ((v (make-array n :element-type '(unsigned-byte 8))))
          (dotimes (i n v) (setf (aref v i) (mem-ref (+ addr i) :u8))))
        (let ((v (make-array n)))
          (dotimes (i n v) (setf (aref v i) (%wrt-peek (+ addr (* i size)) spec)))))))

(defun %wrt-invoke (iface where entry args)
  "Call ENTRY -- (NAME SLOT PARAMS RESULT) -- on the interface pointer IFACE with ARGS."
  (destructuring-bind (name slot params result) entry
    (let ((call-args nil) (cleanup (list nil)) (outs nil))
      (flet ((cell (n) (let ((buf (w32-alloc (max n 8) t)))
                         (push (lambda () (w32-free buf (max n 8))) (car cleanup))
                         buf))
             (receive (elem)
               ;; a length cell and an address cell; read back, then the callee's memory freed
               (let ((nbuf (w32-alloc 8 t)) (pbuf (w32-alloc 8 t)))
                 (push (lambda () (w32-free nbuf 8) (w32-free pbuf 8)) (car cleanup))
                 (push nbuf call-args) (push pbuf call-args)
                 (lambda ()
                   (let ((n (%ww-get32 nbuf)) (a (%ww-get64 pbuf)))
                     (if (eql a 0)
                         (vector)
                         (prog1 (%wrt-array-read a n elem)
                           (w32-call* :void "ole32.dll!CoTaskMemFree" a))))))))
        ;; the inputs, in order; then the declared out parameters; then the result's cell
        (dolist (p params)
          (destructuring-bind (pname dir spec) p
            (declare (ignore pname))
            (if (eq dir :in)
                (let ((v (pop args)))
                  (case (%wrt-kind spec)
                    (:string (let ((h (%wrt-hstring-of (or v ""))))
                               (push (lambda () (w32-call* :hresult "combase.dll!WindowsDeleteString" h)) (car cleanup))
                               (push h call-args)))
                    (:bool (push (if v 1 0) call-args))
                    ((:f32) (push (list :float v) call-args))
                    ((:f64) (push (list :double v) call-args))
                    (:enum (push (logand (%wrt-enum-value spec v) #xFFFFFFFF) call-args))
                    (:struct (let* ((n (%wrt-layout spec)) (buf (cell n)))
                               (%wrt-put buf spec v)
                               ;; Win64: a struct of 8 bytes or less goes in its register, larger by address
                               (push (if (<= n 8) (%ww-get64 buf) buf) call-args)))
                    (:object (push (%wrt-object-arg v spec where name cleanup) call-args))
                    (:array (let* ((elem (second spec)) (size (%wrt-layout elem)) (n (length v))
                                   (buf (cell (* n size))))
                              (let ((i 0)) (map nil (lambda (x) (%wrt-element-put (+ buf (* i size)) elem x where name cleanup)
                                                      (incf i))
                                                v))
                              (push n call-args) (push buf call-args)))
                    (:fill (let* ((elem (second spec)) (size (%wrt-layout elem))
                                  (n (if (integerp v) v (length v))) (buf (cell (* n size))))
                             (push n call-args) (push buf call-args)
                             (push (lambda () (%wrt-array-read buf n elem)) outs)))
                    (t (push (if (integerp v) v (error "modus: ~a's ~a: ~s is not a ~a" where name v
                                                         (%spec-name spec)))
                             call-args))))
                (if (eq (%wrt-kind spec) :receive)
                    (push (receive (second spec)) outs)
                    (let ((buf (cell (%wrt-layout spec))))
                      (push buf call-args)
                      (push (lambda () (%wrt-peek buf spec)) outs))))))
        (let ((got (cond ((eq result :void) nil)
                         ((eq (%wrt-kind result) :array) (receive (second result)))
                         (t (let ((buf (cell (%wrt-layout result))))
                              (push buf call-args)
                              (lambda () (%wrt-peek buf result)))))))
          (unwind-protect
               (let ((hr (apply #'w32-com-call iface slot (reverse call-args))))
                 (unless (w32-succeeded-p hr)
                   (let ((why (%wrt-why)))
                     (error "modus: ~a's ~a failed (~8,'0x)~@[: ~a~]" where name (logand hr #xFFFFFFFF) why)))
                 (let ((vals (mapcar #'funcall (reverse outs))))
                   (values-list (if got (cons (funcall got) vals) vals))))
            (mapc #'funcall (car cleanup))))))))

;;; ---- the calls ------------------------------------------------------------------------------

(defun %wrt-interface-spec-p (spec)
  (and (consp spec)
       (or (eq (first spec) :inst)
           (and (eq (first spec) :ref)
                (let ((ty (ignore-errors (winmd-type (second spec)))))
                  (and ty (eq (winmd-type-kind ty) :interface)))))))

(defun wrt-declare (obj interface)
  "OBJ's methods looked up on INTERFACE (a name) as well as its runtime class's -- for an object whose class
   names no interfaces, as a boxed value's (\"Windows.Foundation.IReferenceArray`1<UInt8>\") does; OBJ."
  (setf (gethash obj *wrt-declared*) (%wrt-parse-name interface))
  obj)

(defun wrt-send (obj method &rest args)
  "OBJ's METHOD with ARGS; what it returns (several values for out parameters)."
  (wrt-ui-open)
  (let* ((class (wrt-class-name obj))
         (declared (gethash obj *wrt-declared*))
         (nargs (length args))
         (hit (or (and class (handler-case (%wrt-lookup class method nargs) (error () nil)))
                  (and declared (%wrt-find (list declared) method nargs))
                  (if class
                      (%wrt-lookup class method nargs)
                      (error "modus: ~x has no runtime class" obj))))
         (where (or class (%spec-name (car hit))))
         (iface (wrt-as obj (car hit))))
    (when (eql iface 0) (error "modus: ~a is not a ~a" where (%spec-name (car hit))))
    (let ((vals (multiple-value-list
                 (unwind-protect (%wrt-invoke iface where (cdr hit) args)
                   (wrt-unref iface))))
          (result (fourth (cdr hit))))
      (when (and (integerp (first vals)) (/= 0 (first vals)) (%wrt-interface-spec-p result))
        (setf (gethash (first vals) *wrt-declared*) result))
      (values-list vals))))

(defun wrt-get (obj prop) (wrt-send obj (concatenate 'string "get_" prop)))
(defun wrt-set (obj prop value) (wrt-send obj (concatenate 'string "put_" prop) value) value)

(defvar *wrt-temps* nil)
(defun %wrt-hstring-of-temp (text) (let ((h (%wrt-hstring-of text))) (push h *wrt-temps*) h))
(defun %wrt-free-temps ()
  (dolist (h *wrt-temps*) (w32-call* :hresult "combase.dll!WindowsDeleteString" h))
  (setq *wrt-temps* nil))

(defun %wrt-factory (class iid)
  (multiple-value-bind (hr err f)
      (w32-call* :hresult "combase.dll!RoGetActivationFactory" (%wrt-hstring-of-temp class)
                 (list :guid iid) '(:out :ptr))
    (declare (ignore err))
    (%wrt-free-temps)
    (unless (w32-succeeded-p hr)
      (error "modus: ~a has no factory ~a (~8,'0x)~@[: ~a~]" class iid (logand hr #xFFFFFFFF) (%wrt-why)))
    f))

(defun wrt-static (class method &rest args)
  "The static METHOD of CLASS with ARGS."
  (wrt-ui-open)
  (let* ((ty (%wrt-type class))
         (hit (or (%wrt-find (mapcar #'%wrt-parse-name (winmd-statics ty)) method (length args))
                  (error "modus: ~a has no static ~a taking ~d argument~:p" class method (length args))))
         (f (%wrt-factory class (%wrt-spec-iid (car hit))))
         (vals (multiple-value-list (unwind-protect (%wrt-invoke f class (cdr hit) args)
                                      (wrt-unref f))))
         (result (fourth (cdr hit))))
    (when (and (integerp (first vals)) (/= 0 (first vals)) (%wrt-interface-spec-p result))
      (setf (gethash (first vals) *wrt-declared*) result))          ; as WRT-SEND: an IVectorView's calls work
    (values-list vals)))

(defun wrt-new (class &rest args)
  "A new CLASS, from ARGS."
  (wrt-ui-open)
  (let* ((ty (%wrt-type class)) (factories (winmd-factories ty)))
    (cond ((and (null args) (find-if (lambda (f) (and (null (car f)) (eq (cdr f) :activatable))) factories))
           (multiple-value-bind (hr err obj)
               (w32-call* :hresult "combase.dll!RoActivateInstance" (%wrt-hstring-of-temp class) '(:out :ptr))
             (declare (ignore err))
             (%wrt-free-temps)
             (unless (w32-succeeded-p hr)
               (error "modus: no new ~a (~8,'0x)~@[: ~a~]" class (logand hr #xFFFFFFFF) (%wrt-why)))
             obj))
          (t
           ;; a factory method with ARGS as its inputs; a composable one also takes the outer
           ;; object (none: 0) and gives back the inner, which is not wanted
           (dolist (f factories (error "modus: ~a has no constructor taking ~d argument~:p" class (length args)))
             (when (car f)
               (let* ((spec (%wrt-parse-name (car f)))
                      (composable (eq (cdr f) :composable))
                      (hit (%wrt-find (list spec) (if composable "CreateInstance" "")
                                      (+ (length args) (if composable 1 0)))))
                 ;; a composable factory's other methods (ButtonAutomationPeer's CreateInstanceWithOwner): ARGS,
                 ;; then the outer object
                 (when (and composable (null hit))
                   (setq hit (find-if (lambda (m) (= (1+ (length args)) (count :in (third m) :key #'second)))
                                      (%wrt-interface-methods spec)))
                   (when hit (setq hit (cons spec hit))))
                 (when (and (not composable) (null hit))
                   (setq hit (find-if (lambda (m) (= (length args) (count :in (third m) :key #'second)))
                                      (%wrt-interface-methods spec)))
                   (when hit (setq hit (cons spec hit))))
                 (when hit
                   (let ((fac (%wrt-factory class (%wrt-spec-iid spec))))
                     (return
                       (unwind-protect
                            (multiple-value-bind (obj inner)
                                (%wrt-invoke fac class (cdr hit) (if composable (append args (list 0)) args))
                              (when (and composable (integerp inner)) (wrt-unref inner))
                              obj)
                         (wrt-unref fac))))))))))))

(defun wrt-on (obj event id)
  "A handler on OBJ's EVENT; its calls arrive from WRT-UI-EVENTS as (ID SENDER ARGS), ID any
   object.  The token."
  (let* ((class (or (wrt-class-name obj) (error "modus: ~x has no runtime class" obj)))
         (hit (%wrt-lookup class (concatenate 'string "add_" event) 1))
         (iid (%wrt-spec-iid (third (first (third (cdr hit))))))
         (key (cons event iid))
         (n+d (or (gethash key *wrt-handlers*)
                  (let* ((n (hash-table-count *wrt-handlers*))
                         (d (wrt-delegate (wrt-ui-open) n iid)))
                    (when (eql d 0) (error "modus: more than 64 kinds of event"))
                    (setf (gethash key *wrt-handlers*) (cons n d)))))
         (d (cdr n+d)))
    (setf (gethash (cons (car n+d) (%wrt-identity obj)) *wrt-handler-ids*) id)
    (let ((iface (wrt-as obj (car hit))))
      (unwind-protect (%wrt-invoke iface class (cdr hit) (list d))
        (wrt-unref iface)))))
