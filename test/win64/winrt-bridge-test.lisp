;;;; test/win64/winrt-bridge-test.lisp -- modus-winrt's bridge (net/win32-winrt-bridge.lisp) on Windows: arrays in
;;;; WinRT's three forms, strings in and out whole, and a Lisp value given where an object is taken.
;;;;
;;;;   modus.exe --script test\win64\winrt-bridge-test.lisp     (from the modus checkout)
;;;;
;;;; Each line PASS or FAIL; the last "== N passed, M failed"; the exit code the failures.

(push (make-pathname :name nil :type nil :defaults (merge-pathnames "../../" *load-truename*)) asdf:*central-registry*)
(asdf:load-system "modus-winrt")
(in-package "MODUS-INT")

(defvar *pass* 0)
(defvar *fail* 0)
(defmacro check (what form)
  `(let ((v (handler-case ,form (error (e) (format nil "error: ~a" e)))))
     (if (and v (not (stringp v)))
         (progn (incf *pass*) (format t "~&PASS ~a~%" ,what))
         (progn (incf *fail*) (format t "~&FAIL ~a~@[ (~a)~]~%" ,what v)))
     (finish-output)))

(defvar *pv* "Windows.Foundation.PropertyValue")
(defun boxed (v) (wrt-declare v "Windows.Foundation.IPropertyValue"))
(defvar *wide* (format nil "Copied ~c 3 files, caf~c, ~c" (code-char #x2014) (code-char #xE9) (code-char #x1F600)))

;; an input array, then a received one
(check "octets in, octets back (CreateUInt8Array, GetUInt8Array)"
       (equalp (wrt-send (boxed (wrt-static *pv* "CreateUInt8Array" #(1 2 3 250))) "GetUInt8Array") #(1 2 3 250)))
(check "an octet array comes back as octets"
       (typep (wrt-send (boxed (wrt-static *pv* "CreateUInt8Array" #(7))) "GetUInt8Array") '(vector (unsigned-byte 8))))
(check "an empty array"
       (equalp (wrt-send (boxed (wrt-static *pv* "CreateUInt8Array" #())) "GetUInt8Array") #()))
(check "32-bit integers, signed (CreateInt32Array, GetInt32Array)"
       (equalp (wrt-send (boxed (wrt-static *pv* "CreateInt32Array" '(-1 0 2147483647))) "GetInt32Array")
               #(-1 0 2147483647)))
(check "doubles (CreateDoubleArray, GetDoubleArray)"
       (equalp (wrt-send (boxed (wrt-static *pv* "CreateDoubleArray" '(1.5d0 -2d0))) "GetDoubleArray") #(1.5d0 -2d0)))
(check "strings, wide characters and all (CreateStringArray, GetStringArray)"
       (equalp (wrt-send (boxed (wrt-static *pv* "CreateStringArray" (list "a" *wide* ""))) "GetStringArray")
               (vector "a" *wide* "")))
;; a string out whole
(check "a string with a dash, an accent and an emoji, back whole"
       (string= (wrt-send (boxed (wrt-static *pv* "CreateString" *wide*)) "GetString") *wide*))
;; a filled array: the caller's, the callee's to fill
(check "a filled array (DataWriter.WriteBytes, DataReader.ReadBytes)"
       (let ((w (wrt-new "Windows.Storage.Streams.DataWriter")))
         (wrt-send w "WriteBytes" #(10 20 30 40))
         (let* ((buf (wrt-send w "DetachBuffer"))
                (r (wrt-static "Windows.Storage.Streams.DataReader" "FromBuffer" buf)))
           (and (= 4 (wrt-get r "UnconsumedBufferLength"))
                (equalp (wrt-send r "ReadBytes" 3) #(10 20 30))
                (equalp (wrt-send r "ReadBytes" (make-array 1)) #(40))))))
;; a Lisp value where an object is taken: boxed, not passed as a pointer
(check "a string given for an object is boxed (CreateInspectable)"
       (string= (wrt-send (boxed (wrt-static *pv* "CreateInspectable" "boxed")) "GetString") "boxed"))
(check "a double given for an object is boxed"
       (= (wrt-send (boxed (wrt-static *pv* "CreateInspectable" 2.5d0)) "GetDouble") 2.5d0))
(check "a symbol given for an object is refused, not passed"
       (handler-case (progn (wrt-static *pv* "CreateInspectable" :nonsense) nil) (error () t)))

(format t "~&== ~d passed, ~d failed~%" *pass* *fail*)
(finish-output)
(sb-ext:exit :code *fail*)
