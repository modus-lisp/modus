;;;; test/make-array-bounds.lisp -- a size that is not a valid array dimension
;;;; signals a TYPE-ERROR naming it, and never reaches an allocator.
;;;;
;;;;   ./modus --script test/make-array-bounds.lisp
;;;;   BOUNDS_MODE=interp ./modus --script test/make-array-bounds.lisp
;;;;
;;;; Every variable-size allocation opcode builds its header as (COUNT << 8) | subtag
;;;; and its size from COUNT, modulo the word (compiler.lisp, ALLOCATION COUNTS).
;;;; Before the count check (make-array -1) on x64 made a vector of length 2^56-1 --
;;;; AREF then took any index, reads and writes anywhere -- and (make-array (expt 2 61))
;;;; one of length 0.  Each case runs inside HANDLER-CASE and must come back
;;;; :TYPE-ERROR with the size as the datum (where the size is what was passed);
;;;; the valid sizes 0 and 1 must still make what they always made.

(defvar *interp* (equal (sb-ext:posix-getenv "BOUNDS_MODE") "interp"))
(when *interp* (setq modus-int::*jit-inhibit* t))

(defvar *checks* 0)
(defvar *fails* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equal got want)
    (setq *fails* (+ *fails* 1))
    (format t "~&FAIL ~a~%   got  ~s~%   want ~s~%" name got want)))

;;; :TYPE-ERROR, or (:TYPE-ERROR datum) when ASK-DATUM; what came back otherwise.
(defmacro trap (form &optional datum-p)
  `(handler-case (let ((v ,form)) (list :no-error (if (arrayp v) (array-total-size v) v)))
     (type-error (e) ,(if datum-p '(list :type-error (type-error-datum e)) :type-error))
     (error (e) (list :other-error (type-of e)))))

;;; One function per allocation shape, so each is compiled through its own path.
(defun mk (n) (make-array n))                                      ; inline 1-D
(defun mk-funcall (n) (funcall #'make-array n))                    ; the defun
(defun mk-u8 (n) (make-array n :element-type '(unsigned-byte 8)))
(defun mk-f32 (n) (make-array n :element-type 'single-float))
(defun mk-f64 (n) (make-array n :element-type 'double-float))
(defun mk-u32 (n) (make-array n :element-type '(unsigned-byte 32)))
(defun mk-bit (n) (make-array n :element-type 'bit))
(defun mk-char (n) (make-array n :element-type 'character))
(defun mk-sb32 (n) (make-array n :element-type '(signed-byte 32)))  ; inlined generic type
(defun mk-zero (n) (make-array n :initial-element 0))
(defun mk-fill (n) (make-array n :initial-element 7))
(defun mk-et (n et) (make-array n :element-type et))               ; variable type: the defun's fast arm
(defun mk-fp (n) (make-array n :fill-pointer 0))
(defun mk-adj (n) (make-array n :adjustable t))
(defun mk-2d (n) (make-array (list n 2)))
(defun mk-str (n) (make-string n))
(defun mk-str-ie (n) (make-string n :initial-element #\a))
(defun mk-seq-str (n) (make-sequence 'string n))
(defun mk-seq-vec (n) (make-sequence 'vector n))
(defun mk-lit-neg () (make-array -1))                              ; literal sizes
(defun mk-lit-huge () (make-array 1152921504606846976))            ; 2^60
(defun mk-lit-str-neg () (make-string -1))

(defvar *bad*
  (list -1 most-negative-fixnum (expt 2 56) (expt 2 60) (expt 2 61)
        (- (expt 2 61) 4) (- (expt 2 62) 1) (expt 2 70) (- (expt 2 70))))

(defun run-all ()
  (dolist (n *bad*)
    (let ((tag (format nil "~d" n)))
      ;; the datum is the size itself where the size is what reaches the check
      (chk (format nil "make-array inline ~a" tag) (trap (mk n) t) (list :type-error n))
      (chk (format nil "make-array funcall ~a" tag) (trap (mk-funcall n) t) (list :type-error n))
      (chk (format nil "make-array u8 ~a" tag) (trap (mk-u8 n) t) (list :type-error n))
      (chk (format nil "make-array single-float ~a" tag) (trap (mk-f32 n) t) (list :type-error n))
      (chk (format nil "make-array double-float ~a" tag) (trap (mk-f64 n)) :type-error)
      (chk (format nil "make-array u32 ~a" tag) (trap (mk-u32 n)) :type-error)
      (chk (format nil "make-array bit ~a" tag) (trap (mk-bit n) t) (list :type-error n))
      (chk (format nil "make-array character ~a" tag) (trap (mk-char n) t) (list :type-error n))
      (chk (format nil "make-array sb32 ~a" tag) (trap (mk-sb32 n) t) (list :type-error n))
      (chk (format nil "make-array ie 0 ~a" tag) (trap (mk-zero n) t) (list :type-error n))
      (chk (format nil "make-array ie 7 ~a" tag) (trap (mk-fill n) t) (list :type-error n))
      (chk (format nil "make-array var u8 ~a" tag) (trap (mk-et n '(unsigned-byte 8))) :type-error)
      (chk (format nil "make-array var single ~a" tag) (trap (mk-et n 'single-float)) :type-error)
      (chk (format nil "make-array fill-pointer ~a" tag) (trap (mk-fp n) t) (list :type-error n))
      (chk (format nil "make-array adjustable ~a" tag) (trap (mk-adj n) t) (list :type-error n))
      (chk (format nil "make-array 2-d ~a" tag) (trap (mk-2d n) t) (list :type-error n))
      (chk (format nil "make-string ~a" tag) (trap (mk-str n) t) (list :type-error n))
      (chk (format nil "make-string ie ~a" tag) (trap (mk-str-ie n) t) (list :type-error n))
      (chk (format nil "make-sequence string ~a" tag) (trap (mk-seq-str n)) :type-error)
      (chk (format nil "make-sequence vector ~a" tag) (trap (mk-seq-vec n)) :type-error)))
  (chk "literal (make-array -1)" (trap (mk-lit-neg) t) (list :type-error -1))
  (chk "literal (make-array 2^60)" (trap (mk-lit-huge) t) (list :type-error (expt 2 60)))
  (chk "literal (make-string -1)" (trap (mk-lit-str-neg) t) (list :type-error -1))
  ;; the product of fitting dimensions need not fit
  (chk "make-array 4 x 2^20 x 2^20 x 2^20" (trap (make-array (list 4 (expt 2 20) (expt 2 20) (expt 2 20))))
       :type-error)
  ;; valid sizes: what they always made
  (dolist (n '(0 1))
    (let ((tag (format nil "~d" n)))
      (chk (format nil "make-array inline ~a" tag) (trap (mk n)) (list :no-error n))
      (chk (format nil "make-array funcall ~a" tag) (trap (mk-funcall n)) (list :no-error n))
      (chk (format nil "make-array u8 ~a" tag) (trap (mk-u8 n)) (list :no-error n))
      (chk (format nil "make-array single-float ~a" tag) (trap (mk-f32 n)) (list :no-error n))
      (chk (format nil "make-array double-float ~a" tag) (trap (mk-f64 n)) (list :no-error n))
      (chk (format nil "make-array u32 ~a" tag) (trap (mk-u32 n)) (list :no-error n))
      (chk (format nil "make-array bit ~a" tag) (trap (mk-bit n)) (list :no-error n))
      (chk (format nil "make-array character ~a" tag) (trap (mk-char n)) (list :no-error n))
      (chk (format nil "make-array sb32 ~a" tag) (trap (mk-sb32 n)) (list :no-error n))
      (chk (format nil "make-array ie 7 ~a" tag) (trap (mk-fill n)) (list :no-error n))
      (chk (format nil "make-array fill-pointer ~a" tag) (trap (length (mk-fp n))) (list :no-error 0))
      (chk (format nil "make-array 2-d ~a" tag) (trap (mk-2d n)) (list :no-error (* 2 n)))
      (chk (format nil "make-string ~a" tag) (trap (mk-str n)) (list :no-error n))
      (chk (format nil "make-sequence string ~a" tag) (trap (mk-seq-str n)) (list :no-error n))))
  (chk "u8 contents" (coerce (make-array 3 :element-type '(unsigned-byte 8) :initial-element 5) 'list)
       '(5 5 5))
  (chk "fill contents" (coerce (mk-fill 3) 'list) '(7 7 7))
  (chk "string contents" (mk-str-ie 3) "aaa")
  (chk "zeroed" (coerce (mk 3) 'list) '(0 0 0))
  ;; bigger valid sizes on the inline path and past it
  (chk "inline 100000" (length (mk 100000)) 100000)
  (chk "u8 1000000" (length (mk-u8 1000000)) 1000000)
  (chk "string 100000" (length (mk-str 100000)) 100000)
  ;; a wrapped header was a length of 2^56-1; nothing now hands one out
  (chk "no huge length" (trap (length (mk -1))) :type-error)
  ;; ARRAY-DIMENSION-LIMIT is the first size refused (one below it would be asked of
  ;; the heap, and exhaust it, so it is not tried here)
  (chk "array-dimension-limit refused" (trap (mk-funcall array-dimension-limit) t)
       (list :type-error array-dimension-limit)))

(defun main ()
  (run-all)
  (format t "~&make-array-bounds (~a): ~d checks, ~d failed~%"
          (if *interp* "interpreted" "compiled") *checks* *fails*)
  (sb-ext:exit :code (if (zerop *fails*) 0 1)))

(main)
