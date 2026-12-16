;;;; test/interp-li-odd-word.lisp -- the interpreter's LI and NEG of a word outside
;;;; the fixnum-word range, ODD as well as even, and boundary literals through EVAL.
;;;;
;;;;   ./modus --script test/interp-li-odd-word.lisp              (x64, aarch64)
;;;;   ./scripts/run-i386.sh exec --script test/interp-li-odd-word.lisp
;;;;
;;;; An LI whose word W is past the in-image fixnum range (|W| >= 2^62 on the
;;;; 62-bit tower, >= 2^30 on the 30-bit one) takes the interpreter's wide path,
;;;; %IFETCH-LI-VALUE, which returns floor(W/2): the right register for an EVEN
;;;; word (a boundary fixnum literal), but an ODD word lost bit 0 and every later
;;;; op saw W - 1, where native code loads W exactly.  Each case here is a small
;;;; program, LI VR W; HALT, run by MVM-INTERPRET; the register's machine word
;;;; must be W (mod the machine word).  mvmproof found it (divergence.md, I2).

(defun lio-sym (name)
  (dolist (p '("MODUS-INT" "MODUS.RUNTIME" "MODUS" "COMMON-LISP-USER"))
    (let ((pk (find-package p)))
      (when pk
        (multiple-value-bind (s st) (find-symbol name pk)
          (when (and s st (fboundp s)) (return-from lio-sym (symbol-function s)))))))
  (error "no function ~a" name))

(defvar *lio-checks* 0)
(defvar *lio-fails* 0)
(defun lio-chk (name got want)
  (setq *lio-checks* (+ *lio-checks* 1))
  (unless (equal got want)
    (setq *lio-fails* (+ *lio-fails* 1))
    (format t "~&FAIL ~a~%   got  ~a~%   want ~a~%" name got want)))

;; machine word: 64 bits on the 62-bit tower, 32 on the 30-bit one
(defvar *lio-bits* (if (> most-positive-fixnum 4294967296) 64 32))
(defvar *lio-mod* (expt 2 *lio-bits*))

(defun lio-li (b vd w)
  (let ((u (mod w 18446744073709551616)))
    (funcall (lio-sym "MVM-LI-HALVES") b vd (mod u 4294967296) (floor u 4294967296))))

(defun lio-code (emit)
  (let ((b (funcall (lio-sym "MAKE-MVM-BUFFER-SIZED") 64)))
    (funcall emit b)
    (funcall (lio-sym "MVM-HALT") b)
    (funcall (lio-sym "MVM-BUFFER-USED-BYTES") b)))

(defun lio-imm (w)
  "The eight immediate bytes LI V0 W encodes, as an unsigned integer."
  (let ((code (lio-code (lambda (b) (lio-li b 0 w)))) (acc 0))
    (dotimes (i 8 acc)
      (setq acc (+ acc (* (aref code (+ 2 i)) (expt 256 i)))))))

(defun lio-run (emit)
  (funcall (lio-sym "MVM-INTERPRET") (lio-code emit) :return-raw nil))

;;; An ODD word is no Lisp object here (9 is an object pointer to address 8 on
;;; a 30-bit tower), so it never leaves the program: shift and mask it into a
;;; small fixnum first.  LOW: ((W << 1) & #x1FE) is the fixnum W & #xFF, bit 0
;;; included.  HIGH: ((W >> (bits-9)) & #x1FE) is the word's top byte.
(defun lio-load (b w neg)
  "V0 := W, or -W through :NEG when NEG."
  (if neg
      (progn (lio-li b 3 w) (funcall (lio-sym "MVM-NEG") b 0 3))
      (lio-li b 0 w)))
(defun lio-low (w &optional neg)
  (lio-run (lambda (b) (lio-load b w neg) (funcall (lio-sym "MVM-SHL") b 1 0 1)
             (lio-li b 2 #x1FE) (funcall (lio-sym "MVM-AND") b 16 1 2))))
(defun lio-high (w &optional neg)
  (lio-run (lambda (b) (lio-load b w neg) (funcall (lio-sym "MVM-SAR") b 1 0 (- *lio-bits* 9))
             (lio-li b 2 #x1FE) (funcall (lio-sym "MVM-AND") b 16 1 2))))

;;; Words past the fixnum-word range for this width (signed), odd and even,
;;; plus narrow odd words (the reg-set path) as a control.
(defvar *lio-words*
  (if (= *lio-bits* 64)
      (list (- (expt 2 63) 1) (+ (expt 2 62) 1) (+ (expt 2 62) 3)
            (- 1 (expt 2 63)) (+ (- (expt 2 62)) 1) (- 3 (expt 2 62))
            (- (expt 2 63) 2) (expt 2 62) (- (expt 2 63)) (- (expt 2 62))
            9 #xDEAD0009 (- (expt 2 62) 1) (- 3 (expt 2 61)))
      (list (- (expt 2 31) 1) (+ (expt 2 30) 1) (+ (expt 2 30) 3)
            (- 1 (expt 2 31)) (+ (- (expt 2 30)) 1) (- 3 (expt 2 30))
            (- (expt 2 31) 2) (expt 2 30) (- (expt 2 31)) (- (expt 2 30))
            9 (- (expt 2 30) 1) (- 3 (expt 2 29)))))

(dolist (w *lio-words*)
  (lio-chk (format nil "encode ~x" w) (lio-imm w) (mod w 18446744073709551616))
  ;; An EVEN word is a fixnum literal's: the register holds the INTEGER W/2
  ;; (a bignum where W/2 is past the in-image fixnum range).
  (when (evenp w)
    (lio-chk (format nil "li ~x" w) (lio-run (lambda (b) (lio-li b 16 w))) (/ w 2)))
  ;; Every word, odd or even: its low and top bytes, as native code has them.
  ;; Not -2^31 on a 30-bit tower: its value -2^30 is a BIGNUM there, which the
  ;; word ops read by its bits (a separate, unreachable divergence: no fixnum
  ;; literal has that word, the fixnum minimum being -2^29).
  (unless (and (= *lio-bits* 32) (= w (- (expt 2 31))))
    (lio-chk (format nil "low byte ~x" w) (lio-low w) (logand w #xFF))
    (lio-chk (format nil "top byte ~x" w) (lio-high w)
             (logand (ash (mod w *lio-mod*) (- 8 *lio-bits*)) #xFF))
    ;; NEG of the word: -W mod 2^bits.  Its non-fixnum arm went through
    ;; reg-get / reg-set, which drop a wide word's top bit.
    (lio-chk (format nil "neg low byte ~x" w) (lio-low w t) (logand (- w) #xFF))
    (lio-chk (format nil "neg top byte ~x" w) (lio-high w t)
             (logand (ash (mod (- w) *lio-mod*) (- 8 *lio-bits*)) #xFF))))

;;; Boundary fixnum literals through EVAL in the interpreter: the wide path's
;;; even words, which must still come back as the integers written.
(setq modus-int::*jit-inhibit* t)
(dolist (s '("536870911" "536870912" "-536870912" "-536870913" "1073741823"
             "1073741824" "-1073741824" "2147483647" "-2147483648" "4294967295"
             "2305843009213693951" "2305843009213693952" "-2305843009213693952"
             "4611686018427387903" "-4611686018427387903"))
  (let ((v (eval (read-from-string s))))
    (lio-chk (format nil "literal ~a" s) (prin1-to-string v) s)))
(setq modus-int::*jit-inhibit* nil)

(format t "~&interp-li-odd-word: ~d checks, ~d failed (~d-bit words)~%"
        *lio-checks* *lio-fails* *lio-bits*)
(sb-ext:exit :code (if (= *lio-fails* 0) 0 1))
