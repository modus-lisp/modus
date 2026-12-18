;;;; read-gray-stream.lisp -- READ, READ-LINE, PEEK-CHAR and printing on Gray streams.
;;;;
;;;; Run: ./modus --script test/read-gray-stream.lisp
;;;;
;;;; The reader took any STREAMP object for a native stream and read its slots:
;;;; READ of an SB-GRAY input stream (micros' REPL input) was a TYPE-ERROR in
;;;; %STREAM-TYPE, and so was READ of T with *TERMINAL-IO* a Gray stream.
;;;; Expected results are SBCL's.

(defclass rgs-stream (sb-gray:fundamental-character-input-stream)
  ((text :initarg :text) (pos :initform 0)))
(defmethod sb-gray:stream-read-char ((s rgs-stream))
  (with-slots (text pos) s
    (if (< pos (length text)) (prog1 (char text pos) (incf pos)) :eof)))
(defmethod sb-gray:stream-unread-char ((s rgs-stream) c)
  (declare (ignore c))
  (decf (slot-value s 'pos)) nil)

(defvar *rgs-fail* 0)
(defun rgs-check (name got want)
  (if (equal got want)
      (format t "~&ok   ~a~%" name)
      (progn (incf *rgs-fail*) (format t "~&FAIL ~a: ~s, want ~s~%" name got want))))

(let ((s (make-instance 'rgs-stream :text "(+ 1 2) foo \"bar\" 42
second line")))
  (rgs-check :form (read s) '(+ 1 2))
  (rgs-check :symbol (symbol-name (read s)) "FOO")
  (rgs-check :string (read s) "bar")
  (rgs-check :peek (peek-char t s) #\4)
  (rgs-check :number (read s) 42)
  ;; READ took the newline that ended 42 (SBCL too)
  (rgs-check :line (read-line s) "second line")
  (rgs-check :eof (read s nil :done) :done))

;; T as a stream designator when *TERMINAL-IO* is a Gray stream (micros binds it)
(let ((*terminal-io* (make-instance 'rgs-stream :text "(a b)")))
  (rgs-check :terminal-io (read t) '(a b)))

;; the output side: a Gray character output stream collecting what is written
(defclass rgs-out (sb-gray:fundamental-character-output-stream)
  ((acc :initform (make-string-output-stream)) (col :initform 0)))
(defmethod sb-gray:stream-write-char ((s rgs-out) c)
  (setf (slot-value s 'col) (if (char= c #\Newline) 0 (1+ (slot-value s 'col))))
  (write-char c (slot-value s 'acc)))
(defmethod sb-gray:stream-line-column ((s rgs-out)) (slot-value s 'col))
(let ((o (make-instance 'rgs-out)))
  (write-string "ab" o) (fresh-line o) (format o "~a ~s~%" :x "y") (prin1 '(1 2) o)
  (terpri o) (print 7 o) (finish-output o) (force-output o)
  (rgs-check :input-stream-p (list (input-stream-p o) (output-stream-p o)) '(nil t))
  (rgs-check :output (get-output-stream-string (slot-value o 'acc))
             (format nil "ab~%X \"y\"~%(1 2)~%~%7 ")))
(let ((*terminal-io* (make-instance 'rgs-out)))
  (write-string "hi" t)
  (rgs-check :terminal-io-out (get-output-stream-string (slot-value *terminal-io* 'acc)) "hi"))

(format t "~&read-gray-stream: ~d failure~:p~%" *rgs-fail*)
(when (> *rgs-fail* 0) (error "read-gray-stream: ~D failure(s)" *rgs-fail*))
