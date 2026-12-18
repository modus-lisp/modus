;;; CALL-NEXT-METHOD with changed arguments (CLHS 7.6.6.2): checked in safe code only
(defun chkf (name thunk want)
  (let ((got (handler-case (funcall thunk) (error (c) (declare (ignore c)) :ERROR-SIGNALLED))))
    (format t "~A ~A got=~S want=~S~%"
            (if (equal got want) "PASS" "FAIL") name got want)))

;; 1. Lem's multi-column-list: an :AROUND unwraps the item it specializes on
(defclass wi () ((v :initarg :v :reader wi-v)))
(defgeneric mc (c item))
(defmethod mc (c item) (list c item))
(defmethod mc :around (c (item wi)) (call-next-method c (wi-v item)))
(chkf "unsafe-around-unwraps" (lambda () (mc 1 (make-instance 'wi :v 7))) '(1 7))

;; 2. upstream CALL-NEXT-METHOD.ERROR.1/2: (safety 3) still signals
(defgeneric ce1 (x)
  (:method ((x (eql 0))) (declare (optimize (safety 3))) (call-next-method 1))
  (:method ((x t)) nil))
(chkf "safe-eql-changed" (lambda () (ce1 0)) :ERROR-SIGNALLED)
(defgeneric ce2 (x)
  (:method ((x integer)) (declare (optimize (safety 3))) (call-next-method :bad))
  (:method ((x t)) x))
(chkf "safe-class-changed" (lambda () (ce2 0)) :ERROR-SIGNALLED)
(defclass ca () ()) (defclass cb (ca) ())
(defgeneric ce3 (x))
(defmethod ce3 ((x ca)) :a)
(defmethod ce3 ((x cb)) (declare (optimize (safety 3))) (call-next-method (make-instance 'cb)))
(chkf "safe-same-set-ok" (lambda () (ce3 (make-instance 'cb))) :a)

;; 3. a nested GF call before a checked CALL-NEXT-METHOD: the check is against THIS GF
(defgeneric other (x)) (defmethod other ((x t)) x)
(defgeneric ce4 (x y))
(defmethod ce4 ((x ca) y) y)
(defmethod ce4 ((x cb) y) (declare (optimize (safety 3))) (call-next-method x (other (+ y 1))))
(chkf "safe-after-nested-gf" (lambda () (ce4 (make-instance 'cb) 1)) 2)

(format t "BATTERY-DONE~%")
