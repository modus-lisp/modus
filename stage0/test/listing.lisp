;;;; listing.lisp OUT -- for the tests: OUT.names, the addresses of the ROM's labels, and OUT.s, the ROM's
;;;; assembly (START and *ROUTINES*) as GNU as source, with OUT.bin its bytes as rom.lisp has them.
(load (merge-pathnames "../rom.lisp" *load-truename*))
(in-package #:stage0-rom)

(defun text (x)
  (cond ((integerp x) (format nil "$~D" x))
        ((and (consp x) (eq (first x) 'mem))
         (if (reg (second x))
             (format nil "~@[~D~](%~(~A~))" (third x) (second x))
             (format nil "~D" (num (second x)))))
        ((or (reg x) (member x '(ax ds cl)) (position x *control*)) (format nil "%~(~A~)" x))
        (t (format nil "~(~A~)" (substitute #\_ #\- (symbol-name x))))))

(defun gas (f)
  (destructuring-bind (op &optional a b) f
    (case op
      ((mov cmp) (format nil "~(~A~)~:[~;l~] ~A,~A" op (and (integerp b) (consp a)) (text b) (text a)))
      ((add or and shl) (format nil "~(~A~) ~A,~A" op (text b) (text a)))
      ((ljmp ljmp16) (format nil "ljmpl $~D,$~D" a (num b)))
      (lgdt16 (format nil "lgdtl %cs:~D" (num a)))
      ((dw dd dq) (format nil ".~A ~D" (ecase op (dw "word") (dd "long") (dq "quad")) (num a)))
      (align (format nil ".fill ~D,1,0" (mod (- *address*) a)))
      (t (format nil "~(~A~)~@[ ~A~]" op (and a (text a)))))))

(let ((out (car (last sb-ext:*posix-argv*))))
  (multiple-value-bind (parts listing names) (parts (make-string 64 :initial-element #\0))
    (declare (ignore parts))
    (with-open-file (s (concatenate 'string out ".names") :direction :output :if-exists :supersede)
      (loop for (name . address) in names do (format s "~(~A ~X~)~%" name address)))
    (with-open-file (s (concatenate 'string out ".s") :direction :output :if-exists :supersede)
      (format s ".code16~%")
      (let ((*labels* names) (rest listing))
        (dolist (f *start*)
          (cond ((eq f 'code32) (format s ".code32~%"))
                ((symbolp f) (format s "~A:~%" (text f)))
                (t (let ((*address* (first (pop rest)))) (format s "  ~A~%" (gas f)))))))
      (format s ".code64~%")
      (loop for (name . lines) in *routines*
            do (format s "~A:~%~{  ~A~%~}" name (mapcar #'first lines))))
    (with-open-file (s (concatenate 'string out ".bin") :direction :output :element-type '(unsigned-byte 8)
                                                        :if-exists :supersede)
      (loop for (nil nil . bytes) in listing do (write-sequence bytes s))
      (loop for (nil . lines) in *routines* do (dolist (l lines) (write-sequence (rest l) s))))))
