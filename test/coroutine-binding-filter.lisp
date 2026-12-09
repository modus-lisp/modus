;;;; test/coroutine-binding-filter.lisp — a coroutine has the wide bound-key
;;;; filter a thread has, so a read of a global it has not bound does not walk
;;;; its binding stack.
;;;; Run: ./modus --dynamic-space-size 16384 --load test/coroutine-binding-filter.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.
;;;;
;;;; A coroutine's window had an extension stack but no wide filter (+0xC70
;;;; zero), so it used the narrow in-window filter: 256 counters, which a
;;;; stack a few hundred deep sets nearly all of.  Every read of an unbound
;;;; global then walked the whole stack -- 10-15% of TI Explorer's boot under
;;;; cortez, whose stack groups are coroutines.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *main* 0)
(defvar *cbf-free* :free)
;;; 256 specials whose keys cover every one of the narrow filter's 256 slots -- so
;;; that without the wide filter the read of *CBF-FREE* is sure to walk -- and
;;; never *CBF-FREE*'s own key.
(defvar *names*
  (let ((key (lambda (s) (modus-int::%sym-global-key s)))
        (seen (make-array 256 :initial-element nil)) (left 256) (out nil))
    (loop for i from 0 below 50000 while (> left 0)
          do (let* ((s (intern (format nil "*CBF-V~d*" i))) (k (funcall key s)))
               (when (and (integerp k) (not (eql k (funcall key '*cbf-free*))))
                 (unless (aref seen (logand k 255))
                   (push s out)
                   (setf (aref seen (logand k 255)) t)
                   (decf left)))))
    (nreverse out)))
(dolist (s *names*) (proclaim (list 'special s)) (setf (symbol-value s) :global))

(defun window-filter ()
  "This computation's wide-filter word (+0xC70 of its window block), or NIL on main."
  (let ((lo (modus-int::mem-ref #x10000C30 :u32)) (hi (modus-int::mem-ref #x10000C34 :u32)))
    (if (and (eql lo 0) (eql hi 0))
        nil
        (modus-int::mem-ref (+ (modus-int::%dynb-block) #xC70) :u64))))

(defun nest (names k)
  (if (null names) (funcall k) (progv (list (car names)) (list (car names)) (nest (cdr names) k))))

(defun spin (n) (let ((x nil)) (dotimes (i n x) (setq x *cbf-free*))))

(coroutines-start)
(setq *main* (coroutine-current))

(let* ((c (coroutine-create
           (lambda (v)
             (declare (ignore v))
             (let ((filter (window-filter)) (inner nil) (outer nil) (free nil) (us nil)
                   (shallow (let ((t0 (get-internal-run-time))) (spin 200000) (- (get-internal-run-time) t0))))
               (nest *names*
                     (lambda ()
                       (setq inner (every (lambda (s) (eq (symbol-value s) s)) *names*))
                       (setq free (eq *cbf-free* :free))
                       (let ((t0 (get-internal-run-time)))
                         (spin 200000)
                         (setq us (- (get-internal-run-time) t0)))))
               (setq outer (every (lambda (s) (eq (symbol-value s) :global)) *names*))
               (coroutine-transfer *main* (list filter inner outer free us shallow)))))))
  (destructuring-bind (filter inner outer free us shallow) (coroutine-transfer c nil)
    (check "a coroutine's window has a wide filter" (and (integerp filter) (/= filter 0)))
    (check (format nil "~d PROGV bindings in a coroutine read back" (length *names*)) inner)
    (check "a global it did not bind reads its global value under them" free)
    (check "the bindings are gone after the PROGVs exit" outer)
    (format t "~&  (200000 reads of an unbound global in a coroutine: ~d deep ~d, no bindings ~d; ~d units/s)~%"
            (length *names*) us shallow internal-time-units-per-second)
    (check "under every binding, those reads cost no more than 2x" (<= us (* 2 (max shallow 1000))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
