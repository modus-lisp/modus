;;; TERMINATE-THREAD ends a thread parked in CONDITION-WAIT or WAIT-ON-SEMAPHORE.
;;; Run: modus --non-interactive --no-userinit --load test/terminate-thread.lisp
;;; (SBCL too: sbcl --script test/terminate-thread.lisp)
(defvar *fails* 0)
(defun check (name ok)
  (format t "~&~a ~a~%" (if ok "ok  " "FAIL") name)
  (unless ok (incf *fails*)))

(defun ends-within (thread seconds)
  "THREAD has ended within SECONDS: JOIN-THREAD with a timeout gives :DEAD."
  (eq :dead (handler-case (sb-thread:join-thread thread :default :dead :timeout seconds)
              (sb-thread:join-thread-error () :dead)
              (error () :timeout))))

;; a thread parked on a condition variable nobody will notify
(let* ((m (sb-thread:make-mutex)) (q (sb-thread:make-waitqueue))
       (th (sb-thread:make-thread
            (lambda () (sb-thread:with-mutex (m) (loop (sb-thread:condition-wait q m))))
            :name "cv-waiter")))
  (sleep 0.3)
  (check "CV-ALIVE" (sb-thread:thread-alive-p th))
  (sb-thread:terminate-thread th)
  (check "CV-ENDS" (ends-within th 5))
  ;; its mutex was released on the way out
  (check "CV-MUTEX-FREE" (sb-thread:with-mutex (m :wait-p nil) t)))

;; a thread parked on a semaphore
(let* ((s (sb-thread:make-semaphore))
       (th (sb-thread:make-thread (lambda () (sb-thread:wait-on-semaphore s) :got) :name "sem-waiter")))
  (sleep 0.3)
  (sb-thread:terminate-thread th)
  (check "SEM-ENDS" (ends-within th 5))
  ;; the semaphore still works
  (sb-thread:signal-semaphore s)
  (check "SEM-USABLE" (sb-thread:try-semaphore s)))

;; a wait that is notified still returns normally
(let* ((m (sb-thread:make-mutex)) (q (sb-thread:make-waitqueue)) (flag (list nil))
       (th (sb-thread:make-thread
            (lambda () (sb-thread:with-mutex (m) (loop until (car flag) do (sb-thread:condition-wait q m))) :woke)
            :name "cv-notified")))
  (sleep 0.5)
  (sb-thread:with-mutex (m) (setf (car flag) t) (sb-thread:condition-broadcast q))
  (check "CV-NOTIFIED" (eq :woke (sb-thread:join-thread th :default nil :timeout 5))))

;; a timed wait still times out
(let ((m (sb-thread:make-mutex)) (q (sb-thread:make-waitqueue)) (t0 (get-internal-real-time)))
  (let ((r (sb-thread:with-mutex (m) (sb-thread:condition-wait q m :timeout 0.5))))
    (check "CV-TIMEOUT" (and (not r) (> (- (get-internal-real-time) t0) (* 0.4 internal-time-units-per-second))))))

(format t "~&terminate-thread: ~d failures~%" *fails*)
