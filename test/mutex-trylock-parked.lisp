;;;; mutex-trylock-parked.lisp -- a failed try of a contended lock keeps the mark that a thread is
;;;; parked on it.  The try exchanges a 1 in; over a 2 it has to put the 2 back, or the holder's
;;;; unlock wakes nobody and the parked thread sleeps out its 20 ms.  And a wait that timed out
;;;; with the lock still held is not counted as a lost wake.
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want)
    (incf *bad*)
    (format t "~&FAIL ~a: ~s, not ~s~%" name got want)))
;; the first thread sets up the page these words are on
(sb-thread:join-thread (sb-thread:make-thread (lambda () 1)))
(defvar *w* (modus-int::%thr-scratch-word))
(defun try-over (state)
  (modus-int::%gc-write64 *w* state)
  (let ((r (modus-int::%mutex-trylock *w*))) (list r (modus-int::%gc-read64 *w*))))
(defun counted (state)
  (modus-int::%gc-write64 *w* state)
  (let ((n (modus-int::%futex-timeouts)))
    (modus-int::%futex-timeout-bump *w*)
    (- (modus-int::%futex-timeouts) n)))
(check "free" (try-over 0) '(1 1))
(check "held" (try-over 1) '(0 1))
(check "held, a thread parked" (try-over 2) '(0 2))
(check "timed out, still held" (counted 2) 0)
(check "timed out, let go" (counted 0) 1)
(modus-int::%gc-write64 *w* 0)
(format t "~&mutex-trylock-parked: ~a~%" (if (= *bad* 0) "PASS" "FAILED"))
(unless (= *bad* 0) (sb-ext:exit :code 1 :abort t))
