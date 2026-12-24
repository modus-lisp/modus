;;;; serial-char-threads.lisp -- two threads printing through WRITE-CHAR-SERIAL.
;;;;
;;;; Run: sh test/serial-char-threads.sh ./modus
;;;;
;;;; AArch64 kept the character in one global byte between the store and write(2), so a thread
;;;; could print the other's character: 19,995 a and 20,005 b, for 20,000 of each.

(defun pr-many (c n) (dotimes (i n) (write-char-serial c)))
(let* ((a (sb-thread:make-thread (lambda () (pr-many 97 20000))))
       (b (sb-thread:make-thread (lambda () (pr-many 98 20000)))))
  (sb-thread:join-thread a)
  (sb-thread:join-thread b))
