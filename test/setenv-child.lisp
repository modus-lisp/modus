;;;; setenv-child.lisp — SB-POSIX:SETENV / UNSETENV and (SETF UIOP:GETENV) reach a child.
;;;;
;;;;   ./modus --script test/setenv-child.lisp      Prints PASS or FAIL last.
;;;;
;;;; A child used to get the envp modus booted with, whatever SETENV had changed since
;;;; (cl-transport's bin/test stopped on it), and (SETF UIOP:GETENV) was undefined.

(defvar *fail* 0)
(defvar *checks* 0)

(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (if (equal got want)
      (format t "  ok   ~A = ~S~%" name got)
      (progn (setq *fail* (+ *fail* 1))
             (format t "  FAIL ~A: got ~S want ~S~%" name got want))))

(defun sh (cmd) (uiop:run-program (list "/bin/sh" "-c" cmd) :output :string))

(defun sb-sh (cmd &rest keys)
  (with-output-to-string (s)
    (apply #'sb-ext:run-program "/bin/sh" (list "-c" cmd) :output s keys)))

(chk "a child sees the boot environment" (sh "echo ${HOME:+set}") (format nil "set~%"))
(sb-posix:setenv "MODUS_SETENV_CHILD" "one" 1)
(chk "UIOP:GETENV sees SETENV" (uiop:getenv "MODUS_SETENV_CHILD") "one")
(chk "UIOP:RUN-PROGRAM's child sees SETENV" (sh "echo $MODUS_SETENV_CHILD") (format nil "one~%"))
(chk "SB-EXT:RUN-PROGRAM's child sees SETENV" (sb-sh "echo $MODUS_SETENV_CHILD") (format nil "one~%"))
(chk "and still the boot environment" (sh "echo ${HOME:+set}") (format nil "set~%"))
(chk "an explicit :ENVIRONMENT is the child's whole environment"
     (sb-sh "echo [$MODUS_SETENV_CHILD][$A]" :environment '("A=1")) (format nil "[][1]~%"))
(setf (uiop:getenv "MODUS_SETENV_CHILD") "two")
(chk "(SETF UIOP:GETENV) is seen by UIOP:GETENV" (uiop:getenv "MODUS_SETENV_CHILD") "two")
(chk "and by a child" (sh "echo $MODUS_SETENV_CHILD") (format nil "two~%"))
(sb-posix:unsetenv "MODUS_SETENV_CHILD")
(chk "UNSETENV reaches a child" (sh "echo [${MODUS_SETENV_CHILD-unset}]") (format nil "[unset]~%"))
(setf (uiop:getenv "MODUS_SETENV_CHILD_2") "three")
(let ((p (uiop:launch-program '("/bin/sh" "-c" "echo $MODUS_SETENV_CHILD_2") :output :stream)))
  (chk "UIOP:LAUNCH-PROGRAM's child sees it" (read-line (uiop:process-info-output p)) "three")
  (uiop:wait-process p))

(format t "~%~:[FAIL (~A of ~A checks)~;PASS (~*~A checks)~]~%"
        (zerop *fail*) (- *checks* *fail*) *checks*)
(uiop:quit (if (zerop *fail*) 0 1))
