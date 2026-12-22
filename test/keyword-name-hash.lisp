;;;; keyword-name-hash.lisp — two keyword names with one 29-bit name hash are two keywords.
;;;;
;;;;   ./modus --script test/keyword-name-hash.lisp      Prints PASS or FAIL last.
;;;;
;;;; A keyword was its name hash alone: "HELLO" and "FOLDED2" both hash to 247655597, so
;;;; :FOLDED2 read as :HELLO (and on net builds, which bake :FOLDED2, :HELLO printed as
;;;; :FOLDED2).  The pairs below were found by brute force against COMPUTE-NAME-HASH:
;;;; GSKFOAA collides with TEST, CURZJVB with CAR, GLQTAYA with KEY -- names the image
;;;; bakes, as a keyword (:TEST, :KEY) or as a symbol (CAR).

(defvar *fail* 0)
(defvar *checks* 0)

(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (if (equal got want)
      (format t "  ok   ~A = ~S~%" name got)
      (progn (setq *fail* (+ *fail* 1))
             (format t "  FAIL ~A: got ~S want ~S~%" name got want))))

(defun kw (name) (read-from-string (concatenate 'string ":" name)))

(chk "HELLO and FOLDED2 are two keywords" (eq (kw "HELLO") (kw "FOLDED2")) nil)
(chk "their names" (list (symbol-name (kw "HELLO")) (symbol-name (kw "FOLDED2")))
     '("HELLO" "FOLDED2"))
(chk "a name colliding with baked :TEST is not :TEST" (eq (kw "GSKFOAA") :test) nil)
(chk "and :TEST still is :TEST" (symbol-name :test) "TEST")
(chk "the colliding keyword's name" (symbol-name (kw "GSKFOAA")) "GSKFOAA")
(chk "reading it again gives the same keyword" (eq (kw "GSKFOAA") (kw "GSKFOAA")) t)
(chk "INTERN gives it" (eq (intern "GSKFOAA" "KEYWORD") (kw "GSKFOAA")) t)
(chk "FIND-SYMBOL gives it" (multiple-value-list (find-symbol "GSKFOAA" "KEYWORD"))
     (list (kw "GSKFOAA") :external))
(chk "printed and read back" (eq (read-from-string (prin1-to-string (kw "GSKFOAA"))) (kw "GSKFOAA")) t)
(chk "a name colliding with the symbol CAR's" (symbol-name (kw "CURZJVB")) "CURZJVB")
(chk "INTERN of GLQTAYA is not :KEY" (eq (intern "GLQTAYA" "KEYWORD") :key) nil)
(chk "FIND-SYMBOL of a lower-case name is not the upper-case keyword"
     (find-symbol "test" "KEYWORD") nil)
(chk "literals in compiled code"
     (funcall (compile nil '(lambda () (list (symbol-name :gskfoaa) (eq :gskfoaa :test)))))
     '("GSKFOAA" nil))
(chk "literals under EVAL" (eval '(list (eq :hello :folded2) (symbol-name :folded2)))
     '(nil "FOLDED2"))
(defun knh-f (&key hello folded2) (list hello folded2))
(chk "&KEY arguments" (knh-f :hello 1 :folded2 2) '(1 2))
(defun knh-g (&key test) test)
(chk "an unknown key that collides with a known one is an error"
     (handler-case (progn (knh-g :gskfoaa 1) :no-error) (program-error () :error))
     :error)
(chk "CASE" (mapcar (lambda (k) (case k (:hello 'h) (:folded2 'f) (t 'other)))
                    (list :hello :folded2))
     '(h f))
(chk "GETF" (getf '(:hello 1 :folded2 2) :folded2) 2)
(chk "an EQL table keeps both"
     (let ((h (make-hash-table))) (setf (gethash :test h) 1 (gethash (kw "GSKFOAA") h) 2)
       (list (gethash :test h) (gethash (kw "GSKFOAA") h)))
     '(1 2))

(format t "~%~:[FAIL (~A of ~A checks)~;PASS (~*~A checks)~]~%"
        (zerop *fail*) (- *checks* *fail*) *checks*)
(uiop:quit (if (zerop *fail*) 0 1))
