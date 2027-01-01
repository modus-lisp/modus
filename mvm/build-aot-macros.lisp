;;;; build-aot-macros.lisp -- mvm/runtime-cl-macros.lisp with its macros compiled into the image.
;;;;
;;;; Loaded by the builds that want it (see AOT RUNTIME MACROS in build-cl-repl-common.lisp, and
;;;; MODUS_COMPILER=module in build-cli-common.lisp: an image that starts without its compiler
;;;; cannot evaluate them at boot); never part of an image.

(defun aot-runtime-macros-text (&key as-defmacro)
  "The text of runtime-cl-macros.lisp with each macro's string replaced by an image function,
   and the number of them.  They are registered with the compiler; AS-DEFMACRO: as a DEFMACRO
   evaluated in the image is (an image without the compiler has only that table)."
  (let* ((text (mvm-text "mvm/runtime-cl-macros.lisp"))
         (at (or (search "(defvar *modus-runtime-macros*" text)
                 (error "mac68k: no *MODUS-RUNTIME-MACROS* in runtime-cl-macros.lisp")))
         (spans nil) (defs nil) (regs nil) (k 0)
         (rt (copy-readtable nil))
         (string-reader (get-macro-character #\" rt)))
    ;; read the list, noting where each string literal starts and ends
    (set-macro-character #\"
                         (lambda (stream ch)
                           (let ((start (1- (file-position stream)))
                                 (str (funcall string-reader stream ch)))
                             (push (list start (file-position stream) str) spans)
                             str))
                         nil rt)
    (with-input-from-string (in text :start at)
      (let ((*readtable* rt) (*package* (make-package (gensym "RTM") :use '(:cl))))
        (read in)))
    (setq spans (reverse spans))
    (dolist (sp spans)
      (let ((src (third sp)))
        (unless (and (> (length src) 10) (string-equal (subseq src 0 10) "(defmacro "))
          (error "mac68k: ~S in *MODUS-RUNTIME-MACROS* is not a DEFMACRO" (subseq src 0 (min 40 (length src)))))
        (let ((*package* (make-package (gensym "RTM") :use '(:cl))))
          (multiple-value-bind (name p1) (read-from-string src t nil :start 10)
            (multiple-value-bind (params p2) (read-from-string src t nil :start p1)
              (let ((req nil) (rest nil) (body (subseq src p2 (position #\) src :from-end t))))
                ;; compiled in MODUS-INT, where boot read the strings; the
                ;; runtime's own helpers they call are named as such
                (dolist (h '("%correctable-case-form" "%rmw-place" "%setf-expansion"
                             "%apply-setf-expander" "%find-setf-expander"))
                  (loop for i = (search (format nil "(~A " h) body) while i
                        do (setq body (concatenate 'string (subseq body 0 (1+ i)) "modus.runtime::"
                                                   (subseq body (1+ i))))))
                (loop for (x . more) on params
                      do (cond ((string= (symbol-name x) "&REST") (setq rest (car more)) (return))
                               ((char= (char (symbol-name x) 0) #\&)
                                (error "mac68k: ~A's lambda list ~S" name params))
                               (t (push x req))))
                (setq req (nreverse req))
                (push (if as-defmacro
                          (format nil "(defun %rtm-~D (~{~A~^ ~}~@[ &rest ~A~])~%~A)~%"
                                  k (mapcar #'symbol-name req) (and rest (symbol-name rest)) body)
                          (format nil "(defun %rtm-~D (%rtm-form)~%  (let* ((%rtm-args (cdr %rtm-form))~{~%         ~A~})~%    %rtm-args~%~A))~%"
                                  k
                                  (append (loop for r in req for i from 0
                                                collect (format nil "(~A (nth ~D %rtm-args))" (symbol-name r) i))
                                          (when rest
                                            (list (format nil "(~A (nthcdr ~D %rtm-args))" (symbol-name rest) (length req)))))
                                  body))
                      defs)
                (push (format nil (if as-defmacro
                                      "    (set-macro-function (intern ~S int) (%make-argfn-expander (function %rtm-~D)))~%"
                                      "    (funcall def (intern ~S int) (function %rtm-~D))~%")
                              (symbol-name name) k)
                      regs)
                (incf k)))))))
    ;; the strings out of the list (from the end, so earlier spans stay put)
    (dolist (sp (reverse spans))
      (setq text (concatenate 'string (subseq text 0 (+ at (first sp))) "nil"
                              (subseq text (+ at (second sp))))))
    ;; ... and the expanders in their place, in the runtime's own package (the
    ;; bodies call its internals, %RMW-PLACE and the like)
    (let* ((default "(defun %install-aot-runtime-macros () nil)")
           (d (or (search default text)
                  (error "mac68k: no default %INSTALL-AOT-RUNTIME-MACROS in runtime-cl-macros.lisp"))))
      (setq text (concatenate 'string (subseq text 0 d)
                              ;; registered as a runtime DEFMACRO registers its
                              ;; expander; the compiler's function by name, since it
                              ;; is MODUS-INT's and this is the runtime's package
                              (format nil "~{~A~}(defun %install-aot-runtime-macros ()~%  (let* ((int (find-package \"MODUS-INT\"))~A~%         (old *package*))~%    ;; in MODUS-INT, as %RT-INSTALL-ONE read and evaluated the strings~%    (setq *package* int)~%~{~A~}    (setq *package* old))~%  t)"
                                      (reverse defs)
                                      (if as-defmacro ""
                                          (format nil "~%         (def (fdefinition (intern \"%DEFINE-COMPILE-TIME-MACRO\" int)))"))
                                      (reverse regs))
                              (subseq text (+ d (length default))))))
    (values text k)))
