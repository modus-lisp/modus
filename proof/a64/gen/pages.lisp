;;;; pages.lisp -- the pages that a RUNNING AArch64 CLI makes, for `imgcheck --pages`.
;;;; Loaded into the image itself:  modus --eval '(defvar cl-user::*pg-file* "OUT")' --load gen/pages.lisp --load YOUR-FILE --quit
;;;;
;;;; It puts itself around the page builder and the translator (redefinition works on what is running) and writes each page that was kept to OUT:
;;;;   p BASE NWORDS             the page's address in memory
;;;;   w HEX ...                 its words, read from memory after the builder has filled in calls and addresses
;;;;   then the lines of dump.lisp (i c s t f l), native positions counted from the page's start, and
;;;;   h OFF SLOT VREG ...       the slots in registers of the function at bytecode offset OFF
;;;;   k KEY CELL WORD           the module's name for a function outside it: the linkage cell of that function and the word #'NAME is, as the image's own
;;;;                             tables have them (0: none yet), not as the page's words have them
;;;; and, for each page not kept, a line "x".
;;;; (CL-USER::PG-END), called last, writes the thunks as they are then, each as a page of 24 words with one more line, and closes the file:
;;;;   q TARGET IDX ...          #'NAME's: where it goes when its cache is empty, and the places of NAME in the bridge's vector
;;;;   r PAD IDX ...             a kernel &rest function's: that function's call pad (in the FILE its fourth word says which %KREST-N), the same places
;;;; after them, for each kernel function whose call pad was patched,  u PAD THUNK W0 W1 W2 W3  the pad, its name's thunk by the tables, the pad's words.
;;;; before them  e E0 E1 E2 E3  the entries of %KREST-0 to -3, and after them  l WORD  what each linkage cell holds.
(defvar cl-user::*pg-out* (open cl-user::*pg-file* :direction :output :if-exists :supersede :if-does-not-exist :create))
(defvar cl-user::*pg-on* nil)
(defvar cl-user::*pg-insns* nil)
(defvar cl-user::*pg-sites* nil)
(defvar cl-user::*pg-homes* nil)
(defvar cl-user::*pg-map* nil "the translator's second value: bytecode offset -> native byte offset")
(defvar cl-user::*pg-buf* nil)

;; (OLD ...) is put in by a walk of the body, not by MACROLET: this image's compiler does not capture a variable that only a
;; MACROLET's expansion inside the LAMBDA mentions.
(defun cl-user::pg-subst (old x)
  (cond ((atom x) x)
        ((eq (car x) 'old) (list* 'funcall old (cl-user::pg-subst old (cdr x))))
        (t (cons (cl-user::pg-subst old (car x)) (cl-user::pg-subst old (cdr x))))))

(defmacro cl-user::pg-around (name args &body body)
  "NAME's definition is replaced; in BODY, (OLD ...) calls the one before."
  (let ((o (gensym "OLD")))
    `(let ((,o (symbol-function ',name)))
       (setf (symbol-function ',name) (lambda ,args ,@(cl-user::pg-subst o body))))))

;; The image has the structure's readers only compiled in place: (tag type offset opcode operands size).
(defun cl-user::pg-offset (i) (svref i 2))
(defun cl-user::pg-opcode (i) (svref i 3))
(defun cl-user::pg-operands (i) (svref i 4))
(defun cl-user::pg-size (i) (svref i 5))

(defun cl-user::pg-word (name)
  "The word that %JIT-TRANSLATE-PAGE-1-AARCH64 writes for #'NAME: an image function's own, or its thunk's."
  (let* ((fn (and name (modus.mvm::%mvm-resolve-runtime-fn name)))
         (w (if fn (modus.mvm::%val->word fn) 0))
         (lo (modus.mvm::%core-jit-arena-lo)))
    (if (and (eql (logand w 15) 3) (> lo 0) (< w lo) (not (modus.mvm::%jit-ovf-addr-p w)))
        w
        (let ((th (and name (modus.mvm::%jit-fnaddr-thunk-entry name)))) (if th (logior (cdr th) 3) 0)))))

(defun cl-user::pg-write (o base bc rt)
  (let* ((buf cl-user::*pg-buf*) (n (modus.mvm::a64-current-index buf)) (pos (make-hash-table)))
    (format o "p ~D ~D~%" base n)
    (dotimes (k n)
      (when (zerop (mod k 16)) (write-string (if (zerop k) "w" (format nil "~%w")) o))
      (let ((a (+ base (* 4 k))))
        (format o " ~X" (+ (modus.mvm::mem-ref a :u8) (ash (modus.mvm::mem-ref (+ a 1) :u8) 8)
                           (ash (modus.mvm::mem-ref (+ a 2) :u8) 16) (ash (modus.mvm::mem-ref (+ a 3) :u8) 24)))))
    (terpri o)
    (dolist (e cl-user::*pg-insns*) (setf (gethash (cl-user::pg-offset (car e)) pos) (cdr e)))
    (let ((p 0))
      (loop while (< p (length bc))
            do (let* ((i (modus.mvm::%a64-decode-one bc p)) (r (gethash p pos)) (next (+ p (cl-user::pg-size i))))
                 (format o "i ~D~{ ~D~} > ~D @ ~A ~A~%" (cl-user::pg-opcode i) (cl-user::pg-operands i)
                         next (if r (car r) "-") (if r (cdr r) "-"))
                 (setq p next))))
    (dolist (s (reverse cl-user::*pg-sites*)) (format o "c~{ ~D~}~%" s))
    (let ((offs nil))
      (maphash (lambda (k v) (push (cons k v) offs)) cl-user::*pg-map*)
      (setq offs (sort offs (lambda (a b) (< (car a) (car b)))))
      (loop for (e next) on offs
            do (let* ((off (car e)) (i (and (< off (length bc)) (modus.mvm::%a64-decode-one bc off)))
                      (code (and i (= (cl-user::pg-opcode i) 2) (first (cl-user::pg-operands i)))))
                 (format o "f ~D ~D ~D ~D ~D~%" off (- (if next (car next) (length bc)) off)
                         (if (and code (modus.mvm::frame-enter-code-p code)) (modus.mvm::frame-enter-slots code) -1)
                         (ash (cdr e) -2) (ash (cdr e) -2)))))
    (dolist (h cl-user::*pg-homes*) (format o "h~{ ~D~}~%" h))
    (maphash (lambda (key name)
               (when (and (integerp key) (>= key #x40000000))
                 (let ((name (modus.mvm::%mvm-runtime-key name)))
                   (format o "k ~D ~D ~D~%" key
                           (or (and name modus.mvm::*jit-lcell-table* (gethash name modus.mvm::*jit-lcell-table*)) 0)
                           (cl-user::pg-word name)))))
             rt)
    (force-output o)))

(cl-user::pg-around modus.mvm::translate-mvm-insn (insn buf labels)
  (if cl-user::*pg-on*
      (let ((a (modus.mvm::a64-current-index buf)) (h modus.mvm::*a64-homes*))
        (when (and h (= (cl-user::pg-opcode insn) 2))
          (let ((c (first (cl-user::pg-operands insn))))
            (when (modus.mvm::frame-enter-code-p c)
              (push (cons (cl-user::pg-offset insn)
                          (loop for i from 0 below (length h) when (svref h i)
                                append (list i (+ 9 (or (position (svref h i) (quote (6 7 4 5 8))) -9)))))
                    cl-user::*pg-homes*))))
        (multiple-value-prog1 (old insn buf labels)
          (push (list* insn a (modus.mvm::a64-current-index buf)) cl-user::*pg-insns*)))
      (old insn buf labels)))

(cl-user::pg-around modus.mvm::a64-emit-cold-call-site (buf tail count target key labels)
  (let ((a (modus.mvm::a64-current-index buf)))
    (multiple-value-prog1 (old buf tail count target key labels)
      (when cl-user::*pg-on*
        (push (list (cl-user::pg-offset (car tail)) count a (modus.mvm::a64-current-index buf) 0) cl-user::*pg-sites*)))))

(cl-user::pg-around modus.mvm::a64-emit-cold-stubs (buf)          ; the stubs' instructions are not the functions'
  (let ((on cl-user::*pg-on*))
    (setq cl-user::*pg-on* nil)
    (multiple-value-prog1 (old buf) (setq cl-user::*pg-on* on))))

(cl-user::pg-around modus.mvm::translate-mvm-to-aarch64 (bc ft)
  (multiple-value-bind (buf map) (old bc ft)
    (setq cl-user::*pg-buf* buf cl-user::*pg-map* map)
    (values buf map)))

(cl-user::pg-around modus.mvm::%jit-translate-page-1-aarch64 (bc entry ft rt)
  (setq cl-user::*pg-insns* nil cl-user::*pg-sites* nil cl-user::*pg-homes* nil cl-user::*pg-on* t)
  (let ((r (unwind-protect (old bc entry ft rt) (setq cl-user::*pg-on* nil))))
    (if r (cl-user::pg-write cl-user::*pg-out* (first r) bc rt) (format cl-user::*pg-out* "x~%"))
    r))

(defun cl-user::pg-u32 (a) (logior (modus.mvm::mem-ref a :u16) (ash (modus.mvm::mem-ref (+ a 2) :u16) 16)))

(defun cl-user::pg-thunk (o addr kind from name)
  (format o "p ~D 24~%w" addr)
  (dotimes (k 24) (format o " ~X" (cl-user::pg-u32 (+ addr (* 4 k)))))
  (format o "~%~A ~D" kind from)
  (dotimes (k modus.mvm::*jit-bridge-count*)
    (when (equal (aref modus.mvm::*jit-bridge-names* k) name) (format o " ~D" k)))
  (terpri o))

(defun cl-user::pg-end ()
  (let ((o cl-user::*pg-out*))
    (format o "e~{ ~D~}~%" (loop for n from 0 to 3 collect (modus.mvm::%krest-entry n)))
    (dolist (e modus.mvm::*jit-fnaddr-thunks*) (cl-user::pg-thunk o (cdr e) "q" (modus.mvm::%jit-bridge-any-entry) (car e)))
    (when modus.mvm::*kernel-rest-thunks*
      (maphash (lambda (name addr) (cl-user::pg-thunk o addr "r" (gethash name modus.mvm::*kernel-redirects*) name)) modus.mvm::*kernel-rest-thunks*))
    (when modus.mvm::*kernel-redirects*
      (maphash (lambda (name pad)
                 (format o "u ~D ~D" pad (or (and modus.mvm::*kernel-rest-thunks* (gethash name modus.mvm::*kernel-rest-thunks*))
                                             (cdr (assoc name modus.mvm::*jit-fnaddr-thunks* :test (function equal))) 0))
                 (dotimes (k 4) (format o " ~X" (cl-user::pg-u32 (+ pad (* 4 k)))))
                 (terpri o))
               modus.mvm::*kernel-redirects*))
    (when modus.mvm::*jit-lcell-table*
      (maphash (lambda (name cell) (declare (ignore name))
                 (format o "l ~D~%" (logior (cl-user::pg-u32 cell) (ash (cl-user::pg-u32 (+ cell 4)) 32))))
               modus.mvm::*jit-lcell-table*))
    (close o)))
