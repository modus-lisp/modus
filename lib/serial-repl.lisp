;;;; serial-repl.lisp — the BARE-METAL counterpart of lib/cli-toplevel.lisp.
;;;;
;;;; A read-eval-print loop over the real Common Lisp runtime, with the serial
;;;; port as the character device:
;;;;
;;;;   READ   — the CL reader (READ-FROM-STRING over mvm/cl-reader.lisp)
;;;;   EVAL   — EVAL = MVM-EVAL: compile the form to MVM bytecode with the
;;;;            self-hosted compiler, then run it through MVM-INTERPRET
;;;;   PRINT  — PRIN1-TO-STRING (the CL printer), then the string to serial;
;;;;            WRITE-OBJECT (mvm/prelude.lisp) only if the printer fails
;;;;
;;;; The ONLY bespoke part is the character source: READ-CHAR-SERIAL (compiled
;;;; to TRAP #x0301 — poll the COM1 line-status register at 0x3FD, then IN from
;;;; 0x3F8) and WRITE-CHAR-SERIAL (TRAP #x0300 — OUT to 0x3F8).  Everything
;;;; above that is the one Lisp.  This file deliberately does NOT reimplement a
;;;; reader, a printer or an evaluator — that is what mvm/repl-source.lisp (the
;;;; second Lisp, being retired in task #204) did.
;;;;
;;;; A bare-metal build adopts it with one call from kernel-main:
;;;;
;;;;     (cl-serial-repl)
;;;;
;;;; Depends on: read-char-serial, write-char-serial, write-string-serial,
;;;; %make-string-array, %prim-aset, read-from-string, eval, write-object,
;;;; handler-case.  No argv, no filesystem, no syscalls.

;;; ===========================================================================
;;; The input buffer
;;; ===========================================================================
;;;
;;; One reusable string buffer.  Characters are stored as raw CODES with
;;; %PRIM-ASET (public AREF/ASET on a string coerce to/from CHARACTER objects
;;; since e159986; the reader consumes raw codes via %PRIM-AREF), and the
;;; accumulated text is handed to READ-FROM-STRING with :END so no copy is
;;; needed and stale bytes past the form are ignored.

(defvar *serial-repl-buf* nil)
(defvar *serial-repl-len* 0)
(defvar *serial-repl-cap* 0)

;;; The buffer starts at 512 characters and doubles as a form needs it, up to
;;; 16384: a fixed 16 KB string was 40% of a 1 MB Mac's young heap (measured:
;;; DEFMACRO exhausted its 40 KB semispaces with it live).
(defun %srepl-init-buf ()
  (setq *serial-repl-cap* 512)
  (setq *serial-repl-buf* (%make-string-array 512))
  (setq *serial-repl-len* 0))

(defun %srepl-grow ()
  "Double the buffer (to at most 16384 characters), keeping what it holds."
  (let* ((cap (* 2 *serial-repl-cap*))
         (new (%make-string-array cap))
         (old *serial-repl-buf*)
         (i 0))
    (loop
      (when (>= i *serial-repl-len*) (return nil))
      (%prim-aset new i (%prim-aref old i))
      (setq i (+ i 1)))
    (setq *serial-repl-buf* new)
    (setq *serial-repl-cap* cap)))

(defun %srepl-push (code)
  "Append CODE to the buffer (dropping the char if the buffer is full)."
  (when (and (>= *serial-repl-len* *serial-repl-cap*) (< *serial-repl-cap* 16384))
    (%srepl-grow))
  (if (< *serial-repl-len* *serial-repl-cap*)
      ;; The store is bound to a variable deliberately: a variable-index ASET
      ;; in non-value position can drop its value (MVM active limitation #2).
      (let ((stored (%prim-aset *serial-repl-buf* *serial-repl-len* code)))
        (setq *serial-repl-len* (+ *serial-repl-len* 1))
        stored)
      nil))

(defun %srepl-echo (code)
  "Echo one input character back to the terminal (CR+LF for a newline)."
  (if (= code 10)
      (progn (write-char-serial 13) (write-char-serial 10))
      (write-char-serial code)))

(defun %srepl-rubout ()
  "Erase the last buffered character and rub it out on the terminal."
  (if (> *serial-repl-len* 0)
      (progn
        (setq *serial-repl-len* (- *serial-repl-len* 1))
        (write-char-serial 8)
        (write-char-serial 32)
        (write-char-serial 8))
      nil))

;;; ===========================================================================
;;; Reading one complete top-level form off the wire
;;; ===========================================================================
;;;
;;; A terminal gives us characters, not forms, so the loop has to know when the
;;; user has finished a form: at a newline, with paren depth back to zero, not
;;; inside a string, and with at least one non-whitespace non-comment character
;;; seen.  That makes multi-line forms work (`(defun f (x)` <newline> `  (* x
;;; 2))`) without the reader ever seeing a partial form.  Returns the number of
;;; characters buffered; the text is *SERIAL-REPL-BUF*[0 .. n).

;; Console seams.  A board with another input device (net/usb-hid-split.lisp)
;; overrides these by last-defun-wins; everywhere else input is the serial port.
(declaim (overridable %console-init))
(defun %console-init () nil)
(declaim (overridable %console-read-char))
(defun %console-read-char () (read-char-serial))

(defun %srepl-read-form-text ()
  (setq *serial-repl-len* 0)
  (let ((depth 0)          ; open parens
        (instr nil)        ; inside a "string"
        (esc nil)          ; previous char was a backslash
        (incom nil)        ; inside a ; comment
        (any nil))         ; saw real content
    (loop
      (let ((c (%console-read-char)))
        ;; Terminals send CR for Return; normalize to LF.
        (when (= c 13) (setq c 10))
        (cond
          ;; Backspace / DEL edit the buffer instead of entering it.
          ((= c 8)   (%srepl-rubout))
          ((= c 127) (%srepl-rubout))
          (t
           (%srepl-echo c)
           (%srepl-push c)
           (cond
             (esc (setq esc nil))
             (incom (when (= c 10) (setq incom nil)))
             (instr
              (cond ((= c 92) (setq esc t))
                    ((= c 34) (setq instr nil))))
             (t
              (cond ((= c 92) (setq esc t) (setq any t))
                    ((= c 34) (setq instr t) (setq any t))
                    ((= c 59) (setq incom t))
                    ((= c 40) (setq depth (+ depth 1)) (setq any t))
                    ((= c 41) (setq depth (- depth 1)))
                    ((= c 32) nil)
                    ((= c 9)  nil)
                    ((= c 10) nil)
                    (t (setq any t)))))
           ;; End of a complete form?
           (when (= c 10)
             (when (if instr nil (if esc nil (if any (<= depth 0) nil)))
               (when (%srepl-form-complete-p *serial-repl-len*)
                 (return *serial-repl-len*))))))))))

;; Depth alone says a line holding only a prefix -- `#+modus', a quote -- is a whole
;; form, and the reader then meets end of file before the datum on the next line (a
;; pasted source file does this at every reader conditional).  So the text must also
;; READ: end of file means keep reading lines.  A false conditional with no form after
;; it (`#+sbcl (x)' alone on modus) therefore waits for the next form, and reads as it.
;; *READ-SUPPRESS*: the trial read interns nothing and runs no #. form.
(defun %srepl-form-complete-p (n)
  (handler-case (let ((*read-suppress* t)) (read-from-string *serial-repl-buf* t nil :end n) t)
    (end-of-file () nil)
    (t () t)))

;;; ===========================================================================
;;; Eval + print
;;; ===========================================================================

;;; PRINT is the CL printer: PRIN1 for a value, PRINC (the report) for an
;;; error.  WRITE-OBJECT, the prelude's boot printer, knows no ratios, prints
;;; :A as A, 4.5 as 4.500000, a structure as #(%STRUCT-INSTANCE ...), a package
;;; as its internal vectors and an error as #(UNDEFINED-FUNCTION ((NAME . SQ))
;;; %CONDITION-MARKER) -- measured on a Mac Classic.  It stays the fallback
;;; for when the printer itself fails.

(defun %srepl-write-via (fn obj budget)
  (let ((s (handler-case (funcall fn obj) (t (c) nil))))
    (if (stringp s)
        (write-string-serial s)
        (progn (setq *write-object-budget* budget)
               (handler-case (write-object obj) (t (c2) (write-string-serial "<unprintable>")))))))

(defun %srepl-report-condition (c)
  (write-string-serial "ERROR: ")
  (%srepl-write-via (function princ-to-string) c 400)
  (write-char-serial 10))

(defun %srepl-eval-print (form)
  (handler-case
      (let ((v (eval form)))
        (%srepl-write-via (function prin1-to-string) v 100000)
        (write-char-serial 10))
    (t (c) (%srepl-report-condition c))))

;;; ===========================================================================
;;; The loop
;;; ===========================================================================

;;; What a board has to say once the console is up, after the banner: nothing by default.
;;; The UEFI x64 image reports how its stub's load of \CORE.BIN went (build-cl-repl-common).
(declaim (overridable %srepl-after-banner))
(defun %srepl-after-banner () nil)

(defun cl-serial-repl ()
  "Interactive CL read-eval-print loop over the serial port.  Never returns."
  (%srepl-init-buf)
  ;; Before the banner: serial drivers send nothing until they see it.
  (handler-case (%console-init) (t (c) nil))
  (write-string-serial "Modus CL REPL (bare metal).  EVAL = MVM-EVAL.")
  (write-char-serial 10)
  (handler-case (%srepl-after-banner) (t (c) nil))
  (loop
    (write-string-serial "> ")
    (let ((n (%srepl-read-form-text)))
      (let ((ok t)
            (form nil))
        (handler-case (setq form (read-from-string *serial-repl-buf* t nil :end n))
          (t (c)
            (setq ok nil)
            ;; what the reader said, not just that it failed
            (write-string-serial "READ-ERROR: ")
            (%srepl-write-via (function princ-to-string) c 2000)
            (write-char-serial 10)))
        (when ok (%srepl-eval-print form))))))
