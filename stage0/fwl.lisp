;;;; fwl.lisp -- the compiler for stage 0's language, FWL, in portable Common Lisp.
;;;;
;;;; FWL is snpfw's small C-like language in Lisp syntax (github.com/modus-lisp/snpfw, at ebc5b6c).  snpfw
;;;; compiles it with a compiler written, and proved correct, in Lean (lean/Snpfw/Fwl/Compile.lean,
;;;; Encode.lean).  This is the same compiler in Lisp: the same code for each construct, the same
;;;; fixed-size encodings, so the same bytes.  It is not proved; what Lean's compiler makes of the same
;;;; source is compared with what this one makes (stage0/test/lean.sh).
;;;;
;;;; The code is meant to be easy to reason about, not fast.  Every variable has a slot in the
;;;; procedure's frame, slot K at [rbp - 8K]; an expression leaves its value in RAX; intermediates are
;;;; pushed; every immediate, displacement and branch offset has its full size.
;;;;
;;;; Values are 64-bit words; conditions stand only where a condition is asked for.  There is no
;;;; recursion and no loop without a bound fixed when it starts, so every procedure ends.
;;;;
;;;;   (import UNIT)                       the procedures of UNIT.fw, beside this file
;;;;   (defconst NAME N)   (deftable NAME (N ...))
;;;;   (defpure NAME ((X u64) ...) EXPR)   (defproc NAME ((X u64) ...) u64|unit FORM ...)
;;;;   + - * bit-and bit-or bit-xor shl shr      = /= < <= > >= not and or (conditions)
;;;;   (let ((X E) ...) FORM ...)  (if C A B)  (when C FORM ...)  (unless C FORM ...)
;;;;   (for (I LO HI) FORM ...)
;;;;   (fold (I LO HI) ((X INIT) ...) (step ... (next E ...)) FORM ...)   a loop that carries variables
;;;;   (tref TABLE I)  (fail CODE)         and calls of earlier procedures and of the *PRIMS*

(defpackage #:fwl (:use #:cl) (:export #:load-unit #:program-code #:image #:*stack-top*))
(in-package #:fwl)

(defstruct unit consts tables procs)      ; alists NAME -> value / words, and a list of PROCs in order
(defstruct proc name params value-p pure body)

;;; A primitive: its name here, how many arguments, whether it has a value, its symbol.  Each is a call of
;;; a few instructions with the arguments in RDI, RSI, RDX and the value in RAX.
(defparameter *prims*
  '((vmgexit-msr 1 t "fw_prim_vmgexit_msr") (pvalidate 3 t "fw_prim_pvalidate")
    (load8 1 t "fw_prim_load8") (load64 1 t "fw_prim_load64") (store8 2 nil "fw_prim_store8")
    (store64 2 nil "fw_prim_store64") (io-out 3 nil "fw_prim_io_out") (io-in 2 t "fw_prim_io_in")
    (handover 2 nil "fw_prim_handover")))
(defparameter *stack-top* #x810000)

(defun bad (fmt &rest args) (error "FWL: ~?" fmt args))
(defun u64-p (n) (typep n '(unsigned-byte 64)))

;;; ------------------------------------------------------------------ reading a unit

(defvar *unit*)
(defvar *proc* nil "the procedure being checked")

(defun find-proc (name) (find name (unit-procs *unit*) :key #'proc-name))
(defun add-proc (p)
  (when (find-proc (proc-name p)) (bad "~A is defined twice" (proc-name p)))
  (setf (unit-procs *unit*) (append (unit-procs *unit*) (list p))))

(defun load-unit (path)
  "The unit in the file PATH.  An import brings a unit's procedures only; its constants stay its own, so
its procedures are kept with them already replaced (RESOLVE)."
  (let ((*unit* (make-unit)))
    (with-open-file (in path)
      (loop for f = (let ((*package* (find-package '#:fwl)) (*read-eval* nil)) (read in nil in))
            until (eq f in)
            do (destructuring-bind (op name &rest rest) f
                 (ecase op
                   (import
                    (dolist (p (unit-procs (load-unit (merge-pathnames
                                                       (concatenate 'string (string-downcase name) ".fw") path))))
                      (unless (find-proc (proc-name p)) (add-proc p))))
                   (defconst (unless (u64-p (first rest)) (bad "constant ~A" name))
                    (push (cons name (first rest)) (unit-consts *unit*)))
                   (deftable (unless (every #'u64-p (first rest)) (bad "table ~A" name))
                    (push (cons name (first rest)) (unit-tables *unit*)))
                   ((defpure defproc) (add-proc (make-checked-proc name rest (eq op 'defpure))))))))
    *unit*))

(defun make-checked-proc (name rest pure)
  (let* ((p (make-proc :name name :pure pure
                       :params (loop for (v type) in (first rest)
                                     do (unless (eq type 'u64) (bad "~A: ~A" name v))
                                     collect v)
                       :value-p (or pure (ecase (second rest) (u64 t) (unit nil)))))
         (body (if pure (rest rest) (cddr rest)))
         (*proc* p)
         (type (check-body body (bind (proc-params p) '()))))
    (when (if (proc-value-p p) (not (member type '(:u64 :any))) (eq type :next)) (bad "~A gives ~A" name type))
    (when (and pure (or (rest body) (not (pure-p (first body))))) (bad "~A is not pure" name))
    (setf (proc-body p) (mapcar #'resolve body))
    p))

(defun resolve (x)
  "X with constants as numbers and each table with its words: (tref NAME I) is (tref (NAME . WORDS) I)."
  (cond ((null x) x)
        ((symbolp x) (let ((c (assoc x (unit-consts *unit*)))) (if c (cdr c) x)))
        ((atom x) x)
        ((eq (first x) 'tref) (list 'tref (assoc (second x) (unit-tables *unit*)) (resolve (third x))))
        ;; an operator, or the name of a binding or a loop's variable; or a list of bindings
        (t (cons (if (consp (first x)) (resolve (first x)) (first x)) (mapcar #'resolve (rest x))))))

;;; ------------------------------------------------------------------ checking
;;; A form's type: :U64, :BOOL (a condition), :UNIT (no value), :NEXT (a step's end), :ANY (it fails).

(defparameter *binops* '((+ . :add) (- . :sub) (* . :mul) (bit-and . :and) (bit-or . :or) (bit-xor . :xor)
                         (shl . :shl) (shr . :shr)))
(defparameter *cmps* '((= . #x94) (/= . #x95) (< . #x92) (<= . #x96) (> . #x97) (>= . #x93))) ; SETcc's opcode
(defvar *carried* nil "in a fold's step: how many values NEXT takes")

(defun pure-p (e)
  (or (atom e)
      (and (not (member (first e) '(fail for fold when unless next)))
           (not (assoc (first e) *prims*))
           (let ((p (find-proc (first e)))) (or (null p) (proc-pure p)))
           (every #'pure-p (rest e)))))

(defun need (type e env)
  (let ((is (check e env)))
    (unless (or (eq is type) (eq is :any)) (bad "~A: ~S is ~A, not ~A" (proc-name *proc*) e is type))))
(defun need-args (op args n env type)
  (unless (= (length args) n) (bad "~A: ~A takes ~D arguments" (proc-name *proc*) op n))
  (dolist (a args) (need type a env)))
(defun bind (names env)
  (dolist (v names env)
    (when (or (member v env) (assoc v (unit-consts *unit*))) (bad "~A: ~A shadows" (proc-name *proc*) v))
    (push v env)))
(defun check-body (forms env)
  (unless forms (bad "~A: an empty body" (proc-name *proc*)))
  (let (type)
    (loop for (f . more) on forms
          do (setf type (check f env))
             (when (and more (eq type :next)) (bad "~A: next must come last" (proc-name *proc*))))
    type))
(defun check-unit (forms env)
  (when (eq (check-body forms env) :next) (bad "~A: a stray next" (proc-name *proc*)))
  :unit)

(defun check (e env)
  (cond
    ((integerp e) (unless (u64-p e) (bad "literal ~D" e)) :u64)
    ((symbolp e)
     (unless (or (member e env) (assoc e (unit-consts *unit*))) (bad "~A: unbound ~A" (proc-name *proc*) e))
     :u64)
    (t (destructuring-bind (op . args) e
         (cond
           ((assoc op *binops*) (need-args op args 2 env :u64) :u64)
           ((assoc op *cmps*) (need-args op args 2 env :u64) :bool)
           ((assoc op *prims*)
            (need-args op args (second (assoc op *prims*)) env :u64)
            (if (third (assoc op *prims*)) :u64 :unit))
           ((find-proc op)
            (need-args op args (length (proc-params (find-proc op))) env :u64)
            (if (proc-value-p (find-proc op)) :u64 :unit))
           (t (check-special op args e env)))))))

(defun check-special (op args e env)
  (case op
    (not (need-args op args 1 env :bool) :bool)
    ((and or)
     (need-args op args 2 env :bool)
     (unless (pure-p (second args)) (bad "~A: an effect in ~S" (proc-name *proc*) e))
     :bool)
    (let
     (dolist (b (first args)) (need :u64 (second b) env) (setf env (bind (list (first b)) env)))
     (check-body (rest args) env))
    (if
     (need :bool (first args) env)
     (let ((a (check (second args) env)) (b (check (third args) env)))
       (cond ((eq a :any) b)
             ((or (eq b :any) (eq a b)) a)
             (t (bad "~A: ~S" (proc-name *proc*) e)))))
    ((when unless) (need :bool (first args) env) (check-unit (rest args) env))
    (for
     (destructuring-bind ((v lo hi) &rest body) args
       (need :u64 lo env) (need :u64 hi env)
       (check-unit body (bind (list v) env))))
    (fold
     (destructuring-bind ((v lo hi) carried (step &rest forms) &rest rest) args
       (let ((names (mapcar #'first carried)))
         (need :u64 lo env) (need :u64 hi env)
         (dolist (c carried) (need :u64 (second c) env))
         (unless (and (eq step 'step)
                      (eq :next (let ((*carried* (length names))) (check-body forms (bind (cons v names) env)))))
           (bad "~A: a fold's step must end in next" (proc-name *proc*)))
         (check-body rest (bind names env)))))
    (next
     (unless *carried* (bad "~A: a stray next" (proc-name *proc*)))
     (need-args op args *carried* env :u64) :next)
    (tref
     (unless (assoc (first args) (unit-tables *unit*)) (bad "no table ~A" (first args)))
     (need :u64 (second args) env) :u64)
    (fail (unless (typep (first args) '(integer 1 255)) (bad "fail ~S" args)) :any)
    (t (bad "~A: unknown operator ~A" (proc-name *proc*) op))))

;;; ------------------------------------------------------------------ to instructions (Compile.lean)
;;; An instruction is a list; branches count instructions, from the next one.  ENV: name -> slot.  N: slots
;;; in use.  DEP: words pushed since the frame was set up, so that RSP can be a multiple of 16 at a call.

(defparameter rax 0) (defparameter rcx 1) (defparameter rsp 4) (defparameter rbp 5) (defparameter rdi 7)
(defparameter *arg-regs* '(7 6 2 1 8 9))  ; RDI RSI RDX RCX R8 R9
(defvar *slots*)                          ; the highest slot used

(defun slot (k) (setf *slots* (max *slots* k)) (* -8 k))
(defun ld (k &optional (r rax)) (list :load r (slot k)))
(defun st (k &optional (r rax)) (list :store (slot k) r))
(defun aligned (dep call) (if (oddp dep) `((:sub-rsp 8) ,call (:add-rsp 8)) (list call)))
(defun value (value-p) (if value-p '() `((:mov-imm ,rax 0))))
(defun bind-slots (names k env) (dolist (v names env) (push (cons v k) env) (incf k)))
(defun pop-slots (n k) (loop for i from (+ n k) above n collect `(:pop ,rax) collect (st i)))
(defun choose (c a b)                     ; the condition's code C, then A if it holds, else B
  `(,@c (:test) (:jz ,(1+ (length a))) ,@a (:jmp ,(length b)) ,@b))

(defun comp-body (forms env n dep) (loop for f in forms append (comp f env n dep)))
(defun comp-args (args env n dep)         ; each one pushed
  (loop for a in args for d from dep append `(,@(comp a env n d) (:push ,rax))))
(defun comp-two (args env n dep)          ; the first in RAX, the second in RCX
  `(,@(comp (first args) env n dep) (:push ,rax) ,@(comp (second args) env n (1+ dep)) (:mov ,rcx ,rax) (:pop ,rax)))

(defun comp-lets (bindings forms env n dep k)
  (if bindings
      `(,@(comp (second (first bindings)) env n dep) ,(st (1+ n))
        ,@(comp-lets (rest bindings) forms (acons (first (first bindings)) (1+ n) env) (1+ n) dep k))
      (funcall k forms env n dep)))

(defun comp-fold (args env n dep k)
  "The carried values in slots N+1 to N+M, then the index and the bound; K compiles what follows the loop."
  (destructuring-bind ((v lo hi) carried (step &rest forms) &rest rest) args
    (declare (ignore step))
    (let* ((names (mapcar #'first carried)) (m (length names)) (i (+ n m 1))
           (body (comp-step forms (bind-slots names (1+ n) (acons v i env)) (1+ i) dep m)))
      `(,@(comp lo env n dep) ,(st i) ,@(comp hi env i dep) ,(st (1+ i))
        ,@(comp-args (mapcar #'second carried) env (1+ i) dep) ,@(pop-slots n m)
        ,(ld i) (:cmp-mem ,(slot (1+ i))) (:jae ,(+ (length body) (* 2 m) 2))
        ,@body ,@(pop-slots n m) (:inc-mem ,(slot i)) (:jmp ,(- (+ (length body) (* 2 m) 5)))
        ,@(funcall k rest (bind-slots names (1+ n) env) (+ n m) dep)))))

(defun comp-step (forms env n dep m)
  "A fold's step, which ends with the M values of its NEXT pushed."
  (destructuring-bind (f . more) forms
    (if more
        (append (comp f env n dep) (comp-step more env n dep m))
        (flet ((k (forms env n dep) (comp-step forms env n dep m)))
          (ecase (first f)
            (next (comp-args (rest f) env n dep))
            (let (comp-lets (second f) (cddr f) env n dep #'k))
            (if (choose (comp-cond (second f) env n dep) (k (list (third f)) env n dep) (k (list (fourth f)) env n dep)))
            (fold (comp-fold (rest f) env n dep #'k))
            (fail (append (comp f env n dep) (comp-args (make-list m :initial-element 0) env n dep))))))))

(defun comp-cond (c env n dep)            ; 1 or 0 in RAX
  (destructuring-bind (op . args) c
    (flet ((c (x) (comp-cond x env n dep)))
      (case op
        (not `(,@(c (first args)) (:xor1)))
        ((and or) (let ((b (c (second args))))
                    `(,@(c (first args)) (:test) (,(if (eq op 'and) :jz :jnz) ,(length b)) ,@b)))
        (t `(,@(comp-two args env n dep) (:cmp) (:setcc ,(cdr (assoc op *cmps*)))))))))

(defun comp-call (name args env n dep)
  "SysV: the arguments into slots, left to right; the 7th on pushed, last first; the first six into registers."
  (let* ((k (length args)) (on-stack (max 0 (- k 6))) (pad (mod (+ dep on-stack) 2)) (inner 0))
    `(,@(loop for a in args for s from n
              append (let ((*slots* s))
                       (prog1 (comp a env s dep) (setf inner (max inner (- *slots* s)))))
              collect (st (1+ s)))
      ,@(progn (slot (+ n k inner)) (when (= pad 1) '((:sub-rsp 8)))) ; Lean's count of the slots
      ,@(loop for i from k above 6 collect (ld (+ n i)) collect `(:push ,rax))
      ,@(loop for r in *arg-regs* for i from 1 to k collect (ld (+ n i) r))
      (:call ,name) (:add-rsp ,(* 8 (+ on-stack pad))))))

(defun comp (e env n dep)
  (cond
    ((integerp e) `((:mov-imm ,rax ,e)))
    ((symbolp e) (list (ld (cdr (assoc e env)))))
    (t (destructuring-bind (op . args) e
         (cond
           ((assoc op *binops*) `(,@(comp-two args env n dep) (:alu ,(cdr (assoc op *binops*)))))
           ((assoc op *prims*)
            (destructuring-bind (arity value-p symbol) (rest (assoc op *prims*))
              `(,@(comp-args args env n dep)
                ,@(loop for i from arity above 0 collect `(:pop ,(nth (1- i) *arg-regs*)))
                ,@(aligned dep `(:call ,symbol)) ,@(value value-p))))
           (t (comp-special op args env n dep)))))))

(defun comp-special (op args env n dep)
  (case op
    (let (comp-lets (first args) (rest args) env n dep #'comp-body))
    (if (choose (comp-cond (first args) env n dep) (comp (second args) env n dep) (comp (third args) env n dep)))
    (when (let ((body (comp-body (rest args) env n dep)))
            `(,@(comp-cond (first args) env n dep) (:test) (:jz ,(length body)) ,@body ,@(value nil))))
    (unless (comp `(when (not ,(first args)) ,@(rest args)) env n dep))
    (for (destructuring-bind ((v lo hi) &rest forms) args
           (let ((body (comp-body forms (acons v (1+ n) env) (+ n 2) dep)))
             `(,@(comp lo env n dep) ,(st (+ n 1)) ,@(comp hi env (1+ n) dep) ,(st (+ n 2))
               ,(ld (+ n 1)) (:cmp-mem ,(slot (+ n 2))) (:jae ,(+ (length body) 2))
               ,@body (:inc-mem ,(slot (+ n 1))) (:jmp ,(- (+ (length body) 5))) ,@(value nil)))))
    (fold (comp-fold args env n dep #'comp-body))
    (tref `(,@(comp (second args) env n dep) (:cmp-imm ,(length (rest (first args)))) (:jae 2)
            (:load-tab ,(first args)) (:jmp 1) ,@(value nil))) ; past its end: 0
    (fail `((:mov-imm ,rdi ,(first args)) ,@(aligned dep '(:call "fw_prim_fail"))))
    (t (comp-call op args env n dep))))

(defun comp-proc (p)
  (let* ((params (proc-params p)) (k (length params)) (*slots* k)
         (code (comp-body (proc-body p) (bind-slots params 1 '()) k 0)))
    `((:push ,rbp) (:mov ,rbp ,rsp) (:sub-rsp ,(* 8 (+ *slots* (mod *slots* 2))))
      ,@(loop for i from 1 to k
              when (> i 6) collect `(:load ,rax ,(+ 16 (* 8 (- i 7)))) and collect (st i)
              else collect (st i (nth (1- i) *arg-regs*)))
      ,@code ,@(value (proc-value-p p)) (:mov ,rsp ,rbp) (:pop ,rbp) (:ret))))

(defun program-code (unit main)
  "The instructions of UNIT's procedures, in order, then the entry: the stack, a call of MAIN and, should it
return, a stop.  Second value: the procedures' names and ENTRY, each with its first instruction."
  (let ((code '()) (at '()))
    (dolist (p (unit-procs unit))
      (push (cons (proc-name p) (length code)) at)
      (setf code (append code (comp-proc p))))
    (push (cons 'entry (length code)) at)
    (values (append code `((:mov-imm ,rsp ,*stack-top*) (:call ,main) (:mov ,rdi ,rax) (:call "fw_prim_fail")))
            (nreverse at))))

;;; ------------------------------------------------------------------ to bytes (Encode.lean)

(defun le (k n) (loop for i below k collect (ldb (byte 8 (* 8 i)) n)))
(defun rex (reg rm) (+ #x48 (* 4 (ash reg -3)) (ash rm -3)))
(defun modrm (md reg rm) (+ (* 64 md) (* 8 (logand reg 7)) (logand rm 7)))

(defun encode (i here index at sym)
  "The bytes of I, instruction number INDEX, at address HERE.  AT gives an instruction's address, SYM a name's."
  (destructuring-bind (op &optional a b) i
    (flet ((rel (size target) (le 4 (- target (+ here size))))
           (to (n) (funcall at (+ index 1 n))))
      (ecase op
        (:mov-imm `(,(rex 0 a) ,(+ #xB8 (logand a 7)) ,@(le 8 b)))
        (:mov `(,(rex b a) #x89 ,(modrm 3 b a)))
        (:load `(,(rex a 0) #x8B ,(modrm 2 a rbp) ,@(le 4 b)))
        (:store `(,(rex b 0) #x89 ,(modrm 2 b rbp) ,@(le 4 a)))
        (:push `(,@(when (> a 7) '(#x41)) ,(+ #x50 (logand a 7))))
        (:pop `(,@(when (> a 7) '(#x41)) ,(+ #x58 (logand a 7))))
        (:alu (ecase a                                ; op rax, rcx (the shifts: by cl)
                (:add '(#x48 #x01 #xC8)) (:sub '(#x48 #x29 #xC8)) (:mul '(#x48 #x0F #xAF #xC1))
                (:and '(#x48 #x21 #xC8)) (:or '(#x48 #x09 #xC8)) (:xor '(#x48 #x31 #xC8))
                (:shl '(#x48 #xD3 #xE0)) (:shr '(#x48 #xD3 #xE8))))
        (:sub-rsp `(#x48 #x81 #xEC ,@(le 4 a)))
        (:add-rsp `(#x48 #x81 #xC4 ,@(le 4 a)))
        (:call `(#xE8 ,@(rel 5 (funcall sym a))))
        (:cmp '(#x48 #x39 #xC8))                      ; cmp rax, rcx
        (:setcc `(#x0F ,a #xC0 #x0F #xB6 #xC0))       ; setcc al; movzx eax, al
        (:xor1 '(#x83 #xF0 #x01))                     ; xor eax, 1
        (:test '(#x85 #xC0))                          ; test eax, eax
        (:jz `(#x0F #x84 ,@(rel 6 (to a))))
        (:jnz `(#x0F #x85 ,@(rel 6 (to a))))
        (:jae `(#x0F #x83 ,@(rel 6 (to a))))
        (:jmp `(#xE9 ,@(rel 5 (to a))))
        (:cmp-mem `(#x48 #x3B #x85 ,@(le 4 a)))       ; cmp rax, [rbp + a]
        (:inc-mem `(#x48 #x83 #x85 ,@(le 4 a) 1))     ; add qword [rbp + a], 1
        (:cmp-imm `(#x48 #x3D ,@(le 4 a)))            ; cmp rax, a
        (:load-tab `(#x48 #x8D #x0D ,@(rel 7 (funcall sym a)) #x48 #x8B #x04 #xC1)) ; rcx = table; rax = [rcx + 8 rax]
        (:ret '(#xC3))))))

(defun image (code starts routines base &optional externals)
  "The bytes of CODE at the address BASE, then ROUTINES, then the tables it reads, each at a multiple of 8.
STARTS: the procedures' first instructions; ROUTINES: (SYMBOL BYTE ...) for the primitives, in order;
EXTERNALS: an alist of the addresses of any that are elsewhere.  Second value: every name's address."
  (let* ((n (length code)) (at (make-array (1+ n))) (syms (reverse externals)) (tables '()) (end base))
    (loop for i in code for k from 0
          do (setf (aref at k) end)
             (incf end (length (encode i 0 k (constantly 0) (constantly 0))))
             (when (eq (first i) :load-tab) (pushnew (second i) tables)))
    (setf (aref at n) end)
    (loop for (name . k) in starts do (push (cons name (aref at k)) syms))
    (loop for (name . bytes) in routines do (push (cons name end) syms) (incf end (length bytes)))
    (let ((table-bytes
            (loop for tb in (reverse tables)
                  for pad = (mod (- base end) 8)
                  do (push (cons tb (+ end pad)) syms) (incf end (+ pad (* 8 (length (rest tb)))))
                  append (make-list pad :initial-element 0)
                  append (loop for w in (rest tb) append (le 8 w)))))
      (values (append (loop for i in code for k from 0
                            append (encode i (aref at k) k (lambda (j) (aref at j))
                                           (lambda (s) (or (cdr (assoc s syms :test #'equal)) (bad "no address for ~S" s)))))
                      (loop for r in routines append (rest r))
                      table-bytes)
              (loop for (name . a) in (reverse syms) collect (cons (if (consp name) (first name) name) a))))))
