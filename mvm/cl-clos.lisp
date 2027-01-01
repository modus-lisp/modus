;;;; cl-clos.lisp — Minimal CLOS implementation
;;;; Part of the Modus CL runtime. Depends on cl-eval.lisp.

(in-package :modus.runtime)

;;; ===================================================
;;; Minimal CLOS implementation for ANSI test suite
;;; ===================================================

;; Class registry: alist of (class-name . cls-array)
;; cls-array: #(%clos-class name slot-names-list supers cpl)
;;   slot [0] = '%clos-class
;;   slot [1] = name (symbol)
;;   slot [2] = slot-names (list)
;;   slot [3] = direct supers (list of class-names)
;;   slot [4] = CPL (list of class-names, most-specific first)
(defvar *clos-classes* nil)

;; Per-class slot info registry: alist of
;;   (class-name . (initarg-map . initform-map))
;; initarg-map: list of (initarg-string-name . slot-name-symbol)
;; initform-map: list of (slot-name-symbol . thunk-fn)
;; Populated by %register-clos-slot-info from the SBCL-side defclass rewriter.
(defvar *clos-slot-info* nil)

;; Per-class default-initargs registry: alist
;;   (class-name . initarg-thunks)
;; initarg-thunks: list of (initarg-key . thunk-fn) pairs.  Per CLHS 7.1.4,
;; the value form is re-evaluated each time make-instance is called, hence
;; the 0-arity thunks.
(defvar *clos-default-initargs* nil)

;; T only while a MAKE-INSTANCE entry path runs SHARED-INITIALIZE, so the
;; default-initargs get applied.  Bare SHARED-INITIALIZE / REINITIALIZE-
;; INSTANCE leave it NIL (defvar default — see CLAUDE.md item 7) so they do
;; NOT apply default-initargs (CLHS 7.1.4).
(defvar *clos-applying-defaults* nil)

;; slot-unbound methods: list of (class-name slot-spec fn)
;; slot-spec: nil = any slot; symbol = that specific slot name
(defvar *slot-unbound-methods* nil)

;; Unbound slot sentinel: fixnum -999.
;; Using a fixnum literal avoids SYMBOL-VALUE call clobbering arr-reg
;; in variable-index aset during %make-instance initialization loop.
(defvar *%unbound-slot* -999)

;; Generic function registry: alist of (name . gf-object)
;; gf-object is a vector: #(%generic-function name lambda-list methods-alist combination)
;;   methods-alist: list of (qualifier specializer-list . fn)
(defvar *generic-functions* nil)

;; Method combination registry: alist of (name . mc-object)
;; mc-object: list (name operator identity-with-one-argument)
(defvar *method-combinations* nil)

;; Default-primary registry: alist of (gf-name . symbol-naming-default-fn).
;; Looked up by %gf-dispatch-standard when an applicable method list contains
;; only auxiliary methods (:before / :after / :around).  Per CLHS, the
;; standard system-supplied primary still runs in that case — fixing
;; shared-initialize.7.x / 8.x, change-class.5.x and similar tests that
;; would otherwise hit "no applicable primary method".
(defvar *gf-default-primaries* nil)

;; Dynamic variable for call-next-method chain
;; Holds: list of (qualifier specializer-list . fn) remaining
(defvar *%next-methods* nil)
;; Dynamic variable for current method's args (for call-next-method with no args)
(defvar *%current-gf-args* nil)
;; Dynamic variable for the GF object currently being dispatched.  Set at the
;; top of each %gf-dispatch-* entry so CALL-NEXT-METHOD with replacement args
;; can recompute the applicable-method set and enforce CLHS 7.6.6.2 (the new
;; argument set must yield the same ordered applicable methods).
(defvar *%current-gf* nil)

;;; ============================================================
;;; Built-in class precedence hierarchy
;;; Used for dispatch on non-CLOS objects
;;; ============================================================

;; Returns the CPL (list of class names, most-specific first)
;; for a built-in type determined from an object
(defun %builtin-cpl (type-name)
  "Return CPL for a built-in type name."
  (cond
    ((eq type-name 'integer)   '(integer rational real number t))
    ((eq type-name 'ratio)     '(ratio rational real number t))
    ((eq type-name 'rational)  '(rational real number t))
    ((eq type-name 'float)     '(float real number t))
    ((eq type-name 'real)      '(real number t))
    ((eq type-name 'complex)   '(complex number t))
    ((eq type-name 'number)    '(number t))
    ((eq type-name 'string)    '(string vector array sequence t))
    ;; VECTOR/ARRAY CPLs append STRUCTURE-OBJECT + STANDARD-OBJECT:
    ;; Modus struct instances are markerless plain arrays (defstruct
    ;; emits bare make-array), indistinguishable from vectors.  Before
    ;; %type-of-for-dispatch knew about vectors at all, BOTH dispatched
    ;; as STANDARD-OBJECT — so make-load-form's STRUCTURE-OBJECT /
    ;; STANDARD-OBJECT methods matched struct objects.  Keeping those
    ;; in the CPL (after the array classes) preserves that matching
    ;; while letting (y array)/(y vector) specializers work
    ;; (defgeneric.33).
    ((eq type-name 'vector)
     '(vector array sequence structure-object standard-object t))
    ((eq type-name 'bit-vector) '(bit-vector vector array sequence t))
    ((eq type-name 'array)
     '(array structure-object standard-object t))
    ((eq type-name 'condition) '(condition standard-object t))
    ((eq type-name 'cons)      '(cons list sequence t))
    ;; READTABLE is a direct subclass of T (CLHS 4.3.1) — deliberately NOT
    ;; (readtable cons list sequence t): it is not a list, even though its
    ;; Modus representation is a tagged cons.
    ((eq type-name 'readtable) '(readtable t))
    ;; HASH-TABLE likewise: a tagged cons underneath, a distinct class above.
    ((eq type-name 'hash-table) '(hash-table t))
    ((eq type-name 'list)      '(list sequence t))
    ((eq type-name 'null)      '(null symbol list sequence t))
    ((eq type-name 'symbol)    '(symbol t))
    ((eq type-name 'character) '(character t))
    ((eq type-name 'function)  '(function t))
    ((eq type-name 'boolean)   '(boolean symbol t))
    ((eq type-name 'standard-generic-function)
     '(standard-generic-function generic-function function t))
    ((eq type-name 'standard-method) '(standard-method method standard-object t))
    ((member type-name '(broadcast-stream concatenated-stream echo-stream
                         file-stream string-stream synonym-stream two-way-stream))
     (list type-name 'stream 't))
    (t                         (list type-name 't))))

(defun %type-of-for-dispatch (obj)
  "Return the most-specific built-in class name for OBJ."
  (cond
    ((null obj)        'null)
    ((eq obj t)        'boolean)
    ((fixnump obj)     'integer)
    ((stringp obj)     'string)
    ((characterp obj)  'character)
    ((symbolp obj)     'symbol)
    ;; ratio check before general cons (ratiop also checks consp)
    ((ratiop obj)      'ratio)
    ;; float check — floatp-impl checks for float objects
    ((floatp-impl obj) 'float)
    ;; complex: 3-slot %complex-marker array (cl-sequences.lisp).
    ;; Without this case complex args fell through to standard-object
    ;; and GF methods specialized on COMPLEX / NUMBER never matched
    ;; (dg-mc.N.6/.8 once complex literals stopped compiling as 0).
    ((%complex-p obj)  'complex)
    ;; READTABLE is a distinct built-in class (CLHS 4.3.1 / the type
    ;; hierarchy), not a LIST — its Modus representation just happens to be
    ;; a tagged cons.  Without this it dispatched as CONS, so a
    ;; `(defmethod f ((rt readtable) …))` was never applicable:
    ;; named-readtables' DEFREADTABLE does
    ;;   (setf (documentation readtable 'readtable) docstring)
    ;; against (defmethod (setf documentation) (d (readtable readtable) …)),
    ;; which failed with "no applicable method for (SETF DOCUMENTATION)".
    ;; Must precede the CONSP branch, like the RATIO / COMPLEX cases above.
    ((readtablep obj)  'readtable)
    ;; HASH-TABLE: a tagged cons (alist . (%ht-tag . meta)), so it too must
    ;; precede CONSP -- jzon's (defmethod write-value (w (v hash-table))) was
    ;; never applicable and every JSON object was written as a list.
    ((hash-table-p obj) 'hash-table)
    ;; Packages, random states and streams are tagged conses too, each a
    ;; class of its own (upstream PACKAGE-CPL, RANDOM-STATE-CPL, the stream
    ;; CPL tests): they dispatched as CONS.
    ((packagep obj)     'package)
    ((random-state-p obj) 'random-state)
    ;; a method record is a cons too (STANDARD-METHOD-CPL)
    ((%standard-method-p obj) 'standard-method)
    ((streamp obj)
     (cond ((broadcast-stream-p obj) 'broadcast-stream)
           ((concatenated-stream-p obj) 'concatenated-stream)
           ((echo-stream-p obj) 'echo-stream)
           ((synonym-stream-p obj) 'synonym-stream)
           ((two-way-stream-p obj) 'two-way-stream)
           ((string-stream-p obj) 'string-stream)
           ((file-stream-p obj) 'file-stream)
           (t 'stream)))
    ((consp obj)       'cons)
    ;; conditions — detectable via the condition-type registry; their
    ;; CPL keeps STANDARD-OBJECT so methods that matched under the old
    ;; blanket fallback still match (make-load-form.6/9).
    ((%condition-p obj) 'condition)
    ;; struct instances carry a %struct-instance marker in slot 0; their
    ;; most-specific "class" is their struct type-name.  Must precede the
    ;; vector/array cases (a struct instance is a #x32 array).
    ((%struct-instance-p obj) (%struct-type-name obj))
    ;; FUNCTIONS -- lambdas, closures, #'CAR, user defuns.  There was no
    ;; branch, so every function dispatched as STANDARD-OBJECT and a method
    ;; specialized on FUNCTION was never applicable.  cl-ppcre's SCAN has a
    ;; (regex function) method for the closure CREATE-SCANNER returns; the
    ;; closure fell through to the (regex t) default, which PARSED it as a
    ;; regex string: "Unknown token #<closure> in parse tree" -- every
    ;; ALL-MATCHES / REGEX-REPLACE on the library ladder.
    ((%generic-function-p obj) 'standard-generic-function)
    ((functionp obj)   'function)
    ((bignump obj)     'integer)
    ;; vectors / arrays — without these every array dispatched as
    ;; STANDARD-OBJECT, so methods specialized on (y array) / (y vector)
    ;; were never applicable (defgeneric.33).  CLOS instances never
    ;; reach here (%obj-cpl handles them first).
    ((bit-vector-p obj) 'bit-vector)
    ((vectorp obj)     'vector)
    ((arrayp obj)      'array)
    (t 'standard-object)))

(defun %obj-class-name (obj)
  "Return most-specific class name for OBJ (CLOS or built-in)."
  (cond ((%clos-instance-p obj) (%inst-key obj))
        ((%fin-p obj) (%inst-key (%fin-instance obj)))
        (t (%type-of-for-dispatch obj))))

(defun %obj-cpl (obj)
  "Return CPL for OBJ as list of class names."
  (cond
    ;; a funcallable instance: its class's CPL, and FUNCTION -- as SBCL's,
    ;; (... FUNCALLABLE-STANDARD-OBJECT FUNCTION STANDARD-OBJECT ... T)
    ((%fin-p obj)
     (let* ((cpl (%obj-cpl (%fin-instance obj)))
            (add (append (unless (member 'funcallable-standard-object cpl)
                           (list 'funcallable-standard-object))
                         (unless (member 'function cpl) (list 'function))))
            (at (position 'standard-object cpl)))
       (cond ((null add) cpl)
             (at (append (subseq cpl 0 at) add (nthcdr at cpl)))
             (t (append (butlast cpl) add (last cpl))))))
    ((%clos-instance-p obj)
     (let ((cls-name (%inst-key obj)))
       (let ((cls (%find-clos-class cls-name)))
         (if cls
           (aref cls 4)
           (list cls-name 't)))))
    ;; A class dispatches as an instance of its metaclass, the CLASS-OF
    ;; answer: a method on STANDARD-CLASS (change-class.6.x), BUILT-IN-CLASS
    ;; or CLASS must apply to it (upstream BUILT-IN-CLASS-CPL).
    ((or (%clos-class-p obj) (%class-proxy-p obj))
     (let ((m (%class-metaclass-name obj)))
       (if (eq m 'funcallable-standard-class)
           (cons m '(standard-class class standard-object t))       ; its superclass here
           (cons m '(class standard-object t)))))
    ;; Struct instance: type-name chain + STRUCTURE-OBJECT STANDARD-OBJECT T.
    ;; Must precede the builtin-cpl fallback — %type-of-for-dispatch returns
    ;; the bare struct type-name, and %builtin-cpl's default would drop the
    ;; structure-object/standard-object tail that make-load-form's default
    ;; method (and any STRUCTURE-OBJECT specializer) dispatches on.
    ((%struct-instance-p obj)
     (%struct-cpl obj))
    ;; Condition: its OWN type and every ancestor from the condition
    ;; registry, then STANDARD-OBJECT T (kept for make-load-form.6/9, see
    ;; %type-of-for-dispatch).  The fallback below knew only CONDITION, so a
    ;; method on ARITHMETIC-ERROR / ERROR / SERIOUS-CONDITION never applied
    ;; to an arithmetic-error: class-precedence-lists 62 of 71 failed.
    ((%condition-p obj)
     (let ((cpl (%condition-all-parents (%condition-type-name obj))))
       (unless (member 'condition cpl) (setq cpl (append cpl (list 'condition))))
       (append cpl (list 'standard-object 't))))
    (t
     (%builtin-cpl (%type-of-for-dispatch obj)))))

(defun %clos-instance-p (x)
  "True if X is a CLOS instance array."
  (if (or (fixnump x) (consp x) (null x)) nil
    (if (= (obj-subtag x) #x32)
      (if (>= (array-length x) 2)
        (eq (aref x 0) '%clos-instance)
        nil)
      nil)))

;;; ============================================================
;;; FUNCALLABLE INSTANCES (AMOP; SBCL's SB-MOP:FUNCALLABLE-STANDARD-CLASS).
;;;
;;; An object that is a function and an instance at once: FUNCALL, APPLY and
;;; FUNCTIONP take it as a function, CLASS-OF, SLOT-VALUE, TYPEP and method
;;; dispatch as an instance of its class, and SET-FUNCALLABLE-INSTANCE-
;;; FUNCTION changes what calling THIS object does -- its identity never
;;; changes.  An instance of a class whose metaclass is FUNCALLABLE-STANDARD-
;;; CLASS is one.
;;;
;;; It is a closure, so every function path takes it with no change: the code
;;; of %FIN-CLOSURE's one lambda, closed over ONE value -- (function . instance),
;;; the instance an ordinary %CLOS-INSTANCE vector holding its class and slots.
;;; One captured value, so its place in the closure's environment is not a
;;; question of the compiler's capture order.  Every funcallable instance
;;; shares that lambda's code, which is how one is known (%FIN-P).  Where the CLOS paths below take an
;;; instance, they take a funcallable one's vector -- and give back the object
;;; itself wherever they give back the instance.

(defvar *%fin-code* nil
  "The code every funcallable instance runs: %FIN-CLOSURE's lambda.  Learned
   the first time %FIN-P is asked on the main thread (a worker's object must
   not reach a global; the code is image code and is not one, but the main
   thread is where it is cached all the same).")

(defun %fin-no-function (&rest args)
  (declare (ignore args))
  (error "This funcallable instance has no function: SET-FUNCALLABLE-INSTANCE-FUNCTION was never called on it."))

(defun %fin-closure (data)
  (lambda (&rest args) (apply (or (car data) (function %fin-no-function)) args)))

(defun %fin-code ()
  (or *%fin-code*
      (let ((c (%prim-aref (%fin-closure (cons nil nil)) 0)))
        (when (%gf-cache-writable-p) (setq *%fin-code* c))
        c)))

(defun %fin-p (x)
  "True of a funcallable instance.  Only a closure can be one: a compiled
   function's or generic function's object (low tag 3) has no slot 0."
  (and (= (%lowtag x) 9) (= (obj-subtag x) #x52)
       (eq (%prim-aref x 0) (%fin-code))))

(defun %fin-instance (fin)
  "The instance vector -- class and slots -- of funcallable instance FIN."
  (cdr (car (%prim-aref fin 1))))

(defun %fin-unwrap (x)
  "X, or its instance vector when X is a funcallable instance."
  (if (%fin-p x) (%fin-instance x) x))

(defun %make-fin (instance)
  "A funcallable instance around INSTANCE, with no function yet."
  (%fin-closure (cons nil instance)))

(defun set-funcallable-instance-function (fin function)
  "Make calling FIN call FUNCTION."
  (unless (%fin-p fin)
    (error 'type-error :datum fin :expected-type 'funcallable-standard-object))
  (setf (car (car (%prim-aref fin 1))) function)
  function)

(defvar *%funcallable-classes* nil
  "Names of the classes DEFCLASS gave the metaclass FUNCALLABLE-STANDARD-CLASS.")

(defun %register-clos-funcallable (name funcallable-p)
  "Record whether NAME's DEFCLASS named FUNCALLABLE-STANDARD-CLASS its metaclass."
  (setq *%funcallable-classes* (remove name *%funcallable-classes*))
  (when funcallable-p (setq *%funcallable-classes* (cons name *%funcallable-classes*)))
  name)

(defun %class-funcallable-p (class-name)
  "True when instances of CLASS-NAME are funcallable: it, or a class it
   inherits from, has the metaclass FUNCALLABLE-STANDARD-CLASS (SBCL requires
   a funcallable class's subclasses to be funcallable too)."
  (and *%funcallable-classes*
       (or (member class-name *%funcallable-classes*)
           (dolist (c (%clos-class-cpl-names class-name) nil)
             (when (member c *%funcallable-classes*) (return t))))
       t))

(defun %funcallable-class-names ()
  "The two class names, as cl-clos spells them, for SB-MOP to export."
  (list 'funcallable-standard-class 'funcallable-standard-object))

(defun %ensure-funcallable-classes ()
  "Boot: make FUNCALLABLE-STANDARD-OBJECT and FUNCALLABLE-STANDARD-CLASS."
  (unless (%find-clos-class 'funcallable-standard-object)
    (%defclass 'funcallable-standard-object nil '(standard-object)))
  (unless (%find-clos-class 'funcallable-standard-class)
    (%defclass 'funcallable-standard-class nil '(standard-class))))

(defun %clos-class-p (x)
  "True if X is a CLOS class descriptor array."
  (if (or (fixnump x) (consp x) (null x)) nil
    (if (= (obj-subtag x) #x32)
      (if (>= (array-length x) 2)
        (eq (aref x 0) '%clos-class)
        nil)
      nil)))

;;; ============================================================
;;; CLASS IDENTITY (CLHS 4.3.6, CLASS-NAME, (SETF FIND-CLASS)).
;;;
;;; A class's slot 1 is its KEY: the symbol every name-keyed registry (slot
;;; info, CPLs, default initargs, class slots, plans) files it under -- its
;;; name, normally.  An instance's slot 1 is its CLASS OBJECT (a symbol for
;;; the built-in shapes, pathnames).  The class's NAME, as CLASS-NAME answers
;;; it, is the key unless (SETF CLASS-NAME) gave it another.
;;;
;;; When a class stops being the class its name names -- renamed, or its name
;;; given to another class / to NIL by (SETF FIND-CLASS) -- it is DETACHED: it
;;; moves to a fresh uninterned key with its registry entries, so a later
;;; DEFCLASS of the name makes a new class and the old one's instances keep
;;; theirs (CLASS-0309..0311, TYPE-OF.8/9).
;;; ============================================================

(defun %inst-key (obj)
  "The registry key of instance OBJ's class."
  (let ((c (aref obj 1)))
    (if (%clos-class-p c) (aref c 1) c)))

(defun %inst-class (obj)
  "Instance OBJ's class object."
  (let ((c (aref obj 1)))
    (if (%clos-class-p c) c (%find-clos-class c))))

(defvar *%class-names* nil
  "Alist (class-object . name) for classes whose name is not their key.  An
   alist, not an EQ table: a copying collector moves the class objects.")

(defun %class-visible-name (cls)
  (let ((e (and (boundp '*%class-names*) *%class-names*
                (assoc cls *%class-names* :test #'eq))))
    (if e (cdr e) (aref cls 1))))

(defun %clos-registry-copy (alist from to)
  "ALIST with an entry for TO copied from FROM's, if FROM has one."
  (let ((e (assoc from alist :test #'eq)))
    (if e (cons (cons to (cdr e)) alist) alist)))

(defvar *%clos-detached-keys* nil
  "The fresh keys detached classes moved to (not found by name hash).")

(defun %clos-detached-key-p (k)
  ;; read guarded: class lookups run at boot, before DEFVAR values are stored
  (and (boundp '*%clos-detached-keys*) *%clos-detached-keys*
       (member k *%clos-detached-keys* :test #'eq) t))

(defun %clos-detach (cls)
  "Move CLS to a fresh key (see above), unless it has one already."
  (let ((k (aref cls 1)))
    (when (and (symbolp k) k (not (%clos-detached-key-p k)))
      (let ((nk (make-symbol (symbol-name k))))
        (setq *%clos-detached-keys*
              (cons nk (if (boundp '*%clos-detached-keys*) *%clos-detached-keys* nil)))
        (unless (and (boundp '*%class-names*) (assoc cls *%class-names* :test #'eq))
          (setq *%class-names* (cons (cons cls k) (if (boundp '*%class-names*) *%class-names* nil))))
        (setq *clos-slot-info* (%clos-registry-copy *clos-slot-info* k nk))
        (setq *clos-default-initargs* (%clos-registry-copy *clos-default-initargs* k nk))
        (setq *clos-class-slots* (%clos-registry-copy *clos-class-slots* k nk))
        (setq *clos-direct-slots* (%clos-registry-copy *clos-direct-slots* k nk))
        (let ((vals nil))
          (dolist (e *clos-class-slot-values*)
            (when (eq (car (car e)) k)
              (push (cons (cons nk (cdr (car e))) (cdr e)) vals)))
          (setq *clos-class-slot-values* (append vals *clos-class-slot-values*)))
        (let ((cpl (aref cls 4)))
          (when (and (consp cpl) (eq (car cpl) k))
            (aset cls 4 (cons nk (cdr cpl)))))
        (aset cls 1 nk)
        (setq *clos-classes* (cons (cons nk cls) *clos-classes*))
        (setq *clos-find-memo* nil)
        (%clos-reg-memo-drop)
        (setq *gf-cache-epoch* (+ (%gf-cache-epoch) 1))))
    cls))

(defun %set-class-name (cls new)
  "(SETF CLASS-NAME): CLS keeps its key (detached) and is called NEW."
  (%clos-detach cls)
  (let ((e (assoc cls *%class-names* :test #'eq)))
    (if e
        (setf (cdr e) new)
        (setq *%class-names* (cons (cons cls new) *%class-names*))))
  new)

;;; ============================================================
;;; Class registration with inheritance + CPL computation
;;; ============================================================

(defun %cpl-head-in-tail-p (head lists)
  "True iff HEAD appears in the tail (cdr) of any list in LISTS."
  (let ((cur lists) (found nil))
    (loop
      (when (null cur) (return found))
      (when (member head (cdr (car cur)) :test #'eq)
        (setq found t)
        (return found))
      (setq cur (cdr cur)))))

(defun %cpl-merge (lists)
  "C3 merge of multiple precedence lists.  Returns merged CPL.
   At each step, pick the first list's head that doesn't appear in
   the tail of any other list, append to result, remove from heads
   of all lists.  Repeat until all lists are empty."
  ;; A precedence list names each class once; %BUILTIN-CPL of T is (T T),
  ;; whose T would sit in its own tail and stop the merge.
  (setq lists (mapcar (lambda (l) (remove-duplicates l :test #'eq :from-end t)) lists))
  (let ((result nil))
    (loop
      ;; Drop empty lists.
      (let ((non-empty nil) (cur lists))
        (loop
          (when (null cur) (return nil))
          (when (consp (car cur)) (setq non-empty (cons (car cur) non-empty)))
          (setq cur (cdr cur)))
        (setq lists (nreverse non-empty)))
      (when (null lists) (return (nreverse result)))
      ;; Find a good head — head of some list, not in tail of any other.
      (let ((found nil) (cur lists))
        (loop
          (when (null cur) (return nil))
          (when (null found)
            (let ((cand (car (car cur))))
              (unless (%cpl-head-in-tail-p cand lists)
                (setq found cand))))
          (setq cur (cdr cur)))
        (when (null found)
          ;; Inconsistent precedence graph: no class precedence list exists
          ;; (CLHS 4.3.5; DEFCLASS.FORWARD-REF.4).  It used to fall back to
          ;; the first head, silently.
          (error "Inconsistent class precedence: no class can come next among ~S"
                 (mapcar #'car lists)))
        (setq result (cons found result))
        ;; Remove found from heads of all lists.
        (setq lists (mapcar (lambda (lst)
                              (if (eq (car lst) found) (cdr lst) lst))
                            lists))))))

(defun %compute-cpl (name supers)
  "The class precedence list of NAME with direct superclasses SUPERS, by CLHS
   4.3.5: the topological sort of the local precedence orders of NAME and all
   its superclasses; among several classes free to come next, the one with a
   direct subclass rightmost in the list so far.  (This was C3, which
   disagrees in the non-monotonic case: CLASS-0306.1 / .2.)  Signals when no
   order exists.  T and the built-in classes contribute their built-in
   precedence lists."
  (let ((classes nil) (pairs nil))
    (labels ((dsupers (n)
               (cond
                 ((eq n name) supers)
                 (t (let ((c (and (not (eq n 't)) (not (eq n 'standard-object))
                                  (%find-clos-class n))))
                      (if c
                          (or (aref c 3) '(standard-object))
                          (let ((b (remove-duplicates (%builtin-cpl n) :test #'eq :from-end t)))
                            (if (and (consp b) (eq (car b) n) (cdr b))
                                (list (cadr b))
                                nil)))))))
             (visit (n)
               (unless (member n classes :test #'eq)
                 (push n classes)
                 (let ((prev n))
                   (dolist (d (dsupers n))
                     (push (cons prev d) pairs)
                     (setq prev d)))
                 (dolist (d (dsupers n)) (visit d)))))
      (visit name)
      (let ((result nil) (remaining (reverse classes)))
        (loop
          (when (null remaining) (return (nreverse result)))
          (let ((cands nil))
            (dolist (x remaining)
              (unless (dolist (p pairs nil)
                        (when (and (eq (cdr p) x) (member (car p) remaining :test #'eq))
                          (return t)))
                (push x cands)))
            (setq cands (nreverse cands))
            (when (null cands)
              (error "Inconsistent class precedence for ~S: no order of ~S exists"
                     name remaining))
            (let ((pick (if (cdr cands)
                            ;; RESULT is rightmost-first
                            (dolist (r result (car cands))
                              (let ((f (dolist (c cands nil)
                                         (when (member c (dsupers r) :test #'eq) (return c)))))
                                (when f (return f))))
                            (car cands))))
              (push pick result)
              (setq remaining (remove pick remaining :test #'eq)))))))))

(defun %defclass (name slot-names supers)
  "Register CLOS class NAME with SLOT-NAMES list and SUPERS.
   SLOT-NAMES is the directly-declared list; the effective slots are
   computed by walking the CPL and unioning names — most-specific class
   first.  This gives instances enough storage for inherited slots.

   The directly-declared list is also recorded in *CLOS-DIRECT-SLOTS* HERE,
   not only in the DEFCLASS macroexpansion.  The macro was the sole caller of
   %REGISTER-CLOS-DIRECT-SLOTS, so a class built by calling %DEFCLASS directly
   — which the ANSI smoke tests and every internal bootstrap class do — had no
   direct-slot entry at all, and CLASS-DIRECT-SLOTS answered NIL for it.  This
   is the definition point and SLOT-NAMES is already in hand, so the record
   belongs here; the macro's own call is now redundant but harmless."
  ;; A built-in class cannot be a superclass of a STANDARD-CLASS (CLHS 4.3.7,
  ;; 7.1: built-in classes have no user-definable subclasses).  Checked
  ;; before anything is registered, so a refused DEFCLASS leaves no trace
  ;; (upstream DEFCLASS.ERROR.23/.24).  A name that is not yet a class is a
  ;; forward reference and is allowed.
  (dolist (s supers)
    (when (and (symbolp s) (not (eq s t)) (%builtin-class-p (find-class s nil))
               (not (%builtin-descriptor-name-p name)))      ; LOGICAL-PATHNAME's own, at boot
      (error "DEFCLASS ~S: ~S is a built-in class and cannot be a superclass." name s)))
  (%register-clos-direct-slots name slot-names)
  ;; Any CPL may change: every GF dispatch cache is stale (THE DISPATCH CACHE).
  (setq *gf-cache-epoch* (+ (%gf-cache-epoch) 1))
  ;; What NAME's subclasses were derived from, to tell whether they must be
  ;; derived again (%CLOS-PROPAGATE-TO-SUBCLASSES).  Both lists are replaced,
  ;; never mutated, so holding them is enough.
  (let* ((old-cls (%find-clos-class name))
         (old-slots (and old-cls (%clos-class-p old-cls) (aref old-cls 2)))
         (old-cpl (and old-cls (%clos-class-p old-cls) (aref old-cls 4))))
  (prog1
  (let* ((cpl (%compute-cpl name (if (null supers) '(standard-object) supers)))
         ;; Effective slots: this class's slots + each ancestor's slots
         ;; (de-duplicated, in CPL order).  Walk cpl skipping the leading
         ;; reference to NAME itself (since slot-names is its own contribution).
         (effective-slots
          (let ((acc nil) (seen nil))
            (dolist (n slot-names)
              (unless (member n seen :test #'eq)
                (setq seen (cons n seen))
                (setq acc (cons n acc))))
            (dolist (cls-name cpl)
              (unless (eq cls-name name)
                (let ((parent (%find-clos-class cls-name)))
                  (when parent
                    (let ((p-slots (aref parent 2)))
                      (dolist (n p-slots)
                        (unless (member n seen :test #'eq)
                          (setq seen (cons n seen))
                          (setq acc (cons n acc)))))))))
            (nreverse acc))))
    ;; CLHS 4.3.6: redefining a class must preserve the class object's
    ;; identity — (eq (find-class N) (find-class N)) stays T and any cobj
    ;; captured before the redefine still denotes the same (now updated)
    ;; class.  So when NAME is already registered, MUTATE the existing
    ;; array in place rather than allocating a fresh one.
    (let ((cls (%find-clos-class name)))
      (if (and cls (%clos-class-p cls))
          (progn
            ;; The same slots keep the same LAYOUT, so its instances stay
            ;; current; different slots invalidate it (see INSTANCES AND
            ;; THEIR LAYOUT).
            (if (equal old-slots effective-slots)
                (aset cls 2 old-slots)
                (progn
                  (%clos-invalidate-layout cls)
                  (aset cls 2 effective-slots)
                  (aset cls 5 (cons effective-slots t))))
            (aset cls 3 supers)
            (aset cls 4 cpl)
            ;; The memoised answers (instantiation plans among them) were
            ;; derived from the old layout.
            (%clos-reg-memo-drop))
          (progn
            (setq cls (make-array 6))
            (aset cls 0 '%clos-class)
            (aset cls 1 name)
            (aset cls 2 effective-slots)
            (aset cls 3 supers)
            (aset cls 4 cpl)
            (aset cls 5 (cons effective-slots t))
            ;; Remove any stale entry (different array object for same
            ;; name) then add the fresh one.
            (let ((new-registry nil)
                  (cur *clos-classes*))
              (loop
                (when (null cur) (return nil))
                (when (not (eq (car (car cur)) name))
                  (setq new-registry (cons (car cur) new-registry)))
                (setq cur (cdr cur)))
              (%clos-reg-memo-drop)
              (setq *clos-classes* (cons (cons name cls) new-registry))
              (setq *clos-find-memo* nil))))
      name))
    (let ((cls (%find-clos-class name)))
      (unless (and old-cls (equal old-slots (aref cls 2)) (equal old-cpl (aref cls 4)))
        (%clos-propagate-to-subclasses name))))))

;;; ---- SUBCLASSES FOLLOW THEIR SUPERCLASSES ----
;;;
;;; A class's CPL and effective slots are computed when it is defined, from
;;; its superclasses as they are THEN.  So a subclass defined before its
;;; superclass (a forward reference -- (defclass b (a) ...) above
;;; (defclass a ...), an ordinary file order) never got A's slots, and one
;;; whose superclass was later redefined kept the old layout: MAKE-INSTANCE
;;; and SLOT-VALUE signalled SLOT-MISSING for an inherited slot.  So when
;;; a class is defined, or redefined with a different CPL or slot list, every
;;; registered class that has it in its CPL is derived again from its own
;;; direct slots and superclasses -- shallowest first, so each sees its
;;; parents' new layout -- and the nested definitions do not propagate again.
;;;
;;; Instances made before the change keep the layout they were made with
;;; (CLHS 4.3.6 updates them; modus does not yet -- see MAKE-INSTANCES-OBSOLETE).

(defvar *%clos-propagating* nil)

(defun %clos-propagate-to-subclasses (name)
  (unless *%clos-propagating*
    (let ((subs nil))
      (dolist (e *clos-classes*)
        (let ((c (cdr e)))
          (when (and (not (eq (car e) name)) (%clos-class-p c)
                     (member name (aref c 4) :test (function eq)))
            (setq subs (cons (cons (length (aref c 4)) (car e)) subs)))))
      (when subs
        (setq subs (sort subs (function <) :key (function car)))
        (setq *%clos-propagating* t)
        (unwind-protect
             (dolist (pr subs)
               (let ((c (%find-clos-class (cdr pr))))
                 (when c
                   (%defclass (cdr pr) (%direct-slots-for (cdr pr)) (aref c 3)))))
          (setq *%clos-propagating* nil))))))

(defvar *clos-find-memo* nil
  "EQ hash: symbol class NAME -> what %FIND-CLOS-CLASS-SCAN answered.  %OBJ-CPL
   asks on every SLOT-VALUE and every class TYPEP, and the scan walks every
   class in the image.  Dropped wherever *CLOS-CLASSES* is set; main thread
   or under the runtime lock, as *GF-FIND-MEMO* (%CLOS-MEMO-PUT).")

(defun %find-clos-class (name)
  "Return class descriptor for NAME, or nil -- through *CLOS-FIND-MEMO*.
   A class object is its own descriptor (an instance's class slot holds one)."
  (when (%clos-class-p name) (return-from %find-clos-class name))
  (if (and (symbolp name) name)
      ;; a miss is remembered too, as :NONE: (typep instance 'number) asked
      ;; for NUMBER's class at every call and scanned every class twice
      (let* ((memo *clos-find-memo*) (hit (and memo (gethash name memo))))
        (cond ((eq hit :none) nil)
              (hit)
              (t (let* ((head *clos-classes*) (c (%find-clos-class-scan name)))
                   (%clos-memo-put 2 name (or c :none) head)
                   c))))
      (%find-clos-class-scan name)))

(defun %find-clos-class-scan (name)
  "Return class descriptor for NAME, or nil.

   TWO PASSES.  Pass 1 is the historical EXACT-EQ scan: for the native /
   tree-walker path the test/init symbol IS eq to the one %defclass stored,
   so this returns the same entry base did — byte-identical, no behavior
   change, and no risk of a fuzzy match returning a stale different-flavor
   duplicate ahead of the real entry (which corrupted user-class SUBTYPEP
   when the lookup was fuzzy-first).  Pass 2 (NAME-HASH) runs ONLY when eq
   found nothing — that is exactly the mvm-eval boundary, where %defclass
   stored a native-MVM-sym and mvm-eval's in-image %INTERN-SYMBOL produced a
   non-eq CL-sym-wrapper for the same source literal (FIND-CLASS otherwise
   errored 'class not found' under mvm-eval).  Mirrors the hash robustness of
   %find-struct-type / the condition registry, but kept strictly secondary."
  (let ((cur *clos-classes*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) name)
        (return-from %find-clos-class-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  (let ((cur *clos-classes*))
    (loop
      (when (null cur) (return nil))
      ;; not a detached class's key: it has the name's NAME, not the name
      (when (and (%clos-class-name-eq (car (car cur)) name)
                 (not (%clos-detached-key-p (car (car cur)))))
        (return-from %find-clos-class-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  nil)

;;; ============================================================
;;; DEFSTRUCT — runtime structure type support
;;; ============================================================
;;;
;;; A struct instance is a heap array shaped exactly like a CLOS
;;; instance so the GC, ARRAYP, and the dispatch machinery all keep
;;; working:
;;;   slot [0] = '%struct-instance   (marker, distinct from %clos-instance)
;;;   slot [1] = type-name           (symbol; the most specific struct type)
;;;   slot [2..] = user slot values  (in effective-slot order)
;;;
;;; The registry maps a struct type's NAME-HASH to a descriptor array:
;;;   #(name-hash type-name parent-name slot-names conc-name)
;;; where slot-names is the EFFECTIVE slot list (own + inherited, parent
;;; slots first per CLHS 3.4.5).  Keying by name-hash (not eq on the
;;; symbol object) keeps the lookup robust across the native-MVM-sym /
;;; CL-sym-wrapper boundary — the same reason the condition registry
;;; and the SFT key by hash.
(defvar *struct-types* nil)

(declaim (inline %struct-type-desc-hash %struct-type-desc-name %struct-type-desc-parent
                 %struct-type-desc-slots %struct-type-desc-conc
                 %struct-instance-p %struct-type-name))
(defun %struct-type-desc-hash (d)   (aref d 0))
(defun %struct-type-desc-name (d)   (aref d 1))
(defun %struct-type-desc-parent (d) (aref d 2))
(defun %struct-type-desc-slots (d)  (aref d 3))
(defun %struct-type-desc-conc (d)   (aref d 4))

(defun %struct-name-hash (name)
  "Return the canonical hash key for a struct type NAME (any symbol
   flavor) or NIL if NAME isn't a symbol."
  (let ((nh (%sym-name-or-hash name)))
    (if nh (cdr nh) nil)))

(defvar *struct-find-memo* nil
  "EQ hash: symbol NAME -> what %FIND-STRUCT-TYPE-SCAN answered, :NONE for a miss.  TYPEP and
   SUBTYPEP ask of every name that is no built-in type's, and the scan walks every structure
   in the image, twice for a miss: with 600 defined, (typep 5 'some-class) took 5 us.  Dropped
   where *STRUCT-TYPES* is set; stored as *CLOS-FIND-MEMO* is (%CLOS-MEMO-PUT).")

(defun %find-struct-type (name)
  "Return the struct-type descriptor for NAME (a symbol), or NIL -- through *STRUCT-FIND-MEMO*."
  (if (and (symbolp name) name (not (eq name t)))
      (let* ((memo *struct-find-memo*) (hit (and memo (gethash name memo))))
        (cond ((eq hit :none) nil)
              (hit)
              (t (let* ((head *struct-types*) (d (%find-struct-type-scan name)))
                   (%clos-memo-put 3 name (or d :none) head)
                   d))))
      (%find-struct-type-scan name)))

(defun %find-struct-type-scan (name)
  "The registry searched for NAME itself first (EQ), then by name hash."
  (let ((cur *struct-types*))
    (loop
      (when (null cur) (return nil))
      (when (eq (%struct-type-desc-name (cdr (car cur))) name)
        (return-from %find-struct-type-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  (let ((key (%struct-name-hash name)))
    (if (null key) nil
      (let ((cur *struct-types*))
        (loop
          (when (null cur) (return nil))
          (when (= (car (car cur)) key) (return (cdr (car cur))))
          (setq cur (cdr cur)))))))

(defun %register-struct-type (name parent-name slot-names conc-name)
  "Register (or redefine) struct type NAME.  PARENT-NAME is the :include
   parent (or NIL).  SLOT-NAMES is the EFFECTIVE slot list.  Returns NAME.
   A name proclaimed a DECLARATION cannot name a structure (CLHS TYPE)."
  (%fasl-taint "%register-struct-type")
  (%check-not-declaration-name name "structure")
  (let* ((key (%struct-name-hash name))
         (desc (make-array 5)))
    (aset desc 0 key)
    (aset desc 1 name)
    (aset desc 2 parent-name)
    (aset desc 3 slot-names)
    (aset desc 4 conc-name)
    ;; A new type, or one with another parent, changes what its instances inherit.
    (let ((old (%find-struct-type name)))
      (unless (and old (eq (%struct-type-desc-parent old) parent-name))
        (setq *gf-cache-epoch* (+ (%gf-cache-epoch) 1))))
    ;; Drop any stale entry with the same key, then prepend.
    (let ((new-reg nil) (cur *struct-types*))
      (loop
        (when (null cur) (return nil))
        (when (not (= (car (car cur)) key))
          (setq new-reg (cons (car cur) new-reg)))
        (setq cur (cdr cur)))
      (setq *struct-types* (cons (cons key desc) new-reg))
      (setq *struct-find-memo* nil))
    name))

(defun %struct-instance-p (x)
  "True if X is a struct instance array (slot-0 = '%struct-instance)."
  (if (or (fixnump x) (consp x) (null x)) nil
    (if (= (obj-subtag x) #x32)
      (if (>= (array-length x) 2)
        (eq (aref x 0) '%struct-instance)
        nil)
      nil)))

(defun %struct-type-name (x)
  "Return the type-name of struct instance X (slot 1)."
  (aref x 1))

(defun %struct-type-ancestor-p (type-name ancestor-name)
  "True if struct type TYPE-NAME is, or descends (via :include) from,
   ANCESTOR-NAME.  Compares by name-hash so symbol-flavor doesn't matter."
  ;; The :include chain by EQ first: no hashing when the names are the
  ;; symbols the registry holds (the common case).
  (let ((cur type-name))
    (loop
      (when (null cur) (return nil))
      (when (eq cur ancestor-name) (return-from %struct-type-ancestor-p t))
      (let ((desc (%find-struct-type cur)))
        (setq cur (if desc (%struct-type-desc-parent desc) nil)))))
  (let ((target (%struct-name-hash ancestor-name))
        (cur-name type-name))
    (if (null target) nil
      (let ((result nil))
        (loop
          (when (null cur-name) (return result))
          (let ((ch (%struct-name-hash cur-name)))
            (when (and ch (= ch target)) (setq result t) (return result)))
          (let ((desc (%find-struct-type cur-name)))
            (if (null desc)
                (return result)
                (setq cur-name (%struct-type-desc-parent desc)))))))))

(defun %struct-instance-typep (x type-name)
  "True if struct instance X is of struct type TYPE-NAME (or a subtype)."
  (if (not (%struct-instance-p x)) nil
    (%struct-type-ancestor-p (%struct-type-name x) type-name)))

(defun %struct-cpl (x)
  "CPL for struct instance X: its own type-name, then each registered
   :include ancestor, then STRUCTURE-OBJECT STANDARD-OBJECT T.  The
   structure-object / standard-object tail preserves the pre-marker
   behavior where struct instances (markerless arrays) matched a default
   make-load-form method specialized on STRUCTURE-OBJECT / STANDARD-OBJECT
   (make-load-form.struct.02 etc.).  The leading type-name chain lets
   struct-type method specializers work once the registry knows the type."
  (let ((chain nil) (cur (%struct-type-name x)))
    ;; Walk own type + :include ancestors (registry-dependent; the
    ;; compile-time defstruct path doesn't register, so chain is usually
    ;; just the single own type-name — that's fine, the tail still matches).
    (loop
      (when (null cur) (return nil))
      (setq chain (cons cur chain))
      (let ((desc (%find-struct-type cur)))
        (if (null desc)
            (setq cur nil)
            (setq cur (%struct-type-desc-parent desc)))))
    ;; chain is now most-general .. most-specific; reverse to specific-first
    (let ((cpl '(structure-object standard-object t)) (c chain))
      (loop
        (when (null c) (return nil))
        (setq cpl (cons (car c) cpl))
        (setq c (cdr c)))
      cpl)))

(defun %struct-instance-named-p (x type-name)
  "True if X is a struct instance whose own type-name is TYPE-NAME, OR
   (via the registry) a subtype of TYPE-NAME.  Registry-independent for
   the direct-type case: compares slot-1 to TYPE-NAME by hash so the
   predicate works even when the boot-time %register-struct-type thunk
   for this type didn't run."
  (if (not (%struct-instance-p x)) nil
   (if (eq (%struct-type-name x) type-name) t   ; the same symbol: no hashing
    ;; %STRUCT-TYPE-ANCESTOR-P walks the chain by EQ and then by name hash,
    ;; and its hash walk starts with this type's own name: the same-hash
    ;; direct case this used to test first.
    (if (%struct-type-ancestor-p (%struct-type-name x) type-name) t nil))))

(defun %alloc-struct (type-name slot-values)
  "Allocate a struct instance of TYPE-NAME with SLOT-VALUES (a list in
   effective-slot order)."
  (let* ((n (length slot-values))
         (inst (make-array (+ 2 n))))
    (aset inst 0 '%struct-instance)
    (aset inst 1 type-name)
    (let ((i 0) (cur slot-values))
      (loop
        (when (null cur) (return nil))
        ;; force dest=frame-slot for variable-index aset (CLAUDE.md item 2)
        (let ((dummy (aset inst (+ 2 i) (car cur)))) dummy)
        (setq i (+ i 1))
        (setq cur (cdr cur))))
    inst))

(defun %struct-slot-index (type-name slot-name)
  "0-based index of SLOT-NAME within TYPE-NAME's effective slots, or -1."
  (let ((desc (%find-struct-type type-name)))
    (if (null desc) -1
      (let ((slots (%struct-type-desc-slots desc))
            (target (%struct-name-hash slot-name))
            (i 0) (result -1))
        (if (null target) -1
          (progn
            (let ((cur slots))
              (loop
                (when (null cur) (return nil))
                (let ((sh (%struct-name-hash (car cur))))
                  (when (and sh (= sh target)) (setq result i) (return nil)))
                (setq i (+ i 1))
                (setq cur (cdr cur))))
            result))))))

(defun %struct-keyword-matches-slot-p (kw slot-name)
  "True if constructor keyword KW (a keyword like :FOO, or any symbol)
   names struct slot SLOT-NAME.  Compares by name string so the keyword
   (#x53, KEYWORD package) and the slot symbol (CL-TEST package) match
   despite differing package hashes."
  (let ((kn (symbol-name kw))
        (sn (symbol-name slot-name)))
    (if (and kn sn (> (length kn) 0) (string= kn sn)) t nil)))

(defun %struct-ref (x slot-name)
  "Read SLOT-NAME from struct instance X."
  (let ((idx (%struct-slot-index (%struct-type-name x) slot-name)))
    (if (< idx 0) nil (aref x (+ 2 idx)))))

(defun %struct-set (x slot-name val)
  "Write VAL to SLOT-NAME of struct instance X.  Returns VAL."
  (let ((idx (%struct-slot-index (%struct-type-name x) slot-name)))
    (when (>= idx 0)
      (let ((dummy (aset x (+ 2 idx) val))) dummy))
    val))

(defun %struct-copy (x)
  "Shallow-copy struct instance X."
  (let* ((n (array-length x))
         (new (make-array n))
         (i 0))
    (loop
      (when (= i n) (return nil))
      (let ((dummy (aset new i (aref x i)))) dummy)
      (setq i (+ i 1)))
    new))

(defvar *%accessor-closures* nil
  "EQ table NAME -> the closure %INSTALL-ACCESSOR-DISPATCHER last installed.")

(defvar *%gf-dispatchers* nil
  "EQUAL table NAME, a symbol or (SETF symbol) -> the function object last installed as generic
   function NAME's dispatcher.")

(defun %gf-note-dispatcher (name)
  (when (and (%gf-cache-writable-p) (fboundp name))
    (unless *%gf-dispatchers*
      (setq *%gf-dispatchers* (make-hash-table :test (quote equal))))
    (puthash name *%gf-dispatchers* (symbol-function name))))

(defun %gf-own-dispatcher-p (name)
  "True when NAME is a generic function and its function is still the dispatcher noted for it."
  (let ((d (and *%gf-dispatchers* (gethash name *%gf-dispatchers*))))
    (and d (%find-gf name) (fboundp name) (eq d (symbol-function name)))))

(defun %gf-swap-dispatcher (name form)
  "EVAL FORM, a DEFUN of NAME's dispatcher in another shape.  The object handed out for the one
   before stays NAME's, running the new code, where that object is a closure; bare native code
   cannot change, and NAME then has a new object."
  (let* ((key (car (%sym-name-or-hash name)))
         (own (%gf-own-dispatcher-p name))
         (old (symbol-function name)))
    (eval form)
    (let ((new (symbol-function name)))
      (when (and key (not (eq old new))) (modus-int::%fn-object-take key old new)))
    (when own (%gf-note-dispatcher name))))

(defun %install-accessor-dispatcher (name kind &optional gf-name)
  "Runtime (mvm-eval) DEFCLASS accessor support: install a FIXED-ARITY
   closure that dispatches the generic function NAME, and register it as a GF
   stub.  KIND :reader -> (obj); :writer -> (nv obj); :setter -> the legacy
   SET-NAME entry (obj nv) forwarding to the (SETF GF-NAME) generic function.
   A closure, not an eval'd defun: no compile per accessor per class, and a
   stable object the persistence trampoline never swaps out, so
   (typep #'NAME 'generic-function) stays T.  The build-time expansion emits
   a native DEFUN instead (baked direct calls must bind to something).
   A second class with the accessor leaves the generic function's dispatcher as it is."
  (when (and (not (eq kind ':setter)) (%gf-own-dispatcher-p name))
    (return-from %install-accessor-dispatcher (symbol-function name)))
  (let ((fn (cond
              ;; Each counts its calls and, at the 64th, promotes NAME to a
              ;; native stub (%GF-PROMOTE-ACCESSOR).
              ((eq kind ':reader)
               ;; &REST, checked here: an image lambda has no arity prologue,
               ;; so (READER OBJ EXTRA) read OBJ and dropped EXTRA (upstream
               ;; CLASS-04.ERROR.*).  The native stub it is promoted to is
               ;; compiled at run time and checks its own count.
               (let ((n 0))
                 (lambda (&rest args)
                   (unless (and (consp args) (null (cdr args)))
                     (%signal-program-error))
                   (when (< n 64)
                     (setq n (+ n 1))
                     (when (= n 64) (%gf-promote-accessor name 1)))
                   (%gf-dispatch-1 name (car args)))))
              ((eq kind ':writer)
               (let ((n 0))
                 (lambda (&rest args)
                   (unless (and (consp args) (consp (cdr args)) (null (cddr args)))
                     (%signal-program-error))
                   (when (< n 64)
                     (setq n (+ n 1))
                     (when (= n 64) (%gf-promote-accessor name 2)))
                   (%gf-dispatch-2 name (car args) (cadr args)))))
              ;; The SET-NAME every compiled (SETF (NAME obj) v) calls: promoted like the others
              ;; (%GF-PROMOTE-SETTER).  Unpromoted, each write was the JIT bridge's &REST + APPLY, then
              ;; %GF-DISPATCH finding the GF by name -- about 500 ns on a Pi, a tenth of stage's physics.
              (t (let ((target (list 'setf gf-name)) (n 0))
                   (lambda (&rest args)
                     (unless (and (consp args) (consp (cdr args)) (null (cddr args)))
                       (%signal-program-error))
                     (when (< n 64)
                       (setq n (+ n 1))
                       (when (= n 64) (%gf-promote-setter name target)))
                     (%gf-dispatch target (list (cadr args) (car args)))))))))
    (set-symbol-function name fn)
    (when (and (symbolp name) (%gf-cache-writable-p))
      (unless *%accessor-closures*
        (setq *%accessor-closures* (make-hash-table :test (quote eq))))
      (puthash name *%accessor-closures* fn))
    (when (consp name) (%install-setf-gf-alias name fn))
    (unless (eq kind ':setter)
      (%register-gf-fn fn name)
      (%gf-note-dispatcher name))
    fn))

;; ((METHOD KIND . SLOT-NAME) ...) for every DEFCLASS-generated reader and
;; writer method, KIND :READER or :WRITER.  Searched only when a dispatch
;; cache entry first computes its plan.
(defvar *%accessor-methods* nil)

(defun %accessor-method-info (m)
  (let ((c *%accessor-methods*))
    (loop (unless (consp c) (return nil))
      (when (eq (car (car c)) m) (return (cdr (car c))))
      (setq c (cdr c)))))

(defun %clos-maybe-accessor-method (fn-name class-name slot-name kind)
  "DEFCLASS :reader/:writer/:accessor support (CLHS 7.6.2): the accessor is
   a METHOD on the generic function FN-NAME, specialized on CLASS-NAME; the
   GF is created (with the accessor's lambda list) when it does not exist.
   FN-NAME is a symbol or a (SETF NAME) list.  KIND :writer gets
   (new-value obj) params.  The DEFCLASS expansion emits the GF dispatcher
   defun alongside this call, so both compiled direct calls and runtime
   symbol calls dispatch -- two classes sharing an accessor name each get
   their own method instead of colliding by last-defun-wins (task #278;
   made structural while baking quicklisp)."
  (let ((gf (%find-gf fn-name)))
    (when (null gf)
      (let ((saved *gf-stub-reuse-fbound*))
        (setq *gf-stub-reuse-fbound* t)
        (%defgeneric fn-name (if (eq kind ':writer) '(nv obj) '(obj)) nil)
        (setq *gf-stub-reuse-fbound* saved))
      (setq gf (%find-gf fn-name)))
    (when gf
      (let ((m (if (eq kind ':writer)
                   (%defmethod fn-name nil (list 't class-name)
                               (lambda (nv obj) (set-slot-value obj slot-name nv)))
                   (%defmethod fn-name nil (list class-name)
                               (lambda (obj) (slot-value obj slot-name))))))
        ;; Remembered so a dispatch whose only applicable method is this one
        ;; can read or write the slot directly (%GF-MAKE-PLAN).
        (when (consp m)
          (setq *%accessor-methods*
                (cons (cons m (cons (if (eq kind ':writer) ':writer ':reader) slot-name))
                      *%accessor-methods*))))
      ;; The DEFCLASS expansion's dispatcher DEFUN (emitted just before this
      ;; call) is the current definition; when the GF already existed no stub
      ;; re-install happens, so register it here or (typep #'NAME
      ;; 'generic-function) reads NIL for every class after the first.
      (handler-case (%register-gf-fn (fdefinition fn-name) fn-name) (t (c) nil))))
  nil)

(defun %clos-make-initform-thunk (f)
  "Identity pass-through for a defclass :initform thunk lambda.  The point
   is the CALL BOUNDARY: under mvm-eval, a captureless (lambda () initform)
   materializes as an in-module #x52 closure whose slot-0 is a BYTECODE
   OFFSET valid only while ITS OWN module is interpreted.  The DEFCLASS
   expansion used to embed that closure inside the (list (cons 'slot
   thunk) ...) argument to %register-clos-slot-info — nested in data, so
   the native-bridge arg wrapper (%mvm-wrap-escaping, TOP-LEVEL args
   only) never saw it.  A later MAKE-INSTANCE from a DIFFERENT module
   funcalled the stale offset → garbage execution (asdf gauntlet form
   241: make-instance 'component died with an uncaught \"throw\").
   Passing the lambda as the SOLE argument of this native fn makes the
   bridge wrap it into a re-entrant native trampoline bound to its
   defining module; the returned value is what gets registered.  On the
   native build path this is a plain identity call."
  f)

;;; Per-class-name registry memo.  %CLOS-SLOT-INFO-FOR, %CLASS-SLOTS-FOR,
;;; %DIRECT-SLOTS-FOR and %CLOS-DEFAULT-INITARGS-1 each scan an alist by EQ
;;; and, on a miss, again by name hash -- and a miss is the usual answer
;;; (STANDARD-OBJECT and T are in every CPL, most classes have no default
;;; initargs), so MAKE-INSTANCE paid two full scans per CPL class per lookup.
;;; One EQ table per registry, NAME -> answer (:%NONE for NIL), dropped
;;; whenever any of these registries is set.  Main thread only, as
;;; *GF-FIND-MEMO*.
(defvar *clos-reg-memo* nil)

(defun %clos-reg-memo-drop () (setq *clos-reg-memo* nil))

(defun %clos-reg-memo-vector ()
  ;; Slot 9 holds the per-class instantiation plans (%CLOS-INSTANCE-PLAN).
  (let ((v (make-array 10)) (i 0))
    (loop (when (= i 10) (return v))
      (setf (svref v i) (make-hash-table :test (quote eq)))
      (setq i (+ i 1)))))

(defun %clos-reg-memo2 (idx name key scan)
  "SCAN's answer for (NAME KEY) through slot IDX: NAME -> alist of
   (KEY . answer), KEY compared by EQ.  For the CPL-walking per-slot and
   per-initarg lookups MAKE-INSTANCE repeats for every instance; dropped with
   the rest of *CLOS-REG-MEMO*, which a class (CPL) change drops too."
  (if (and (symbolp name) name (symbolp key) (%gf-cache-writable-p))
      (let ((v *clos-reg-memo*))
        (when (null v)
          (setq v (%clos-reg-memo-vector))
          (setq *clos-reg-memo* v))
        (let* ((tbl (svref v idx))
               (al (gethash name tbl))
               (e (let ((x al))
                    (loop (when (null x) (return nil))
                      (when (eq (car (car x)) key) (return (car x)))
                      (setq x (cdr x))))))
          (if e
              (if (eq (cdr e) :%none) nil (cdr e))
              (let ((r (funcall scan name key)))
                (puthash name tbl (cons (cons key (if r r :%none)) al))
                r))))
      (funcall scan name key)))

(defun %clos-reg-memo (idx name scan)
  "SCAN's answer for NAME through slot IDX of *CLOS-REG-MEMO*."
  (if (and (symbolp name) name (%gf-cache-writable-p))
      (let ((v *clos-reg-memo*))
        (when (null v)
          (setq v (%clos-reg-memo-vector))
          (setq *clos-reg-memo* v))
        (let* ((tbl (svref v idx))
               (hit (gethash name tbl)))
          (cond ((eq hit :%none) nil)
                (hit hit)
                (t (let ((r (funcall scan name)))
                     (puthash name tbl (if r r :%none))
                     r)))))
      (funcall scan name)))

(defun %register-clos-slot-info (class-name initarg-map initform-map)
  "Register per-slot initarg→slot mapping and initform thunks for CLASS-NAME.
   Called from rewriter-emitted code right after %defclass."
  ;; Replace existing entry if present
  (let ((new-reg nil)
        (cur *clos-slot-info*))
    (loop
      (when (null cur) (return nil))
      (when (not (eq (car (car cur)) class-name))
        (setq new-reg (cons (car cur) new-reg)))
      (setq cur (cdr cur)))
    (%clos-reg-memo-drop)
    (setq *clos-slot-info*
          (cons (cons class-name (cons initarg-map initform-map))
                new-reg)))
  class-name)

;;; ============================================================
;;; :allocation :class — per-class shared slot storage
;;; ============================================================
;;; *clos-class-slots* maps class-name → list of slot names with
;;;   :allocation :class.  Walked through the CPL when checking
;;;   whether a slot reference should hit class-shared storage.
;;; *clos-class-slot-values* maps (class-name . slot-name) → value.
;;;   For a class-allocated slot, the storage lives in the FIRST
;;;   class in the CPL that declares it (the "owning" class).
;;;
;;; CLHS 7.5.2: instances of subclasses share the inherited
;;; class-allocated slot.  We find the owning class via CPL walk
;;; (first ancestor that declared :allocation :class for the slot).
(defvar *clos-class-slots* nil)
(defvar *clos-class-slot-values* nil)

(defun %register-clos-class-slots (class-name class-slot-names)
  "Register CLASS-SLOT-NAMES as the :allocation :class slots of CLASS-NAME."
  (let ((new-reg nil) (cur *clos-class-slots*))
    (loop
      (when (null cur) (return nil))
      (when (not (eq (car (car cur)) class-name))
        (setq new-reg (cons (car cur) new-reg)))
      (setq cur (cdr cur)))
    (%clos-reg-memo-drop)
    (setq *clos-class-slots*
          (cons (cons class-name class-slot-names) new-reg)))
  class-name)

(defun %class-slots-for (class-name)
  (%clos-reg-memo 1 class-name (function %class-slots-for-scan)))

(defun %class-slots-for-scan (class-name)
  "Return list of class-allocated slot names for CLASS-NAME (no CPL walk).
   TWO PASSES (see %clos-slot-info-for): exact-eq first (native path,
   byte-identical), name-hash fallback for the mvm-eval class-name boundary."
  (let ((cur *clos-class-slots*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) class-name)
        (return-from %class-slots-for-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  (let ((cur *clos-class-slots*))
    (loop
      (when (null cur) (return nil))
      (when (%clos-class-name-eq (car (car cur)) class-name)
        (return-from %class-slots-for-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  nil)

;; Per-class directly-declared-slot-names registry: alist
;;   (class-name . direct-slot-names).
;; Records every slot a class directly declares (any allocation).  Needed
;; so %slot-class-owner can detect when a subclass shadows an ancestor's
;; :allocation :class slot with its own :allocation :instance declaration
;; — CLHS 7.5.2: the most-specific class's allocation wins.
(defvar *clos-direct-slots* nil)

(defun %register-clos-direct-slots (class-name direct-slot-names)
  "Register DIRECT-SLOT-NAMES as the slots CLASS-NAME directly declares
   (any allocation).  Replaces any prior entry."
  (let ((new-reg nil) (cur *clos-direct-slots*))
    (loop
      (when (null cur) (return nil))
      (when (not (eq (car (car cur)) class-name))
        (setq new-reg (cons (car cur) new-reg)))
      (setq cur (cdr cur)))
    (%clos-reg-memo-drop)
    (setq *clos-direct-slots*
          (cons (cons class-name direct-slot-names) new-reg)))
  class-name)

(defun %direct-slots-for (class-name)
  (%clos-reg-memo 2 class-name (function %direct-slots-for-scan)))

(defun %direct-slots-for-scan (class-name)
  "Return list of direct-slot-names for CLASS-NAME (any allocation).
   TWO PASSES (see %clos-slot-info-for): exact-eq first (native path,
   byte-identical), name-hash fallback for the mvm-eval class-name boundary."
  (let ((cur *clos-direct-slots*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) class-name)
        (return-from %direct-slots-for-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  (let ((cur *clos-direct-slots*))
    (loop
      (when (null cur) (return nil))
      (when (%clos-class-name-eq (car (car cur)) class-name)
        (return-from %direct-slots-for-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  nil)

(defun %slot-class-owner (class-name slot-name)
  (%clos-reg-memo2 5 class-name slot-name (function %slot-class-owner-scan)))

(defun %slot-class-owner-scan (class-name slot-name)
  "Return the class-name in CLASS-NAME's CPL that declared SLOT-NAME
   as :allocation :class — or NIL if no class-allocation found, or NIL
   if a more-specific class shadows an ancestor's :class allocation with
   its own :instance declaration (CLHS 7.5.2).

   Walk CPL most-specific first.  For each class:
   - If class directly declares the slot AS :class → return class
   - If class directly declares the slot AS :instance → return NIL
     (shadowing — slot lives on the instance, no class storage)
   - Otherwise continue walking."
  (let ((cls (%find-clos-class class-name)))
    (when (null cls) (return-from %slot-class-owner-scan nil))
    (let ((cpl (aref cls 4))
          (result nil)
          (decided nil))
      (let ((cur cpl))
        (loop
          (when (or decided (null cur)) (return nil))
          (let ((cn (car cur)))
            (when (member slot-name (%direct-slots-for cn) :test #'eq)
              (cond
                ((member slot-name (%class-slots-for cn) :test #'eq)
                 (setq result cn)
                 (setq decided t))
                (t
                 ;; :instance at this class → no class storage above
                 (setq decided t)))))
          (setq cur (cdr cur))))
      result)))

(defun %class-slot-get (class-name slot-name default)
  "Return the class-shared value for SLOT-NAME on CLASS-NAME (resolves
   to the owning class in the CPL).  Returns DEFAULT if unset."
  (let ((owner (%slot-class-owner class-name slot-name)))
    (when owner
      (let ((cur *clos-class-slot-values*))
        (loop
          (when (null cur) (return default))
          (let ((entry (car cur)))
            (when (and (eq (car (car entry)) owner)
                       (eq (cdr (car entry)) slot-name))
              (return (cdr entry))))
          (setq cur (cdr cur)))))))

(defun %class-slot-set (class-name slot-name value)
  "Set the class-shared value for SLOT-NAME on CLASS-NAME (writes
   to the owning class in the CPL)."
  (let ((owner (%slot-class-owner class-name slot-name)))
    (when owner
      ;; Update existing entry or prepend new one.
      (let ((found nil) (cur *clos-class-slot-values*))
        (loop
          (when (null cur) (return nil))
          (let ((entry (car cur)))
            (when (and (eq (car (car entry)) owner)
                       (eq (cdr (car entry)) slot-name))
              (setf (cdr entry) value)
              (setq found t)
              (return nil)))
          (setq cur (cdr cur)))
        (unless found
          (setq *clos-class-slot-values*
                (cons (cons (cons owner slot-name) value)
                      *clos-class-slot-values*))))
      value)))

(defun %class-slot-bound-p (class-name slot-name)
  "True iff SLOT-NAME on CLASS-NAME (or an ancestor) has been set."
  (let ((owner (%slot-class-owner class-name slot-name)))
    (when owner
      (let ((cur *clos-class-slot-values*))
        (loop
          (when (null cur) (return nil))
          (let ((entry (car cur)))
            (when (and (eq (car (car entry)) owner)
                       (eq (cdr (car entry)) slot-name))
              (return t)))
          (setq cur (cdr cur)))))))

(defun %clos-init-class-slots (class-name)
  "DEFCLASS: give each shared slot CLASS-NAME itself has its initform's value, unless a former
   definition left it one (CLHS 4.3.6).  The first MAKE-INSTANCE did it, so an instance that was
   changed to the class, or there when the slot became shared, found it unbound."
  (dolist (nm (%class-slots-for class-name))
    (unless (%class-slot-bound-p class-name nm)
      (let ((thunk (%clos-initform-thunk class-name nm)))
        (when thunk (%class-slot-set class-name nm (funcall thunk)))))))

(defun %clos-slot-info-for (class-name)
  (%clos-reg-memo 0 class-name (function %clos-slot-info-for-scan)))

(defun %clos-slot-info-for-scan (class-name)
  "Return (initarg-map . initform-map) for CLASS-NAME, or nil.

   TWO PASSES, mirroring %find-clos-class.  Pass 1 is the historical
   exact-EQ scan: on the native / tree-walker path the query symbol IS eq
   to the one %register-clos-slot-info stored, so this is byte-identical to
   the old single-pass body — no behavior change for that path.  Pass 2
   (slot-0 name-hash via %clos-sym-name-eq) runs ONLY when eq found nothing
   — that is exactly the mvm-eval boundary, where %defclass/%register stored a
   native-MVM-sym class name while mvm-eval's in-image %INTERN-SYMBOL handed us
   a non-eq CL-sym-wrapper for the same literal.  Without pass 2 the initarg
   /initform maps were invisible under mvm-eval, so MAKE-INSTANCE rejected every
   (valid) initarg as 'invalid initarg' and SHARED-INITIALIZE ran no
   initforms — every slot stayed -999 (make-instance / make-load-form-saving-
   slots / shared-initialize mvm-eval divergences)."
  (let ((cur *clos-slot-info*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) class-name)
        (return-from %clos-slot-info-for-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  (let ((cur *clos-slot-info*))
    (loop
      (when (null cur) (return nil))
      (when (%clos-class-name-eq (car (car cur)) class-name)
        (return-from %clos-slot-info-for-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  nil)

(defun %clos-initarg-lookup-1 (class-name initarg-key)
  "Look up INITARG-KEY in the initarg-map of just this CLASS-NAME
   (no super walk).  Returns slot-name or nil."
  (let ((info (%clos-slot-info-for class-name)))
    (when (null info) (return-from %clos-initarg-lookup-1 nil))
    (let ((iar (car info)))
      (let ((cur iar))
        (loop
          (when (null cur) (return nil))
          (let ((entry (car cur)))
            (let ((stored-key (car entry)))
              (when (cond
                      ((eq stored-key initarg-key) t)
                      ((and (%native-mvm-sym-p stored-key)
                            (%native-mvm-sym-p initarg-key))
                       (= (%native-mvm-sym-hash stored-key)
                          (%native-mvm-sym-hash initarg-key)))
                      ((and (%cl-sym-p stored-key) (%cl-sym-p initarg-key))
                       (string-equal (%cl-sym-name stored-key)
                                     (%cl-sym-name initarg-key)))
                      (t nil))
                (return (cdr entry)))))
          (setq cur (cdr cur)))))))

(defun %clos-initarg-to-slot (class-name initarg-key)
  "Map INITARG-KEY to slot-name walking the class's CPL — inherited
   slots get their parent's initarg map.  Without the CPL walk,
   (make-instance 'subclass :inherited-arg V) would silently drop V
   because the subclass's own initarg-map only knows its OWN slots."
  (let ((direct (%clos-initarg-lookup-1 class-name initarg-key)))
    (when direct (return-from %clos-initarg-to-slot direct)))
  (let ((cls (%find-clos-class class-name)))
    (when (null cls) (return-from %clos-initarg-to-slot nil))
    ;; aref cls 4 is the CPL.  Skip the leading class itself (already checked).
    (let ((cpl (cdr (aref cls 4))))
      (let ((cur cpl))
        (loop
          (when (null cur) (return nil))
          (let ((found (%clos-initarg-lookup-1 (car cur) initarg-key)))
            (when found (return found)))
          (setq cur (cdr cur)))))))

(defun %clos-initarg-lookup-all-1 (class-name initarg-key acc)
  "Collect ALL slot-names INITARG-KEY maps to in just CLASS-NAME's initarg
   map (no super walk), prepending onto ACC.  Per CLHS 7.1.4 a single
   initarg may initialize several slots (e.g. slot s1 and s2 both declare
   :initarg :s1b) — every such slot must be set."
  (let ((info (%clos-slot-info-for class-name)))
    (when (null info) (return-from %clos-initarg-lookup-all-1 acc))
    (let ((cur (car info)))
      (loop
        (when (null cur) (return acc))
        (let* ((entry (car cur))
               (stored-key (car entry)))
          (when (cond
                  ((eq stored-key initarg-key) t)
                  ((and (%native-mvm-sym-p stored-key)
                        (%native-mvm-sym-p initarg-key))
                   (= (%native-mvm-sym-hash stored-key)
                      (%native-mvm-sym-hash initarg-key)))
                  ((and (%cl-sym-p stored-key) (%cl-sym-p initarg-key))
                   (string-equal (%cl-sym-name stored-key)
                                 (%cl-sym-name initarg-key)))
                  (t nil))
            (let ((sn (cdr entry)))
              (when (null (member sn acc :test #'eq))
                (setq acc (cons sn acc))))))
        (setq cur (cdr cur))))))

(defun %clos-initarg-to-slots (class-name initarg-key)
  (%clos-reg-memo2 4 class-name initarg-key (function %clos-initarg-to-slots-scan)))

(defun %clos-initarg-to-slots-scan (class-name initarg-key)
  "Map INITARG-KEY to the LIST of all slot-names it initializes, walking
   the class's CPL.  CLHS 7.1.4: one initarg may set several slots."
  (let ((acc (%clos-initarg-lookup-all-1 class-name initarg-key nil)))
    (let ((cls (%find-clos-class class-name)))
      (when cls
        (let ((cur (cdr (aref cls 4))))
          (loop
            (when (null cur) (return nil))
            (setq acc (%clos-initarg-lookup-all-1 (car cur) initarg-key acc))
            (setq cur (cdr cur))))))
    (nreverse acc)))

(defun %clos-initform-thunk-1 (class-name slot-name)
  "Look up initform thunk for SLOT-NAME on just CLASS-NAME (no super walk)."
  (let ((info (%clos-slot-info-for class-name)))
    (when (null info) (return-from %clos-initform-thunk-1 nil))
    (let ((ifm (cdr info)))
      (let ((cur ifm))
        (loop
          (when (null cur) (return nil))
          (let ((entry (car cur)))
            (when (eq (car entry) slot-name)
              (return (cdr entry))))
          (setq cur (cdr cur)))))))

(defun %clos-initform-thunk (class-name slot-name)
  (%clos-reg-memo2 6 class-name slot-name (function %clos-initform-thunk-scan)))

(defun %clos-initform-thunk-scan (class-name slot-name)
  "Return the initform thunk for SLOT-NAME in CLASS-NAME, walking the
   CPL — inherited slots get their parent's initform.  Without the
   walk, subclass instances would leave inherited slots unbound."
  (let ((direct (%clos-initform-thunk-1 class-name slot-name)))
    (when direct (return-from %clos-initform-thunk-scan direct)))
  (let ((cls (%find-clos-class class-name)))
    (when (null cls) (return-from %clos-initform-thunk-scan nil))
    (let ((cpl (cdr (aref cls 4))))
      (let ((cur cpl))
        (loop
          (when (null cur) (return nil))
          (let ((found (%clos-initform-thunk-1 (car cur) slot-name)))
            (when found (return found)))
          (setq cur (cdr cur)))))))

(defun %clos-initform-alist (class-name)
  "Return a list of (slot-name . thunk) for every slot of CLASS-NAME (and
   its supers via the CPL) that has an initform.  Most-specific entry wins
   per slot (direct class shadows ancestor).  Used by the mvm-eval MAKE-INSTANCE
   expansion to apply initforms IN BYTECODE — funcalling each thunk at the
   top mvm-eval level rather than from deep inside native %shared-init-apply-
   initargs, which SIGSEGV'd when the thunk is a re-entrant interp trampoline
   (the aset-destination/value GC-eval-order hazard on the native side)."
  (let* ((cname (if (%clos-class-p class-name) (aref class-name 1) class-name))
         (cls (if (%clos-class-p class-name)
                  class-name
                  (%find-clos-class class-name))))
    (when (null cls) (return-from %clos-initform-alist nil))
    (setq class-name cname)
    (let ((slots (aref cls 2))
          (acc nil))
      (let ((cur slots))
        (loop
          (when (null cur) (return nil))
          (let* ((sname (car cur))
                 (thunk (%clos-initform-thunk class-name sname)))
            (when thunk
              (setq acc (cons (cons sname thunk) acc))))
          (setq cur (cdr cur))))
      (nreverse acc))))

;;; ============================================================
;;; Default-initargs registry (per CLHS 7.1.4)
;;; ============================================================
;;; *clos-default-initargs* maps class-name → list of (initarg-key . thunk).
;;; Per CLHS the value form is re-evaluated for each make-instance call —
;;; we store a 0-arity thunk so the eval-each-time semantics is preserved.

(defun %register-clos-default-initargs (class-name initarg-thunks)
  "Register INITARG-THUNKS (list of (initarg-key . thunk) pairs) as the
   :default-initargs of CLASS-NAME.  Always replaces — re-defining a
   class with no default-initargs clears any prior entry."
  (let ((new-reg nil) (cur *clos-default-initargs*))
    (loop
      (when (null cur) (return nil))
      (when (not (eq (car (car cur)) class-name))
        (setq new-reg (cons (car cur) new-reg)))
      (setq cur (cdr cur)))
    (%clos-reg-memo-drop)
    (setq *clos-default-initargs*
          (cons (cons class-name initarg-thunks) new-reg)))
  class-name)

(defun %clos-default-initargs-1 (class-name)
  (%clos-reg-memo 3 class-name (function %clos-default-initargs-1-scan)))

(defun %clos-default-initargs-1-scan (class-name)
  "Return the directly-declared default-initarg thunks for CLASS-NAME
   (no CPL walk).  Returns nil if none registered.
   TWO PASSES (see %clos-slot-info-for): exact-eq first (native path,
   byte-identical), name-hash fallback for the mvm-eval class-name boundary."
  (let ((cur *clos-default-initargs*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) class-name)
        (return-from %clos-default-initargs-1-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  (let ((cur *clos-default-initargs*))
    (loop
      (when (null cur) (return nil))
      (when (%clos-class-name-eq (car (car cur)) class-name)
        (return-from %clos-default-initargs-1-scan (cdr (car cur))))
      (setq cur (cdr cur))))
  nil)

(defun %clos-default-initarg-key-in-p (key lst)
  "True iff KEY (initarg keyword) is already in LST.  Uses hash/name
   comparison so cross-file cl-sym vs native-MVM-sym shapes for the same
   :foo compare correctly (eq alone is fragile across calls)."
  (let ((cur lst))
    (loop
      (when (null cur) (return nil))
      (let ((a (car cur)))
        (when (cond
                ((eq a key) t)
                ((and (%native-mvm-sym-p a) (%native-mvm-sym-p key))
                 (= (%native-mvm-sym-hash a) (%native-mvm-sym-hash key)))
                ((and (%cl-sym-p a) (%cl-sym-p key))
                 (string-equal (%cl-sym-name a) (%cl-sym-name key)))
                (t nil))
          (return t)))
      (setq cur (cdr cur)))))

(defun %clos-default-initargs-for-class (class-name)
  (%clos-reg-memo 7 class-name (function %clos-default-initargs-for-class-scan)))

(defun %clos-default-initargs-for-class-scan (class-name)
  "Return the combined default-initargs alist (initarg-key . thunk) for
   CLASS-NAME walking its CPL.  Per CLHS 7.1.4, more-specific classes
   win — when two classes in the CPL declare the same key, the
   more-specific class's thunk is used.  Returns a fresh list in CPL
   (most-specific first) order."
  (let ((cls (%find-clos-class class-name)))
    (when (null cls) (return-from %clos-default-initargs-for-class-scan nil))
    (let ((seen-keys nil)
          (result nil))
      (let ((cur (aref cls 4)))
        (loop
          (when (null cur) (return nil))
          (let* ((cn (car cur))
                 (entries (%clos-default-initargs-1 cn)))
            (let ((ec entries))
              (loop
                (when (null ec) (return nil))
                (let* ((entry (car ec))
                       (k (car entry)))
                  (unless (%clos-default-initarg-key-in-p k seen-keys)
                    (setq seen-keys (cons k seen-keys))
                    (setq result (cons entry result))))
                (setq ec (cdr ec)))))
          (setq cur (cdr cur))))
      (nreverse result))))

(defun %clos-slot-index (cls slot-name)
  "Return 0-based index of SLOT-NAME in cls, or -1 if not found.
   Uses a NEGATIVE sentinel (was nil) to avoid the AArch64 truthiness
   collision: on AArch64, NIL register x26 = raw 0 and fixnum 0 also
   has bit-pattern 0, so callers doing `(when (null idx) …slot-missing…)`
   wrongly entered the not-found path for slot 0 (the first slot of
   every class) — which then either signaled slot-missing or dereferenced
   NIL.  See reference_aa64_fixnum_zero_nil.md.  Numeric comparisons
   work correctly on fixnum 0 vs -1, so callers now use `(< idx 0)`
   to detect the not-found case."
  ;; EQ first: the query is almost always the very symbol the class stored,
  ;; and the name-robust test below is several calls per slot.
  (let ((cur (aref cls 2)) (i 0))
    (loop
      (when (null cur) (return nil))
      (when (eq (car cur) slot-name) (return-from %clos-slot-index i))
      (setq i (+ i 1))
      (setq cur (cdr cur))))
  (let ((slots (aref cls 2))
        (idx 0))
    (let ((cur slots))
      (loop
        (when (null cur) (return -1))
        ;; Use name/hash-robust equality (not raw EQ): a class defined at
        ;; runtime-EVAL time interns its slot-name symbols as one object,
        ;; while a query symbol arriving from a *different* compilation unit
        ;; (e.g. map-slot-exists-p* walking a quoted list in ansi-test-aux, or
        ;; an eval'd test body) can be a distinct native-MVM-sym / CL-sym
        ;; wrapper with the SAME name+hash.  Mirrors the condition-slot path
        ;; and %collect-all-slots, which already key by name/hash.
        (when (%clos-sym-name-eq (car cur) slot-name) (return idx))
        (setq idx (+ idx 1))
        (setq cur (cdr cur))))))

;;; make-instance: user-facing function (build-time rewriter expands
;;; the common (make-instance 'class :k v ...) shape inline; this defun
;;; handles the rest — class-object args, missing/extra args, runtime
;;; (eval `(make-instance ...)) callers).
(defun %clos-cpl-name-member-p (class-name cpl-names)
  "True if CLASS-NAME (a specializer symbol) is EQ to some entry in
   CPL-NAMES, or name-matches one (mvm-eval class-name boundary)."
  ;; EQ over the whole list first: a miss is the common answer, and the name
  ;; test is several calls per element.
  (when (member class-name cpl-names :test (function eq))
    (return-from %clos-cpl-name-member-p t))
  (let ((cur cpl-names))
    (loop
      (when (null cur) (return nil))
      (when (%clos-class-name-eq (car cur) class-name)
        (return t))
      (setq cur (cdr cur)))))

(defun %clos-init-gf-allows-other-keys-p (gf-name cpl-names)
  "Scan the methods of GF-NAME (initialize-instance / shared-initialize)
   for one specialized on a class in CPL-NAMES whose stored method
   lambda-list contains &ALLOW-OTHER-KEYS.  CLHS 7.1.2: such a method
   makes EVERY keyword argument a valid initarg for MAKE-INSTANCE."
  (let ((gf (%find-gf gf-name)))
    (when gf
      (let ((methods (%gf-methods gf)))
        (let ((cur methods))
          (loop
            (when (null cur) (return nil))
            (let* ((m (car cur))
                   (specs (%method-specializers m))
                   ;; the class specializer is the LAST required arg for
                   ;; shared-initialize (obj slot-names) → index 0; for
                   ;; initialize-instance (obj) → index 0.  We only need
                   ;; the object specializer, always position 0.
                   (obj-spec (car specs)))
              (when (and obj-spec
                         (%clos-cpl-name-member-p obj-spec cpl-names))
                ;; %gf-record-method-meta stores
                ;;   (has-key has-rest aok key-name-strings)
                ;; so &ALLOW-OTHER-KEYS is at index 2.
                (let ((meta (%gf-method-meta-for gf m)))
                  (when (and meta (nth 2 meta))
                    (return t)))))
            (setq cur (cdr cur))))))))

(defun %clos-class-cpl-names (class-name)
  "CLASS-NAME consed onto its CPL (the class itself + ancestors)."
  (let ((cls (%find-clos-class class-name)))
    (if cls (aref cls 4) (list class-name))))

(defun %clos-methods-accept-other-initargs-p (class-name)
  "CLHS 7.1.2: MAKE-INSTANCE accepts ANY keyword when an applicable
   INITIALIZE-INSTANCE or SHARED-INITIALIZE method (specialized on a class
   in CLASS-NAME's CPL) declares &ALLOW-OTHER-KEYS.  asdf's
   `initialize-instance :after ((plan plan-traversal) &key ... &allow-other-keys)`
   is exactly this shape — without honoring it, (make-instance 'sequential-plan
   :system s :verbose t) wrongly rejected :verbose and every asdf OPERATE died."
  ;; Memoised per class, stamped with what the answer depends on: the
  ;; dispatch epoch (any CPL change) and the two GFs' method lists (replaced,
  ;; not mutated, by %GF-SET-METHODS).  Unmemoised, every MAKE-INSTANCE walked
  ;; every INITIALIZE-INSTANCE method -- one :AFTER method per class in
  ;; cl-bench's hierarchy -- checking CPL membership by name.
  (let* ((ii (%find-gf 'initialize-instance))
         (si (%find-gf 'shared-initialize))
         (iim (and ii (%gf-methods ii)))
         (sim (and si (%gf-methods si)))
         (ep (%gf-cache-epoch))
         (memo (and (symbolp class-name) class-name (%gf-cache-writable-p)
                    (or *clos-aok-memo*
                        (setq *clos-aok-memo* (make-hash-table :test (quote eq))))))
         (hit (and memo (gethash class-name memo))))
    (if (and hit (eql (svref hit 0) ep) (eq (svref hit 1) iim) (eq (svref hit 2) sim))
        (svref hit 3)
        (let* ((cpl-names (%clos-class-cpl-names class-name))
               (r (if (or (%clos-init-gf-allows-other-keys-p 'initialize-instance cpl-names)
                          (%clos-init-gf-allows-other-keys-p 'shared-initialize cpl-names))
                      t nil)))
          (when memo (puthash class-name memo (vector ep iim sim r)))
          r))))

(defvar *clos-aok-memo* nil
  "EQ hash: class name -> #(epoch ii-methods si-methods answer) for
   %CLOS-METHODS-ACCEPT-OTHER-INITARGS-P.")

(defun %clos-initarg-key-string (key)
  "Printable NAME of an initarg key, or NIL when it can't be recovered.
   Native-MVM symbols whose hash isn't in the build-time name table
   reverse-look-up to \"\" — treat that as unknown rather than letting
   every such symbol collapse into one equivalence class (the trap
   documented on %clos-sym-name-eq)."
  (let ((n (cond
             ((null key) nil)
             ((%cl-sym-p key) (%cl-sym-name key))
             ((symbolp key) (symbol-name key))
             ((stringp key) key)
             (t nil))))
    (if (and (stringp n) (> (length n) 0)) n nil)))

(defun %clos-init-gf-key-name-p (gf-name cpl-names key-name)
  "True if some method of GF-NAME whose OBJECT specializer is a class in
   CPL-NAMES declares a &KEY parameter named KEY-NAME (a string).

   CLHS 7.1.2: the valid initargs of MAKE-INSTANCE are the UNION of the
   slot :initarg names AND the keyword-parameter names of every applicable
   method on INITIALIZE-INSTANCE / SHARED-INITIALIZE / ALLOCATE-INSTANCE.
   Validating against slot :initargs alone rejects the extremely common
   shape

     (defclass character-encoding () (...no such slot...))
     (defmethod initialize-instance :after ((enc character-encoding)
                                            &key literal-char-code-limit) ...)
     (make-instance 'ascii :literal-char-code-limit 128)

   which is how babel (and many other libraries) pass configuration to an
   :after method without a backing slot."
  (when (null key-name) (return-from %clos-init-gf-key-name-p nil))
  (let ((gf (%find-gf gf-name)))
    (when gf
      (let ((cur (%gf-methods gf)))
        (loop
          (when (null cur) (return nil))
          (let* ((m (car cur))
                 ;; The instance is always the FIRST required parameter of
                 ;; initialize-instance / shared-initialize, so its
                 ;; specializer is at index 0 (same convention as
                 ;; %clos-init-gf-allows-other-keys-p).
                 (obj-spec (car (%method-specializers m))))
            (when (and obj-spec
                       (%clos-cpl-name-member-p obj-spec cpl-names))
              ;; %gf-record-method-meta stores
              ;;   (has-key has-rest aok key-name-strings)
              ;; so the &KEY parameter names are at index 3.
              (let ((meta (%gf-method-meta-for gf m)))
                (when meta
                  (let ((kc (nth 3 meta)))
                    (loop
                      (when (null kc) (return nil))
                      (let ((kn (car kc)))
                        (when (and (stringp kn) (> (length kn) 0)
                                   (string-equal kn key-name))
                          (return-from %clos-init-gf-key-name-p t)))
                      (setq kc (cdr kc))))))))
          (setq cur (cdr cur)))))))

(defun %clos-init-methods-declare-key-p (class-name key)
  "CLHS 7.1.2 union term: KEY is a &KEY parameter of some applicable
   INITIALIZE-INSTANCE / SHARED-INITIALIZE / ALLOCATE-INSTANCE method."
  (let ((key-name (%clos-initarg-key-string key)))
    (when key-name
      (let ((cpl-names (%clos-class-cpl-names class-name)))
        (or (%clos-init-gf-key-name-p 'initialize-instance cpl-names key-name)
            (%clos-init-gf-key-name-p 'shared-initialize cpl-names key-name)
            (%clos-init-gf-key-name-p 'allocate-instance cpl-names key-name))))))

(defun %clos-initarg-key-valid-p (class-name key)
  "True if KEY is a declared :initarg for some slot of CLASS-NAME (walking
   the CPL), a &KEY parameter of an applicable initialization method, or
   one of the always-accepted standard initargs.  Used to reject unknown
   initargs in MAKE-INSTANCE per CLHS 7.1.2."
  (cond
    ;; :allow-other-keys is always accepted (CLHS 7.1.2).
    ((%clos-sym-name-eq key :allow-other-keys) t)
    ;; Maps to at least one slot anywhere in the CPL → valid.
    ((%clos-initarg-to-slot class-name key) t)
    ;; Declared &KEY by an applicable initialization method → valid.
    ((%clos-init-methods-declare-key-p class-name key) t)
    (t nil)))

;;; ------------------------------------------------------------------
;;; CLHS 7.2.2 (CHANGE-CLASS) and 7.3 (REINITIALIZE-INSTANCE) initarg
;;; validity.  Same UNION shape as 7.1.2 above, but over DIFFERENT generic
;;; functions — and the standard is specific about which:
;;;
;;;   make-instance          initialize-instance / shared-initialize /
;;;                          allocate-instance
;;;   reinitialize-instance  reinitialize-instance / shared-initialize
;;;   change-class           update-instance-for-different-class /
;;;                          shared-initialize
;;;
;;; so none of the three can reuse another's predicate.  In particular an
;;; INITIALIZE-INSTANCE &key name is NOT a valid initarg for either of the
;;; other two operations, which is why these take the GF name as a
;;; parameter rather than hard-coding the 7.1.2 trio.
;;;
;;; The specializer POSITION is a parameter for the same reason: the class
;;; being initialized is parameter 0 of initialize-instance / shared-
;;; initialize / reinitialize-instance, but the NEW class is parameter 1 of
;;; UPDATE-INSTANCE-FOR-DIFFERENT-CLASS (its lambda list is (previous
;;; current …)).  Scanning index 0 there would test the OLD class and
;;; answer a different question.
;;; ------------------------------------------------------------------

(defun %clos-gf-method-key-at-p (gf-name cpl-names key-name idx)
  "True if some method of GF-NAME whose specializer at position IDX is a
   class in CPL-NAMES declares a &KEY parameter named KEY-NAME (a string).
   The generalization of %clos-init-gf-key-name-p, which is the IDX 0 case
   over the 7.1.2 generic functions."
  (when (null key-name) (return-from %clos-gf-method-key-at-p nil))
  (let ((gf (%find-gf gf-name)))
    (when gf
      (let ((cur (%gf-methods gf)))
        (loop
          (when (null cur) (return nil))
          (let* ((m (car cur))
                 (spec (nth idx (%method-specializers m))))
            (when (and spec (%clos-cpl-name-member-p spec cpl-names))
              ;; meta = (has-key has-rest aok key-name-strings)
              (let ((meta (%gf-method-meta-for gf m)))
                (when meta
                  (let ((kc (nth 3 meta)))
                    (loop
                      (when (null kc) (return nil))
                      (let ((kn (car kc)))
                        (when (and (stringp kn) (> (length kn) 0)
                                   (string-equal kn key-name))
                          (return-from %clos-gf-method-key-at-p t)))
                      (setq kc (cdr kc))))))))
          (setq cur (cdr cur)))))))

(defun %clos-gf-method-aok-at-p (gf-name cpl-names idx)
  "True if some method of GF-NAME whose specializer at position IDX is a
   class in CPL-NAMES declares &ALLOW-OTHER-KEYS — which makes EVERY
   keyword a valid initarg for that operation."
  (let ((gf (%find-gf gf-name)))
    (when gf
      (let ((cur (%gf-methods gf)))
        (loop
          (when (null cur) (return nil))
          (let* ((m (car cur))
                 (spec (nth idx (%method-specializers m))))
            (when (and spec (%clos-cpl-name-member-p spec cpl-names))
              (let ((meta (%gf-method-meta-for gf m)))
                (when (and meta (nth 2 meta))
                  (return-from %clos-gf-method-aok-at-p t)))))
          (setq cur (cdr cur)))))))

(defun %clos-reinit-initarg-valid-p (class-name key)
  "CLHS 7.3: KEY is a valid initarg for (REINITIALIZE-INSTANCE instance …)
   when it names a slot :initarg anywhere in CLASS-NAME's CPL, or is a &KEY
   parameter of an applicable REINITIALIZE-INSTANCE / SHARED-INITIALIZE
   method, or is :ALLOW-OTHER-KEYS.  INITIALIZE-INSTANCE keys are
   deliberately absent — reinitialize-instance never calls it."
  (cond
    ((%clos-sym-name-eq key :allow-other-keys) t)
    ((%clos-initarg-to-slot class-name key) t)
    (t
     (let ((kn (%clos-initarg-key-string key))
           (cpl (%clos-class-cpl-names class-name)))
       (and kn
            (or (%clos-gf-method-key-at-p 'reinitialize-instance cpl kn 0)
                (%clos-gf-method-key-at-p 'shared-initialize cpl kn 0)))))))

(defun %clos-reinit-methods-aok-p (class-name)
  "CLHS 7.3 leniency: an applicable REINITIALIZE-INSTANCE /
   SHARED-INITIALIZE method with &ALLOW-OTHER-KEYS accepts any keyword."
  (let ((cpl (%clos-class-cpl-names class-name)))
    (or (%clos-gf-method-aok-at-p 'reinitialize-instance cpl 0)
        (%clos-gf-method-aok-at-p 'shared-initialize cpl 0))))

(defun %clos-validate-reinit-initargs (class-name initargs)
  "Validate INITARGS for REINITIALIZE-INSTANCE on CLASS-NAME (CLHS 7.3).
   PROGRAM-ERROR on a malformed / odd-length plist or a non-symbol key,
   ERROR on an initarg outside the 7.3 union — unless :ALLOW-OTHER-KEYS is
   true at the call site or an applicable method declares it.
   Does nothing when CLASS-NAME is not a registered CLOS class."
  (when (%find-clos-class class-name)
    ;; 1. proper, even-length, symbol-keyed plist
    (let ((cur initargs))
      (loop
        (when (null cur) (return nil))
        (when (not (consp cur)) (%signal-program-error))
        (when (null (cdr cur)) (%signal-program-error))
        (let ((key (car cur)))
          (when (not (or (symbolp key) (%cl-sym-p key)))
            (%signal-program-error)))
        (setq cur (cdr (cdr cur)))))
    ;; 2. call-site :allow-other-keys — leftmost occurrence wins
    (let ((aok nil) (aok-seen nil) (cur initargs))
      (loop
        (when (or (null cur) (null (cdr cur))) (return nil))
        (when (and (not aok-seen) (%clos-sym-name-eq (car cur) :allow-other-keys))
          (setq aok-seen t)
          (when (car (cdr cur)) (setq aok t)))
        (setq cur (cdr (cdr cur))))
      (when (and (not aok) (%clos-reinit-methods-aok-p class-name))
        (setq aok t))
      ;; 3. every supplied initarg must be in the union
      (unless aok
        (let ((c2 initargs))
          (loop
            (when (null c2) (return nil))
            (let ((key (car c2)))
              (unless (%clos-reinit-initarg-valid-p class-name key)
                (error 'simple-program-error
                       :format-control "reinitialize-instance: invalid initarg ~S"
                       :format-arguments (list key))))
            (setq c2 (cdr (cdr c2)))))))))

(defun %clos-change-class-initarg-valid-p (new-name key)
  "CLHS 7.2.2: KEY is a valid initarg for (CHANGE-CLASS instance NEW-NAME …)
   when it names a slot :initarg anywhere in NEW-NAME's CPL, or is a &KEY
   parameter of an applicable UPDATE-INSTANCE-FOR-DIFFERENT-CLASS method
   (whose NEW-class parameter is the SECOND one) or SHARED-INITIALIZE
   method, or is :ALLOW-OTHER-KEYS."
  (cond
    ((%clos-sym-name-eq key :allow-other-keys) t)
    ((%clos-initarg-to-slot new-name key) t)
    (t
     (let ((kn (%clos-initarg-key-string key))
           (cpl (%clos-class-cpl-names new-name)))
       (and kn
            (or (%clos-gf-method-key-at-p 'update-instance-for-different-class
                                          cpl kn 1)
                (%clos-gf-method-key-at-p 'shared-initialize cpl kn 0)))))))

(defun %clos-change-class-methods-aok-p (new-name)
  "CLHS 7.2.2 leniency: an applicable UPDATE-INSTANCE-FOR-DIFFERENT-CLASS /
   SHARED-INITIALIZE method with &ALLOW-OTHER-KEYS accepts any keyword."
  (let ((cpl (%clos-class-cpl-names new-name)))
    (or (%clos-gf-method-aok-at-p 'update-instance-for-different-class cpl 1)
        (%clos-gf-method-aok-at-p 'shared-initialize cpl 0))))

(defun %clos-validate-initargs-d (class-or-name initargs)
  "Like %clos-validate-initargs but accepts a class designator (name
   symbol OR class object).  Used by the compiled make-instance
   expansion, which may pass a (find-class …) result.  Resolves the
   class-name, then validates only when the class is registered."
  (let ((class-name (if (%clos-class-p class-or-name)
                        (aref class-or-name 1)
                        class-or-name)))
    (when (%find-clos-class class-name)
      (%clos-validate-initargs class-name initargs))))

(defun %clos-validate-initargs (class-name initargs)
  "Validate INITARGS (a plist) for MAKE-INSTANCE on CLASS-NAME.  Signals
   PROGRAM-ERROR for a malformed (odd-length) initarg list, and ERROR for
   an unrecognised initarg keyword unless :allow-other-keys is non-NIL.
   Per CLHS 7.1.2 / 7.1.1."
  ;; 1. The initarg list must be a proper even-length plist.  CLHS 7.1.2:
  ;; a malformed / odd-length initarg list is a PROGRAM-ERROR
  ;; (make-instance.error.2), not a plain simple-error.
  (let ((cur initargs) (count 0))
    (loop
      (when (null cur) (return nil))
      (when (not (consp cur))
        (%signal-program-error))
      (setq count (+ count 1))
      (setq cur (cdr cur)))
    (when (not (= 0 (mod count 2)))
      (%signal-program-error)))
  ;; 2. Determine whether :allow-other-keys is non-NIL.  CLHS 7.1.2: a
  ;; supplied :allow-other-keys in the CALL takes precedence; if absent
  ;; from the call, a :default-initargs :allow-other-keys on the class
  ;; (or an ancestor) supplies it (class-24.2: :nonsense is allowed
  ;; because the default-initarg sets :allow-other-keys t).  An explicit
  ;; :allow-other-keys nil in the call overrides the default (class-24.3).
  (let ((aok nil)
        (aok-supplied nil)
        (cur initargs))
    (loop
      (when (null cur) (return nil))
      (when (and (consp (cdr cur))
                 (%clos-sym-name-eq (car cur) :allow-other-keys))
        (setq aok-supplied t)
        (when (cadr cur) (setq aok t)))
      (setq cur (cddr cur)))
    ;; Not in the call?  Consult the class's combined default-initargs.
    (when (not aok-supplied)
      (let ((dis (%clos-default-initargs-for-class class-name)))
        (let ((dc dis))
          (loop
            (when (null dc) (return nil))
            (let ((entry (car dc)))
              (when (%clos-sym-name-eq (car entry) :allow-other-keys)
                ;; entry = (key . thunk); evaluate the thunk for its value.
                (let ((v (funcall (cdr entry))))
                  (when v (setq aok t)))
                (return nil)))
            (setq dc (cdr dc))))))
    ;; CLHS 7.1.2: an applicable INITIALIZE-INSTANCE / SHARED-INITIALIZE
    ;; method declaring &ALLOW-OTHER-KEYS makes all keywords valid initargs.
    (when (and (not aok) (%clos-methods-accept-other-initargs-p class-name))
      (setq aok t))
    ;; 3. Unless :allow-other-keys, every supplied initarg must be valid.
    (unless aok
      (let ((c2 initargs))
        (loop
          (when (null c2) (return nil))
          (let ((key (car c2)))
            (unless (%clos-initarg-key-valid-p class-name key)
              (error 'simple-program-error
                     :format-control "make-instance: invalid initarg ~S"
                     :format-arguments (list key))))
          (setq c2 (cddr c2)))))))

(defun %clos-defaulted-initargs (class-name initargs)
  "INITARGS, then each default initarg of CLASS-NAME whose key they lack, its form evaluated now."
  (let ((more nil))
    (dolist (e (and (symbolp class-name) (%clos-default-initargs-for-class class-name)))
      (unless (%initargs-has-key-p initargs (car e))
        (setq more (cons (funcall (cdr e)) (cons (car e) more)))))
    (if more (append initargs (nreverse more)) initargs)))

(defvar *%plan-dm* nil
  "Direct-mapped front of %CLOS-INSTANCE-PLAN for MAKE-INSTANCE: 64 of #(CLASS-NAME PLAN MEMO) by the
   name's hash, good while *CLOS-REG-MEMO* is MEMO and the plan's own stamp holds.")

(defun %make-instance-fast (args)
  "The instance MAKE-INSTANCE of ARGS makes, when its class's DIRECT plan is at hand and has seen
   these very initarg keys: they are valid, then, and not odd in number.  Else NIL."
  (let* ((name (car args)) (st (obj-subtag name)) (dm *%plan-dm*))
    (when (and (or (eq st #x50) (eq st #x53)) (%prim-simple-vector-p dm) (fixnump (%slot-ref name 0)))
      (let ((e (svref dm (logand (the fixnum (%slot-ref name 0)) 63))))
        (when (and e (eq (%slot-ref e 0) name) (eq (%slot-ref e 2) *clos-reg-memo*))
          (let* ((plan (%slot-ref e 1)) (initargs (cdr args)) (sigs (%slot-ref plan 6)))
            (when (eql (%slot-ref plan 0) (%clos-method-gen))
              (loop
                (when (null sigs) (return nil))
                (when (%clos-plan-sig-p (car sigs) initargs)
                  (return (%clos-plan-make plan name initargs)))
                (setq sigs (cdr sigs))))))))))

(defun %plan-dm-put (name plan)
  (let ((h (%slot-ref name 0)) (memo *clos-reg-memo*))
    (when (and (fixnump h) memo (%gf-cache-writable-p))
      (unless (%prim-simple-vector-p *%plan-dm*)
        (setq *%plan-dm* (make-array 64 :initial-element nil)))
      (setf (svref *%plan-dm* (logand (the fixnum h) 63)) (vector name plan memo)))))

(defun %make-instance-list (args)
  "List-form MAKE-INSTANCE.  ARGS is (class-designator . initargs).

   This is THE single implementation of the CLHS 7.1.1 instance-creation
   protocol: allocate, validate the initarg plist (7.1.2), then dispatch
   INITIALIZE-INSTANCE — which is what runs the user's
   `(defmethod initialize-instance :after ...)` / SHARED-INITIALIZE
   methods.  Every entry point routes here:

     - the MAKE-INSTANCE defun below (apply / funcall / #'make-instance),
     - compiler.lisp's MAKE-INSTANCE macro (the ordinary compiled
       `(make-instance 'c ...)` call form, both build-time image source
       and runtime eval2), and
     - the SBCL-side ANSI corpus rewriter in build-ansi-common.lisp.

   Before task #246 the latter two each open-coded
   `%make-instance` + `%shared-init-default-spread`, which skips GF
   dispatch entirely — so user initialization methods NEVER ran on the
   ordinary call form (only via apply/funcall), and the direct form also
   failed to bind *clos-applying-defaults* so (:default-initargs ...)
   silently did not apply.

   Takes a LIST rather than a &rest tail because modus's funcall+&rest
   path collapses arguments when nargs > +max-reg-args+, which would
   silently drop trailing initargs."
  (cond
    ((null args) (error "make-instance: requires a class designator"))
    ((%make-instance-fast args))
    ;; Neither a class nor a class name: the user's own MAKE-INSTANCE
    ;; methods decide (MAKE-INSTANCE.1/.2 specialise it on an instance).
    ((and (not (symbolp (car args))) (not (%clos-class-p (car args)))
          (not (%class-proxy-p (car args))) (%find-gf 'make-instance))
     (%gf-dispatch 'make-instance args))
    (t
     (let* ((class-or-name (car args))
            (initargs (cdr args))
            (class-name (if (%clos-class-p class-or-name)
                            (aref class-or-name 1)
                            class-or-name))
            ;; CLHS 7.1.2: an odd-length initarg plist is a PROGRAM-ERROR
            ;; regardless of whether the class resolves, so check it
            ;; BEFORE allocating (make-instance.error.2).
            (odd (oddp (length initargs)))
            (plan (progn (when odd (%signal-program-error))
                         (when (%builtin-descriptor-name-p class-name)
                           (error "make-instance: ~S is a built-in class" class-name))
                         (and (symbolp class-name) class-name
                              (%clos-instance-plan class-name)))))
       (when (and plan (svref plan 1))
         (return-from %make-instance-list
           (%make-instance-planned plan class-name initargs))))
     (let* ((class-or-name (car args))
            (initargs (cdr args))
            (class-name (if (%clos-class-p class-or-name)
                            (aref class-or-name 1)
                            class-or-name))
            (inst (%make-instance class-or-name))
            (plan (and (symbolp class-name) class-name (%clos-instance-plan class-name)))
            ;; make-instance applies default-initargs (CLHS 7.1.4); the
            ;; SHARED-INITIALIZE default body reads this flag.
            ;;
            ;; SETQ + UNWIND-PROTECT, deliberately NOT a LET rebinding.
            ;; The MVM compiler only turns a LET of a special into a real
            ;; save/set/restore of the global when the name is in the
            ;; CLHS-standard specials table, *clhs-extra-specials*, or the
            ;; runtime-defvar registry (compiler.lisp compile-form's
            ;; LET/LET* dispatch).  *clos-applying-defaults* is in none of
            ;; them, so `(let ((*clos-applying-defaults* t)) ...)` compiles
            ;; to a plain LEXICAL frame slot and the callee that reads the
            ;; GLOBAL sees no change at all.  Verified by dumping the IR for
            ;; both shapes with the real compiler: the LET form emits 29 IR
            ;; ops and zero global ops, while a LET of a known CLHS special
            ;; (*print-base*) emits 80 with the save/set/restore triple.
            (saved-defaults *clos-applying-defaults*))
       ;; No standard class: a built-in or structure class, or no class at all
       ;; (MAKE-INSTANCE.ERROR.6).  This answered NIL.
       (when (null inst)
         (error "make-instance: ~S does not name a standard class" class-or-name))
       ;; CLHS 7.1.2: reject malformed / unknown initargs.  Only validate
       ;; for genuine CLOS classes (registered); skip when inst allocation
       ;; succeeded but the class has no slot-info (defensive).
       (when (%find-clos-class class-name)
         (if (and plan (svref plan 8))
             (%clos-plan-validate plan class-name initargs)
             (%clos-validate-initargs class-name initargs)))
       ;; INITIALIZE-INSTANCE gets the DEFAULTED initargs (CLHS 7.1.3, 7.1.4): its methods saw
       ;; only the ones in the call.
       (setq initargs (%clos-defaulted-initargs class-name initargs))
       (setq *clos-applying-defaults* t)
       (unwind-protect
            (%dispatch-initialize-instance (cons inst initargs))
         (setq *clos-applying-defaults* saved-defaults))
       inst))))

;;; ---- THE INSTANTIATION PLAN ----
;;;
;;; Everything MAKE-INSTANCE's default protocol looks up -- which slots each
;;; initarg fills, the class's default initargs and the slots they fill, each
;;; slot's initform, whether an initarg list is valid -- depends on the class
;;; and on the methods of the initialization GFs, not on the call.  cl-bench
;;; CLOS/simple-instantiate spent ~3 us per instance re-deriving it:
;;; validation 31%, the slot-filling walk 45%, most of both in memo-table
;;; GETHASHes per slot and per initarg.
;;;
;;; So the answers are computed once per class into a PLAN, kept in slot 9 of
;;; *CLOS-REG-MEMO* -- which every class or slot-registry change drops -- and
;;; stamped with *CLOS-METHOD-GEN*, which every method-list change bumps.
;;; Three uses, each with its own condition:
;;;   VALIDATE  the initarg key lists already validated (validity depends only
;;;             on the keys once :ALLOW-OTHER-KEYS is ruled out); not for a
;;;             class with an :ALLOW-OTHER-KEYS default initarg.
;;;   FILL      the default SHARED-INITIALIZE body for SLOT-NAMES T under
;;;             MAKE-INSTANCE; not with a class-allocated slot, more than 60
;;;             slots, or an initarg naming a slot missing from the layout.
;;;   DIRECT    MAKE-INSTANCE without dispatching INITIALIZE-INSTANCE at all:
;;;             FILL, and no INITIALIZE-INSTANCE / SHARED-INITIALIZE method
;;;             could apply.
;;; A class none of them covers takes the general path, unchanged.
;;;
;;;             Or only :AFTER methods of INITIALIZE-INSTANCE, which then run on the
;;;             instance and the defaulted initargs.
;;; Plan: #(gen direct-p nslots initarg-map defaults initforms sigs
;;;         fill-p validate-p layout afters class)
;;;   afters       those :AFTER methods, in the order they run
;;;   initarg-map  ((key (idx . bit) ...) ...)
;;;   defaults     ((key thunk (idx . bit) ...) ...)   CPL order
;;;   initforms    ((idx bit . thunk) ...)
;;;   sigs         validated initarg key lists

(defun %clos-plan-idxs (cls class-name key)
  "The (index . bit) pairs of the slots initarg KEY fills, or :MISSING when
   one of them is not in CLS's layout (a superclass redefined under it):
   SET-SLOT-VALUE's SLOT-MISSING is the answer there, so no FILL."
  (let ((acc nil))
    (dolist (nm (%clos-initarg-to-slots class-name key) (nreverse acc))
      (let ((i (%clos-slot-index cls nm)))
        (if (>= i 0)
            (setq acc (cons (cons i (ash 1 i)) acc))
            (return :missing))))))

(defun %clos-plan-methods-apply-p (gf-name cpl-names)
  "True if some method of GF-NAME could apply to an instance whose class
   has CPL-NAMES (a non-symbol specializer counts as applicable)."
  (let ((gf (%find-gf gf-name)))
    (and gf
         (dolist (m (%gf-methods gf) nil)
           (let ((spec (car (%method-specializers m))))
             (when (or (not (symbolp spec))
                       (%clos-cpl-name-member-p spec cpl-names))
               (return t)))))))

(defun %clos-plan-after-methods (class-name cls)
  "The INITIALIZE-INSTANCE methods for an instance of CLASS-NAME in the order they run, when
   every one is an :AFTER method on the class alone that cannot look at the next-method state;
   else :NO."
  (let* ((gf (%find-gf 'initialize-instance))
         (inst (%clos-alloc-instance class-name (length (aref cls 2)) (%clos-layout cls)))
         (applicable (%collect-applicable-methods gf (list inst))) (acc nil))
    (dolist (m (%gf-methods gf))          ; an (EQL x) method may be for an instance to come
      (unless (symbolp (car (%method-specializers m))) (return-from %clos-plan-after-methods :no)))
    (dolist (m applicable acc)
      (unless (and (eq (%method-qualifier m) :after)
                   (%gf-methods-cnm-free-p (list m))
                   (dolist (sp (cdr (%method-specializers m)) t)
                     (unless (eq sp 't) (return nil))))
        (return :no))
      (setq acc (cons m acc)))))

(defun %clos-instance-plan-build (class-name)
  (let ((p (make-array 12))
        ;; no plan for a funcallable class: the plan writes slots by index
        ;; into the instance vector, and its instance is a closure
        (cls (and (not (%class-funcallable-p class-name)) (%find-clos-class class-name))))
    (aset p 0 (%clos-method-gen))
    (aset p 1 nil) (aset p 6 nil) (aset p 7 nil) (aset p 8 nil) (aset p 10 nil)
    (aset p 11 cls)
    (when cls
      (let* ((names (aref cls 2))
             (n (length names))
             (cpl (%clos-class-cpl-names class-name))
             (dis (%clos-default-initargs-for-class class-name))
             (imap nil) (defs nil) (ifs nil) (i 0)
             (fill (and (<= n 60)
                        (dolist (nm names t)
                          (when (%slot-class-owner class-name nm) (return nil))))))
        (aset p 8 (dolist (e dis t)
                    (when (%clos-sym-name-eq (car e) :allow-other-keys) (return nil))))
        (when fill
          (dolist (nm names)
            (let ((th (%clos-initform-thunk class-name nm)))
              (when th (setq ifs (cons (cons i (cons (ash 1 i) th)) ifs))))
            (setq i (+ i 1)))
          ;; Every key some class of the CPL names as a slot initarg.
          (dolist (c cpl)
            (let ((info (%clos-slot-info-for c)))
              (dolist (e (and info (car info)))
                (let ((k (car e)))
                  (unless (assoc k imap :test (function eq))
                    (let ((prs (%clos-plan-idxs cls class-name k)))
                      (when (eq prs :missing) (setq fill nil))
                      (setq imap (cons (cons k prs) imap))))))))
          (dolist (e dis)
            (let ((prs (%clos-plan-idxs cls class-name (car e))))
              (when (eq prs :missing) (setq fill nil))
              (setq defs (cons (cons (car e) (cons (cdr e) prs)) defs)))))
        (aset p 2 n)
        (aset p 9 (%clos-layout cls))
        (aset p 3 imap)
        (aset p 4 (nreverse defs))
        (aset p 5 (nreverse ifs))
        (aset p 7 fill)
        (aset p 1 (and fill (svref p 8)
                       (not (%clos-plan-methods-apply-p 'shared-initialize cpl))
                       (or (not (%clos-plan-methods-apply-p 'initialize-instance cpl))
                           (let ((after (%clos-plan-after-methods class-name cls)))
                             (and (not (eq after :no))
                                  (progn (aset p 10 after) t))))))))
    p))

(defvar *clos-last-plan* nil
  "#(memo-vector class-name plan): the last plan %CLOS-INSTANCE-PLAN found,
   valid while *CLOS-REG-MEMO* is that vector and the plan's stamp holds.")

(defun %clos-instance-plan (class-name)
  "CLASS-NAME's instantiation plan, or NIL (no such class, or a worker thread
   before the main thread built one).  Built and stored on the main thread
   only."
  (let ((v *clos-reg-memo*)
        (last *clos-last-plan*))
    (if (and last v (eq (svref last 0) v) (eq (svref last 1) class-name)
             (eql (svref (svref last 2) 0) (%clos-method-gen)))
        (svref last 2)
        (let ((hit (and v (gethash class-name (svref v 9)))))
          (if (and hit (eql (svref hit 0) (%clos-method-gen)))
              (progn (when (%gf-cache-writable-p)
                       (setq *clos-last-plan* (vector v class-name hit)))
                     hit)
              (if (and (%gf-cache-writable-p) (%find-clos-class class-name))
                  (let ((p (%clos-instance-plan-build class-name))
                        (v2 *clos-reg-memo*))
                    (when (null v2)
                      (setq v2 (%clos-reg-memo-vector))
                      (setq *clos-reg-memo* v2))
                    (puthash class-name (svref v2 9) p)
                    p)
                  nil))))))

(defun %clos-plan-sig-p (sig initargs)
  "True if SIG lists exactly INITARGS's keys, in order, by EQ, and each has its value."
  (loop
    (when (null initargs) (return (null sig)))
    (when (or (null sig) (not (eq (car sig) (car initargs))) (null (cdr initargs))) (return nil))
    (setq sig (cdr sig))
    (setq initargs (cddr initargs))))

(defun %clos-plan-validate (plan class-name initargs)
  "%CLOS-VALIDATE-INITARGS through PLAN's memo of validated key lists."
  (unless (dolist (sig (svref plan 6) nil)
            (when (%clos-plan-sig-p sig initargs) (return t)))
    (%clos-validate-initargs class-name initargs)
    ;; Valid.  Remember the key list unless :ALLOW-OTHER-KEYS is among the
    ;; keys -- then validity turned on its VALUE, not just the keys.
    (let ((keys nil) (aok nil) (cur initargs))
      (loop (when (null cur) (return nil))
        (when (%clos-sym-name-eq (car cur) :allow-other-keys) (setq aok t))
        (setq keys (cons (car cur) keys))
        (setq cur (cddr cur)))
      (when (and (not aok) (%gf-cache-writable-p)
                 (< (length (svref plan 6)) 8))
        (aset plan 6 (cons (nreverse keys) (svref plan 6)))))))

(defun %clos-plan-fill (sv prs val mask)
  "Store VAL into each slot of PRS ((idx . bit) ...) of slot vector SV not
   yet in MASK; the new mask."
  (dolist (pr prs mask)
    (when (eql (logand mask (cdr pr)) 0)
      ;; %WORD-ASET: the instance is a plain vector, and ASET dispatched on
      ;; the array type per store.
      (%word-aset sv (car pr) val)
      (setq mask (logior mask (cdr pr))))))

(defun %clos-plan-init (plan class-name inst initargs)
  "The default SHARED-INITIALIZE of INST for SLOT-NAMES T under MAKE-INSTANCE,
   through PLAN -- as %SHARED-INIT-DEFAULT-SPREAD does it: explicit initargs
   (leftmost wins per slot), then each default initarg whose key was not
   supplied (evaluated, filling its slots not yet filled), then the initform
   of every slot neither filled nor already bound."
  (let ((imap (svref plan 3)) (mask 0) (cur initargs) (sv (%inst-slots inst)))
    (loop
      (when (or (null cur) (null (cdr cur))) (return nil))
      (let* ((key (car cur))
             (e (let ((m imap))
                  (loop (when (null m) (return nil))
                    (when (eq (car (car m)) key) (return (car m)))
                    (setq m (cdr m))))))
        ;; A key the map does not hold by EQ (a method's &KEY, or the same
        ;; name as another symbol object) is looked up the general way.
        (if e
            (setq mask (%clos-plan-fill sv (cdr e) (cadr cur) mask))
            (let ((prs (%clos-plan-idxs (%find-clos-class class-name) class-name key)))
              (if (eq prs :missing)
                  (dolist (nm (%clos-initarg-to-slots class-name key))
                    (set-slot-value inst nm (cadr cur)))
                  (setq mask (%clos-plan-fill sv prs (cadr cur) mask))))))
      (setq cur (cddr cur)))
    (dolist (d (svref plan 4))
      (unless (%initargs-has-key-p initargs (car d))
        (setq mask (%clos-plan-fill sv (cddr d) (funcall (cadr d)) mask))))
    (dolist (f (svref plan 5))
      (when (and (eql (logand mask (cadr f)) 0)
                 (eql (aref sv (car f)) -999))
        (%word-aset sv (car f) (funcall (cddr f)))))
    inst))

(defun %make-instance-planned (plan class-name initargs)
  "MAKE-INSTANCE through a DIRECT plan: validate, allocate, initialize."
  (%clos-plan-validate plan class-name initargs)
  (%plan-dm-put class-name plan)
  (%clos-plan-make plan class-name initargs))

(defun %clos-plan-make (plan class-name initargs)
  "The instance a DIRECT plan makes with INITARGS, which are valid."
  (let ((after (svref plan 10)))
    ;; Evaluated here, the defaults are in INITARGS and %CLOS-PLAN-INIT does not evaluate them.
    (when (and after (svref plan 4))
      (setq initargs (%clos-defaulted-initargs class-name initargs)))
    ;; a class with a plan is not funcallable: %CLOS-ALLOC-INSTANCE's other question
    (let ((inst (%clos-plan-init plan class-name
                                 (%clos-alloc-of (svref plan 11) (svref plan 2) (svref plan 9))
                                 initargs)))
      (when after (%gf-run-each after (cons inst initargs)))
      inst)))

(defun make-instance (&rest args)
  "Per CLHS 7.1.1, MAKE-INSTANCE allocates an instance and dispatches
   INITIALIZE-INSTANCE on it with the initargs.  We bypass apply on
   initialize-instance — that goes through funcall+&rest, which in
   modus loses trailing args when nargs > +max-reg-args+.  Instead we
   call the list-form entry directly with the args list."
  (%make-instance-list args))

(defun %make-instance (class-or-name)
  "Allocate a new CLOS instance.  Accepts either a class name (symbol)
   or a class-object (returned by find-class).  Initargs are handled
   at build time by the SBCL-side rewriter for the (make-instance
   'symbol :k v ...) shape; the class-object shape is for runtime
   (eval `(make-instance (find-class 'X))) and similar."
  (let* ((cls (if (%clos-class-p class-or-name)
                  class-or-name
                  (%find-clos-class class-or-name)))
         (class-name (if (%clos-class-p class-or-name)
                         (aref class-or-name 1)
                         class-or-name)))
    (when (null cls) (return-from %make-instance nil))
    (%clos-alloc-instance class-name (length (aref cls 2)) (%clos-layout cls))))

;;; ---- INSTANCES AND THEIR LAYOUT ----
;;;
;;; An instance is #(%CLOS-INSTANCE class-name SLOTS LAYOUT): SLOTS a vector of
;;; the slot values in the class's effective-slot order (-999 = unbound), and
;;; LAYOUT the class's (effective-slot-names . VALID) when it was made -- what
;;; SBCL calls the wrapper.  The slots live in their own vector so a class
;;; REDEFINITION can give an existing instance a different number of them
;;; without changing the instance's identity (CLHS 4.3.6), and so CHANGE-CLASS
;;; can.  Redefining a class with different slots, or MAKE-INSTANCES-OBSOLETE,
;;; clears VALID on its layout and installs a new one; the next slot access to
;;; an instance holding the old one updates it first (%CLOS-UPDATE-OBSOLETE-
;;; INSTANCE): values carried over by slot name, then
;;; UPDATE-INSTANCE-FOR-REDEFINED-CLASS with the added and discarded slots.
;;; Before this, an instance was the flat vector #(%CLOS-INSTANCE class-name
;;; s0 s1 ...), and after a redefinition its reads used the NEW slot indices
;;; on the OLD cells -- another slot's value, silently.
;;;
;;; Pathnames are %CLOS-INSTANCE vectors of their own shape (cl-fileio) with
;;; no slots; nothing here indexes them.

(defun %clos-layout (cls)
  "CLS's current layout: (effective-slot-names . T)."
  (if (>= (array-length cls) 6)
      (aref cls 5)
      (let ((l (cons (aref cls 2) t))) l)))

(defun %clos-invalidate-layout (cls)
  "Make CLS's instances obsolete: their layout stops being VALID."
  (when (>= (array-length cls) 6)
    (let ((l (aref cls 5)))
      (when (consp l) (set-cdr l nil)))))

(defun %clos-alloc-of (c n layout)
  "An instance vector: class C (its object, or a name that has none), N unbound slots, LAYOUT."
  (let ((inst (make-array 4))
        (sv (make-array n))
        (i 0))
    (declare (fixnum n i))
    (loop
      (when (= i n) (return nil))
      ;; Literal -999 (the unbound marker); %WORD-ASET, the vector is fresh.
      (%word-aset sv i -999)
      (setq i (+ i 1)))
    (%word-aset inst 0 '%clos-instance)
    (%word-aset inst 1 c)
    (%word-aset inst 2 sv)
    (%word-aset inst 3 layout)
    inst))

(defun %clos-alloc-instance (class-name n layout)
  "A fresh instance of CLASS-NAME with N unbound slots and LAYOUT."
  ;; the class OBJECT (see CLASS IDENTITY), when there is one
  (let ((inst (%clos-alloc-of (or (%find-clos-class class-name) class-name) n layout)))
    (if (%class-funcallable-p class-name) (%make-fin inst) inst)))

(defun %inst-slots (obj)
  "OBJ's slot vector, after bringing OBJ up to its class's current layout."
  (let ((l (aref obj 3)))
    (if (and (consp l) (null (cdr l)))
        (%clos-update-obsolete-instance obj)
        (aref obj 2))))

(defun %clos-list-index (nm names)
  (let ((i 0))
    (loop
      (when (null names) (return nil))
      (when (eq (car names) nm) (return i))
      (setq i (+ i 1))
      (setq names (cdr names)))))

(defun %clos-update-obsolete-instance (obj)
  "CLHS 4.3.6: OBJ's class was redefined since OBJ was made (its layout is
   no longer valid).  Carry each slot's value over by name into a vector for
   the current layout, install both, then call
   UPDATE-INSTANCE-FOR-REDEFINED-CLASS with the added local slots, the
   discarded ones and a plist of the discarded slots' values (whose default
   method runs SHARED-INITIALIZE on the added slots, i.e. their initforms).
   Returns the new slot vector."
  (let* ((class-name (%inst-key obj))
         (cls (%find-clos-class class-name))
         (new-layout (and cls (%clos-layout cls))))
    (if (or (null new-layout) (eq new-layout (aref obj 3)))
        (aref obj 2)
        (let* ((old-names (car (aref obj 3)))
               (old-v (aref obj 2))
               (old-n (array-length old-v))
               (new-names (car new-layout))
               (nv (make-array (length new-names)))
               (added nil) (discarded nil) (plist nil) (i 0))
          (dolist (nm new-names)
            (let ((j (%clos-list-index nm old-names)))
              (if (and j (< j old-n))
                  (aset nv i (aref old-v j))
                  (progn
                    (aset nv i -999)
                    (unless (%slot-class-owner class-name nm)
                      (setq added (cons nm added))))))
            (setq i (+ i 1)))
          (let ((j 0))
            (dolist (nm old-names)
              (unless (%clos-list-index nm new-names)
                (setq discarded (cons nm discarded))
                (when (< j old-n)
                  (let ((v (aref old-v j)))
                    (unless (and (fixnump v) (= v -999))
                      (setq plist (cons nm (cons v plist)))))))
              (setq j (+ j 1))))
          (aset obj 2 nv)
          (aset obj 3 new-layout)
          ;; Default initargs belong to MAKE-INSTANCE, not to this update.
          (let ((saved *clos-applying-defaults*))
            (setq *clos-applying-defaults* nil)
            (unwind-protect
                 (update-instance-for-redefined-class
                  obj (nreverse added) (nreverse discarded) plist)
              (setq *clos-applying-defaults* saved)))
          (aref obj 2)))))

(defun %slot-locate-scan (class-name slot-name)
  "Where SLOT-NAME lives for instances of CLASS-NAME: its instance slot index,
   :CLASS for a class-allocated slot, :MISSING when the class has no such slot
   or is unknown."
  (let ((cls (%find-clos-class class-name)))
    (cond ((null cls) :missing)
          ((%slot-class-owner class-name slot-name) :class)
          (t (let ((idx (%clos-slot-index cls slot-name)))
               (if (< idx 0) :missing idx))))))

(defun %struct-slot-missing (obj slot-name op)
  "A DEFSTRUCT instance has no slot SLOT-NAME: signal, as SLOT-MISSING's default does."
  (error "~S: the slot ~S is missing from ~S, a structure of type ~S."
         op slot-name obj (%struct-type-name obj)))

(defun %struct-slot-location (obj slot-name op)
  "Where slot SLOT-NAME of DEFSTRUCT instance OBJ is stored: its array index (the slots follow
   the marker and the type name), or a SLOT-MISSING error."
  (let ((idx (%struct-slot-index (%struct-type-name obj) slot-name)))
    (if (< idx 0) (%struct-slot-missing obj slot-name op) (+ 2 idx))))

(defvar *%slot-dm* nil
  "Direct-mapped front of %SLOT-LOCATE-SCAN: 256 of #(CLASS SLOT-NAME INDEX MEMO), good while
   *CLOS-REG-MEMO* is MEMO -- any class change drops that.  The memo itself is a hash table by the
   class's name and a list by the slot's: 80 of a SLOT-VALUE's 120 ns.")

(defun %slot-dm-index (c slot-name)
  "Where (C SLOT-NAME) goes in *%SLOT-DM*, or NIL: C is no class object, or a name has no hash."
  (let ((st (obj-subtag slot-name)))
    (and (or (eq st #x50) (eq st #x53)) (eq (obj-subtag c) #x32) (>= (%prim-array-length c) 6)
         (let* ((h (%slot-ref slot-name 0)) (n (%slot-ref c 1)) (sn (obj-subtag n)))
           (and (fixnump h) (or (eq sn #x50) (eq sn #x53))
                (let ((g (%slot-ref n 0)))
                  (and (fixnump g)
                       (logand (logxor (the fixnum h) (the fixnum g)) 255))))))))

(defun %slot-cell (obj slot-name)
  "The index of SLOT-NAME in the slot vector of OBJ, a CLOS instance of its class's present
   layout, when *%SLOT-DM* has it or it can be put there; else NIL, for the long way."
  (let* ((c (%slot-ref obj 1)) (l (%slot-ref obj 3)) (i (%slot-dm-index c slot-name)))
    (and i (not (and (consp l) (null (cdr l))))
         (let* ((dm *%slot-dm*) (memo *clos-reg-memo*)
                (e (and memo (%prim-simple-vector-p dm) (svref dm i))))
           (if (and e (eq (%slot-ref e 0) c) (eq (%slot-ref e 1) slot-name) (eq (%slot-ref e 3) memo))
               (%slot-ref e 2)
               (and (%gf-cache-writable-p)
                    (let ((loc (%clos-reg-memo2 8 (%inst-key obj) slot-name
                                                (function %slot-locate-scan)))
                          (new (make-array 4)))
                      (and (fixnump loc)
                           (progn
                             (setf (svref new 0) c) (setf (svref new 1) slot-name)
                             (setf (svref new 2) loc) (setf (svref new 3) *clos-reg-memo*)
                             (unless (%prim-simple-vector-p dm)
                               (setq dm (make-array 256 :initial-element nil))
                               (setq *%slot-dm* dm))
                             (setf (svref dm i) new)
                             loc)))))))))

(declaim (inline %plain-instance-p))
(defun %plain-instance-p (x)
  "True of a CLOS instance that is not funcallable."
  (and (eq (obj-subtag x) #x32) (>= (%prim-array-length x) 4) (eq (%slot-ref x 0) '%clos-instance)))

(defun %slot-value (obj slot-name)
  "Read slot SLOT-NAME from CLOS instance OBJ.
   Calls slot-unbound if the slot has no value, slot-missing when
   SLOT-NAME doesn't name a slot of OBJ's class.

   :allocation :class slots route to per-class shared storage via
   %slot-class-owner / %class-slot-get."
  (when (%plain-instance-p obj)
    (let ((i (%slot-cell obj slot-name)))
      (when i
        (let ((v (svref (%slot-ref obj 2) i)))
          (unless (eq v -999) (return-from %slot-value v))))))
  (when (%fin-p obj) (return-from %slot-value (%slot-value (%fin-instance obj) slot-name)))
  (when (or (null obj) (not (%clos-instance-p obj)))
    ;; A DEFSTRUCT instance: its own registry knows the slots (SLOT-VALUE on a structure is
    ;; SBCL's and every implementation's; it answered NIL for every slot, and a program that
    ;; did arithmetic on that crashed the bare-metal board)
    (when (%struct-instance-p obj)
      (return-from %slot-value (aref obj (%struct-slot-location obj slot-name 'slot-value))))
    (return-from %slot-value nil))
  ;; FAST PATH: the instance slot index through *CLOS-REG-MEMO* (one lookup
  ;; for what took a class lookup, a CPL walk for class allocation and a
  ;; linear slot search on every read).  Class slots and missing slots take
  ;; the full path below.
  (let ((loc (%clos-reg-memo2 8 (%inst-key obj) slot-name (function %slot-locate-scan))))
    (when (fixnump loc)
      (let ((val (aref (%inst-slots obj) loc)))
        (return-from %slot-value
          (if (and (fixnump val) (= val -999))
              (%dispatch-slot-unbound (%find-clos-class (%inst-key obj)) obj slot-name)
              val)))))
  (let* ((class-name (%inst-key obj))
         (cls (%find-clos-class class-name)))
    (when (null cls) (return-from %slot-value nil))
    ;; Class-allocated slot?  Walk CPL via %slot-class-owner.
    (when (%slot-class-owner class-name slot-name)
      (if (%class-slot-bound-p class-name slot-name)
          (return-from %slot-value
            (%class-slot-get class-name slot-name nil))
          (return-from %slot-value
            (%dispatch-slot-unbound cls obj slot-name))))
    (let ((idx (%clos-slot-index cls slot-name)))
      ;; AArch64 fixnum-0 / NIL bit-pattern collision (see
      ;; reference_aa64_fixnum_zero_nil.md): `(null 0)` returns T on
      ;; AArch64, so for slot 0 (first slot of every class) `(null idx)`
      ;; was wrongly triggering slot-missing and crashing the fork.
      ;; Use (not (integerp idx)) — the only non-integer return from
      ;; %clos-slot-index is NIL (not found).
      (when (< idx 0)
        (return-from %slot-value
          (%dispatch-slot-missing cls obj slot-name 'slot-value nil nil)))
      (let ((val (aref (%inst-slots obj) idx)))
        ;; -999 is the unbound slot sentinel (fixnum, no global lookup needed)
        ;; Guard with fixnump to avoid type error when slot contains non-fixnum
        (if (and (fixnump val) (= val -999))
          ;; Call slot-unbound method
          (%dispatch-slot-unbound cls obj slot-name)
          val)))))

(defun set-slot-value (obj slot-name new-val)
  "Set slot SLOT-NAME in CLOS instance OBJ to NEW-VAL. Returns NEW-VAL.
   Calls slot-missing when SLOT-NAME doesn't name a slot.

   :allocation :class slots route to per-class shared storage."
  (when (%plain-instance-p obj)
    (let ((i (%slot-cell obj slot-name)))
      (when i
        (setf (svref (%slot-ref obj 2) i) new-val)
        (return-from set-slot-value new-val))))
  (when (%fin-p obj)
    (return-from set-slot-value (set-slot-value (%fin-instance obj) slot-name new-val)))
  (when (or (null obj) (not (%clos-instance-p obj)))
    (when (%struct-instance-p obj)
      (let ((dummy (aset obj (%struct-slot-location obj slot-name 'setf) new-val))) dummy)
      (return-from set-slot-value new-val))
    (when (%builtin-class-proxy-p (class-of obj))
      (%slot-of-builtin-error '(setf slot-value) obj slot-name))
    (return-from set-slot-value new-val))
  ;; FAST PATH: the memoised instance slot index, as %SLOT-VALUE.
  (let ((loc (%clos-reg-memo2 8 (%inst-key obj) slot-name (function %slot-locate-scan))))
    (when (fixnump loc)
      (aset (%inst-slots obj) loc new-val)
      (return-from set-slot-value new-val)))
  (let* ((class-name (%inst-key obj))
         (cls (%find-clos-class class-name)))
    (when (null cls) (return-from set-slot-value new-val))
    ;; Class-allocated slot?
    (when (%slot-class-owner class-name slot-name)
      (%class-slot-set class-name slot-name new-val)
      (return-from set-slot-value new-val))
    (let ((idx (%clos-slot-index cls slot-name)))
      ;; See %slot-value for the AArch64 fixnum-0/NIL rationale.
      (when (< idx 0)
        (%dispatch-slot-missing cls obj slot-name 'setf new-val t)
        (return-from set-slot-value new-val))
      (aset (%inst-slots obj) idx new-val)
      new-val)))

(defun %slot-boundp (obj slot-name)
  "True if slot SLOT-NAME of OBJ is bound.  Calls slot-missing for
   nonexistent slots; whatever it returns is taken as the boundp answer."
  (when (%plain-instance-p obj)
    (let ((i (%slot-cell obj slot-name)))
      (when i (return-from %slot-boundp (not (eq (svref (%slot-ref obj 2) i) -999))))))
  (when (%fin-p obj) (return-from %slot-boundp (%slot-boundp (%fin-instance obj) slot-name)))
  ;; a structure's slots are always bound (they are initialised, to NIL at worst)
  (when (%struct-instance-p obj)
    (%struct-slot-location obj slot-name 'slot-boundp)
    (return-from %slot-boundp t))
  (let* ((class-name (%inst-key obj))
         (cls (%find-clos-class class-name)))
    (when (null cls) (return-from %slot-boundp nil))
    ;; Class-allocated slot?
    (when (%slot-class-owner class-name slot-name)
      (return-from %slot-boundp (%class-slot-bound-p class-name slot-name)))
    (let ((idx (%clos-slot-index cls slot-name)))
      ;; See %slot-value for the AArch64 fixnum-0/NIL rationale.
      ;; One value: SLOT-BOUNDP is a predicate even when SLOT-MISSING's
      ;; method returns several (upstream SLOT-MISSING.8).
      (when (< idx 0)
        (return-from %slot-boundp
          (values (if (%dispatch-slot-missing cls obj slot-name 'slot-boundp nil nil) t nil))))
      ;; -999 is the unbound slot sentinel (fixnum guard prevents type error)
      (let ((v (aref (%inst-slots obj) idx)))
        (not (and (fixnump v) (= v -999)))))))

(defun %slot-makunbound (obj slot-name)
  "Mark slot SLOT-NAME in OBJ as unbound.  Calls slot-missing for
   nonexistent slots; either way returns OBJ.  Routes :allocation :class
   slots to per-class storage so the shared slot is actually cleared
   (otherwise slot-value would still return the class-bound value via
   %class-slot-get — defeating class-0203/0207-style makunbound semantics)."
  ;; an instance that can be called: its slots are the instance's it holds (this did nothing)
  (when (%fin-p obj) (%slot-makunbound (%fin-instance obj) slot-name) (return-from %slot-makunbound obj))
  (let* ((class-name (%inst-key obj))
         (cls (%find-clos-class class-name)))
    (when (null cls) (return-from %slot-makunbound obj))
    ;; Class-allocated slot? Remove the per-class storage entry.
    (when (%slot-class-owner class-name slot-name)
      (%class-slot-makunbound class-name slot-name)
      (return-from %slot-makunbound obj))
    (let ((idx (%clos-slot-index cls slot-name)))
      ;; See %slot-value for the AArch64 fixnum-0/NIL rationale.
      (when (< idx 0)
        (%dispatch-slot-missing cls obj slot-name 'slot-makunbound nil nil)
        (return-from %slot-makunbound obj))
      ;; Use literal -999 to avoid SYMBOL-VALUE clobber in variable-index aset
      (aset (%inst-slots obj) idx -999)
      obj)))

(defun %class-slot-makunbound (class-name slot-name)
  "Remove the per-class storage entry for SLOT-NAME on CLASS-NAME (resolves
   via the owning class in the CPL).  After this %class-slot-bound-p
   returns NIL so slot-value will signal unbound-slot."
  (let ((owner (%slot-class-owner class-name slot-name)))
    (when owner
      (let ((new-list nil) (cur *clos-class-slot-values*))
        (loop
          (when (null cur) (return nil))
          (let ((entry (car cur)))
            (unless (and (eq (car (car entry)) owner)
                         (eq (cdr (car entry)) slot-name))
              (setq new-list (cons entry new-list))))
          (setq cur (cdr cur)))
        (setq *clos-class-slot-values* new-list)))))

(defun %cond-type-name-of (obj)
  "If OBJ is structurally a condition instance (a 2-element #x32 array whose
   slot-0 is a non-NIL symbol that names a registered condition type), return
   that registry type-name; else NIL.  Matches the type-name by NAME/HASH
   (not raw EQ) so a condition built via (make-condition 'X) in an eval'd test
   body still resolves to the registry entry that an init-form's
   define-condition created under a DIFFERENT native-MVM-sym / CL-sym object.
   %condition-p / %cond-reg-find use raw EQ assoc and miss that drift, which
   poisoned slot-exists-p.15/.16 (all-NIL)."
  (when (or (fixnump obj) (consp obj) (null obj)) (return-from %cond-type-name-of nil))
  (when (not (= (obj-subtag obj) #x32)) (return-from %cond-type-name-of nil))
  (when (not (and (= (array-length obj) 3) (eq (aref obj 2) '%condition-marker)))
    (return-from %cond-type-name-of nil))
  (let ((tn (aref obj 0)))
    (when (or (null tn) (not (symbolp tn))) (return-from %cond-type-name-of nil))
    (let ((cur *condition-type-registry*))
      (loop
        (when (null cur) (return-from %cond-type-name-of nil))
        (let ((reg-name (car (car cur))))
          (when (%clos-class-name-eq reg-name tn)
            (return-from %cond-type-name-of reg-name)))
        (setq cur (cdr cur))))))

(defun %slot-exists-p (obj slot-name)
  "True if OBJ has a slot named SLOT-NAME.  Per CLHS, SLOT-EXISTS-P may
   be called on any object, not just standard objects — in particular it
   must work on condition objects (slot-exists-p.15/.16)."
  (when (null obj) (return-from %slot-exists-p nil))
  (when (%fin-p obj) (return-from %slot-exists-p (%slot-exists-p (%fin-instance obj) slot-name)))
  (when (%struct-instance-p obj)
    (return-from %slot-exists-p
      (>= (%struct-slot-index (%struct-type-name obj) slot-name) 0)))
  ;; Condition objects: query the condition-type slot registry.  Conditions
  ;; are #x32 arrays too, so check this before the CLOS-instance path.  Use a
  ;; NAME/HASH-robust registry resolve (%cond-type-name-of) rather than
  ;; %condition-p, which would miss a drifted type-name symbol and report
  ;; every slot as absent.
  (let ((cond-tn (%cond-type-name-of obj)))
    (when cond-tn
      (let ((cur (%collect-all-slots cond-tn)))
        (loop
          (when (null cur) (return-from %slot-exists-p nil))
          (when (%clos-sym-name-eq (car (car cur)) slot-name)
            (return-from %slot-exists-p t))
          (setq cur (cdr cur))))))
  ;; Struct objects: SLOT-EXISTS-P must work on structure instances too
  ;; (slot-exists-p.11-.14).  Structs are #x32 arrays with slot-0 =
  ;; '%struct-instance; query the struct-type effective slot list by hash.
  (when (%struct-instance-p obj)
    (return-from %slot-exists-p
      (>= (%struct-slot-index (%struct-type-name obj) slot-name) 0)))
  (when (not (%clos-instance-p obj))
    (return-from %slot-exists-p nil))
  (let ((cls (%find-clos-class (%inst-key obj))))
    (when (null cls) (return-from %slot-exists-p nil))
    (let ((idx (%clos-slot-index cls slot-name)))
      ;; See %slot-value for the AArch64 fixnum-0/NIL rationale —
      ;; (if 0 t nil) returns nil on AArch64 (fixnum 0 == NIL bits).
      (if (< idx 0) nil t))))

;; slot-missing dispatch
;; Methods stored as: (class-name . fn).  Class-name = T matches all
;; classes; otherwise eq match on instance class.  fn signature is
;; (class instance slot-name operation new-value-list) where
;; new-value-list is nil for slot-value/slot-boundp/slot-makunbound
;; or (NEW) for setf — letting slot-missing distinguish via &rest.

(defvar *slot-missing-methods* nil)

(defun %add-slot-missing-method (class-name fn &optional (slot-eql :any) (op-eql :any))
  "Register a slot-missing method.  SLOT-EQL / OP-EQL are :any (no
   constraint) or a 1-element list (VALUE) giving an eql-specializer on
   the slot-name / operation argument.  Entry shape:
   (class-name slot-eql op-eql . fn)."
  (setq *slot-missing-methods*
        (cons (cons class-name (cons slot-eql (cons op-eql fn)))
              *slot-missing-methods*)))

(defun %sym-obj-50-p (x)
  "True if X is a subtag-#x50 symbol object (native-MVM-sym OR CL-sym-
   wrapper).  Slot 0 of such an object is its compute-name-hash."
  (and (not (consp x)) (not (fixnump x)) (not (characterp x)) (not (null x))
       (not (eq x t))
       (= (obj-subtag x) #x50)))

(defun %clos-sym-name-eq (a b)
  "True if class-name symbols A and B denote the same name, robust to
   native-MVM-sym vs CL-sym identity drift across init-form / test
   boundaries (same name/hash, different object).  NOT a substitute for
   EQ on genuinely distinct symbols — callers eq-check first.

   Both flavors of class-name symbol are subtag-#x50 objects whose slot 0
   is the SAME compute-name-hash of the name (%native-mvm-sym-hash and
   %cl-sym-hash are both (aref s 0)).  Comparing that stored slot-0 hash is
   a single flavor-independent identity key that closes the mvm-eval boundary:
   %defclass / DEFCLASS-macro stored the class name as a native-MVM-sym,
   while mvm-eval's in-image %INTERN-SYMBOL produces a CL-sym-wrapper for the
   SAME source literal `'cls-name`.  They are not eq, but share slot 0, so
   the MIXED case now matches — FIND-CLASS used to error 'class not found'
   for every shared-initialize / slot-exists-p / make-instance test under
   mvm-eval.

   This deliberately does NOT canonicalise via the resolved NAME (the old
   string-equal / %sym-name-or-hash path).  A compile-time-literal CL-sym
   interned with only a hash lazy-reverse-looks-up the build-time
   *SYM-NAME-TABLE* and returns \"\" when the hash isn't there — exactly the
   runtime-loaded tac-3 / mvm-eval classes.  (string-equal \"\" \"\") and
   (compute-name-hash \"\") then collapse EVERY such symbol into one
   equivalence class, making %find-clos-class return a wrong/oversized class
   so user-class SUBTYPEP regressed (tac-3.3/.4/.5/.6/.13/.14/.15 went
   (NIL T)->(T T)).  The slot-0 hash is always present and distinct, so it
   has neither failure mode."
  (cond
    ((eq a b) t)
    ;; Both are subtag-#x50 symbol objects — native-MVM-sym (1 slot) OR
    ;; CL-sym-wrapper (>=3 slots).  In BOTH layouts slot 0 is the same
    ;; compute-name-hash of the symbol name (see %native-mvm-sym-hash /
    ;; %cl-sym-hash, both = (aref s 0)), so the stored slot-0 hash is a
    ;; flavor-independent identity key.  This is what closes the mvm-eval
    ;; boundary: a class stored as a native-MVM-sym vs the in-image
    ;; %INTERN-SYMBOL CL-sym-wrapper for the same literal share slot 0.
    ;;
    ;; We MUST NOT canonicalise via the resolved NAME (the old
    ;; string-equal / %sym-name-or-hash path): for compile-time-literal
    ;; CL-syms interned with only a hash, %cl-sym-name lazy-reverse-looks-
    ;; up the build-time *SYM-NAME-TABLE* and returns "" when the hash
    ;; isn't there (exactly the mvm-eval / runtime-loaded tac-3 classes).
    ;; string-equal "" "" — and compute-name-hash "" — then collapse EVERY
    ;; such symbol into one equivalence class, so %find-clos-class returns
    ;; a wrong/oversized class and user-class SUBTYPEP regresses
    ;; (tac-3.3/.4/.5/.6/.13/.14/.15 went (NIL T)->(T T)).  The slot-0
    ;; hash is always present and distinct, so it has neither failure mode.
    ((and (%sym-obj-50-p a) (%sym-obj-50-p b))
     (= (aref a 0) (aref b 0)))
    (t nil)))

(defun %clos-class-name-eq (a b)
  "%CLOS-SYM-NAME-EQ for TYPE / CLASS / CONDITION-TYPE names, minus the
   cross-package collapse.

   The slot-0 name hash that %CLOS-SYM-NAME-EQ compares carries NO package,
   so on its own it makes RA::CC and RB::CC the same class.  Probed on the
   pre-fix CLI: (typep (make-instance 'ra::cc) 'rb::cc) => T, and — the
   damaging one — a DEFINE-CONDITION of the same name in two packages made
   (handler-case (error 'sa::ce) (sb::ce () :caught)) catch the WRONG
   package's condition.  CLHS 11.1: symbols in different packages are
   different symbols, and classes / condition types / types are named BY
   SYMBOL, so this is simply wrong.  Same defect as the #211 fn table, the
   e4d26a8 macro table and the 101c5eb GF registry.

   The name-hash pass is NOT deleted, only DISCRIMINATED.  It exists to
   close the mvm-eval symbol-flavor boundary — %defclass / define-condition
   may store a class name as a native-MVM-sym while mvm-eval's in-image
   %INTERN-SYMBOL hands back a non-eq CL-sym-wrapper for the same source
   literal — and deleting it would make FIND-CLASS / SLOT-EXISTS-P /
   MAKE-INSTANCE fail wholesale under mvm-eval.  %GF-PKG-COMPATIBLE rejects
   a hash match ONLY when BOTH symbols carry a RESOLVABLE home package and
   those packages differ; an unresolvable package on either side (native-
   MVM-syms, uninterned syms, build-time-registered classes) keeps the exact
   historic behaviour, so the boundary the pass exists for is untouched.

   Applies to class-NAME keys only.  Slot names and initarg keywords keep
   plain %CLOS-SYM-NAME-EQ / %INITARG-KEY-EQ — a separate question, and one
   the registry differential battery (probes/registry-differential.lisp)
   now covers explicitly."
  (and (%clos-sym-name-eq a b)
       ;; EQ short-circuit keeps the native fast path exactly as cheap as it
       ;; was -- the package resolve only runs on a NON-eq hash match, which
       ;; is precisely the mvm-eval-boundary case the guard is about.
       (or (eq a b) (%gf-pkg-compatible a b))))

(defun %dispatch-slot-missing (cls obj slot-name op new-val new-val-p)
  "Call the most-specific slot-missing method for OBJ's class.  When
   no user method is registered, fall through to the documented default
   of erroring on slot-value / setf and returning NIL on the others."
  (let ((class-name (aref cls 1))
        (best-fn nil)         ; most-specific applicable, eql-specialized
        (best-any-fn nil))    ; class-only fallback (slot-eql/op-eql = :any)
    (let ((cur *slot-missing-methods*))
      (loop
        (when (null cur) (return nil))
        (let ((m (car cur)))
          (let ((m-class (car m))
                (m-slot-eql (cadr m))
                (m-op-eql   (caddr m))
                (m-fn       (cdddr m)))
            ;; Robust class match: a method registered from a different
            ;; top-level init-form may hold a different symbol OBJECT for the
            ;; same class name (native-MVM-sym vs CL-sym drift across the
            ;; defmethod-rewrite / %defclass boundary).  Compare by name/hash
            ;; as well as eq so the user slot-missing method actually fires.
            (when (or (eq m-class t)
                      (eq m-class class-name)
                      (%clos-class-name-eq m-class class-name))
              ;; Honor eql-specializers on slot-name / operation.  :any =
              ;; no constraint; (VALUE) = must eql VALUE.
              (let ((slot-ok (or (eq m-slot-eql :any)
                                 (eql (car m-slot-eql) slot-name)))
                    (op-ok   (or (eq m-op-eql :any)
                                 (eql (car m-op-eql) op))))
                (when (and slot-ok op-ok)
                  (if (and (eq m-slot-eql :any) (eq m-op-eql :any))
                      ;; class-only method — record as fallback only
                      (when (null best-any-fn) (setq best-any-fn m-fn))
                      ;; eql-specialized and applicable — most specific
                      (when (null best-fn) (setq best-fn m-fn))))))))
        (setq cur (cdr cur))))
    (let ((fn (or best-fn best-any-fn)))
      (if fn
        ;; The rewriter emits a fixed 6-param method (… new-value supplied-p)
        ;; so we always pass both — MVM's &optional default for a missing
        ;; arg reads stack garbage, so we never rely on it.
        (funcall fn cls obj slot-name op new-val (and new-val-p t))
        ;; No rewriter-registered method: the SLOT-MISSING generic
        ;; function, so a method added with DEFMETHOD runs (upstream
        ;; SLOT-MISSING.1-8).  Its default signals.
        (if new-val-p
            (slot-missing (class-of obj) obj slot-name op new-val)
            (slot-missing (class-of obj) obj slot-name op))))))

;; slot-unbound dispatch
;; Methods stored as: (class-name slot-spec fn)
;; slot-spec: nil = any, or a symbol to match specific slot

(defun %add-slot-unbound-method (class-name slot-spec fn)
  "Register a slot-unbound method."
  (setq *slot-unbound-methods*
        (cons (cons class-name (cons slot-spec fn)) *slot-unbound-methods*)))

(defun %dispatch-slot-unbound (cls obj slot-name)
  "Find and call the most specific slot-unbound method."
  (let ((class-name (aref cls 1))
        (best-fn nil)
        (best-specific nil))
    ;; Search methods (most recently added = most specific wins for eql specializer)
    (let ((cur *slot-unbound-methods*))
      (loop
        (when (null cur) (return nil))
        (let ((m (car cur)))
          (let ((m-class (car m))
                (m-slot  (cadr m))
                (m-fn    (cddr m)))
            ;; Check class match: t matches any, or eq check
            (when (or (eq m-class t) (eq m-class class-name))
              ;; Check slot specializer
              (cond
                ;; Specific slot match: overrides general
                ((and (not (null m-slot)) (eq m-slot slot-name))
                 (when (null best-specific)
                   (setq best-specific m-fn)))
                ;; General (t) match: only use if no specific found yet
                ((null m-slot)
                 (when (null best-fn)
                   (setq best-fn m-fn)))))))
        (setq cur (cdr cur))))
    ;; Call best match: specific > general > runtime-GF method > default error
    (let ((fn (if best-specific best-specific best-fn)))
      ;; (VALUES …): CLHS 7.7.x SLOT-UNBOUND -- "if slot-unbound returns, its
      ;; PRIMARY value will be used by the caller".  A method returning
      ;; (values) made SLOT-VALUE return no values (SLOT-UNBOUND.3/5).
      (if fn
        (values (funcall fn cls obj slot-name))
        ;; A RUNTIME (defmethod slot-unbound ((c t) (o CLASS) (s (eql 'X))) …)
        ;; — e.g. quicklisp's lazily-computed BASE-DIRECTORY (ql-dist
        ;; dist.lisp:508) — registers as a plain GF method on SLOT-UNBOUND,
        ;; NOT via the build-time rewriter's %add-slot-unbound-method, so the
        ;; list above never sees it.  Mirror CLASS-NAME's pattern below:
        ;; dispatch to an applicable user method when one exists, else the
        ;; default unbound-slot signal.
        (let ((gf (%find-gf 'slot-unbound)))
          (if (and gf (%gf-p gf) (%gf-methods gf))
              (let ((applicable (%collect-applicable-methods
                                 gf (list cls obj slot-name))))
                (if applicable
                    (values (%gf-dispatch-standard gf (list cls obj slot-name)
                                                   applicable))
                    (error 'unbound-slot :name slot-name :instance obj)))
              (error 'unbound-slot :name slot-name :instance obj)))))))

(defun %slot-unbound-builtin (class obj slot-name)
  "Default slot-unbound: signals an unbound-slot condition with
   :instance OBJ and :name SLOT-NAME so handler-case can pull them
   back out via unbound-slot-instance / cell-error-name."
  (declare (ignore class))
  (error 'unbound-slot :name slot-name :instance obj))

(defun slot-unbound (class obj slot-name)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'slot-unbound (list class obj slot-name))))
    (if %r (car %r) (%slot-unbound-builtin class obj slot-name))))

(defun class-name (cls)
  "Return the name of class CLS.

   CLASS-NAME is a standard generic function (CLHS), so a user may add
   methods to it — e.g. (defmethod class-name ((x my-class)) 'silly).
   When such a user method is applicable to CLS, dispatch to it; this
   covers class-name.2 where the arg is an INSTANCE, not a class object.
   The builtin behaviour (read slot-1 of a class / class-proxy) is the
   fallback when no user method applies, which is the common internal
   path and avoids dispatch overhead on every class-object call."
  (let ((%r (%builtin-gf-try 'class-name (list cls))))
    (if %r (car %r) (%class-name-builtin cls))))

(defun %class-name-builtin (cls)
  (if (%clos-class-p cls)
    (%class-visible-name cls)
    (if (%class-proxy-p cls)
      (%class-proxy-name cls)
      nil)))



;;; ============================================================
;;; MOP accessors — class introspection
;;; ============================================================

(defun %clos-name-to-class (n)
  "Resolve a stored class NAME to the class OBJECT the MOP is specified to hand
   back.  Storage stays name-keyed — cheap, and what every internal CPL walk
   wants — so only the AMOP accessors pay this, and only at the boundary.
   FIND-CLASS supplies the cached %CLASS-PROXY for T, STANDARD-OBJECT and the
   built-ins, which is the same object CLASS-OF returns for them.  Anything that
   resolves to no class at all is passed through unchanged rather than dropped."
  (or (%find-clos-class n)
      (and (symbolp n) (find-class n nil))
      n))

(defun class-precedence-list (cls)
  "Return the CPL of CLS as a list of class OBJECTS, most-specific first, ending
   in the class T — AMOP §5.5.1.

   This used to return the stored NAMES, with a docstring conceding the
   deviation on the grounds that `tests only check the structure'.  They did,
   because they were ours: modus's own smoke tests asserted (member 'smoke-shape
   cpl) and so pinned the wrong answer in place.  A caller doing the portable
   thing — (mapcar #'class-name (class-precedence-list c)) — got a list of NILs."
  (cond
    ((%clos-class-p cls) (mapcar #'%clos-name-to-class (aref cls 4)))
    ((symbolp cls)
     (let ((c (%find-clos-class cls)))
       (mapcar #'%clos-name-to-class (if c (aref c 4) (%builtin-cpl cls)))))
    (t nil)))

(defun class-direct-superclasses (cls)
  "Return the direct superclasses of CLS as a list of class OBJECTS (AMOP).
   Name-keyed in storage, resolved here — see %CLOS-NAME-TO-CLASS."
  (cond
    ((%clos-class-p cls) (mapcar #'%clos-name-to-class (aref cls 3)))
    ((symbolp cls)
     (let ((c (%find-clos-class cls)))
       (if c (mapcar #'%clos-name-to-class (aref c 3)) nil)))
    (t nil)))

(defun class-direct-subclasses (cls)
  "Return the direct subclasses of CLS — the CLASS OBJECTS that name CLS in
   their direct supers.  It answered their NAMES, so AMOP code walking the tree
   (Lem's (find NAME subclasses :key 'class-name)) got symbols back."
  (let* ((name (cond ((%clos-class-p cls) (aref cls 1))
                     ((symbolp cls) cls)
                     (t nil)))
         (acc nil))
    (when name
      (dolist (entry *clos-classes*)
        (let ((c (cdr entry)))
          (when (member name (aref c 3) :test #'eq)
            (setq acc (cons c acc))))))
    acc))

(defun class-direct-slots (cls)
  "Return the slots CLS declares ITSELF — not the inherited ones.

   This used to return (aref cls 2), the EFFECTIVE slot list, on the grounds
   that modus does not track direct vs inherited.  It does: %DEFCLASS records
   every directly-declared name in *CLOS-DIRECT-SLOTS* (see
   %REGISTER-CLOS-DIRECT-SLOTS), because %SLOT-CLASS-OWNER needs it to resolve
   CLHS 7.5.2 allocation shadowing.  So the data was already there and this
   function was the only thing not reading it: for (defclass d (b) (x)) it
   answered with b's slots too, and CLASS-SLOTS — which is defined as this
   function — was accidentally the correct one of the pair."
  (let ((name (cond ((%clos-class-p cls) (aref cls 1))
                    ((symbolp cls) cls)
                    (t nil))))
    (cond ((null name)
           (if (%class-proxy-p cls) (%struct-class-slot-names (%class-proxy-name cls) t) nil))
          ((and (symbolp cls) (null (%find-clos-class cls)) (%find-struct-type cls))
           (%struct-class-slot-names cls t))
          (t (%direct-slots-for name)))))

(defun class-slots (cls)
  "Return the EFFECTIVE slots of CLS: its own plus every inherited one.

   Reads the effective list %DEFCLASS computed and stored in the class array.
   Formerly this delegated to CLASS-DIRECT-SLOTS, which was harmless only
   because that function also returned the effective list; now that
   CLASS-DIRECT-SLOTS answers its own question, this must read slot 2 itself."
  (cond
    ((%clos-class-p cls) (aref cls 2))
    ((symbolp cls)
     (let ((c (%find-clos-class cls)))
       (if c (aref c 2) (%struct-class-slot-names cls nil))))
    ((%class-proxy-p cls) (%struct-class-slot-names (%class-proxy-name cls) nil))
    (t nil)))

(defun %struct-class-slot-names (name direct)
  "The slots of DEFSTRUCT type NAME (a fresh list): every effective slot, or with DIRECT
   only those NAME declares itself, i.e. less its :INCLUDE parent's.  CLASS-OF a structure
   is a class proxy, and CLASS-SLOTS of one answered NIL, so a portable deep copy
   (copy-structure, then each SB-MOP:CLASS-SLOTS slot) shared every slot's contents."
  (let ((desc (and name (%find-struct-type name))))
    (if (null desc) nil
        (let ((all (copy-list (%struct-type-desc-slots desc)))
              (parent (and direct (%struct-type-desc-parent desc)
                           (%find-struct-type (%struct-type-desc-parent desc)))))
          (if parent (nthcdr (length (%struct-type-desc-slots parent)) all) all)))))

(defun compute-slots (cls)
  "MOP: the effective slots of CLS.  Modus computes them once, at %DEFCLASS, so
   this answers the stored list — the same as CLASS-SLOTS."
  (class-slots cls))

(defun class-prototype (cls)
  "MOP: an instance of CLS whose slots need not be initialized, for code that
   wants to dispatch on the class without making a real one.  A fresh
   ALLOCATE-INSTANCE (unbound slots), not cached: modus redefines classes in place."
  (allocate-instance (if (symbolp cls) (find-class cls) cls)))

(defun compute-class-precedence-list (cls)
  "MOP function: recompute the CPL.  We just return the stored CPL."
  (class-precedence-list cls))

(defun class-default-initargs (cls)
  "ANSI: list of default initargs for CLS.  We don't currently track
   per-class default initargs, so the list is always NIL."
  (declare (ignore cls))
  nil)

(defun class-direct-default-initargs (cls)
  "ANSI: list of directly-declared default initargs.  Same NIL story."
  (declare (ignore cls))
  nil)

(defun class-finalized-p (cls)
  "MOP: classes are eagerly finalized in modus, so always T."
  (declare (ignore cls))
  t)

(defun finalize-inheritance (cls)
  "MOP no-op — modus finalizes inheritance at %defclass time."
  cls)

(defun validate-superclass (class superclass)
  "AMOP: may CLASS have SUPERCLASS as a superclass?  Modus has one class
   metaclass, so the answer is always T — there is no metaclass mismatch to
   detect.  Defined so portable code that consults it before DEFCLASS gets an
   answer rather than an undefined function."
  (declare (ignore class superclass))
  t)

(defun standard-instance-access (instance location)
  "MOP raw slot access by LOCATION (integer slot index).  Returns
   the unbound sentinel if the slot is unbound."
  (setq instance (%fin-unwrap instance))
  (when (%clos-instance-p instance)
    (let ((sv (%inst-slots instance)))
      (when (< location (array-length sv))
        (aref sv location)))))

(defun (setf standard-instance-access) (new-val instance location)
  (setq instance (%fin-unwrap instance))
  (when (%clos-instance-p instance)
    (let ((sv (%inst-slots instance)))
      (when (< location (array-length sv))
        (aset sv location new-val)
        new-val))))

(defun ensure-class (name &rest options)
  "Lightweight ensure-class — looks up the class by NAME and returns it,
   or creates a new one with the supplied :direct-superclasses /
   :direct-slot-names options.  Full MOP semantics aren't implemented."
  (let ((existing (%find-clos-class name)))
    (cond
      (existing existing)
      (t
       (let ((supers (or (cadr (member :direct-superclasses options :test #'eq))
                         '(standard-object)))
             (slots (cadr (member :direct-slot-names options :test #'eq))))
         (%defclass name slots supers)
         (%find-clos-class name))))))



(defun %slot-of-builtin-error (fn obj slot-name)
  "A built-in object (a number, a symbol, a cons ...) has no slots, so
   SLOT-MISSING's default method signals (CLHS 7.7.27 / 7.7.21).  These used
   to answer NIL quietly (upstream SLOT-VALUE.ERROR.5/.6, SLOT-BOUNDP.ERROR.5,
   SLOT-MAKUNBOUND.ERROR.4)."
  (error "~S: ~S has no slot named ~S (its class ~S is a built-in class)."
         fn obj slot-name (class-name (class-of obj))))

(defun %builtin-instance-p (obj)
  "True when OBJ is an instance of a BUILT-IN class -- decided by its CLASS,
   the criterion CLHS and the upstream tests use, not by a list of the
   representations that are not built-in."
  (and (not (%clos-instance-p obj))
       (%builtin-class-proxy-p (class-of obj))))

(defun %defclass-name-check (name)
  "DEFCLASS cannot redefine a built-in class's name (CLHS 4.3.7; upstream
   DEFCLASS.ERROR.24).  Called from the DEFCLASS expansion only: boot code
   calls %DEFCLASS directly and may promote a proxied name on purpose.
   A name proclaimed a DECLARATION cannot name a class (CLHS TYPE)."
  (%check-not-declaration-name name "class")
  (when (and (symbolp name) (%builtin-class-p (find-class name nil)))
    (error "DEFCLASS: ~S names a built-in class and cannot be redefined." name))
  ;; NAME's class has been renamed (it is detached): NAME names it no more for
  ;; DEFCLASS, which makes a new class (CLASS-0309/0310).
  (let ((e (assoc name *clos-classes* :test #'eq)))
    (when (and e (%clos-class-p (cdr e)) (not (eq (aref (cdr e) 1) name)))
      (setq *clos-classes* (remove e *clos-classes* :test #'eq))
      (setq *clos-find-memo* nil)
      (%clos-reg-memo-drop))))

(defun slot-boundp (obj slot-name)
  "True if slot SLOT-NAME of OBJ is bound."
  (when (%builtin-instance-p obj) (%slot-of-builtin-error 'slot-boundp obj slot-name))
  (%slot-boundp obj slot-name))

(defun slot-exists-p (obj slot-name)
  "True if OBJ has a slot named SLOT-NAME."
  (%slot-exists-p obj slot-name))

(defun slot-makunbound (obj slot-name)
  "Unset slot SLOT-NAME in OBJ."
  (when (%builtin-instance-p obj) (%slot-of-builtin-error 'slot-makunbound obj slot-name))
  (%slot-makunbound obj slot-name))

;;; ============================================================
;;; Generic Function System
;;; ============================================================

;; GF storage: vector #(%generic-function name methods-alist combination)
;;   methods-alist: list of method-records
;;   method-record: list (qualifier specializer-list fn)
;;     qualifier: nil = primary, :before, :after, :around, or custom symbol
;;     specializer-list: list of class-names (or (eql val) forms)
;;   combination: nil = standard, or method-combination name symbol

(defvar *%gf-skip-stub* nil
  "Bound true by %BUILTIN-DEFGENERIC: %MAKE-GF makes no dispatch stub.")

(defun %make-gf (name)
  "Create a new generic function object.
   5-slot vector: #(%generic-function name methods combination lambda-list).
   The lambda-list slot stores the GF's full lambda-list (set by
   %defgeneric) so %defmethod / find-method can validate method
   congruence (CLHS 7.6.4).  NIL means unknown — auto-created GFs
   from a leading %defmethod skip the check."
  (let ((gf (make-array 11)))
    (aset gf 0 '%generic-function)
    (aset gf 1 name)
    (aset gf 2 nil)  ; methods-alist
    (aset gf 3 nil)  ; method-combination name
    (aset gf 4 nil)  ; lambda-list (NIL = unknown)
    (aset gf 5 nil)  ; methods added by a DEFGENERIC form (CLHS removal)
    (aset gf 6 nil)  ; :argument-precedence-order as arg-index list
    (aset gf 7 nil)  ; method-meta alist: (method . (key rest aok keynames))
    ;; Slot 8: a &rest dispatch stub `(lambda (&rest a) (%gf-dispatch NAME a))`.
    ;; compile-funcall's GF-struct path loads THIS slot and call-indirects it,
    ;; so `(funcall gf-struct …)` in COMPILED code works at ANY arity (>4 args
    ;; too) — the stub's &rest prologue packs reg+stack args, with NO fragile
    ;; per-arity register shuffle in the compiler.  The stub is EQ-recorded in
    ;; *gf-fn-to-name* by %make-gf-stub so %generic-function-p / find-method
    ;; can reverse-map it.
    ;;
    ;; SLOT 8 MUST BE A CLOSURE OBJECT, not whatever %MAKE-GF-STUB returns.
    ;; That call site reads slot 1 as the env and slot 0 as the code address
    ;; (the CLOSURE convention), and since c992425 the stub is a NATIVE DEFUN
    ;; -- or, on the DEFCLASS-accessor path, a reused fixed-arity dispatcher --
    ;; neither of which has those slots.  (funcall (defgeneric ...) 1 :a 2 :b 3)
    ;; then jumped through garbage: 0, or a hang (DEFGENERIC.14/22/28/29).
    ;; %MAKE-GF-STUB still runs for its side effect, installing NAME's fast
    ;; native dispatcher; this closure is only the >4-arg FUNCALL entry.
    (unless *%gf-skip-stub* (%make-gf-stub name))
    (aset gf 8 (%make-gf-rest-closure name gf))
    ;; Slot 9: the dispatch cache -- see THE DISPATCH CACHE.
    (aset gf 9 nil)
    ;; Slot 10: the one-entry inline cache in front of it (%GF-DISPATCH).
    (aset gf 10 nil)
    gf))

(defun %make-gf-rest-closure (gf-name &optional gf)
  "A `(lambda (&rest args) (%gf-dispatch GF-NAME args))' CLOSURE OBJECT for
   GF slot 8.  Captures the PARAMETER directly -- the shape %MAKE-GF-STUB's
   SETF branch uses; a LET-bound capture beside &rest came back NIL."
  (lambda (&rest args) (%gf-dispatch gf-name args gf)))

(defun %gf-p (x)
  "True if X is a generic function object."
  (if (or (fixnump x) (consp x) (null x)) nil
    (if (= (obj-subtag x) #x32)
      (if (>= (array-length x) 1)
        (eq (aref x 0) '%generic-function)
        nil)
      nil)))

(defun %gf-name (gf)     (aref gf 1))
(defun %gf-methods (gf)  (aref gf 2))
(defun %gf-combination (gf) (aref gf 3))
;; %gf-lambda-list: safe-read — old 4-slot GFs (deserialized images) may
;; lack slot 4.  Guard via array-length.
(defun %gf-lambda-list (gf)
  (if (>= (array-length gf) 5) (aref gf 4) nil))
(defvar *clos-method-gen* 0
  "Bumped whenever any generic function's method list changes; stamps the
   instantiation plans (%CLOS-INSTANCE-PLAN), which depend on the methods of
   INITIALIZE-INSTANCE, SHARED-INITIALIZE and ALLOCATE-INSTANCE.")

(defun %clos-method-gen ()
  ;; INTEGERP, as %GF-CACHE-EPOCH: CLOS runs before every defvar initform has.
  (if (integerp *clos-method-gen*) *clos-method-gen* 0))

(defun %gf-set-methods (gf m)
  (aset gf 2 m)
  (%gf-cache-clear gf)
  (setq *clos-method-gen* (+ (%clos-method-gen) 1)))
(defun %gf-set-combination (gf c) (aset gf 3 c) (%gf-cache-clear gf))
(defun %gf-set-lambda-list (gf ll)
  (when (>= (array-length gf) 5) (aset gf 4 ll))
  (%gf-cache-clear gf)
  (%gf-install-stub (%gf-name gf) ll gf))

;;; ---- THE DISPATCH CACHE --------------------------------------------------
;;; %GF-DISPATCH used to collect and sort the applicable methods on every
;;; call: with the arity check, ~2.4 us of a slot accessor, which an app's
;;; layout and paint make thousands of times a frame.  Slot 9 remembers the
;;; sorted applicable list per (class of the first argument, argument count).
;;;
;;; ONLY where that pair decides it: every method's specializers are a class
;;; name (or T) for the first argument and T for the rest -- every DEFCLASS
;;; accessor and most single-dispatch protocols.  An EQL specializer anywhere,
;;; or a class specializer past the first argument, and the GF is not cached.
;;; Only a CLOS INSTANCE as first argument is cached, keyed by the class name
;;; it carries (its slot 1), which is what %OBJ-CPL looks its CPL up by.
;;;
;;; INVALIDATION.  The method list, combination or lambda list changing
;;; clears the GF's cache (the setters above).  A class (re)definition can
;;; change any instance's CPL, so %DEFCLASS bumps *GF-CACHE-EPOCH* and every
;;; cache stamped with an older epoch reads as empty.  CHANGE-CLASS changes
;;; the instance's slot 1, so its key, so it misses on its own.
;;;
;;; THREADS.  Only the main thread fills a cache: a worker's conses would be
;;; worker-region objects stored into a shared GF (the forbidden direction,
;;; see %MVM-ON-MAIN-THREAD-P).  Workers read it like anyone else.
(defvar *gf-cache-epoch* 0)

(defun %gf-cache-epoch ()
  ;; CLOS runs at boot, before every defvar initform has: an absent global
  ;; reads as NIL (%GV-REF), hence INTEGERP -- and not BOUNDP, which costs a
  ;; microsecond on a path that is all about the microsecond.
  (if (integerp *gf-cache-epoch*) *gf-cache-epoch* 0))

(defun %gf-cache-clear (gf)
  (when (>= (array-length gf) 10) (aset gf 9 nil))
  (when (>= (array-length gf) 11) (aset gf 10 nil)))

(defun %gf-cache-writable-p ()
  ;; %MVM-ON-MAIN-THREAD-P's test, here because not every image has mvm-eval.
  (if (= (mem-ref #x10000FF8 :u32) 0) t (if (= (percpu-ref 16) 0) t nil)))

;;; THE KEY.  Every argument position some method specialises (non-T) is part
;;; of the key, one entry per position: a CLOS instance by its class name
;;; (slot 1, what %OBJ-CPL resolves); a fixnum, character, keyword, other
;;; symbol, NIL, T, float, bignum or ratio by a fixed tag (floats, bignums and
;;; ratios by subtag), whose applicable methods cannot differ within the tag; a
;;; structure by its type's name, and any other object by its built-in class's.
;;; A class or a condition there makes the call uncacheable.  At a position with EQL specialisers, an argument
;;; EQL to one keys as that specialiser (see %GF-CACHE-KEYS).  (Only a
;;; first-argument instance with every other position T used to be cached:
;;; one NUMBER-specialised second parameter, cl-bench's SIMPLE-METHOD, and
;;; every call collected and sorted the applicable methods again.)
(defun %gf-fin-key (a)
  "The key of closure A when it is a funcallable instance, else NIL.  Its class's precedence list:
   as good as the class, an object of its own while the epoch lasts, and never the key of a plain
   instance (the class), whose plans read the instance vector A only holds."
  (and (eq (%prim-aref a 0) (%fin-code))
       (let ((c (%slot-ref (%fin-instance a) 1)))
         (and (%clos-class-p c) (consp (aref c 4)) (aref c 4)))))

(defun %gf-arg-key (a)
  (cond ((and (%prim-simple-vector-p a) (>= (array-length a) 2)
              (eq (aref a 0) '%clos-instance))
         (aref a 1))
        ;; An instance that can be called: every call with one collected its methods again,
        ;; 2.5 us to read a slot (TI's flavor instances: 41 s of their window system coming up).
        ((and (eql (%lowtag a) 9) (eql (obj-subtag a) #x52)) (%gf-fin-key a))
        ;; a structure by its type's name, whose ancestors change only with the epoch
        ((and (%prim-simple-vector-p a) (>= (array-length a) 2)
              (eq (aref a 0) '%struct-instance))
         (aref a 1))
        ((fixnump a) :%fixnum)
        ((null a) :%null)
        ((eq a t) :%t)
        ((characterp a) :%char)
        ((keywordp a) :%keyword)
        ((symbolp a) :%symbol)
        ((or (%ieee-float-p a) (bignump a) (ratiop a)) (+ 100000 (obj-subtag a)))
        ;; A class and a condition have precedence lists of their own; for any other object
        ;; %OBJ-CPL answers by this name alone, so it is the key.  (A method on STRING, LIST or
        ;; HASH-TABLE collected and sorted the applicable methods at every call.)
        ((stringp a) 'string)
        ((or (%clos-class-p a) (%class-proxy-p a) (%condition-p a)) nil)
        (t (%type-of-for-dispatch a))))

(defun %gf-cache-keys (positions args)
  "The key list for ARGS at POSITIONS ((POS . EQL-SPECS) ascending), or :%NO
   when one is uncacheable.  At a position with EQL specialisers an argument
   EQL to one of them keys as that specialiser (a cons no other key can be);
   any other argument there keys by class as usual, since then only the
   class-specialised methods can apply."
  (let ((acc nil) (i 0) (a args) (p positions))
    (loop
      (when (null p) (return (nreverse acc)))
      (when (null a) (return :%no))
      (if (= i (car (car p)))
          (let* ((x (car a))
                 (k (let ((sp (cdr (car p))))
                      (loop
                        (when (null sp) (return (%gf-arg-key x)))
                        (when (eql x (car (cdr (car sp)))) (return (car sp)))
                        (setq sp (cdr sp))))))
            (when (null k) (return :%no))
            (setq acc (cons k acc))
            (setq p (cdr p))
            (setq a (cdr a))
            (setq i (+ i 1)))
          (progn (setq a (cdr a)) (setq i (+ i 1)))))))

(defun %gf-cache-positions (gf)
  "((POS . EQL-SPECS) ...) ascending by POS for the argument positions some
   method of GF specialises (non-T), EQL-SPECS the (EQL x) specialisers seen
   there; :%NO for any other compound specialiser."
  (let ((ms (%gf-methods gf)) (pos nil))
    (loop
      (when (null ms) (return nil))
      (let ((specs (%method-specializers (car ms))) (i 0))
        (loop
          (when (null specs) (return nil))
          (let ((sp (car specs)))
            (unless (eq sp 't)
              (when (and (consp sp) (not (eq (car sp) 'eql)))
                (return-from %gf-cache-positions :%no))
              (let ((e (%gf-pos-entry i pos)))
                (unless e
                  (setq e (cons i nil))
                  (setq pos (%gf-insert-pos e pos)))
                (when (consp sp) (setf (cdr e) (cons sp (cdr e)))))))
          (setq specs (cdr specs))
          (setq i (+ i 1))))
      (setq ms (cdr ms)))
    pos))

(defun %gf-pos-entry (i pos)
  (loop (when (null pos) (return nil))
    (when (= (car (car pos)) i) (return (car pos)))
    (setq pos (cdr pos))))

(defun %gf-insert-pos (e pos)
  "POS (alist ascending by CAR) with entry E inserted in order."
  (if (or (null pos) (< (car e) (car (car pos))))
      (cons e pos)
      (cons (car pos) (%gf-insert-pos e (cdr pos)))))

(defun %gf-cache-entry (gf args)
  "The cache entry for ARGS, or NIL.  Cache cell (aref gf 9) =
   (EPOCH POSITIONS . ENTRIES), entry = (KEYS NARGS APPLICABLE . PLAN), PLAN
   filled by %GF-DISPATCH on the entry's first hit (see %GF-MAKE-PLAN)."
  (when (and (>= (array-length gf) 10) (consp args))
    (or (%gf-cell-entry (aref gf 9) args)
        (and (not (%gf-cache-writable-p))
             (let ((c (%gf-own-cell gf nil))) (and c (%gf-cell-entry c args)))))))

;;; A WORKER'S OWN CACHE.  It cannot fill the GF's (THREADS, above), and the first thread's start
;;; empties them all by its epoch: a worker's every call of a GF main did not call again
;;; collected its methods, 2 to 4 us.  What it finds it keeps for itself, in objects of its own
;;; that nobody else reads: cells as slot 9's, in a vector by the GF's name.  Main changes a GF
;;; without a word to workers, so a cell carries the method list, the combination and the lambda
;;; list it was begun under, each replaced and never edited by a change; it answers while the
;;; GF still has those very ones.  A cell is begun BEFORE the methods are collected for it.
(defvar *%gf-own-cells* nil
  "Of a worker, bound by %WITH-COMPUTATION-STATE: 128 of (GF METHODS COMBINATION LAMBDA-LIST . CELL).")

(defun %gf-own-cell (gf make)
  "This worker's cell for GF, if good; else a new one when MAKE and the worker has a binding
   to keep it in, or NIL."
  (let* ((v *%gf-own-cells*) (name (aref gf 1))
         (h (if (and name (symbolp name) (not (eq name t))) (aref name 0) 0))
         (i (if (fixnump h) (logand h 127) 0))
         (e (and v (svref v i))))
    (cond ((and (consp e) (eq (%ucar e) gf)
                (let ((r (%ucdr e)))
                  (and (eq (%ucar r) (aref gf 2)) (eq (%ucar (%ucdr r)) (aref gf 3))
                       (eq (%ucar (%ucdr (%ucdr r))) (aref gf 4))
                       (eql (%ucar (%ucdr (%ucdr (%ucdr r)))) (%gf-cache-epoch))
                       (%ucdr (%ucdr (%ucdr r)))))))
          ((not make) nil)
          ((and (null v) (eql (%dynb-value-addr (aref '*%gf-own-cells* 0)) 0)) nil)
          (t (unless v
               (setq v (make-array 128 :initial-element nil))
               (setq *%gf-own-cells* v))
             (let* ((m (aref gf 2)) (cm (aref gf 3)) (ll (aref gf 4)) (ep (%gf-cache-epoch))
                    (c (cons ep (cons (%gf-cache-positions gf) nil))))
               (setf (svref v i) (cons gf (cons m (cons cm (cons ll c)))))
               c)))))

(defun %gf-cell-entry (c args)
  "The entry for ARGS of the cache cell C (see %GF-CACHE-ENTRY), or NIL."
  (progn
    (progn
      (when (and (consp c) (eql (car c) (%gf-cache-epoch)) (consp (cdr c))
                 (not (eq (car (cdr c)) :%no)))
        ;; ONE specialised position (the common case): compare its key
        ;; directly, consing no key list.
        (let ((positions (car (cdr c))))
          (when (and (consp positions) (null (cdr positions)))
            (let* ((pe (car positions))
                   (a (nthcdr (car pe) args))
                   (k (and (consp a)
                           (let ((x (car a)) (sp (cdr pe)))
                             (loop
                               (when (null sp) (return (%gf-arg-key x)))
                               (when (eql x (car (cdr (car sp)))) (return (car sp)))
                               (setq sp (cdr sp)))))))
              (return-from %gf-cell-entry
                (and k
                     (let ((n (if (null (cdr args)) 1 (length args))) (e (cdr (cdr c))))
                       (loop
                         (when (null e) (return nil))
                         (let ((x (car e)))
                           (when (and (eql (car (cdr x)) n) (eql (car (car x)) k))
                             (return x)))
                         (setq e (cdr e)))))))))
        (let ((keys (%gf-cache-keys (car (cdr c)) args)))
          (unless (eq keys :%no)
            (let ((n (length args)) (e (cdr (cdr c))))
              (loop
                (when (null e) (return nil))
                (let ((x (car e)))
                  (when (and (eql (car (cdr x)) n) (%gf-keys-eq (car x) keys))
                    (return x)))
                (setq e (cdr e))))))))))

(defun %gf-cache-get (gf args)
  "The cached applicable-method list for ARGS (:%NONE for a cached empty
   answer), or NIL."
  (let ((x (%gf-cache-entry gf args)))
    (and x (car (cdr (cdr x))))))

(defun %gf-keys-eq (a b)
  (loop
    (when (null a) (return (null b)))
    (when (or (null b) (not (eql (car a) (car b)))) (return nil))
    (setq a (cdr a))
    (setq b (cdr b))))

(defun %gf-cache-put (gf args applicable)
  ;; An EMPTY answer is cached too, as :%NONE (readers turn it back into NIL):
  ;; INITIALIZE-INSTANCE on a class no method applies to collected over every
  ;; method on every MAKE-INSTANCE.
  (when (null applicable) (setq applicable :%none))
  (when (and applicable (>= (array-length gf) 10) (consp args)
             (%gf-cache-writable-p))
    (let ((c (aref gf 9)) (ep (%gf-cache-epoch)))
      (unless (and (consp c) (eql (car c) ep) (consp (cdr c)))
        (setq c (cons ep (cons (%gf-cache-positions gf) nil)))
        (aset gf 9 c))
      (%gf-cell-put c args applicable))))

(defun %gf-cell-put (c args applicable)
  "Put APPLICABLE (:%NONE for none) in the cache cell C for ARGS."
  (progn
    (progn
      (unless (eq (car (cdr c)) :%no)
        (let ((keys (%gf-cache-keys (car (cdr c)) args)))
          ;; Up to 64 key combinations per GF (INITIALIZE-INSTANCE sees every
          ;; class); past that, stop growing rather than turn the lookup into
          ;; the scan it replaced.
          (when (and (not (eq keys :%no)) (< (length (cdr (cdr c))) 64))
            (setf (cdr (cdr c))
                  (cons (cons keys (cons (length args) (cons applicable nil)))
                        (cdr (cdr c))))))))))

(defun %gf-applicable-cached (gf args)
  "%COLLECT-APPLICABLE-METHODS through the GF's dispatch cache: for the
   system dispatchers (INITIALIZE-INSTANCE, SHARED-INITIALIZE, PRINT-OBJECT,
   ...) that collect directly instead of going through %GF-DISPATCH.  Every
   MAKE-INSTANCE of a class with an :AFTER INITIALIZE-INSTANCE method used to
   collect and sort the applicable methods afresh."
  (let ((applicable (%gf-cache-get gf args)))
    (cond ((eq applicable :%none) nil)
          (applicable applicable)
          (t (%gf-collect-and-cache gf args)))))

(defun %gf-collect-and-cache (gf args)
  "%COLLECT-APPLICABLE-METHODS, the answer kept: in GF's cache, or a worker's own."
  (let* ((own (and (consp args) (>= (array-length gf) 10) (not (%gf-cache-writable-p))
                   (%gf-own-cell gf t)))
         (applicable (%collect-applicable-methods gf args)))
    (if own
        (%gf-cell-put own args (or applicable :%none))
        (%gf-cache-put gf args applicable))
    applicable))

;; Slot 5: methods added by a DEFGENERIC form for NAME.  CLHS DEFGENERIC:
;; redefining a GF removes the methods the PREVIOUS defgeneric form added
;; (but keeps DEFMETHOD-added ones).  Guarded reads for old 5-slot GFs.
(defun %gf-defgeneric-methods (gf)
  (if (>= (array-length gf) 6) (aref gf 5) nil))
(defun %gf-set-defgeneric-methods (gf ms)
  (when (>= (array-length gf) 6) (aset gf 5 ms)))

;; Slot 6: :argument-precedence-order, stored as a list of required-arg
;; INDICES (e.g. (1 0) for (:argument-precedence-order y x) on (x y)).
(defun %gf-apo (gf)
  (if (>= (array-length gf) 7) (aref gf 6) nil))
(defun %gf-set-apo (gf v)
  (when (>= (array-length gf) 7) (aset gf 6 v)))

;; Slot 7: method-meta alist mapping method-record → (has-key has-rest
;; aok key-name-strings), harvested from the method's full lambda-list.
;; Used by %gf-check-keys for CLHS 7.6.5 keyword validity checking.
(defun %gf-method-meta (gf)
  (if (>= (array-length gf) 8) (aref gf 7) nil))
(defun %gf-set-method-meta (gf v)
  (when (>= (array-length gf) 8) (aset gf 7 v)))
(defun %gf-method-meta-for (gf m)
  "Meta entry for method record M on GF, or NIL."
  (let ((cur (%gf-method-meta gf)))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) m) (return (cdr (car cur))))
      (setq cur (cdr cur)))))

(defun %lambda-list-required-count (ll)
  "Count required parameters in lambda-list LL — items before any
   &optional/&rest/&key/&aux/&allow-other-keys keyword."
  (let ((n 0) (cur ll))
    (loop
      (when (null cur) (return n))
      (let ((p (car cur)))
        (when (and (symbolp p)
                   (let ((nm (symbol-name p)))
                     (or (string= nm "&OPTIONAL")
                         (string= nm "&REST")
                         (string= nm "&KEY")
                         (string= nm "&AUX")
                         (string= nm "&ALLOW-OTHER-KEYS")
                         (string= nm "&BODY"))))
          (return n)))
      (setq n (+ n 1))
      (setq cur (cdr cur)))))

(defun %lambda-list-has-rest-or-key (ll)
  "True if LL has &REST, &KEY, or &OPTIONAL — i.e., accepts a
   variable / open-ended number of args."
  (let ((cur ll))
    (loop
      (when (null cur) (return nil))
      (let ((p (car cur)))
        (when (and (symbolp p)
                   (let ((nm (symbol-name p)))
                     (or (string= nm "&OPTIONAL")
                         (string= nm "&REST")
                         (string= nm "&KEY")
                         (string= nm "&BODY"))))
          (return t)))
      (setq cur (cdr cur)))))

(defun %lambda-list-keyword-p (sym name)
  "True iff SYM is a symbol whose name is NAME (case-sensitive)."
  (and (symbolp sym) (string= (symbol-name sym) name)))

(defvar *ll-shape-memo* nil
  "eq-hash memo: lambda-list object -> its parsed %lambda-list-shape.  A GF's
   lambda-list is set once and never mutated, so caching by object identity
   needs no invalidation (a redefined GF gets a fresh ll object -> fresh key).
   %gf-check-arity + %gf-check-keys run on EVERY generic call and each re-parsed
   the lambda-list (string= over the LL keywords) -- ~4 us/call on the Pi Zero
   2 W, a big slice of the residual %gf-dispatch cost.")
(defvar *%ll-shape-dm* nil
  "Direct-mapped front for %GF-LL-SHAPE: 256 (lambda-list . shape) cells by the GF name's hash.")

(defun %gf-ll-shape (gf ll)
  "GF's lambda-list LL parsed, as %LAMBDA-LIST-SHAPE-CACHED -- through a front keyed by GF's
   NAME, since the memo behind it is an EQ table on conses, which only a thread in region 0
   can hash by address: anywhere else every generic call's arity check scanned every lambda
   list in it.  A hit must be LL itself (EQ), so a redefined GF misses.  Filled under the
   runtime lock (the shape is already a shared-heap copy)."
  (let ((name (%gf-name gf)))
    (if (and name (let ((st (obj-subtag name))) (or (eq st #x50) (eq st #x53)))
             (fixnump (%slot-ref name 0)))
        (let* ((i (logand (the fixnum (%slot-ref name 0)) 255)) (dm *%ll-shape-dm*)
               (e (and (%prim-simple-vector-p dm) (svref dm i))))
          (if (and (consp e) (eq (%ucar e) ll))
              (%ucdr e)
              (let ((sh (%lambda-list-shape-cached ll)))
                (%rt-enter)
                (let ((dm *%ll-shape-dm*))
                  (unless (%prim-simple-vector-p dm)
                    (setq dm (make-array 256))
                    (setq *%ll-shape-dm* dm))
                  (setf (svref dm i) (cons ll sh)))
                (%rt-leave)
                sh)))
        (%lambda-list-shape-cached ll))))

(defun %lambda-list-shape-cached (ll)
  "LOCKED, like every shared runtime table (see %RT-ENTER, mvm/prelude.lisp).
   The memo is filled lazily by WHICHEVER thread first calls a generic
   function, and a worker's allocations live in its own GC region: a worker
   that created the table (or an entry) left region 0 holding pointers into a
   region reclaimed when the worker exited, and the next generic call on any
   thread died TYPE-ERROR -- every sb-thread:grab-mutex included, since the
   mutex's cell is a slot accessor.  Under the lock, allocation goes to the
   immortal arena.  A load and a branch while one thread runs Lisp.
   %LAMBDA-LIST-SHAPE runs before the lock: it walks a list and cannot longjmp
   out of a held lock."
  (if (null ll) nil
      (progn
        (%rt-enter)
        (let ((hit (%ll-shape-memo-get ll)))
          (%rt-leave)
          (if hit hit
              (let ((sh (%lambda-list-shape ll)))
                (%rt-enter)
                (let ((r (%ll-shape-memo-put ll sh)))
                  (%rt-leave)
                  r)))))))

(defun %ll-shape-memo-get (ll)
  (and *ll-shape-memo* (gethash ll *ll-shape-memo*)))

(defun %ll-shape-memo-put (ll sh)
  "Store SH for LL, copied (it was consed by the caller, possibly in a
   worker's region); answers the stored value."
  (when (null *ll-shape-memo*)
    (setq *ll-shape-memo* (make-hash-table :test (function eq))))
  (or (gethash ll *ll-shape-memo*)
      (let ((copy (copy-list sh)))
        (puthash ll *ll-shape-memo* copy)
        copy)))

(defun %lambda-list-shape (ll)
  "Return (req-count optional-count has-rest has-key has-allow-other-keys).
   Used for CLHS 7.6.4 method-vs-GF congruence checks."
  (let ((mode :required)
        (req 0) (opt 0)
        (has-rest nil) (has-key nil) (allow-other nil)
        (cur ll))
    (loop
      (when (null cur)
        (return (list req opt has-rest has-key allow-other)))
      (let ((p (car cur)))
        (cond
          ((%lambda-list-keyword-p p "&OPTIONAL") (setq mode :optional))
          ((%lambda-list-keyword-p p "&REST") (setq mode :rest) (setq has-rest t))
          ((%lambda-list-keyword-p p "&BODY") (setq mode :rest) (setq has-rest t))
          ((%lambda-list-keyword-p p "&KEY") (setq mode :key) (setq has-key t))
          ((%lambda-list-keyword-p p "&AUX") (setq mode :aux))
          ((%lambda-list-keyword-p p "&ALLOW-OTHER-KEYS") (setq allow-other t))
          (t
           (cond ((eq mode :required) (setq req (+ req 1)))
                 ((eq mode :optional) (setq opt (+ opt 1)))))))
      (setq cur (cdr cur)))))

(defun %method-ll-congruent-p (gf-shape spec-count method-ll-shape)
  "CLHS 7.6.4 congruence rules.
   GF-SHAPE = (req opt rest key aok) from %lambda-list-shape.
   SPEC-COUNT = method's specializer count (must equal GF req).
   METHOD-LL-SHAPE = (req opt rest key aok) from method's full LL.

   Rules:
   1. Specializer count = GF required count.
   2. Method optional count = GF optional count.
   3. If GF has &rest or &key, method must have &rest or &key.
   4. If GF has neither &rest nor &key, method must have neither."
  (let ((g-req  (nth 0 gf-shape))
        (g-opt  (nth 1 gf-shape))
        (g-rest (nth 2 gf-shape))
        (g-key  (nth 3 gf-shape))
        (m-req  (nth 0 method-ll-shape))
        (m-opt  (nth 1 method-ll-shape))
        (m-rest (nth 2 method-ll-shape))
        (m-key  (nth 3 method-ll-shape)))
    (declare (ignore m-req))   ; spec-count carries the required count
    (and (= spec-count g-req)
         (= m-opt g-opt)
         (eq (and (or g-rest g-key) t)
             (and (or m-rest m-key) t)))))

(defun %method-accepts-gf-keys-p (gf-ll method-ll)
  "CLHS 7.6.4: if the GF lambda-list names keyword parameters after &KEY,
   each must be accepted by the method — explicitly in the method's &KEY
   list, or via &ALLOW-OTHER-KEYS, or via &REST-without-&KEY.  Returns
   NIL when some GF key is unaccepted (defmethod.error.10)."
  (let ((gf-shape (%lambda-list-shape gf-ll))
        (m-shape  (%lambda-list-shape method-ll)))
    ;; GF declares no &key names to enforce → trivially OK.
    (if (not (nth 3 gf-shape))
        t
        (cond
          ;; Method has &allow-other-keys → accepts anything.
          ((nth 4 m-shape) t)
          ;; Method has &rest but not &key → accepts any keyword.
          ((and (nth 2 m-shape) (not (nth 3 m-shape))) t)
          ;; Method has no &key (and no &rest) → accepts nothing extra:
          ;; OK only if the GF named no keys (handled above).
          ((not (nth 3 m-shape)) nil)
          ;; Both have &key: every GF key name must be in the method's.
          (t
           (let ((gf-keys (%lambda-list-key-names gf-ll))
                 (m-keys  (%lambda-list-key-names method-ll))
                 (ok t))
             (let ((cur gf-keys))
               (loop
                 (when (null cur) (return nil))
                 (unless (%dg-string-member (car cur) m-keys)
                   (setq ok nil) (return nil))
                 (setq cur (cdr cur))))
             ok))))))

;;; ============================================================
;;; DEFGENERIC option validation (CLHS macro DEFGENERIC + 7.6.4)
;;; ============================================================

(defun %dg-param-name (p)
  "Name string of a lambda-list element.  Handles native MVM symbols,
   CL-symbol wrappers (which are conses), and the (var ...) /
   ((:key var) ...) list shapes — recursing on the head."
  (cond
    ((null p) "")
    ((symbolp p) (symbol-name p))
    ((consp p) (%dg-param-name (car p)))
    (t "")))

(defun %dg-amp-p (p)
  "True iff P is a lambda-list keyword (&optional / &rest / &key /...)."
  (and (symbolp p)
       (let ((n (symbol-name p)))
         (and (stringp n) (> (length n) 0) (char= (char n 0) #\&)))))

(defun %dg-string-member (s lst)
  "True iff string S is STRING= to some element of LST (strings)."
  (let ((cur lst))
    (loop
      (when (null cur) (return nil))
      (when (string= s (car cur)) (return t))
      (setq cur (cdr cur)))))

(defun %lambda-list-key-names (ll)
  "Names (strings) of the keyword parameters declared after &KEY in LL.
   ((:bar foo) ...) shapes yield the exposed key name (BAR)."
  (let ((mode nil) (names nil) (cur ll))
    (loop
      (when (null cur) (return (nreverse names)))
      (let ((p (car cur)))
        (cond
          ((%lambda-list-keyword-p p "&KEY") (setq mode t))
          ((%dg-amp-p p)
           (unless (%lambda-list-keyword-p p "&ALLOW-OTHER-KEYS")
             (setq mode nil)))
          (mode (setq names (cons (%dg-param-name p) names)))))
      (setq cur (cdr cur)))))

(defun %dg-method-ll (mopt)
  "Specialized lambda-list of a (:method ...) defgeneric option — the
   first list element after the head, skipping qualifier symbols.
   CL-symbol-wrapper qualifiers (conses) are NOT mistaken for the ll."
  (let ((cur (cdr mopt)))
    (loop
      (when (null cur) (return nil))
      (let ((x (car cur)))
        (when (or (null x) (and (consp x) (not (%cl-sym-p x))))
          (return x)))
      (setq cur (cdr cur)))))

(defun %dg-congruent-p (gf-ll m-ll)
  "CLHS 7.6.4 congruence between a GF lambda-list and a method's
   specialized lambda-list: same required count, same optional count,
   matching &rest/&key acceptance, and the method accepts every keyword
   name the GF declares (explicitly, via &allow-other-keys, or via
   &rest without &key)."
  (let ((g (%lambda-list-shape gf-ll))
        (m (%lambda-list-shape m-ll)))
    (let ((g-req  (nth 0 g)) (g-opt (nth 1 g))
          (g-rest (nth 2 g)) (g-key (nth 3 g))
          (m-req  (nth 0 m)) (m-opt (nth 1 m))
          (m-rest (nth 2 m)) (m-key (nth 3 m)) (m-aok (nth 4 m)))
      (cond
        ((not (= m-req g-req)) nil)
        ((not (= m-opt g-opt)) nil)
        ((not (eq (if (or g-rest g-key) t nil)
                  (if (or m-rest m-key) t nil)))
         nil)
        ;; Keyword-name acceptance (rule 4).  Only binds when the GF
        ;; declares &key and the method uses &key without
        ;; &allow-other-keys (a &rest-only method accepts everything).
        ((and g-key m-key (not m-aok))
         (let ((g-names (%lambda-list-key-names gf-ll))
               (m-names (%lambda-list-key-names m-ll))
               (ok t)
               (cur nil))
           (setq cur g-names)
           (loop
             (when (null cur) (return nil))
             (unless (%dg-string-member (car cur) m-names)
               (setq ok nil))
             (setq cur (cdr cur)))
           ok))
        (t t)))))

(defun %dg-sym-eq (a b)
  "Lambda-list element identity: EQ first (same quoted form → same
   interned symbol), then non-empty name STRING= as a cross-flavor
   fallback.  Robust against native MVM syms whose names aren't in
   *sym-name-table* (SYMBOL-NAME returns \"\")."
  (or (eq a b)
      (let ((na (%dg-param-name a))
            (nb (%dg-param-name b)))
        (and (> (length na) 0) (string= na nb)))))

(defun %dg-member-sym (x lst)
  "Member via %dg-sym-eq."
  (let ((cur lst))
    (loop
      (when (null cur) (return nil))
      (when (%dg-sym-eq x (car cur)) (return t))
      (setq cur (cdr cur)))))

(defun %dg-required-params (ll)
  "Required parameter SYMBOLS (heads) of lambda-list LL —
   identity-preserving so callers can compare with EQ."
  (let ((acc nil) (cur ll))
    (loop
      (when (null cur) (return (nreverse acc)))
      (let ((p (car cur)))
        (when (%dg-amp-p p) (return (nreverse acc)))
        (setq acc (cons (if (and (consp p) (not (%cl-sym-p p)))
                            (car p)
                            p)
                        acc)))
      (setq cur (cdr cur)))))

(defun %dg-check-apo (lambda-list apo)
  "CLHS DEFGENERIC: :argument-precedence-order must name each required
   parameter of LAMBDA-LIST exactly once and nothing else.  Signals
   PROGRAM-ERROR on violation.  Comparison is EQ-based (with name
   fallback) so it works even when symbol names aren't recoverable."
  (let ((req (%dg-required-params lambda-list)))
    (let ((seen nil) (count 0) (cur apo))
      (loop
        (when (null cur) (return nil))
        (let ((a (car cur)))
          (unless (%dg-member-sym a req)
            (%signal-program-error))
          (when (%dg-member-sym a seen)
            (%signal-program-error))
          (setq seen (cons a seen))
          (setq count (+ count 1)))
        (setq cur (cdr cur)))
      (unless (= count (length req))
        (%signal-program-error)))))

(defun %validate-defgeneric-options (gf-name lambda-list options)
  "CLHS DEFGENERIC validation, signaled as PROGRAM-ERROR:
   - unknown options (defgeneric.error.6)
   - repeated singleton options (:documentation etc. — error.5)
   - bad :argument-precedence-order (error.4 / error.8)
   - inline :method lambda-lists not congruent with LAMBDA-LIST
     (error.9-19, CLHS 7.6.4)."
  (let ((apo-seen 0) (doc-seen 0) (mc-seen 0) (gfc-seen 0) (mcl-seen 0)
        (cur options))
    (loop
      (when (null cur) (return nil))
      (let ((opt (car cur)))
        (let ((nm (if (and (consp opt) (symbolp (car opt)))
                      (symbol-name (car opt))
                      nil)))
          (cond
            ((null nm) (%signal-program-error))
            ;; Name unrecoverable (native MVM symbol whose name isn't in
            ;; *sym-name-table*) — can't classify the option; be lenient
            ;; rather than mis-reporting it as unknown.
            ((string= nm "") nil)
            ((string= nm "METHOD")
             (unless (%dg-congruent-p lambda-list (%dg-method-ll opt))
               (%signal-program-error)))
            ((string= nm "ARGUMENT-PRECEDENCE-ORDER")
             (setq apo-seen (+ apo-seen 1))
             (when (> apo-seen 1) (%signal-program-error))
             (%dg-check-apo lambda-list (cdr opt)))
            ((string= nm "DOCUMENTATION")
             (setq doc-seen (+ doc-seen 1))
             (when (> doc-seen 1) (%signal-program-error)))
            ((string= nm "METHOD-COMBINATION")
             (setq mc-seen (+ mc-seen 1))
             (when (> mc-seen 1) (%signal-program-error)))
            ((string= nm "GENERIC-FUNCTION-CLASS")
             (setq gfc-seen (+ gfc-seen 1))
             (when (> gfc-seen 1) (%signal-program-error)))
            ((string= nm "METHOD-CLASS")
             (setq mcl-seen (+ mcl-seen 1))
             (when (> mcl-seen 1) (%signal-program-error)))
            ((string= nm "DECLARE") nil)
            (t (%signal-program-error)))))
      (setq cur (cdr cur))))
  nil)

(defun %gf-set-arg-precedence (gf-name apo lambda-list)
  "Record :argument-precedence-order on GF-NAME's gf as a list of
   required-argument indices (used by %method-more-specific-p)."
  (let ((gf (%find-gf gf-name)))
    (when gf
      (let ((req (%dg-required-params lambda-list))
            (idxs nil)
            (cur apo))
        (loop
          (when (null cur) (return nil))
          (let ((a (car cur))
                (pos nil))
            (let ((i 0) (rcur req))
              (loop
                (when (null rcur) (return nil))
                (when (%dg-sym-eq a (car rcur)) (setq pos i) (return nil))
                (setq i (+ i 1))
                (setq rcur (cdr rcur))))
            (when pos (setq idxs (cons pos idxs))))
          (setq cur (cdr cur)))
        (%gf-set-apo gf (nreverse idxs))))))

(defun %gf-record-method-meta (gf m method-ll)
  "Stash key-acceptance meta for method record M on GF, harvested from
   METHOD-LL: (has-key has-rest aok key-name-strings)."
  (when (and gf m)
    (let ((shape (%lambda-list-shape method-ll))
          (keys (%lambda-list-key-names method-ll)))
      (let ((meta (list (nth 3 shape) (nth 2 shape) (nth 4 shape) keys)))
        (%gf-set-method-meta gf (cons (cons m meta)
                                      (%gf-method-meta gf)))))))

(defun %defmethod-meta (gf-name qualifier specializers fn method-ll)
  "BUILD-TIME DEFMETHOD entry point: %DEFMETHOD plus the key-acceptance
   metadata.

   The compiler's DEFMETHOD expansion had two arms — the mvm-eval one
   routes through %DEFMETHOD-FULL, which records meta; the build-time one
   called bare %DEFMETHOD and recorded NOTHING.  So every method COMPILED
   INTO the image was invisible to the three consumers of the meta table:
   %CLOS-INIT-GF-ALLOWS-OTHER-KEYS-P (CLHS 7.1.2 &allow-other-keys term),
   %CLOS-INIT-GF-KEY-NAME-P (7.1.2 &key-parameter-name term) and
   %GF-CHECK-KEYS (7.6.5 call-time keyword validity).  A missing entry
   reads as \"unknown lambda list\", which those consumers treat as
   LENIENT — so initarg validation silently did nothing for the entire
   compiled corpus.

   Kept as a single 5-argument helper rather than an inline LET in the
   expansion: DEFMETHOD expands at hundreds of sites in a gate image, and
   one call is markedly less code than a let + two calls each time."
  (let ((m (%defmethod gf-name qualifier specializers fn)))
    (%gf-record-method-meta (%find-gf gf-name) m method-ll)
    m))

;;; ------------------------------------------------------------------
;;; PER-PACKAGE generic-function resolution (the CLOS-side analogue of
;;; the #211 fn-key fold and the e513ab0 macro-table fold — this is the
;;; THIRD name-keyed registry found package-blind).
;;;
;;; *GENERIC-FUNCTIONS* is an alist keyed by the name SYMBOL OBJECT, so
;;; its PRIMARY lookup (pass 1 of %FIND-GF, plain EQ) was already
;;; package-exact.  The package-blindness lived entirely in the SECONDARY
;;; name-hash pass, which exists only to close the mvm-eval symbol-flavor
;;; boundary (a GF stored as a native-MVM-sym vs the CL-sym-wrapper the
;;; in-image %INTERN-SYMBOL produces for the same source literal).  That
;;; pass compares the stored slot-0 name hash, which carries no package,
;;; so GRAY-STREAMS:STREAM-READ-SEQUENCE resolved to TRIVIAL-GRAY-STREAMS'
;;; own same-named GF.  Two observed consequences (probe-gf.lisp):
;;;   - spurious PROGRAM-ERROR: a DEFMETHOD/DEFGENERIC in one package is
;;;     congruence-checked against the OTHER package's lambda list;
;;;   - SILENT MIS-DISPATCH: with matching arity the two packages share
;;;     ONE GF object, so (PA::F 1) ran PB::F's method.
;;;
;;; The fix is a DISCRIMINATOR on the secondary pass rather than a new
;;; side table: the side table's job (per-package resolution keyed by the
;;; already-computed bare name) is already done by the existing alist +
;;; EQ pass, and adding one would duplicate every registry walk
;;; (METHOD-GENERIC-FUNCTION, %METHOD-META-ANYWHERE, ...).  It allocates
;;; nothing.
;;;
;;; Deliberately CONSERVATIVE: a match is rejected ONLY when BOTH symbols
;;; carry a resolvable home package and those packages differ.  An
;;; unknown package on either side (native-MVM-syms, uninterned syms,
;;; build-time-registered GFs) keeps the exact historical behaviour, so
;;; the mvm-eval boundary the pass exists for is untouched.  Home-package
;;; resolution already honours inheritance — (INTERN "CAR" "PQA") reports
;;; COMMON-LISP — so no #211-style CL/CL-USER/KEYWORD exemption is needed
;;; here: a library's inherited CL:PRINT-OBJECT and the CL:PRINT-OBJECT a
;;; method was registered under agree on package by construction.
;;; ------------------------------------------------------------------

(defun %gf-sym-pkg-name (s)
  "Home package NAME of symbol S as a string, or NIL when S carries no
   RESOLVABLE package (native-MVM-sym, uninterned sym, non-symbol, or a
   slot-1 that is not actually a package object).

   The %PKG-P check is load-bearing, not belt-and-braces.  %PKG-NAME is a
   raw (AREF (CDR P) 0) with no type test, so a slot 1 holding anything
   other than a package cons -- a hash, a name string, a half-initialised
   symbol from a runtime intern path -- makes it CDR a non-cons and AREF a
   wild address.  While this helper was only reachable from %FIND-GF's
   secondary pass that never bit; task #241 puts it on TYPEP's CPL walk and
   on %COND-REG-FIND, i.e. on nearly every symbol the system ever compares,
   and an unguarded wild read there killed an ANSI fork outright (test
   22141, print.integers.base.various.2, died with no marker at all)."
  (and s
       (%cl-sym-p s)
       (let ((p (%cl-sym-package s)))
         (and p (%pkg-p p)
              (let ((n (%pkg-name p)))
                (and n (stringp n) (> (length n) 0) n))))))

(defun %clos-pkg-obj-compatible (a b)
  "%GF-PKG-COMPATIBLE for REENTRANT call sites: compares the package
   OBJECTS with EQ and never touches %PKG-NAME.

   %PKG-NAME is (AREF (CDR P) 0), and AREF / STRINGP / LENGTH / STRING= are
   themselves runtime functions that can route back through TYPEP.  That is
   harmless from %FIND-GF, but %COND-REG-FIND is reachable FROM TYPEP (via
   %CONDITION-P and the condition-type-name branch), so putting a
   %PKG-NAME-based guard there closes a TYPEP -> %COND-REG-FIND -> %PKG-NAME
   -> ... -> TYPEP loop.  Measured, not theorised: with the %PKG-NAME guard
   in %COND-REG-FIND, ANSI test 22141 (print.integers.base.various.2 -- 3500
   bignum print/read round trips, i.e. a already-deep stack) killed its fork
   outright, with no crash marker and no T: line; bisected to cl-conditions,
   then to this one call.

   Packages are interned by FIND-PACKAGE, so EQ on package objects is the
   right identity test anyway.  Same conservative contract: NIL only when
   BOTH sides carry a real package object and those differ."
  (let ((pa (and a (%cl-sym-p a) (%cl-sym-package a))))
    (if (or (null pa) (not (%pkg-p pa)))
        t
        (let ((pb (and b (%cl-sym-p b) (%cl-sym-package b))))
          (if (or (null pb) (not (%pkg-p pb)))
              t
              (eq pa pb))))))

(defun %gf-pkg-compatible (k name)
  "NIL only when registry key K and lookup NAME both have a resolvable
   home package and those packages DIFFER.  Unknown package on either
   side => T (historic behaviour)."
  (let ((pk (%gf-sym-pkg-name k)))
    (if (null pk)
        t
        (let ((pn (%gf-sym-pkg-name name)))
          (if (null pn) t (string= pk pn))))))

(defvar *gf-find-memo* nil
  "EQ hash: symbol GF NAME -> what %FIND-GF-SCAN answered for it.  The scan is
   a walk of every GF in the image -- twice when the EQ pass misses -- and it
   ran on every generic call: 10-17% of a media-player frame.  Entries are
   only ever PUSHED onto *GENERIC-FUNCTIONS*, so an answer stays right until
   the next push, which drops the memo (%DEFGENERIC).  Main thread only, for
   reads as well as writes: an EQ table may rehash itself during a lookup, and
   a worker must not write a shared table.")

(defvar *gf-find-setf-memo* nil
  "EQ hash: NAME -> what %FIND-GF-SCAN answered for (SETF NAME).  A (SETF X)
   name is a fresh list at each call site, so *GF-FIND-MEMO* never sees it;
   every accessor INCF / SETF rescanned every GF.  Dropped with *GF-FIND-MEMO*.")

(defvar *%gf-dm* nil)

(defun %gf-dm-fill (name gf)
  (unless (eq name t)
    (let ((h (aref name 0)))
      (when (fixnump h)
        (let ((dm *%gf-dm*))
          (unless (%prim-simple-vector-p dm)
            (setq dm (make-array 256))
            (setq *%gf-dm* dm))
          (setf (svref dm (logand h 255)) (cons name gf)))))))

(defun %clos-memo-put (which key val head)
  "KEY -> VAL into memo WHICH (0 *GF-FIND-MEMO*, 1 *GF-FIND-SETF-MEMO*, 2 *CLOS-FIND-MEMO*,
   3 *STRUCT-FIND-MEMO*),
   made if absent -- and only while the list the answer was scanned from still starts at HEAD:
   a GF or class defined since would make a stored miss permanent.  ANY THREAD.  A worker takes
   the runtime lock, which also makes the shared heap the active one, so the table and its
   growth are not worker-region objects held by a global (the rule the dispatch caches keep by
   being main-only).  Before this a worker never stored, so every generic call the gateway's
   own thread made that main had not made first scanned every GF -- twice for a miss."
  (let ((w (%gf-cache-writable-p)))
    (unless w (%rt-enter))
    (when (eq head (cond ((= which 2) *clos-classes*) ((= which 3) *struct-types*)
                         (t *generic-functions*)))
      (let ((memo (cond ((= which 0) *gf-find-memo*) ((= which 1) *gf-find-setf-memo*)
                        ((= which 3) *struct-find-memo*)
                        (t *clos-find-memo*))))
        (when (null memo)
          (setq memo (make-hash-table :test (quote eq)))
          (cond ((= which 0) (setq *gf-find-memo* memo))
                ((= which 1) (setq *gf-find-setf-memo* memo))
                ((= which 3) (setq *struct-find-memo* memo))
                (t (setq *clos-find-memo* memo))))
        (puthash key memo val)))
    (unless w (%rt-leave))
    val))

(defun %gf-dm-fill-any (name gf)
  "%GF-DM-FILL from any thread: a worker's under the runtime lock (see %CLOS-MEMO-PUT)."
  (if (%gf-cache-writable-p)
      (%gf-dm-fill name gf)
      (progn (%rt-enter) (%gf-dm-fill name gf) (%rt-leave))))

(defun %find-gf (name)
  "Find generic function by name -- through *GF-FIND-MEMO* for a symbol, and
   *GF-FIND-SETF-MEMO* for a (SETF symbol) name."
  (when (and (consp name) (symbolp (car name))
             (or (eq (car name) (quote setf)) (%clos-sym-name-eq (car name) (quote setf)))
             (consp (cdr name)) (symbolp (car (cdr name))) (car (cdr name))
             (null (cdr (cdr name))))
    (let* ((memo *gf-find-setf-memo*) (sym (car (cdr name))) (hit (and memo (gethash sym memo))))
      (cond ((eq hit :%no-gf) (return-from %find-gf nil))
            (hit (return-from %find-gf hit))
            (t (let* ((head *generic-functions*) (gf (%find-gf-scan name)))
                 (%clos-memo-put 1 sym (if gf gf :%no-gf) head)
                 (return-from %find-gf gf))))))
  ;; DIRECT-MAPPED FRONT: 256 (symbol . gf) cells indexed by the symbol's
  ;; name hash, read before the EQ table (whose GETHASH was a tenth of every
  ;; generic call).  Filled from the table's hits, dropped with it.
  (when (and (symbolp name) name (not (eq name t)))
    (let ((dm *%gf-dm*))
      (when (%prim-simple-vector-p dm)
        (let ((h (aref name 0)))
          (when (fixnump h)
            (let ((e (svref dm (logand h 255))))
              (when (and (consp e) (eq (car e) name))
                (return-from %find-gf (cdr e)))))))))
  (if (and (symbolp name) name)
      ;; No BOUNDP (1 us here): an absent global reads as NIL (%GV-REF).
      (let* ((memo *gf-find-memo*) (hit (and memo (gethash name memo))))
        (cond
          ((eq hit :%no-gf) nil)
          (hit (%gf-dm-fill-any name hit) hit)
          (t
           ;; A MISS is memoised too: MAKE-INSTANCE asks for GFs that
           ;; usually do not exist (no user INITIALIZE-INSTANCE method),
           ;; and each miss rescanned every GF, twice.  The one push onto
           ;; *GENERIC-FUNCTIONS* drops the memo, misses included.
           (let* ((head *generic-functions*) (gf (%find-gf-scan name)))
             (%clos-memo-put 0 name (if gf gf :%no-gf) head)
             gf))))
      (%find-gf-scan name)))

(defun %find-gf-scan (name)
  "Find generic function by name.  (setf X) function names are LISTS —
   each quoted occurrence is a distinct cons, so EQ never matches across
   call sites; compare those structurally by their inner symbol.

   TWO PASSES, mirroring %find-clos-class (c6eaa47) and the slot accessors
   (d7d27e8).  Pass 1 is the historical EXACT-EQ (+ setf-list structural)
   scan: for the native / tree-walker path the lookup symbol IS eq to the
   one %defgeneric stored, so this returns the same entry base did — byte-
   identical, no behavior change.  Pass 2 (NAME-HASH via %clos-sym-name-eq
   on the symbol's stored slot-0 hash, NOT symbol-name which returns \"\" for
   runtime-interned syms) runs ONLY when eq found nothing — exactly the
   mvm-eval boundary, where %defgeneric stored a native-MVM-sym and mvm-eval's
   in-image %INTERN-SYMBOL produced a non-eq CL-sym-wrapper for the same
   source literal.  Kept strictly secondary and gated on plain-symbol NAME
   (never a setf-list) so it can't fuzzy-collapse distinct (setf X) names.
   Required for ENSURE-GENERIC-FUNCTION eql-identity across the boundary."
  (let ((cur *generic-functions*))
    (loop
      (when (null cur) (return nil))
      (let ((k (car (car cur))))
        (when (or (eq k name)
                  (and (consp k) (consp name)
                       (not (%cl-sym-p k)) (not (%cl-sym-p name))
                       (consp (cdr k)) (consp (cdr name))
                       (eq (car (cdr k)) (car (cdr name)))))
          (return-from %find-gf-scan (cdr (car cur)))))
      (setq cur (cdr cur))))
  (when (not (consp name))
    (let ((cur *generic-functions*))
      (loop
        (when (null cur) (return nil))
        (let ((k (car (car cur))))
          (when (and (not (consp k))
                     (%clos-sym-name-eq k name)
                     ;; ... but never across two DIFFERENT home packages:
                     ;; the slot-0 name hash carries no package, so this
                     ;; pass used to collapse PA:FOO and PB:FOO into one
                     ;; GF (spurious congruence PROGRAM-ERROR one way,
                     ;; silent mis-dispatch the other).
                     (%gf-pkg-compatible k name))
            (return-from %find-gf-scan (cdr (car cur)))))
        (setq cur (cdr cur)))))
  nil)

(defun %gf-forget (name)
  "FMAKUNBOUND of NAME: NAME no longer names its generic function.  The GF
   object lives on for whoever holds it (a saved #'NAME keeps dispatching its
   methods, as in SBCL), but a later DEFGENERIC / DEFMETHOD of NAME creates a
   fresh one with no methods instead of reviving the old -- whose methods,
   say of another arity, made the new DEFGENERIC incongruent."
  (let ((gf (and (symbolp name) (%find-gf name))))
    (when gf
      (let ((acc nil) (cur *generic-functions*))
        (loop
          (when (null cur) (return nil))
          (unless (eq (cdr (car cur)) gf) (setq acc (cons (car cur) acc)))
          (setq cur (cdr cur)))
        (setq *generic-functions* (nreverse acc)))
      (setq *gf-find-memo* nil)
      (setq *%gf-dm* nil)
      (setq *gf-find-setf-memo* nil)
      (when (and (boundp (quote *e2-gf-name-memo*)) *e2-gf-name-memo*)
        (remhash name *e2-gf-name-memo*)))))

(defun %defgeneric (name lambda-list combination)
  "Register or update a generic function.
   Stores the lambda-list so %defmethod / find-method can verify
   method-vs-GF congruence per CLHS 7.6.4.  LAMBDA-LIST = NIL means
   the GF is being auto-created by an early %defmethod (no declared
   shape known yet); congruence validation is skipped in that case."
  (let ((existing (%find-gf name)))
    (cond
      (existing
       (when lambda-list
         ;; CLHS DEFGENERIC redefinition: methods added by the PREVIOUS
         ;; defgeneric form are removed (defgeneric.31/32); methods added
         ;; by DEFMETHOD survive.
         (let ((dg-methods (%gf-defgeneric-methods existing)))
           (when dg-methods
             (let ((kept nil) (cur (%gf-methods existing)))
               (loop
                 (when (null cur) (return nil))
                 (let ((m (car cur))
                       (drop nil))
                   (let ((dcur dg-methods))
                     (loop
                       (when (null dcur) (return nil))
                       (when (eq m (car dcur)) (setq drop t) (return nil))
                       (setq dcur (cdr dcur))))
                   (unless drop (setq kept (cons m kept))))
                 (setq cur (cdr cur)))
               (%gf-set-methods existing (nreverse kept))))
           (%gf-set-defgeneric-methods existing nil))
         ;; Surviving (DEFMETHOD-added) methods must be congruent with
         ;; the new lambda-list (defgeneric.error.22): specializer count
         ;; must equal the new required-parameter count.
         (let ((req (%lambda-list-required-count lambda-list))
               (cur (%gf-methods existing)))
           (loop
             (when (null cur) (return nil))
             (unless (= (length (%method-specializers (car cur))) req)
               (%signal-program-error))
             (setq cur (cdr cur))))
         ;; A redefinition resets :argument-precedence-order (the new
         ;; form re-establishes it via %gf-set-arg-precedence if given).
         (%gf-set-apo existing nil))
       (%gf-set-combination existing combination)
       ;; Only update lambda-list when we actually got one — don't clear
       ;; an existing declaration with an implicit auto-create call.
       (when lambda-list
         (%gf-set-lambda-list existing lambda-list))
       existing)
      (t
       (let ((gf (%make-gf name)))
         (%gf-set-combination gf combination)
         (when lambda-list
           (%gf-set-lambda-list gf lambda-list))
         (setq *generic-functions* (cons (cons name gf) *generic-functions*))
         ;; A new entry can answer a name an older one answered by NAME-HASH.
         (setq *gf-find-memo* nil)
         (setq *%gf-dm* nil)
         (setq *gf-find-setf-memo* nil)
         ;; A new named GF changes the answer %e2-name-names-gf-p memoized --
         ;; but only for THIS name.  Nuking the whole table made the memo
         ;; useless during a CLOS-heavy load (genera-shim registers constantly,
         ;; so every sharp-quote fell back to the linear scan again).
         (when (and (boundp (quote *e2-gf-name-memo*)) *e2-gf-name-memo*)
           (remhash name *e2-gf-name-memo*))
         gf)))))

;; Make a method record: (7770007 qualifier specializer-list . fn).  A TAGGED
;; cons like a package or a stream (%RT-CONSP), so to user code a method is
;; not a CONS and TYPE-OF says STANDARD-METHOD (upstream TYPE-OF.1, TYPES.9A).
;; It used to be (qualifier specializer-list . fn), which also made every list
;; of that shape a method.
(defun %make-method (qualifier specializers fn)
  (cons (%marker :method) (cons qualifier (cons specializers fn))))

(defun %method-qualifier (m)    (cadr m))
(defun %method-specializers (m) (caddr m))
(defun %method-fn (m)           (cdddr m))

(defun %builtin-gf-registered-names ()
  "Names whose BUILT-IN function %INIT-CLOS-PROTOCOL registers as a generic
   function (so #'NAME is a GENERIC-FUNCTION) without making a GF object."
  '(shared-initialize change-class reinitialize-instance))

(defun %gf-existing-plain-function (gf-name)
  "The ordinary (non-generic) function GF-NAME names right now, or NIL.  A
   built-in registered by %INIT-CLOS-PROTOCOL counts: it is the system's own
   implementation, which the first DEFMETHOD must adopt, not drop."
  (and (symbolp gf-name) gf-name (not (eq gf-name t))
       (null (%find-gf gf-name))
       (fboundp gf-name)
       (let ((f (handler-case (fdefinition gf-name) (t (c) nil))))
         (and (functionp f)
              (or (not (typep f 'generic-function))
                  (member gf-name (%builtin-gf-registered-names)))
              f))))

(defun %gf-adopt-plain-function (gf-name old n)
  "DEFMETHOD just turned GF-NAME, which named the ordinary function OLD,
   into a generic function.  Keep OLD as the least specific method (T on
   every one of the N required parameters), so the built-in behaviour
   survives for arguments no user method specialises.  Without it one
   (defmethod class-name ((x my-class)) ...) -- or DOCUMENTATION, or
   MAKE-INSTANCE -- took the standard function away from EVERY other
   argument: \"no applicable method for generic function CLASS-NAME\"."
  (when (and old (> n 0))
    (if (%gf-self-dispatching-builtin-p gf-name)
        ;; This built-in already consults its own GF and runs applicable user
        ;; methods itself (CLASS-NAME, PRINT-OBJECT, ...).  As a T method it
        ;; would be applicable to itself and recurse forever; just keep it as
        ;; the function binding the new GF stub replaced.
        (set-symbol-function gf-name old)
        (let ((specs nil))
          (dotimes (i n) (setq specs (cons t specs)))
          (%defmethod gf-name nil specs (lambda (&rest args) (apply old args)))))))

(defun %gf-self-dispatching-builtin-p (gf-name)
  "Built-ins whose body looks up their own generic function and dispatches
   applicable user methods before falling back (grep: (%find-gf 'NAME) and
   %BUILTIN-GF-TRY)."
  (dolist (n '("CLASS-NAME" "SLOT-UNBOUND" "SLOT-MISSING" "PRINT-OBJECT"
               "DESCRIBE-OBJECT" "SHARED-INITIALIZE" "CHANGE-CLASS"
               "INITIALIZE-INSTANCE" "NO-APPLICABLE-METHOD" "NO-NEXT-METHOD"
               "UPDATE-INSTANCE-FOR-DIFFERENT-CLASS"
               "UPDATE-INSTANCE-FOR-REDEFINED-CLASS"
               "ADD-METHOD" "REMOVE-METHOD" "FIND-METHOD" "ALLOCATE-INSTANCE"
               "COMPUTE-APPLICABLE-METHODS" "FUNCTION-KEYWORDS"
               "MAKE-INSTANCES-OBSOLETE" "METHOD-QUALIFIERS")
           nil)
    (when (%gf-name-is-p gf-name nil n) (return t))))

(defvar *%builtin-gf-default-fns* nil
  "The function of each built-in GF's default T method (%INIT-CLOS-PROTOCOL).")

(defun %builtin-gf-try (name args)
  "For a standard generic function implemented as a built-in: when user
   methods on NAME apply to ARGS, run them -- the built-in's own default T
   method last, so CALL-NEXT-METHOD reaches it -- and return (LIST result).
   NIL when only the default applies: the caller runs the built-in directly,
   with no dispatch.  The default method exists because runtime-compiled
   calls to a GF's name dispatch through the GF without calling this
   function, so every argument must find an applicable method."
  (let ((gf (%find-gf name)))
    (when (and gf (%gf-p gf))
      (let ((ms (%gf-methods gf)))
        (when (and ms (cdr ms))
          (let ((applicable (%collect-applicable-methods gf args)))
            (when (and applicable
                       (not (and (null (cdr applicable))
                                 (member (%method-fn (car applicable))
                                         *%builtin-gf-default-fns*))))
              (list (%gf-dispatch-standard gf args applicable)))))))))

;;; (EQL V) is a list made anew by each DEFMETHOD.  Compared by EQ, a method redefined was one more, and
;;; its :AFTER ran once for each time its file had been loaded.  Two are one specializer when their
;;; objects are EQL (CLHS 7.6.3): not when they are EQUAL.
(defun %same-specializer-p (a b)
  (or (eq a b)
      (and (consp a) (consp b) (consp (cdr a)) (consp (cdr b))
           (eq (car a) (car b)) (eql (cadr a) (cadr b)))))

(defun %same-method-key-p (method qualifier specializers)
  "Has METHOD this QUALIFIER and these SPECIALIZERS: would one of them replace it?"
  (and (equal (%method-qualifier method) qualifier)
       (let ((s1 (%method-specializers method)) (s2 specializers))
         (loop
           (when (or (null s1) (null s2)) (return (and (null s1) (null s2))))
           (unless (%same-specializer-p (car s1) (car s2)) (return nil))
           (setq s1 (cdr s1) s2 (cdr s2))))))

(defun %defmethod (gf-name qualifier specializers fn)
  "Add or replace a method on a generic function.
   CLHS 7.6.4: method specializers list must have the same length as
   the GF's required-parameter count.  When the GF has a declared
   lambda-list, validate.  Skip the check when the lambda-list is
   unknown (e.g., the auto-create case from a leading %defmethod)."
  ;; Ensure GF exists
  (when (null (%find-gf gf-name))
    (let ((old (%gf-existing-plain-function gf-name)))
      (%defgeneric gf-name nil nil)
      (%gf-adopt-plain-function gf-name old (length specializers))))
  (let ((gf (%find-gf gf-name)))
    (let ((decl-ll (%gf-lambda-list gf)))
      (when decl-ll
        (let ((req-count (%lambda-list-required-count decl-ll))
              (spec-count (length specializers)))
          (unless (= spec-count req-count)
            (%signal-program-error)))))
    (let ((new-method (%make-method qualifier specializers fn)))
      ;; Remove existing method with same qualifier+specializers, then prepend
      (let ((old (%gf-methods gf))
            (filtered nil))
        (let ((cur old))
          (loop
            (when (null cur) (return nil))
            (let ((m (car cur)))
              (unless (%same-method-key-p m qualifier specializers)
                (setq filtered (cons m filtered))))
            (setq cur (cdr cur))))
        (%gf-set-methods gf (cons new-method (nreverse filtered))))
      new-method)))

(defun %setf-gf-alias-name (gf-name)
  "If GF-NAME is a (SETF INNER) function-name list, return the string
   \"SET-<INNER>\" — the symbol the compiler's SETF-place expansion
   (compiler.lisp: (setf (INNER args) v) -> (SET-INNER args v)) calls.
   The (setf INNER) GF itself installs under \"SETF-INNER\" (the SETF-NAME
   convention in %sym-name-or-hash), so without this alias the two never
   connect and (setf (plan-action-status ...) ...) hit UNDEFINED-FUNCTION
   SET-PLAN-ACTION-STATUS.  Returns NIL for a plain symbol name."
  (when (and (consp gf-name) (consp (cdr gf-name)) (null (cddr gf-name)))
    (let ((head (car gf-name))
          (inner (cadr gf-name)))
      (let ((hn (cond ((stringp head) head)
                      ((%cl-sym-p head) (%cl-sym-name head))
                      ((symbolp head) (symbol-name head))
                      (t nil))))
        (when (and hn (string= hn "SETF")
                   (or (symbolp inner) (stringp inner) (%cl-sym-p inner)))
          (let ((in (cond ((stringp inner) inner)
                          ((%cl-sym-p inner) (%cl-sym-name inner))
                          (t (symbol-name inner)))))
            (concatenate 'string "SET-" in)))))))

(defun %setf-alias-reorder-call (gf-name args)
  "The compiler's SETF-place expansion calls (SET-INNER place-args... VALUE)
   — VALUE LAST.  A (SETF INNER) generic function follows the CL convention
   VALUE FIRST: (setf INNER) is called (new-value place-args...).  Rotate
   the trailing VALUE to the front, then dispatch the (SETF INNER) GF."
  (when (null args) (return-from %setf-alias-reorder-call nil))
  ;; Split ARGS into (place-args... . value): value is the last element.
  (let ((place nil) (cur args))
    (loop
      (when (null (cdr cur)) (return nil))
      (setq place (cons (car cur) place))
      (setq cur (cdr cur)))
    (let ((value (car cur)))
      (%gf-dispatch gf-name (cons value (nreverse place))))))

(defun %install-setf-gf-alias (gf-name stub)
  "Install a reordering wrapper in the function tables under the
   SET-<INNER> symbol name so the compiler's SETF-place call
   (SET-INNER place... VALUE) resolves to the (SETF INNER) GF with the
   CL value-first convention.  No-op unless GF-NAME is a (SETF INNER) list.
   STUB is accepted for signature symmetry but not used directly (we need
   the arg rotation)."
  (declare (ignore stub))
  (let ((alias (%setf-gf-alias-name gf-name)))
    (when alias
      (let ((hash (compute-name-hash alias))
            (wrapper (lambda (&rest args)
                       (%setf-alias-reorder-call gf-name args))))
        (unless *symbol-function-table* (%sft-init))
        (%jit-fnaddr-thunk-invalidate alias)
        (%fn-code-forget alias)
        (puthash alias *symbol-function-table* wrapper)
        (when *native-sym-function-table*
          (puthash hash *native-sym-function-table* wrapper))
        ;; The bare-string / bare-hash keys above predate the #211
        ;; package-aware function tables: a caller in the GF's home
        ;; package compiles (SET-INNER … v) with a PACKAGE-QUALIFIED
        ;; key (e.g. QL-DIST::SET-PREFERENCE for quicklisp's
        ;; (defgeneric (setf preference) …)) and never finds the blind
        ;; entry.  Intern SET-INNER in the INNER symbol's package and
        ;; register through set-symbol-function, which builds the same
        ;; qualified key the call-site lookup uses.
        (let* ((inner (cadr gf-name))
               (pkg (handler-case (symbol-package inner) (t (c) nil))))
          (when pkg
            (let ((alias-sym (handler-case (intern alias pkg) (t (c) nil))))
              (when alias-sym
                (set-symbol-function alias-sym wrapper))))))))
  nil)

(defun %defmethod-full (gf-name qualifier specializers fn params)
  "Full runtime DEFMETHOD semantics — the mvm-eval DEFMETHOD expansion's
   single entry point (compiler.lisp's DEFMETHOD macro under
   *mvm-eval-runtime-p*).  Mirrors the tree-walker's DEFMETHOD handler
   (cl-eval.lisp) so mvm-eval of `(defmethod ...)` behaves identically:
   1. CLHS 7.6.4 congruence validation against a DECLARED GF lambda-list
      (shape + &key acceptance) -> PROGRAM-ERROR on mismatch
      (defmethod.error.1-12).
   2. Implicit GF creation with a lambda-list DERIVED from the method's
      params, so %gf-check-arity can reject wrong-arity calls
      (defmethod.error.13/.14/.15).
   3. Dispatch-stub installation into the FUNCTION CELL when the name has
      none — the old mvm-eval expansion's nested `(defun NAME (&rest a)
      (%gf-dispatch 'NAME a))` was a COMPILE-TIME-ONLY module registration
      (never persisted), so a later native `(funcall sym ...)` resolved
      nothing, %native-sym-resolve returned the SYMBOL itself on miss, and
      call-indirect jumped into symbol heap data — the defmethod-via-eval
      UNCATCHABLE SEGV cluster.
   4. Method registration + key-acceptance meta recording (CLHS 7.6.5).
   PARAMS is the method's unspecialized lambda-list (markers verbatim)."
  (let ((gf (%find-gf gf-name)))
    (when (and gf (%gf-lambda-list gf))
      (let ((gf-ll (%gf-lambda-list gf)))
        (let ((gf-shape (%lambda-list-shape gf-ll))
              (m-shape  (%lambda-list-shape params)))
          (unless (%method-ll-congruent-p gf-shape (length specializers)
                                          m-shape)
            (%signal-program-error)))
        (unless (%method-accepts-gf-keys-p gf-ll params)
          (%signal-program-error)))))
  (unless (or (%find-gf gf-name) (consp gf-name) (%cl-generic-name-p gf-name))
    (modus-int::%check-package-lock gf-name "a generic function"))
  ;; The lock has had its say: the stubs EVAL'd below are how a generic function
  ;; is built, not definitions the program made.  Checked there, the lock refused
  ;; (DEFMETHOD CLOSE ...), which SBCL's allows -- CLOSE is generic -- and
  ;; cortez's machine never closed a file.
  (let ((modus-int::*%package-locks-off* t))
    (%defmethod-full-1 gf-name qualifier specializers fn params)))

(defun %cl-generic-name-string-p (name)
  "NAME, a string, is the name of a COMMON-LISP function that a program may add
   methods to: the ones that are generic functions in SBCL."
  (and (stringp name)
       (member name
               '("ADD-METHOD" "ALLOCATE-INSTANCE" "CHANGE-CLASS" "CLASS-NAME" "CLOSE"
                 "COMPUTE-APPLICABLE-METHODS" "DESCRIBE-OBJECT" "DOCUMENTATION"
                 "FIND-METHOD" "FUNCTION-KEYWORDS" "INITIALIZE-INSTANCE"
                 "INPUT-STREAM-P" "INTERACTIVE-STREAM-P" "MAKE-INSTANCE"
                 "MAKE-INSTANCES-OBSOLETE" "MAKE-LOAD-FORM" "METHOD-QUALIFIERS"
                 "NO-APPLICABLE-METHOD" "NO-NEXT-METHOD" "OPEN-STREAM-P"
                 "OUTPUT-STREAM-P" "PRINT-OBJECT" "REINITIALIZE-INSTANCE"
                 "REMOVE-METHOD" "SHARED-INITIALIZE" "SLOT-MISSING" "SLOT-UNBOUND"
                 "STREAM-ELEMENT-TYPE" "UPDATE-INSTANCE-FOR-DIFFERENT-CLASS"
                 "UPDATE-INSTANCE-FOR-REDEFINED-CLASS")
               :test (function string=))
       t))

(defun %cl-generic-name-p (name)
  "NAME, a symbol, is named as one of those functions."
  (and (symbolp name) name (%cl-generic-name-string-p (symbol-name name))))

(defun %defmethod-full-1 (gf-name qualifier specializers fn params)
  "%DEFMETHOD-FULL from step 2 on, the lock checked."
  (when (null (%find-gf gf-name))
    (let ((old (%gf-existing-plain-function gf-name)))
      (%defgeneric gf-name (%derive-gf-ll-from-method params) nil)
      (%gf-adopt-plain-function gf-name old (length specializers))))
  ;; Install a runtime dispatch stub in the function cell unless the name
  ;; already has a function (a prior defgeneric/defmethod installed one —
  ;; don't clobber it).  set-symbol-function handles every name flavor
  ;; (CL-sym wrapper, native #x50 sym, (setf X) list via the SETF-NAME
  ;; convention), and fboundp uses the same %sym-name-or-hash keying.
  (when (and (%sym-name-or-hash gf-name) (not (fboundp gf-name)))
    (set-symbol-function gf-name (%make-gf-stub gf-name)))
  ;; For a (SETF INNER) GF, also alias the dispatch stub under the
  ;; SET-INNER symbol the compiler's SETF-place expansion calls.
  (when (fboundp gf-name)
    (%install-setf-gf-alias gf-name (fdefinition gf-name)))
  (let ((m (%defmethod gf-name qualifier specializers fn)))
    (%gf-record-method-meta (%find-gf gf-name) m params)
    m))

(defun %defgeneric-mvm-eval-precheck (gf-name)
  "CLHS DEFGENERIC error semantics for the mvm-eval expansion, mirroring the
   tree-walker's pre-%defgeneric checks (cl-eval.lisp): a name bound to a
   macro, a special operator, or an ordinary (non-generic) function cannot
   be made generic -> PROGRAM-ERROR (defgeneric.error.1/2/3).  Only checked
   when no GF exists yet (redefinition of an existing GF is fine — its
   dispatch stub IS fbound)."
  (when (null (%find-gf gf-name))
    (let ((symish (or (%cl-sym-p gf-name)
                      (and (symbolp gf-name)
                           (not (consp gf-name))))))
      (when symish
        (when (macro-function gf-name)
          (%signal-program-error))
        (when (special-operator-p gf-name)
          (%signal-program-error))
        (when (and (fboundp gf-name)
                   (not (%generic-function-p (fdefinition gf-name))))
          (%signal-program-error)))))
  nil)

(defun %gf-install-dispatch-stub (gf-name)
  "Install a %gf-dispatch stub as GF-NAME's function (mvm-eval DEFGENERIC
   expansion).  The old expansion's nested `(defun NAME ...)` registered a
   module function at COMPILE time only — nothing reached the runtime
   function tables, so native (funcall sym ...) / (fdefinition sym) after
   an mvm-eval defgeneric failed.  Mirrors the tree-walker's unconditional
   `(set-symbol-function gf-name (%make-gf-stub gf-name))`."
  (when (%sym-name-or-hash gf-name)
    ;; Defined again: the generic function stays the object it was.
    (unless (%gf-own-dispatcher-p gf-name)
      (set-symbol-function gf-name (%make-gf-stub gf-name))
      (%gf-note-dispatcher gf-name))
    ;; The lambda list was set before this runs, so its fixed-arity stub
    ;; (%GF-INSTALL-STUB) was just replaced by an &rest one: put it back.
    (let ((gf (%find-gf gf-name)))
      (when gf (%gf-install-stub gf-name (%gf-lambda-list gf))))
    ;; (SETF INNER) GF: alias the stub under SET-INNER for the compiler's
    ;; SETF-place call convention (see %install-setf-gf-alias).
    (%install-setf-gf-alias gf-name (fdefinition gf-name)))
  nil)

(defun %gf-set-class (name class)
  "Generic function NAME is an instance of CLASS (:GENERIC-FUNCTION-CLASS), a class or its name.
   For a class of the program's own that is a funcallable instance, with the class's slots, whose
   function dispatches; it becomes NAME's function.  One of that class already stays."
  (let* ((c (if (symbolp class) (find-class class) class)) (cname (class-name c)))
    (unless (or (eq cname 'standard-generic-function) (eq cname 'generic-function))
      (unless (and (%clos-class-p c) (subtypep cname 'generic-function) (%class-funcallable-p cname))
        (error "~S is not a class of generic functions: it cannot be ~S's" cname name))
      (let ((old (symbol-function name)))
        (unless (and (%fin-p old) (eq (class-of old) c))
          (let ((fin (%make-instance-list (list c))))
            (set-funcallable-instance-function
             fin (lambda (&rest args) (%gf-dispatch name args)))
            (set-symbol-function name fin)
            (%register-gf-fn fin name)
            ;; not a stub to be given another shape (%GF-INSTALL-STUB)
            (when (and *%gf-stub-shapes* (symbolp name)) (remhash name *%gf-stub-shapes*))
            (%gf-note-dispatcher name)
            (%install-setf-gf-alias name fin))))))
  nil)

(defun %gf-callable (name gf)
  "The function object of the generic function GF, named NAME, that a program sees: what #'NAME
   gives, the dispatcher, so that FDEFINITION, DEFGENERIC, ENSURE-GENERIC-FUNCTION and
   METHOD-GENERIC-FUNCTION agree with it under EQ.  GF itself when NAME's function is not a
   dispatcher (a built-in that consults its GF, a name since given another function)."
  (let ((f (and (fboundp name) (symbol-function name))))
    (cond ((null f) gf)
          ;; asked first: %GENERIC-FUNCTION-P walks a list of every dispatcher there is
          ((and *%gf-dispatchers* (eq f (gethash name *%gf-dispatchers*))) f)
          ((%generic-function-p f) f)
          (t gf))))

(defun %dg-gf-callable (gf-name)
  "Value of a DEFGENERIC form and of ENSURE-GENERIC-FUNCTION: GF-NAME's generic function."
  (let ((gf (%find-gf gf-name)))
    (and gf (%gf-callable gf-name gf))))

(defun %defgeneric-method (gf-name qualifier specializers fn method-ll)
  "Add an inline (:method ...) from a DEFGENERIC form.  Like %defmethod
   but (a) records the method as defgeneric-owned so a redefinition of
   the GF removes it (CLHS DEFGENERIC), and (b) stashes key-acceptance
   meta from METHOD-LL for CLHS 7.6.5 keyword checking."
  (let ((m (%defmethod gf-name qualifier specializers fn)))
    (let ((gf (%find-gf gf-name)))
      (when gf
        (%gf-set-defgeneric-methods
         gf (cons m (%gf-defgeneric-methods gf)))
        (%gf-record-method-meta gf m method-ll)))
    m))

;;; ============================================================
;;; Method Combination (short form)
;;; ============================================================

;; mc-record: vector #(%method-combination name operator identity-with-one)
(defun %make-mc (name operator identity-with-one)
  (let ((mc (make-array 4)))
    (aset mc 0 '%method-combination)
    (aset mc 1 name)
    (aset mc 2 operator)
    (aset mc 3 identity-with-one)
    mc))

(defun %mc-p (x)
  (if (or (fixnump x) (consp x) (null x)) nil
    (if (= (obj-subtag x) #x32)
      (if (>= (array-length x) 1)
        (eq (aref x 0) '%method-combination)
        nil)
      nil)))

(defun %mc-name (mc)               (aref mc 1))
(defun %mc-operator (mc)           (aref mc 2))
(defun %mc-identity-with-one (mc)  (aref mc 3))

(defun %find-mc (name)
  "Look up a registered method combination by NAME.
   Uses a symbol-name comparison instead of EQ because the runtime
   intern table doesn't always unify non-keyword #x50 symbols by
   eq (see MEMORY/feedback_eq_works_on_symbols caveats) — the
   `'and` symbol the cl-eval defgeneric handler stashes in the GF's
   combination slot may be a different object than the `'and`
   %init-method-combinations registered at build time.  Falling
   back to a name-equality probe makes the dispatch route to
   %gf-dispatch-custom even when the two symbols are not EQ.

   TASK #241: that name-equality probe was PACKAGE-BLIND, making this the
   last of the name-keyed registries.  Two libraries defining a combination
   of the same name shared one, and the wrong one ran — probed on the
   pre-fix CLI with MA::MC (:operator progn) and MB::MC (:operator list):

     (defgeneric ma::g (x) (:method-combination ma::mc))   (ma::g 5)
       SBCL  => 2          (progn 1 2)
       Modus => (1 2)      MB::MC's LIST operator

   Same guard as the class / condition registries: the probe is not deleted
   (it exists to close a real symbol-identity boundary), it is DISCRIMINATED
   — rejected only when BOTH symbols carry a resolvable home package and
   those packages differ.  %CLOS-PKG-OBJ-COMPATIBLE, not %GF-PKG-COMPATIBLE:
   compares package OBJECTS with EQ and calls nothing re-entrant (8efb421).
   The registry keeps distinct entries per package by construction — the
   dedup in %DEFINE-METHOD-COMBINATION is EQ on the name symbol, so DB's
   registration never removed DA's; only the LOOKUP conflated them."
  (let ((cur *method-combinations*)
        (name-str (cond ((stringp name) name)
                        ((symbolp name) (symbol-name name))
                        (t nil))))
    (loop
      (when (null cur) (return nil))
      (let ((k (car (car cur))))
        (when (or (eq k name)
                  (and name-str (symbolp k)
                       (string= (symbol-name k) name-str)
                       (%clos-pkg-obj-compatible k name)))
          (return (cdr (car cur)))))
      (setq cur (cdr cur)))))

(defun %define-method-combination (name operator identity-with-one)
  "Register a method combination (short form)."
  (let ((mc (%make-mc name operator identity-with-one)))
    ;; Remove old entry if any
    (let ((new-reg nil)
          (cur *method-combinations*))
      (loop
        (when (null cur) (return nil))
        (when (not (eq (car (car cur)) name))
          (setq new-reg (cons (car cur) new-reg)))
        (setq cur (cdr cur)))
      (setq *method-combinations* (cons (cons name mc) new-reg))
      ;; the plans made from the old one
      (setq *gf-cache-epoch* (+ (%gf-cache-epoch) 1)))
    ;; Return the name (CLHS says define-method-combination returns the name)
    name))

;;; ============================================================
;;; Method Combination (long form)
;;; ============================================================
;;;
;;; A long-form combination is stored as a 5-slot array, distinct from the
;;; 4-slot short-form mc so %mc-long-p can tell them apart while both live
;;; in the single *method-combinations* registry (%find-mc finds either):
;;;   slot [0] = '%method-combination-long  (marker)
;;;   slot [1] = name
;;;   slot [2] = builder-fn   — fn (applicable-methods combination-args) →
;;;                             effective-method FORM.  The builder does the
;;;                             method-group partition (so :order / :required
;;;                             forms evaluate in the combination's lexical
;;;                             scope), binds the group vars + the combination
;;;                             lambda-list params, and runs the body, which
;;;                             returns the emf form.
;;;   slot [3] = nparams      — number of required combination lambda-list
;;;                             params (for arity validation against the
;;;                             defgeneric :method-combination args)
;;;   slot [4] = doc          — documentation string or NIL
(defun %make-mc-long (name builder-fn nparams doc)
  (let ((mc (make-array 5)))
    (aset mc 0 '%method-combination-long)
    (aset mc 1 name)
    (aset mc 2 builder-fn)
    (aset mc 3 nparams)
    (aset mc 4 doc)
    mc))

(defun %mc-long-p (x)
  (if (or (fixnump x) (consp x) (null x)) nil
    (if (= (obj-subtag x) #x32)
      (if (>= (array-length x) 1)
        (eq (aref x 0) '%method-combination-long)
        nil)
      nil)))

(defun %mc-long-name (mc)    (aref mc 1))
(defun %mc-long-builder (mc) (aref mc 2))
(defun %mc-long-nparams (mc) (aref mc 3))

(defun %define-method-combination-long (name builder-fn nparams)
  "Register a long-form method combination NAME.  BUILDER-FN, given the
   applicable methods and the combination args, returns the effective
   method FORM.  Returns NAME (CLHS)."
  (let ((mc (%make-mc-long name builder-fn nparams nil)))
    (let ((new-reg nil)
          (cur *method-combinations*))
      (loop
        (when (null cur) (return nil))
        (when (not (eq (car (car cur)) name))
          (setq new-reg (cons (car cur) new-reg)))
        (setq cur (cdr cur)))
      (setq *method-combinations* (cons (cons name mc) new-reg))
      ;; the plans made from the old one
      (setq *gf-cache-epoch* (+ (%gf-cache-epoch) 1)))
    name))

;;; --- Method-group qualifier-pattern matching ---
;;;
;;; A group specifier lists one or more qualifier patterns.  Per CLHS
;;; 7.6.6.2:
;;;   *            matches ANY method (used for the catch-all group)
;;;   ()  / nil    matches an UNQUALIFIED method (qualifier list is empty)
;;;   (sym)        matches a method with exactly that one qualifier
;;;   sym          (bare symbol) means "single qualifier = sym"
;;; Modus stores a method's qualifier as a single value (nil = unqualified,
;;; or a symbol like FOO / :AROUND).  We match accordingly.
(defun %dmc-qual-pattern-matches-p (pattern method-qualifier)
  "True if PATTERN (one qualifier-pattern from a method-group spec) matches
   a method whose stored qualifier is METHOD-QUALIFIER (nil = unqualified)."
  (cond
    ;; * matches everything.
    ((and (symbolp pattern) (not (null pattern))
          (string= (symbol-name pattern) "*")) t)
    ;; nil / () pattern matches an unqualified method.
    ((null pattern) (null method-qualifier))
    ;; (sym) list pattern — single qualifier match.
    ((consp pattern)
     (and (null (cdr pattern))
          (not (null method-qualifier))
          (symbolp method-qualifier)
          (symbolp (car pattern))
          (string= (symbol-name (car pattern)) (symbol-name method-qualifier))))
    ;; bare symbol pattern — single qualifier match.
    ((and (symbolp pattern) (not (null method-qualifier))
          (symbolp method-qualifier))
     (string= (symbol-name pattern) (symbol-name method-qualifier)))
    (t nil)))

(defun %dmc-method-matches-group-p (patterns method)
  "True if METHOD matches any of PATTERNS (a method-group's qualifier
   patterns)."
  (let ((q (%method-qualifier method))
        (cur patterns))
    (loop
      (when (null cur) (return nil))
      (when (%dmc-qual-pattern-matches-p (car cur) q) (return t))
      (setq cur (cdr cur)))))

(defun %dmc-apply-order (methods order)
  "Order a group's METHODS per ORDER.  METHODS arrive most-specific-first
   (the order %collect-applicable-methods produced).  :most-specific-last
   reverses; anything else keeps most-specific-first."
  (cond
    ((null order) methods)
    ((and (symbolp order)
          (string= (symbol-name order) "MOST-SPECIFIC-LAST"))
     (reverse methods))
    (t methods)))

;;; --- Effective-method-form evaluation ---
;;;
;;; The builder body returns an effective-method FORM built from the
;;; selected method objects.  Rather than route that form through the full
;;; runtime evaluator (the embedded method records are conses that EVAL
;;; would try to call), %dmc-eval-emf interprets the limited sublanguage
;;; the long-form bodies use: VECTOR, LIST, CALL-METHOD, MAKE-METHOD,
;;; QUOTE, PROGN, AND, OR, plus self-evaluating leaves.

;; Holds the generic function's runtime arguments while a long-form
;; effective method runs, so CALL-METHOD invokes each method with the
;; original GF args (CLHS 7.6.6.1 — a method is run on the GF args).
;; make-method-wrapped fns ignore args; ordinary methods need them.
;; defvar default NIL (CLAUDE.md item 7); %gf-dispatch-custom-long sets it
;; with save/restore (Modus LET doesn't dynamically bind a defvar).
(defvar *%dmc-call-args* nil)
(defvar *%dmc-gf* nil)

(defun %dmc-ll-split (ll)
  "Counts of required and &optional parameters of lambda list LL."
  (let ((req 0) (opt 0) (state :req))
    (dolist (p ll)
      (cond ((member p '(&optional)) (setq state :opt))
            ((member p '(&rest &key &aux &allow-other-keys &body &whole)) (setq state :other))
            ((eq state :req) (setq req (+ req 1)))
            ((eq state :opt) (setq opt (+ opt 1)))))
    (cons req opt)))

(defun %dmc-arguments-values (ll)
  "The values of the variables of a long-form combination's :ARGUMENTS lambda
   list LL, in order (a supplied-p variable after its parameter), for the
   current call (CLHS 7.6.6.1.3): matched against the generic function's own
   lambda list position by position -- a required parameter with no
   counterpart is NIL, an &OPTIONAL one gets its default."
  (let* ((args *%dmc-call-args*)
         (g (%dmc-ll-split (and *%dmc-gf* (%gf-lambda-list *%dmc-gf*))))
         (greq (car g)) (gopt (cdr g))
         (out nil) (state :req) (i 0) (j 0) (rest nil))
    (dolist (p ll)
      (cond
        ((eq p '&whole) (setq state :whole))
        ((eq p '&optional) (setq state :opt))
        ((eq p '&rest) (setq state :rest))
        ((eq p '&key) (setq state :key)
         (setq rest (nthcdr (+ greq gopt) args)))
        ((eq p '&allow-other-keys) nil)
        ((eq p '&aux) (setq state :aux))
        ((eq state :whole) (push args out) (setq state :req))
        ((eq state :req)
         (push (if (< i greq) (nth i args) nil) out)
         (setq i (+ i 1)))
        ((eq state :opt)
         (let* ((spec (if (consp p) p (list p)))
                (pos (+ greq j))
                (sup (and (< j gopt) (< pos (length args)))))
           (push (if sup (nth pos args) (eval (cadr spec))) out)
           (when (cddr spec) (push sup out))
           (setq j (+ j 1))))
        ((eq state :rest) (push (nthcdr (+ greq gopt) args) out))
        ((eq state :key)
         (let* ((spec (if (consp p) p (list p)))
                (v (car spec))
                (kw (if (consp v) (car v) (intern (symbol-name v) "KEYWORD")))
                (tail (do ((r rest (cddr r))) ((or (null r) (eq (car r) kw)) r))))
           (push (if tail (cadr tail) (eval (cadr spec))) out)
           (when (cddr spec) (push (if tail t nil) out))))
        ((eq state :aux)
         (push (if (consp p) (eval (cadr p)) nil) out))))
    (nreverse out)))

(defun %dmc-emf-call-method (method)
  "Invoke METHOD (a method record) with the current GF args (held in
   *%dmc-call-args*) for CALL-METHOD inside an effective-method form."
  (let ((fn (%method-fn method)))
    (apply fn *%dmc-call-args*)))

(defun %dmc-eval-emf (form)
  "Interpret an effective-method FORM produced by a long-form combination
   body.  Supports VECTOR / LIST / CALL-METHOD / MAKE-METHOD / QUOTE /
   PROGN / AND / OR and self-evaluating leaves."
  (cond
    ((null form) nil)
    ((not (consp form)) form)
    (t
     (let ((head (car form)))
       (cond
         ((not (symbolp head))
          ;; Non-symbol head — a method record or other datum; pass through.
          form)
         ((string= (symbol-name head) "QUOTE")
          (cadr form))
         ((string= (symbol-name head) "CALL-METHOD")
          ;; (call-method METHOD [next-methods]) — METHOD is an embedded
          ;; method record (literal), not a sub-form to evaluate.
          (%dmc-emf-call-method (cadr form)))
         ((string= (symbol-name head) "MAKE-METHOD")
          ;; (make-method FORM) → a method record wrapping FORM; when the
          ;; surrounding emf call-methods it, FORM is evaluated.
          (make-method (cadr form)))
         ((string= (symbol-name head) "VECTOR")
          (%dmc-list-to-vector (%dmc-eval-emf-args (cdr form))))
         ((string= (symbol-name head) "LIST")
          (%dmc-eval-emf-args (cdr form)))
         ((string= (symbol-name head) "PROGN")
          (let ((vals (%dmc-eval-emf-args (cdr form))) (last nil) (c nil))
            (setq c vals)
            (loop (when (null c) (return last))
                  (setq last (car c)) (setq c (cdr c)))))
         ((string= (symbol-name head) "AND")
          (let ((c (cdr form)) (acc t))
            (loop (when (null c) (return acc))
                  (setq acc (%dmc-eval-emf (car c)))
                  (when (null acc) (return nil))
                  (setq c (cdr c)))))
         ((string= (symbol-name head) "OR")
          (let ((c (cdr form)) (acc nil))
            (loop (when (null c) (return acc))
                  (setq acc (%dmc-eval-emf (car c)))
                  (when acc (return acc))
                  (setq c (cdr c)))))
         (t
          ;; Unknown operator — fall back to the general evaluator.
          (eval form)))))))

(defun %dmc-eval-emf-args (forms)
  "Evaluate each form in FORMS via %dmc-eval-emf, returning a fresh list."
  (let ((acc nil) (cur forms))
    (loop
      (when (null cur) (return (nreverse acc)))
      (setq acc (cons (%dmc-eval-emf (car cur)) acc))
      (setq cur (cdr cur)))))

(defun %dmc-list-to-vector (lst)
  "Build a simple-vector from list LST."
  (let* ((n (length lst))
         (v (make-array n))
         (i 0)
         (cur lst))
    (loop
      (when (null cur) (return v))
      (let ((dummy (aset v i (car cur)))) dummy)
      (setq i (+ i 1))
      (setq cur (cdr cur)))))

;;; --- Method-group partition (CLHS 7.6.6.2) ---
;;;
;;; GROUP-RECS is a list of (patterns order required-p) — one per method
;;; group, in declaration order.  Each APPLICABLE method is assigned to the
;;; FIRST group whose patterns match it.  A method matching no group is an
;;; error.  A :required group left empty is an error.  Returns the list of
;;; per-group ordered method lists (parallel to GROUP-RECS).
(defun %dmc-group-rec-patterns (r) (car r))
(defun %dmc-group-rec-order (r)    (cadr r))
(defun %dmc-group-rec-required (r) (caddr r))

(defun %dmc-partition-groups (applicable group-recs)
  "Partition APPLICABLE methods into the method groups GROUP-RECS.  Signals
   an error on a method matching no group, or an empty :required group.
   Returns a list of ordered method-lists (one per group)."
  ;; Build per-group accumulators (most-specific-first preserved by walking
  ;; APPLICABLE in order and appending).  We collect reversed then nreverse.
  (let ((rev-lists nil) (gr group-recs))
    ;; Initialize one empty accumulator per group.
    (loop (when (null gr) (return nil))
          (setq rev-lists (cons nil rev-lists))
          (setq gr (cdr gr)))
    (setq rev-lists (nreverse rev-lists))   ; list of NILs, parallel to recs
    ;; Assign each applicable method to its first matching group.
    (let ((cur applicable))
      (loop
        (when (null cur) (return nil))
        (let ((m (car cur)) (gi 0) (placed nil) (recs group-recs) (accs rev-lists))
          (loop
            (when (or placed (null recs)) (return nil))
            (when (%dmc-method-matches-group-p (%dmc-group-rec-patterns (car recs)) m)
              ;; Prepend m onto this group's accumulator (in-place via nth).
              (%dmc-nth-cons-push accs gi m)
              (setq placed t))
            (setq gi (+ gi 1))
            (setq recs (cdr recs)))
          (when (null placed)
            (error "method matches no method-combination group")))
        (setq cur (cdr cur))))
    ;; Finalize: reverse each accumulator (we pushed → reversed), apply
    ;; :order, and check :required.
    (let ((result nil) (recs group-recs) (accs rev-lists))
      (loop
        (when (null recs) (return (nreverse result)))
        (let* ((methods (nreverse (car accs)))
               (rec (car recs)))
          (when (and (%dmc-group-rec-required rec) (null methods))
            (error "required method-combination group is empty"))
          (setq result (cons (%dmc-apply-order methods (%dmc-group-rec-order rec))
                             result)))
        (setq recs (cdr recs))
        (setq accs (cdr accs))))))

;; Because Modus's mutable-closure cells are global, we can't reliably
;; mutate a captured per-group accumulator inside the partition loop.  We
;; instead keep the accumulators in a single list and splice via index.
;; %dmc-nth-cons-push prepends VAL to the GI-th element of the list ACCS,
;; mutating that cons in place with setf-of-car.
(defun %dmc-nth-cons-push (accs gi val)
  "Prepend VAL onto (nth GI ACCS), mutating the GI-th cons of ACCS."
  (let ((cur accs) (i 0))
    (loop
      (when (= i gi) (return nil))
      (setq cur (cdr cur))
      (setq i (+ i 1)))
    (setf (car cur) (cons val (car cur))))
  accs)

(defun %dmc-nth (lst n)
  "0-based nth element of LST (local helper to avoid relying on global nth
   semantics during dispatch)."
  (let ((cur lst) (i 0))
    (loop
      (when (null cur) (return nil))
      (when (= i n) (return (car cur)))
      (setq cur (cdr cur))
      (setq i (+ i 1)))))

;;; --- Long-form dispatch ---
(defun %gf-dispatch-custom-long (gf args applicable mc)
  "Long-form method combination dispatch.  Runs the combination's builder
   (which partitions APPLICABLE into method groups, binds params + group
   vars, and returns the effective-method FORM) then interprets that form.
   Binds *%dmc-call-args* to ARGS (save/restore — Modus LET doesn't
   dynamically bind a defvar) so CALL-METHOD runs each method on the GF's
   own arguments."
  (let* ((comb-raw (%gf-combination gf))
         (cargs (if (consp comb-raw) (cdr comb-raw) nil))
         (builder (%mc-long-builder mc))
         (saved-args *%dmc-call-args*)
         (saved-gf *%dmc-gf*))
    (setq *%dmc-call-args* args)
    (setq *%dmc-gf* gf)
    (let ((emf (unwind-protect (funcall builder applicable cargs)
                 (setq *%dmc-gf* saved-gf))))
      ;; emf is built before any method runs; partition errors propagate
      ;; here (caught by the test's handler-case).  Restore on normal exit;
      ;; an error unwinds straight past (the next dispatch re-sets it).
      (let ((result (%dmc-eval-emf emf)))
        (setq *%dmc-call-args* saved-args)
        result))))

(defun %register-gf-default-primary (gf-name default-fn-sym)
  "Register DEFAULT-FN-SYM as the standard primary fallback for GF-NAME.
   When %gf-dispatch-standard finds no applicable primary method (only
   :before / :after / :around), it consults this registry and applies
   the named function to the runtime args list."
  (let ((new-reg nil)
        (cur *gf-default-primaries*))
    (loop
      (when (null cur) (return nil))
      (when (not (eq (car (car cur)) gf-name))
        (setq new-reg (cons (car cur) new-reg)))
      (setq cur (cdr cur)))
    (setq *gf-default-primaries*
          (cons (cons gf-name default-fn-sym) new-reg)))
  gf-name)

(defun %gf-default-primary (gf-name)
  "Look up the registered default-primary symbol for GF-NAME, or NIL."
  (let ((cur *gf-default-primaries*))
    (loop
      (when (null cur) (return nil))
      (when (eq (car (car cur)) gf-name)
        (return (cdr (car cur))))
      (setq cur (cdr cur)))))

(defun %gf-name-is-p (gf-name target-name target-name-str)
  "True iff GF-NAME refers to the symbol TARGET-NAME.  Uses both eq
   and symbol-name string-equal because Modus's intern can produce
   distinct symbol objects for the same name (CLAUDE.md: 'Two symbols
   with identical hashes may be eql but not eq').  The same dual
   compare is used by %find-mc — see its docstring."
  (cond
    ((eq gf-name target-name) t)
    ((and (symbolp gf-name)
          (string= (symbol-name gf-name) target-name-str)) t)
    (t nil)))

(defun %default-primary-shape-p (n)
  "True iff the string N has the length and first letter of one of the names
   %HAS-DEFAULT-PRIMARY-P knows."
  (let ((len (length n)))
    (and (> len 0)
         (let ((c (char n 0)))
           (cond ((= len 12) (or (char= c #\C) (char= c #\P)))   ; CHANGE-CLASS PRINT-OBJECT
                 ((= len 17) (char= c #\S))                       ; SHARED-INITIALIZE
                 ((= len 19) (char= c #\I))                       ; INITIALIZE-INSTANCE
                 ((= len 21) (char= c #\R))                       ; REINITIALIZE-INSTANCE
                 ((= len 35) (char= c #\U))                       ; UPDATE-INSTANCE-FOR-...
                 (t nil))))))

(defun %documentation-gf-name-p (name)
  "NAME is DOCUMENTATION or (SETF DOCUMENTATION)."
  (let ((sym (cond ((symbolp name) name)
                   ((and (consp name) (symbolp (car name))
                         (string= (symbol-name (car name)) "SETF")
                         (consp (cdr name)) (symbolp (cadr name)))
                    (cadr name))
                   (t nil))))
    (and sym (string= (symbol-name sym) "DOCUMENTATION")
         (or (null (symbol-package sym))
             (string= (package-name (symbol-package sym)) "COMMON-LISP")))))

(defun %has-default-primary-p (gf-name)
  "True iff GF-NAME has a registered default-primary fallback.  Driven
   by a small symbol set rather than the *gf-default-primaries* alist
   so the test is cheap and the supported set is visible at one spot.

   LENGTH AND FIRST LETTER FIRST.  This runs on EVERY generic call (the
   single-method fast path asks it), and seven STRING= compares were 0.7 us of
   a 1.3 us call.  A name that does not share a length AND an initial with one
   of the seven cannot be it -- nearly every GF -- and that takes no STRING=.
   (Length alone let CONSUMER-SCROLL-Y through: 17, like SHARED-INITIALIZE.)"
  (cond
    ((not (symbolp gf-name)) nil)
    ((not (%default-primary-shape-p (symbol-name gf-name))) nil)
    ((%gf-name-is-p gf-name 'shared-initialize "SHARED-INITIALIZE")    t)
    ((%gf-name-is-p gf-name 'change-class "CHANGE-CLASS")              t)
    ((%gf-name-is-p gf-name 'initialize-instance "INITIALIZE-INSTANCE") t)
    ((%gf-name-is-p gf-name 'reinitialize-instance "REINITIALIZE-INSTANCE") t)
    ((%gf-name-is-p gf-name 'update-instance-for-different-class
                    "UPDATE-INSTANCE-FOR-DIFFERENT-CLASS")             t)
    ((%gf-name-is-p gf-name 'update-instance-for-redefined-class
                    "UPDATE-INSTANCE-FOR-REDEFINED-CLASS")             t)
    ((%gf-name-is-p gf-name 'print-object "PRINT-OBJECT")              t)
    (t                                                                 nil)))

(defun %dispatch-default-primary (gf-name args)
  "Run the standard primary body for GF-NAME on ARGS, bypassing GF
   dispatch.  Called from the synthetic primary built by
   %gf-dispatch-standard when no user primary is applicable.

   Dispatches on the GF name and calls the matching default helper (later
   in this file) directly — those helpers internally bypass GF
   dispatch so this can't loop back into %gf-dispatch-standard.

   Uses %gf-name-is-p (eq + symbol-name string-equal) because Modus's
   intern can produce distinct symbol objects for the same name."
  (cond
    ((%gf-name-is-p gf-name 'shared-initialize "SHARED-INITIALIZE")
     (%shared-initialize-via-args args))
    ((%gf-name-is-p gf-name 'change-class "CHANGE-CLASS")
     (%change-class-via-args args))
    ((%gf-name-is-p gf-name 'initialize-instance "INITIALIZE-INSTANCE")
     (%initialize-instance-via-args args))
    ((%gf-name-is-p gf-name 'reinitialize-instance "REINITIALIZE-INSTANCE")
     (%reinitialize-instance-via-args args))
    ((%gf-name-is-p gf-name 'update-instance-for-different-class
                    "UPDATE-INSTANCE-FOR-DIFFERENT-CLASS")
     (%uifdc-via-args args))
    ((%gf-name-is-p gf-name 'update-instance-for-redefined-class
                    "UPDATE-INSTANCE-FOR-REDEFINED-CLASS")
     (%uifrc-via-args args))
    ((%gf-name-is-p gf-name 'print-object "PRINT-OBJECT")
     (%print-object-via-args args))
    (t nil)))

;; Default-primary trampolines.  Each forwards an args list (instance
;; / new-class / etc., followed by initargs) to the matching default-fn
;; later in this file without going through GF dispatch.  Defined as
;; weak forward-references via top-level defun stubs — the real bodies
;; are defined later via last-defun-wins; if those
;; %shared-initialize-default isn't loaded yet for some reason, the
;; stub returns NIL rather than crashing.
(defun %shared-initialize-via-args (args)
  ;; (apply #'%shared-initialize-default args)
  ;; %shared-initialize-default is defined later in this file; here we
  ;; spread by hand since (apply fn args) on a captured arg can lose
  ;; trailing elements past the register-arg limit (CLAUDE.md known
  ;; bug 7).  Same shape as %shared-init-default-spread.
  (cond
    ((null args) nil)
    ((null (cdr args)) (%shared-initialize-default (car args) nil))
    (t (%shared-init-default-spread args))))

(defun %change-class-via-args (args)
  (cond
    ((null args) nil)
    (t (%change-class-default-spread args))))

(defun %initialize-instance-via-args (args)
  (cond
    ((null args) nil)
    (t (apply #'%initialize-instance-default args))))

(defun %reinitialize-instance-via-args (args)
  (cond
    ((null args) nil)
    ;; reinitialize-instance's default body lives later in this file;
    ;; the canonical bypass path there is `reinitialize-instance`, which
    ;; itself dispatches.  Instead, follow the
    ;; same pattern as shared-initialize: instance + (t) covers the
    ;; "init non-changed slots" semantics per CLHS.
    (t (apply #'%shared-initialize-default
              (car args) t (cdr args)))))

(defun %uifdc-via-args (args)
  (cond
    ((null args) nil)
    (t (apply #'%uifdc-default args))))

(defun %uifrc-via-args (args)
  (cond
    ((null args) nil)
    (t (apply #'%uifrc-default args))))

(defun %print-object-via-args (args)
  (cond
    ((null args) nil)
    (t (apply #'%print-object-default args))))

(defun %synthetic-primary-closure-fn (&rest %actual)
  "Top-level closure body for the synthetic primary built by
   %gf-dispatch-standard when no user primary is applicable.
   Reads (gf-name . (args . nil)) from %get-cenv and forwards to
   %dispatch-default-primary.  Lives at top level so the closure
   captures via heap cells (is-eql-p pattern) rather than the
   broken naïve let-bound + funcall path.

   The arguments it is called with win over the dispatch-time ones: a
   user primary's (CALL-NEXT-METHOD instance :items wrapped ...) reaches
   the standard method with ITS arguments (CLHS 7.6.6.1).  Lem's
   multi-column-list rewrites :ITEMS that way; the default filled the
   slots from MAKE-INSTANCE's own initargs.  Called with none (a chain
   runner that passes nothing), the dispatch-time ones."
  (let* ((env (%get-cenv))
         (gf-name (car env))
         (args (if %actual %actual (car (cdr env)))))
    (%dispatch-default-primary gf-name args)))

(defun %init-method-combinations ()
  "Register the nine ANSI-defined short-form method combinations:
   AND, OR, APPEND, LIST, MAX, MIN, NCONC, PROGN, +.
   Each takes the same name as its operator; the :identity-with-one-argument
   semantics matches CLHS 7.6.6.4 (PROGN/AND/OR don't fold for one method,
   the rest do).  Without these, %gf-dispatch falls through to standard
   dispatch which silently calls primary methods on a custom-combination
   GF — wrong per ANSI (DG-MC.APPEND.10/etc. should error out).

   Also registers built-in default primaries for the standard CLOS GFs
   (shared-initialize, initialize-instance, reinitialize-instance,
   change-class).  Without these, a user-supplied :before/:after/:around
   method WITHOUT a corresponding primary method causes
   %gf-dispatch-standard to error 'no applicable primary method' — but
   CLHS says the system-supplied primary still runs.  See
   shared-initialize.7.x / 8.x / change-class.5.x / etc.

   These initializations are called from kernel-main AFTER every defun
   has been compiled, so (symbol-function 'NAME) succeeds at the lookup
   site below."
  (%define-method-combination 'and    'and    t)
  (%define-method-combination 'or     'or     t)
  (%define-method-combination 'append 'append t)
  (%define-method-combination 'list   'list   nil)
  (%define-method-combination 'max    'max    t)
  (%define-method-combination 'min    'min    t)
  (%define-method-combination 'nconc  'nconc  t)
  (%define-method-combination 'progn  'progn  t)
  (%define-method-combination '+      '+      t)
  ;; Default primaries: gf-name → SYMBOL naming the function that runs
  ;; the standard primary for that GF when no user primary is
  ;; applicable.  %gf-dispatch-standard calls (apply (symbol-function
  ;; SYM) args) with the GF's runtime args.  The functions named here
  ;; are defined later in this file and MUST
  ;; bypass GF dispatch internally — otherwise the fallback would
  ;; re-enter %gf-dispatch-standard infinitely.
  ;;
  ;; %init-method-combinations is invoked from kernel-main AFTER every
  ;; runtime defun has compiled, so symbol-function lookup at the
  ;; fallback call site resolves correctly.
  (%register-gf-default-primary 'shared-initialize        '%shared-initialize-default)
  (%register-gf-default-primary 'change-class             '%change-class-default)
  (%register-gf-default-primary 'initialize-instance      '%initialize-instance-default)
  (%register-gf-default-primary 'update-instance-for-different-class
                                '%uifdc-default)
  (%register-gf-default-primary 'update-instance-for-redefined-class
                                '%uifrc-default)
  (%register-gf-default-primary 'print-object             '%print-object-default)
  nil)

;;; ============================================================
;;; Specializer matching
;;; ============================================================

(defun %cpl-name-eq (c spec)
  "EQ, or the same class name across the symbol-flavor drift
   (%CLOS-CLASS-NAME-EQ).  The CPL of a CONDITION comes from the condition
   registry, whose names are the runtime's own symbols, while a method's
   specializer is whatever the caller's reader produced: 'SERIOUS-CONDITION
   in user code is not EQ to the registry's, so a method on it never
   applied.  The slot-0 name-hash compare gates the slow path, so the common
   mismatch costs one AREF each."
  (or (eq c spec)
      (and (symbolp c) (symbolp spec)
           (not (null c)) (not (eq c t))
           (not (null spec)) (not (eq spec t))
           (= (aref c 0) (aref spec 0))
           (%clos-class-name-eq c spec))))

(defun %specializer-matches-p (spec obj)
  "Return true if specializer SPEC matches OBJ.
   SPEC is a class name symbol, (eql val), or t."
  (cond
    ((eq spec 't) t)
    ;; (eql val) specializer
    ((and (consp spec) (eq (car spec) 'eql))
     (eql obj (cadr spec)))
    ;; Class name: check if obj's CPL includes it
    (t
     (let ((cpl (%obj-cpl obj)))
       (let ((cur cpl) (found nil))
         (loop
           (when (null cur) (return found))
           (let ((c (car cur)))
             (when (%cpl-name-eq c spec) (setq found t) (return found))
             ;; FRAGILITY DIAG: detect the same-shape sixth bug.
             ;; If two symbols with the same name-hash failed to
             ;; compare eq, that's cross-function intern
             ;; non-determinism — the very thing the
             ;; contact predicted for the call-NIL path.
             ;; Only fire on eq-mismatch + name-hash match (rare
             ;; diagnostic event, doesn't perturb the hot success
             ;; path).  Budget at slot 0x10000C60 caps prints to
             ;; prevent flood + Heisenberg; kernel-main initializes
             ;; it to 5 (defvar init-thunks don't run on bare metal).
             ;; Gated on symbolp on both sides so we skip conses/etc.
             ;; that wouldn't have name-hashes anyway.  NOTE: T and NIL
             ;; ARE symbols (symbolp now correctly returns T for the
             ;; immediates) but they have NO slot-0 hash — (aref t 0) /
             ;; (aref nil 0) would deref the immediate as a heap pointer
             ;; and SEGV.  Exclude them explicitly before the aref.
             (let ((budget (mem-ref #x10000C60 :u64)))
               (when (and (> budget 0)
                          (symbolp c) (symbolp spec)
                          (not (null c)) (not (eq c t))
                          (not (null spec)) (not (eq spec t))
                          (= (aref c 0) (aref spec 0)))
                 (write-string-serial "EQ-COLL hash=")
                 (print-dec (aref spec 0))
                 (write-string-serial " a/4=")
                 (print-dec (ash c -1))
                 (write-string-serial " b/4=")
                 (print-dec (ash spec -1))
                 (write-char-serial 10)
                 (setf (mem-ref #x10000C60 :u64) (- budget 1)))))
           (setq cur (cdr cur))))))))

(defun %specializers-match-p (specs args)
  "True if all specializers in SPECS match corresponding ARGS."
  (let ((s specs) (a args) (ok t))
    (loop
      (when (or (null s) (null a)) (return ok))
      (when (not (%specializer-matches-p (car s) (car a)))
        (setq ok nil) (return ok))
      (setq s (cdr s))
      (setq a (cdr a)))
    ok))

;;; ============================================================
;;; Method applicability + ordering
;;; ============================================================

(defun %method-specificity (m args)
  "Return a specificity score for method M on ARGS.
   Lower = more specific. Based on position of primary specializer in CPL."
  (let ((specs (%method-specializers m))
        (score 0))
    (let ((s specs) (a args))
      (loop
        (when (or (null s) (null a)) (return score))
        (let ((spec (car s))
              (arg  (car a)))
          (cond
            ;; (eql val) — extremely specific (score 0)
            ((and (consp spec) (eq (car spec) 'eql))
             (setq score score))
            ((eq spec 't)
             (setq score (+ score 10000)))
            (t
             ;; Position in CPL (0 = most specific)
             (let ((cpl (%obj-cpl arg))
                   (pos 0)
                   (found nil))
               (let ((c cpl))
                 (loop
                   (when (null c) (return nil))
                   (when (%cpl-name-eq (car c) spec) (setq found t) (return nil))
                   (setq pos (+ pos 1))
                   (setq c (cdr c))))
               (if found
                 (setq score (+ score pos))
                 (setq score (+ score 10000)))))))
        (setq s (cdr s))
        (setq a (cdr a))))
    score))

(defun %spec-rank (spec arg)
  "Rank of specializer SPEC for argument ARG: lower = more specific.
   (eql v) = -1, class = its position in ARG's CPL, T / not-in-CPL =
   10000.  Mirrors the matching rules of %method-specificity."
  (cond
    ((and (consp spec) (eq (car spec) 'eql)) -1)
    ((eq spec 't) 10000)
    (t
     (let ((cpl (%obj-cpl arg))
           (pos 0)
           (found nil))
       (let ((c cpl))
         (loop
           (when (null c) (return nil))
           (when (%cpl-name-eq (car c) spec) (setq found t) (return nil))
           (setq pos (+ pos 1))
           (setq c (cdr c))))
       (if found pos 10000)))))

(defun %dg-nth-or-t (n lst)
  "NTH that falls back to the symbol T past the end of LST — missing
   specializer positions rank as T (least specific)."
  (let ((cur lst) (i 0))
    (loop
      (when (null cur) (return 't))
      (when (= i n) (return (car cur)))
      (setq i (+ i 1))
      (setq cur (cdr cur)))))

(defun %method-more-specific-p (m1 m2 args apo)
  "CLHS 7.6.6.1.2: T iff M1 is strictly more specific than M2 for ARGS.
   Specializers are compared POSITION BY POSITION (lexicographically),
   in argument-precedence order when APO (a list of arg indices) is
   non-NIL, left-to-right otherwise.  The old sum-of-scores comparator
   got two-arg cases like defgeneric.3 backwards."
  (let ((s1 (%method-specializers m1))
        (s2 (%method-specializers m2))
        (idxs apo))
    (when (null idxs)
      ;; Build (0 1 ... n-1) for left-to-right comparison.
      (let ((n (length args))
            (acc nil))
        (let ((i (- n 1)))
          (loop
            (when (< i 0) (return nil))
            (setq acc (cons i acc))
            (setq i (- i 1))))
        (setq idxs acc)))
    (let ((cur idxs))
      (loop
        (when (null cur) (return nil))
        (let ((k (car cur)))
          (let ((r1 (%spec-rank (%dg-nth-or-t k s1) (%dg-nth-or-t k args)))
                (r2 (%spec-rank (%dg-nth-or-t k s2) (%dg-nth-or-t k args))))
            (when (< r1 r2) (return t))
            (when (> r1 r2) (return nil))))
        (setq cur (cdr cur))))))

(defun %collect-applicable-methods (gf args)
  "Return all applicable methods sorted most-specific first.
   Sorting is the CLHS lexicographic specializer comparison
   (%method-more-specific-p), honoring :argument-precedence-order."
  (let ((methods (%gf-methods gf))
        (applicable nil)
        (apo (%gf-apo gf)))
    ;; Collect applicable
    (let ((cur methods))
      (loop
        (when (null cur) (return nil))
        (let ((m (car cur)))
          (when (%specializers-match-p (%method-specializers m) args)
            (setq applicable (cons m applicable))))
        (setq cur (cdr cur))))
    ;; Insertion sort, most-specific first (usually few methods)
    (let ((sorted nil))
      (let ((cur applicable))
        (loop
          (when (null cur) (return nil))
          (let ((m (car cur)))
            ;; Insert m into sorted before the first method it beats
            (let ((new-sorted nil)
                  (inserted nil)
                  (prev sorted))
              (loop
                (when (null prev)
                  (if inserted
                    (setq new-sorted (nreverse new-sorted))
                    (setq new-sorted (nreverse (cons m new-sorted))))
                  (return nil))
                (let ((pm (car prev)))
                  (if (and (not inserted)
                           (%method-more-specific-p m pm args apo))
                    (progn
                      (setq new-sorted (cons m new-sorted))
                      (setq new-sorted (cons pm new-sorted))
                      (setq inserted t))
                    (setq new-sorted (cons pm new-sorted))))
                (setq prev (cdr prev)))
              (setq sorted new-sorted)))
          (setq cur (cdr cur))))
      sorted)))

;;; ============================================================
;;; Standard method combination dispatch
;;; ============================================================

(defun %gf-dispatch-standard (gf args applicable)
  "Standard method combination: :around > :before + primary + :after."
  ;; FAST PATH: one applicable PRIMARY method, no aux methods, no system
  ;; default-primary to splice.  Skips the run-primary closure alloc +
  ;; multiple-value-list of the general path; *%next-methods*=NIL so
  ;; CALL-NEXT-METHOD errors correctly.  This is every single-method GF -- the
  ;; pagetree/cabinet device layer.  Gated OFF when the GF has a default primary
  ;; (then a lone user primary still needs the synthetic tail, CLHS 7.6.6.2).
  (when (and (consp applicable)
             (null (cdr applicable))
             (null (%method-qualifier (car applicable)))
             (not (%has-default-primary-p (%gf-name gf))))
    (let ((m (car applicable))
          (saved-gf *%current-gf*)
          (saved-nm *%next-methods*)
          (saved-args *%current-gf-args*))
      (setq *%current-gf* gf)
      (setq *%next-methods* nil)
      (setq *%current-gf-args* args)
      (return-from %gf-dispatch-standard
        (multiple-value-prog1 (apply (%method-fn m) args)
          (setq *%current-gf* saved-gf)
          (setq *%next-methods* saved-nm)
          (setq *%current-gf-args* saved-args)))))
  ;; Record the GF being dispatched so CALL-NEXT-METHOD can recompute the
  ;; applicable-method set on replacement args (CLHS 7.6.6.2).  Save/restore
  ;; for nested GF calls from within method bodies.
  ;; ... and put the caller's back on return: a method body's nested GF call
  ;; left *%CURRENT-GF* naming THAT GF, and a later checked CALL-NEXT-METHOD
  ;; compared its arguments against the wrong function's methods.
  (let ((%outer-gf *%current-gf*))
  (setq *%current-gf* gf)
  (multiple-value-prog1
  (let ((around-methods nil)
        (before-methods nil)
        (primary-methods nil)
        (after-methods nil))
    ;; Partition by qualifier
    (let ((cur applicable))
      (loop
        (when (null cur) (return nil))
        (let ((m (car cur)))
          (let ((q (%method-qualifier m)))
            (cond
              ((eq q :around)
               (setq around-methods (cons m around-methods)))
              ((eq q :before)
               (setq before-methods (cons m before-methods)))
              ((eq q :after)
               (setq after-methods (cons m after-methods)))
              ;; nil or primary
              (t
               (setq primary-methods (cons m primary-methods))))))
        (setq cur (cdr cur))))
    (setq around-methods  (nreverse around-methods))
    (setq before-methods  (nreverse before-methods))
    (setq primary-methods (nreverse primary-methods))
    ;; AFTER-METHODS stays as the consing left it: least specific first, the order they run in
    ;; (CLHS 7.6.6.2).
    ;;
    ;; CLHS standard method combination: the system-supplied primary
    ;; runs even when the user has only added :before / :after / :around
    ;; methods.  When no user primary is applicable, look up the GF's
    ;; default-primary symbol and synthesize a method record that calls
    ;; it with the runtime args.  This is what makes
    ;; shared-initialize.7.x / 8.x pass — defmethod shared-initialize
    ;; :before runs alongside the standard primary, not instead of it.
    (let ((gf-name (%gf-name gf)))
      ;; Hardwired fallbacks for the standard CLOS GFs.  When the GF
      ;; has only auxiliary methods (:before / :after / :around) the
      ;; CLHS-mandated system primary still runs — we synthesize a
      ;; fake primary that delegates to a bypass helper
      ;; (%shared-initialize-via-args et al., above).
      ;;
      ;; Closure representation: use the is-eql-p heap-cell pattern
      ;; (%make-closure + top-level helper + %get-cenv) because the
      ;; naïve (lambda ...) capture pattern breaks when the closure
      ;; is let-bound + funcalled via a method record — see
      ;; CLAUDE.md Known Bug "Closure-mutation: let-bound + funcall
      ;; fails" and feedback_closure_mutation_let_bound.  Without
      ;; this dodge the synthetic primary's captured gf-name / args
      ;; were stale by the time run-primary did (apply method-fn
      ;; args), and the fallback silently no-op'd — sweeps came
      ;; back exactly == baseline.
      (cond
        ((null primary-methods)
         (cond
           ((%has-default-primary-p gf-name)
            (let ((synthetic
                   (%make-closure #'%synthetic-primary-closure-fn
                                  (cons gf-name (cons args nil)))))
              (setq primary-methods
                    (list (%make-method nil '(t) synthetic)))))
           (t (error "no applicable primary method"))))
        ;; User primaries exist AND the GF has a system-supplied
        ;; default primary: append a synthetic tail method so
        ;; CALL-NEXT-METHOD from the least-specific user primary
        ;; reaches the standard behavior (CLHS 7.6.6.2 — the
        ;; system primary on standard-object is always least
        ;; specific; change-class.6.x relies on this).
        ((%has-default-primary-p gf-name)
         (let ((synthetic
                (%make-closure #'%synthetic-primary-closure-fn
                               (cons gf-name (cons args nil)))))
           (setq primary-methods
                 (append primary-methods
                         (list (%make-method nil '(t) synthetic))))))))
    ;; Build the effective method chain
    (let ((run-primary
           ;; Accept &rest: the :around chain wraps run-primary in a
           ;; primary-sentinel and call-next-method does (apply (method-fn
           ;; sentinel) actual-args).  Those arguments are the ones the
           ;; :before, primary and :after methods get (CLHS 7.6.6.1): an
           ;; :around's (call-next-method c (unwrap item)) -- Lem's
           ;; multi-column-list -- passed the primary the wrapped item.
           ;; Called with none ((funcall run-primary), no :around), the
           ;; dispatch-time ones.
           (lambda (&rest %rp-actual)
            (let ((args (if %rp-actual %rp-actual args)))
             ;; Run before methods
             (let ((cur before-methods))
               (loop
                 (when (null cur) (return nil))
                 (apply (%method-fn (car cur)) args)
                 (setq cur (cdr cur))))
             ;; Run primary methods with call-next-method chain.
             ;; Use setq+save/restore so the binding is visible to method
             ;; bodies in other functions; bare-metal LET on a defvar
             ;; doesn't create dynamic scope by default.
             ;; Save primary chain's MV via multiple-value-list so :after
             ;; can run between the primary call and the value return
             ;; without collapsing MV to a single value.
             (let ((result-list
                    (let ((saved-nm *%next-methods*)
                          (saved-args *%current-gf-args*))
                      (setq *%next-methods* (cdr primary-methods))
                      (setq *%current-gf-args* args)
                      (setq *%current-gf* gf)
                      (let ((rl (multiple-value-list
                                 (apply (%method-fn (car primary-methods)) args))))
                        (setq *%next-methods* saved-nm)
                        (setq *%current-gf-args* saved-args)
                        rl))))
               ;; It was NREVERSEd here, so they ran most specific first -- and an :AROUND that
               ;; called its next method twice found one of them the second time.
               (let ((cur after-methods))
                 (loop
                   (when (null cur) (return nil))
                   (apply (%method-fn (car cur)) args)
                   (setq cur (cdr cur))))
               (values-list result-list))))))
      (if around-methods
        ;; Run around methods wrapping the primary chain.  Modus's LET
        ;; on a defvar doesn't create dynamic scope, so we have to use
        ;; setq+save/restore around the call — same pattern as the
        ;; primary chain above.  Without this, call-next-method inside
        ;; an :around method reads the GLOBAL *%next-methods* (still
        ;; whatever the OUTER dispatch left it at) and gets the wrong
        ;; chain.
        (let ((primary-sentinel (%make-method nil nil run-primary)))
          (let ((next-chain
                 (let ((rev-around (cdr around-methods)))
                   ;; Append primary-sentinel after the remaining arounds.
                   (let ((result nil) (cur rev-around))
                     (loop
                       (when (null cur)
                         (setq result (cons primary-sentinel result))
                         (return nil))
                       (setq result (cons (car cur) result))
                       (setq cur (cdr cur)))
                     (nreverse result)))))
            (let ((saved-nm   *%next-methods*)
                  (saved-args *%current-gf-args*))
              (setq *%next-methods*    next-chain)
              (setq *%current-gf-args* args)
              (setq *%current-gf* gf)
              (multiple-value-prog1
                  (apply (%method-fn (car around-methods)) args)
                (setq *%next-methods*    saved-nm)
                (setq *%current-gf-args* saved-args)))))
        ;; No around: just run primary + before/after
        (funcall run-primary))))
    (setq *%current-gf* %outer-gf))))

;;; ============================================================
;;; Custom method combination dispatch (short form)
;;; ============================================================

(defun %gf-fold-combination (operator methods args)
  "(OPERATOR (call-method M1) (call-method M2) ...) over METHODS, each on ARGS: AND and OR stop
   where the operator does."
  (cond
    ((eq operator 'and)
     ;; Short-circuit on NIL; value is last non-NIL or NIL.
     (let ((acc t) (cur methods))
       (loop
         (when (null cur) (return acc))
         ;; the last form of an AND, OR or PROGN gives all its values
         (when (null (cdr cur)) (return (apply (%method-fn (car cur)) args)))
         (setq acc (apply (%method-fn (car cur)) args))
         (when (null acc) (return nil))
         (setq cur (cdr cur)))))
    ((eq operator 'or)
     ;; Short-circuit on truthy; value is first non-NIL or NIL.
     (let ((acc nil) (cur methods))
       (loop
         (when (null cur) (return acc))
         (when (null (cdr cur)) (return (apply (%method-fn (car cur)) args)))
         (setq acc (apply (%method-fn (car cur)) args))
         (when acc (return acc))
         (setq cur (cdr cur)))))
    ((eq operator 'progn)
     ;; Run all, return last; matches (progn ...) semantics.
     (let ((acc nil) (cur methods))
       (loop
         (when (null cur) (return acc))
         (when (null (cdr cur)) (return (apply (%method-fn (car cur)) args)))
         (setq acc (apply (%method-fn (car cur)) args))
         (setq cur (cdr cur)))))
    ((eq operator 'list)
     (let ((acc nil) (cur methods))
       (loop
         (when (null cur) (return (nreverse acc)))
         (setq acc (cons (apply (%method-fn (car cur)) args) acc))
         (setq cur (cdr cur)))))
    ((eq operator '+)
     (let ((acc 0) (cur methods))
       (loop
         (when (null cur) (return acc))
         (setq acc (+ acc (apply (%method-fn (car cur)) args)))
         (setq cur (cdr cur)))))
    ((eq operator '*)
     (let ((acc 1) (cur methods))
       (loop
         (when (null cur) (return acc))
         (setq acc (* acc (apply (%method-fn (car cur)) args)))
         (setq cur (cdr cur)))))
    ((eq operator 'max)
     (let ((acc (apply (%method-fn (car methods)) args))
           (cur (cdr methods)))
       (loop
         (when (null cur) (return acc))
         (let ((v (apply (%method-fn (car cur)) args)))
           (when (> v acc) (setq acc v)))
         (setq cur (cdr cur)))))
    ((eq operator 'min)
     (let ((acc (apply (%method-fn (car methods)) args))
           (cur (cdr methods)))
       (loop
         (when (null cur) (return acc))
         (let ((v (apply (%method-fn (car cur)) args)))
           (when (< v acc) (setq acc v)))
         (setq cur (cdr cur)))))
    ((eq operator 'append)
     (let ((acc nil) (cur methods))
       (loop
         (when (null cur) (return acc))
         (setq acc (append acc (apply (%method-fn (car cur)) args)))
         (setq cur (cdr cur)))))
    ((eq operator 'nconc)
     (let ((acc nil) (cur methods))
       (loop
         (when (null cur) (return acc))
         (setq acc (nconc acc (apply (%method-fn (car cur)) args)))
         (setq cur (cdr cur)))))
    (t
     ;; Unknown operator -- fall back to collect-then-apply.
     (let ((results nil) (cur methods))
       (loop
         (when (null cur) (return nil))
         (setq results (cons (apply (%method-fn (car cur)) args) results))
         (setq cur (cdr cur)))
       (apply operator (nreverse results))))))

(defun %gf-dispatch-custom (gf args applicable mc &optional msl)
  "Short-form method combination: collect qualifying methods and apply
   operator.  MSL non-nil = :most-specific-last — primary methods run
   in reverse (least-specific-first) order; :around ordering is
   unaffected (CLHS 7.6.6.4)."
  (let ((comb-name (%mc-name mc))
        (operator (%mc-operator mc))
        (identity-with-one (%mc-identity-with-one mc)))
    ;; Collect :around and comb-name-qualified methods.  Any OTHER
    ;; qualifier (including NIL/unqualified) on an APPLICABLE method is
    ;; invalid for a short-form combination — CLHS 7.6.6.4 requires the
    ;; CALL to signal (dg-mc.append.13: a `nonsense`-qualified method
    ;; only errors for argument classes where it's applicable; calls
    ;; that don't reach it return normally).
    (let ((around-methods nil)
          (primary-methods nil)
          (invalid-methods nil))
      (let ((cur applicable))
        (loop
          (when (null cur) (return nil))
          (let ((m (car cur)))
            (let ((q (%method-qualifier m)))
              (cond
                ((eq q :around)
                 (setq around-methods (cons m around-methods)))
                ((or (eq q comb-name)
                     (and (symbolp q) (symbolp comb-name)
                          (string= (symbol-name q) (symbol-name comb-name))))
                 ;; Symbol-name comparison covers the case where two
                 ;; non-keyword symbols carry the same name but aren't
                 ;; EQ (see %find-mc docstring for the cl-eval
                 ;; intern-table caveat).
                 (setq primary-methods (cons m primary-methods)))
                (t
                 (setq invalid-methods (cons m invalid-methods))))))
          (setq cur (cdr cur))))
      (when invalid-methods
        (error "invalid method qualifier for method combination"))
      (setq around-methods  (nreverse around-methods))
      (setq primary-methods (nreverse primary-methods))
      ;; :most-specific-last — reverse the primary order (collected
      ;; most-specific-first above).  Arounds keep their order.
      (when msl
        (setq primary-methods (reverse primary-methods)))
      (when (null primary-methods)
        (error "no applicable method for combination"))
      ;; Compute the combined result.
      ;; &rest in the lambda list because call-next-method in an :around
      ;; method does `(apply (%method-fn sentinel) actual-args)` —
      ;; passing the GF's runtime args — and the standard run-primary
      ;; (line ~1326) takes &rest for the same reason.  Without &rest
      ;; here, calling combined-thunk with the GF args triggered an
      ;; arity mismatch that surfaced as SIGSEGV inside the heap on
      ;; defgeneric-method-combination.and.{4,5,6,7,8} — the
      ;; user-pointed-out crashes.  The body ignores the runtime args
      ;; and uses the captured `args` list (closed over the outer let),
      ;; matching standard-method semantics for AROUND→primary chains.
      ;; combined-thunk: invoke applicable primary methods one at a time
      ;; and short-circuit per the combination operator's semantics.
      ;;
      ;; Why inline per-method evaluation instead of collect-then-fold?
      ;; CLHS 7.6.6.4 mandates the effective method behave as
      ;;   (OP (call-method m1) (call-method m2) ...)
      ;; which for AND / OR is short-circuiting — methods AFTER the
      ;; first NIL (for AND) or first non-NIL (for OR) MUST NOT run.
      ;; Tests defgeneric-method-combination.and.1 expect *x* = (3 4)
      ;; for input 1 (only integer + rational push, AND sees NIL from
      ;; rational and stops); the prior collect-then-fold incorrectly
      ;; pushed 1 2 3 4 because all four methods ran.
      ;;
      ;; The previous lambda took &rest so call-next-method's
      ;; `(apply sentinel actual-args)` wouldn't arity-mismatch.  We
      ;; keep that shape — the body still ignores the runtime args and
      ;; uses the captured `args` list from the outer let, matching
      ;; standard-method semantics for AROUND->primary chains.
      (let ((combined-thunk
             (lambda (&rest %ignored-actual-args)
               (declare (ignore %ignored-actual-args))
               ;; identity-with-one + single method: pass MV through.
               (if (and identity-with-one (null (cdr primary-methods)))
                 (apply (%method-fn (car primary-methods)) args)
                 ;; Multi-method: per-operator inline fold with the
                 ;; short-circuit semantics the operator demands.
                 (%gf-fold-combination operator primary-methods args)))))
        (if around-methods
          ;; Around wraps combined.  Modus's LET on a defvar doesn't create
          ;; dynamic scope, so we have to use setq+save/restore around the
          ;; call — same pattern as the standard run-primary path above.
          ;; Without this, call-next-method inside an :around method reads
          ;; the GLOBAL *%next-methods* (whatever the OUTER dispatch left
          ;; it at) and gets the wrong chain — corrupting tests like
          ;; AND.6 with two layered around methods.
          (let ((primary-sentinel (%make-method nil nil combined-thunk)))
            (let ((next-chain
                   (let ((result nil)
                         (cur (cdr around-methods)))
                     (loop
                       (when (null cur)
                         (setq result (cons primary-sentinel result))
                         (return nil))
                       (setq result (cons (car cur) result))
                       (setq cur (cdr cur)))
                     (nreverse result))))
              (let ((saved-nm   *%next-methods*)
                    (saved-args *%current-gf-args*))
                (setq *%next-methods*    next-chain)
                (setq *%current-gf-args* args)
                (multiple-value-prog1
                    (apply (%method-fn (car around-methods)) args)
                  (setq *%next-methods*    saved-nm)
                  (setq *%current-gf-args* saved-args)))))
          ;; No around
          (funcall combined-thunk))))))

;;; ============================================================
;;; Main dispatch entry point
;;; ============================================================

(defun %gf-check-keys (gf args applicable)
  "CLHS 7.6.5: when the GF's lambda-list mentions &KEY (and not
   &ALLOW-OTHER-KEYS), each keyword argument must be accepted by the GF
   or by some applicable method.  :ALLOW-OTHER-KEYS <true> at the call
   site disables the check.  Methods with &ALLOW-OTHER-KEYS, &REST
   without &KEY, or unknown lambda-lists (no meta) make the call
   lenient.  Signals PROGRAM-ERROR on an invalid keyword
   (defgeneric.error.20/21)."
  (let ((ll (%gf-lambda-list gf)))
    (when ll
      (let ((shape (%gf-ll-shape gf ll)))
        (when (and (nth 3 shape) (not (nth 4 shape)))
          ;; Skip required + optional args to reach the keyword portion.
          (let ((skip (+ (nth 0 shape) (nth 1 shape)))
                (kp args))
            (let ((i 0))
              (loop
                (when (or (null kp) (>= i skip)) (return nil))
                (setq kp (cdr kp))
                (setq i (+ i 1))))
            (when kp
              ;; CLHS 3.5.1.6: the keyword portion must be a proper
              ;; even-length plist — an odd trailing keyword (e.g.
              ;; (gf 1 :y) with no value) is a program-error
              ;; (defmethod.error.15).
              (let ((klen 0) (kc kp))
                (loop
                  (when (null kc) (return nil))
                  (setq klen (+ klen 1))
                  (setq kc (cdr kc)))
                (when (not (= 0 (mod klen 2)))
                  (%signal-program-error)))
              ;; Call-site :allow-other-keys — leftmost occurrence wins.
              (let ((aok-seen nil) (aok-val nil))
                (let ((cur kp))
                  (loop
                    (when (or (null cur) (null (cdr cur))) (return nil))
                    (let ((k (car cur)))
                      (when (and (not aok-seen) (symbolp k)
                                 (string= (symbol-name k)
                                          "ALLOW-OTHER-KEYS"))
                        (setq aok-seen t)
                        (setq aok-val (car (cdr cur)))))
                    (setq cur (cdr (cdr cur)))))
                (unless (and aok-seen aok-val)
                  ;; Valid names = GF keys + applicable methods' keys.
                  (let ((valid (%lambda-list-key-names ll))
                        (lenient nil))
                    (let ((mcur applicable))
                      (loop
                        (when (null mcur) (return nil))
                        (let ((meta (%gf-method-meta-for gf (car mcur))))
                          (cond
                            ((null meta) (setq lenient t))
                            ((nth 2 meta) (setq lenient t))
                            ((and (nth 1 meta) (not (nth 0 meta)))
                             (setq lenient t))
                            (t
                             (let ((c (nth 3 meta)))
                               (loop
                                 (when (null c) (return nil))
                                 (setq valid (cons (car c) valid))
                                 (setq c (cdr c)))))))
                        (setq mcur (cdr mcur))))
                    (unless lenient
                      (let ((cur kp))
                        (loop
                          (when (null cur) (return nil))
                          (let ((k (car cur)))
                            (let ((kn (if (symbolp k) (symbol-name k) nil)))
                              (when (null kn) (%signal-program-error))
                              (unless (or (string= kn "ALLOW-OTHER-KEYS")
                                          (%dg-string-member kn valid))
                                (%signal-program-error))))
                          (setq cur (cdr (cdr cur))))))))))))))
    nil))

(defun %derive-gf-ll-from-method (params)
  "Derive an implicit generic-function lambda-list from a method's
   lambda-list PARAMS (CLHS 7.6.4).  Only the SHAPE matters for arity
   checking: keep the required parameter names, and if the method has
   any &optional/&rest/&key, give the GF a compatible variadic tail
   (&optional o1 o2 … for each optional, plus &rest for open-endedness
   when the method has &rest/&key).  Method-only &aux is dropped (it is
   not part of the congruence-relevant lambda list)."
  (let ((required nil)
        (optionals nil)
        (has-rest nil)
        (has-key nil)
        (has-aok nil)
        (mode :required)
        (cur params))
    (loop
      (when (null cur) (return nil))
      (let ((p (car cur)))
        (cond
          ((%lambda-list-keyword-p p "&OPTIONAL") (setq mode :optional))
          ((%lambda-list-keyword-p p "&REST")
           (setq mode :rest) (setq has-rest t))
          ((%lambda-list-keyword-p p "&BODY")
           (setq mode :rest) (setq has-rest t))
          ((%lambda-list-keyword-p p "&KEY")
           (setq mode :key) (setq has-key t))
          ((%lambda-list-keyword-p p "&AUX") (setq mode :aux))
          ((%lambda-list-keyword-p p "&ALLOW-OTHER-KEYS") (setq has-aok t))
          (t
           (cond
             ((eq mode :required)
              (setq required (cons (if (consp p) (car p) p) required)))
             ((eq mode :optional)
              (setq optionals (cons (if (consp p) (car p) p) optionals)))))))
      (setq cur (cdr cur)))
    (let ((ll (nreverse required)))
      (when optionals
        (setq ll (append ll (cons '&optional (nreverse optionals)))))
      ;; CLHS 7.6.4: the GF lambda-list must contain &rest / &key when the
      ;; method does, so the GF is variadic AND so %gf-check-keys (which
      ;; only activates when the GF declares &KEY) runs keyword validation
      ;; against the applicable methods' accepted keys (defmethod.error.14/.15).
      (cond
        (has-key
         (setq ll (append ll (list '&key)))
         (when has-aok (setq ll (append ll (list '&allow-other-keys)))))
        (has-rest
         (setq ll (append ll (list '&rest '%gf-derived-rest)))))
      ll)))

(defvar *%builtin-gf-arity*
  '((add-method 2 2) (remove-method 2 2) (find-method 3 4)
    (allocate-instance 1 nil) (compute-applicable-methods 2 2)
    (function-keywords 1 1) (make-instances-obsolete 1 1)
    (method-qualifiers 1 1) (class-name 1 1) (slot-unbound 3 3)
    ((setf class-name) 2 2))
  "(NAME MIN MAX) of each standard GF %INIT-CLOS-PROTOCOL makes without a
   lambda list (MAX NIL: no upper bound), for %GF-CHECK-ARITY.")

(defun %gf-check-arity (gf args)
  "CLHS 7.6.4: a call to a generic function must supply at least as many
   args as the GF has required parameters, and — unless the GF lambda-
   list has &optional/&rest/&key — exactly that many.  A mismatch is a
   PROGRAM-ERROR (defmethod.error.13/.14/.15: the implicitly-created GF
   from a lone DEFMETHOD enforces its (x) / (x &key) shape).  Skipped
   when the GF has no declared lambda-list (auto-create case, shape
   unknown)."
  (let ((ll (%gf-lambda-list gf)))
    (when (null ll)
      ;; a standard GF implemented as a built-in (%INIT-CLOS-PROTOCOL) has
      ;; no declared list, but CLHS fixes its arity (CLASS-NAME.ERROR.1,
      ;; FIND-METHOD.ERROR.1 ...)
      (let ((e (assoc (%gf-name gf) *%builtin-gf-arity* :test #'equal)))
        (when e
          (let ((n (length args)))
            (when (or (< n (cadr e)) (and (caddr e) (> n (caddr e))))
              (error 'simple-program-error
                     :format-control "invalid number of arguments to generic function ~S: ~D"
                     :format-arguments (list (%gf-name gf) n)))))))
    (when ll
      (let* ((sh (%gf-ll-shape gf ll))
             (req (nth 0 sh))
             ;; variadic = &optional / &rest / &key present (matches the old
             ;; %lambda-list-has-rest-or-key, which also returns T for &optional)
             (variadic (or (> (nth 1 sh) 0) (nth 2 sh) (nth 3 sh)))
             (n (length args)))
        (when (or (< n req) (and (not variadic) (> n req)))
          ;; The message names the gf and the counts.  (It used to be
          ;; written to the console before a message-less PROGRAM-ERROR, so
          ;; a HANDLED arity error still printed.)
          (error 'simple-program-error
                 :format-control "invalid number of arguments to generic function ~S: ~D (it takes ~D)"
                 :format-arguments (list (%gf-name gf) n req)))))))

(defvar *%cnm-free-fns* nil
  "EQ table of method functions whose bodies cannot call CALL-NEXT-METHOD or
   NEXT-METHOD-P (DEFMETHOD's expansion decides, %MARK-CNM-FREE records).")

(defun %mark-cnm-free (fn)
  "Record method function FN as CNM-free; return FN.  Main thread only (a
   worker's table entry would point a shared table into its region)."
  (when (%gf-cache-writable-p)
    (let ((tbl *%cnm-free-fns*))
      (when (null tbl)
        (setq tbl (make-hash-table :test (quote eq)))
        (setq *%cnm-free-fns* tbl))
      (puthash fn tbl t)))
  fn)

(defun %cnm-free-p (fn)
  (let ((tbl *%cnm-free-fns*))
    (and tbl (gethash fn tbl))))

(defun %gf-fin-accessor-plan (info obj)
  "(:DIRECT . FUNCTION) for the DEFCLASS accessor method INFO describes, on the funcallable
   instance OBJ's class, or NIL: its instance slot by index.  An obsolete instance or an unbound
   slot is SLOT-VALUE's."
  (let* ((name (cdr info)) (loc (%slot-locate-scan (%inst-key (%fin-instance obj)) name)))
    (and (fixnump loc)
         (cons :direct
               (if (eq (car info) ':writer)
                   (lambda (v o)
                     (let* ((i (%fin-instance o)) (l (%slot-ref i 3)))
                       (if (and (consp l) (null (cdr l)))
                           (set-slot-value o name v)
                           (progn (setf (svref (%slot-ref i 2) loc) v) v))))
                   (lambda (o)
                     (let* ((i (%fin-instance o)) (l (%slot-ref i 3)))
                       (if (and (consp l) (null (cdr l)))
                           (slot-value o name)
                           (let ((v (svref (%slot-ref i 2) loc)))
                             (if (eq v -999) (slot-value o name) v))))))))))

;;; PLANS FOR WHAT HAS MORE THAN PRIMARIES.  Which methods run, in what order, and which keyword
;;; arguments they accept are as fixed for a cache entry as its one primary is, and were worked
;;; out again at every call: 0.8 us for an :AFTER method, 1.0 for an AND combination, 1.8 for
;;; &KEY.  A plan keeps them: a function of the call's arguments, run as :DIRECT.

(defun %gf-methods-cnm-free-p (methods)
  "True when no method of METHODS can look at the next-method state, which these plans do not set."
  (loop
    (when (null methods) (return t))
    (unless (%cnm-free-p (%method-fn (car methods))) (return nil))
    (setq methods (cdr methods))))

(defun %gf-run-each (methods args)
  (loop
    (when (null methods) (return nil))
    (%gf-call-direct (%method-fn (car methods)) args)
    (setq methods (cdr methods))))

(defun %gf-standard-plan (gf applicable)
  "The function APPLICABLE is under the STANDARD combination, when some of it is :BEFORE or :AFTER
   methods; NIL for what %GF-DISPATCH-STANDARD is to do."
  (let ((before nil) (primary nil) (after nil) (other nil))
    (dolist (m applicable)
      (let ((q (%method-qualifier m)))
        (cond ((null q) (setq primary (cons m primary)))
              ((eq q :before) (setq before (cons m before)))
              ((eq q :after) (setq after (cons m after)))    ; least specific first, as they run
              (t (setq other t)))))
    (setq before (nreverse before))
    (setq primary (nreverse primary))
    (if (or other (null primary)
            (not (%gf-methods-cnm-free-p before)) (not (%gf-methods-cnm-free-p after)))
        nil
        (let ((fn (and (%gf-methods-cnm-free-p (list (car primary))) (%method-fn (car primary)))))
          (lambda (&rest args)
            (%gf-run-each before args)
            (if (null after)
                (if fn (%gf-call-direct fn args) (%gf-run-chain gf args primary))
                (multiple-value-prog1
                    (if fn (%gf-call-direct fn args) (%gf-run-chain gf args primary))
                  (%gf-run-each after args))))))))

(defun %gf-combination-plan (gf applicable)
  "The function APPLICABLE is under GF's short-form combination, or NIL: a long form, an :AROUND
   method, an error to signal."
  (let* ((raw (%gf-combination gf)) (name (if (consp raw) (car raw) raw))
         (msl (and (consp raw) (symbolp (cdr raw))
                   (string= (symbol-name (cdr raw)) "MOST-SPECIFIC-LAST")))
         (mc (%find-mc name)))
    (and mc (not (%mc-long-p mc))
         (dolist (m applicable t)
           (unless (eq (%method-qualifier m) (%mc-name mc)) (return nil)))
         (%gf-methods-cnm-free-p applicable)
         (let ((methods (if msl (reverse applicable) applicable)) (operator (%mc-operator mc)))
           (if (and (%mc-identity-with-one mc) (null (cdr methods)))
               (%method-fn (car methods))
               (lambda (&rest args) (%gf-fold-combination operator methods args)))))))

(defun %gf-accepted-keys (gf ll applicable)
  "The names of the keywords a call of GF for APPLICABLE may use, or :ANY."
  (let ((names (%lambda-list-key-names ll)))
    (dolist (m applicable names)
      (let ((meta (%gf-method-meta-for gf m)))
        (when (or (null meta) (nth 2 meta) (and (nth 1 meta) (not (nth 0 meta))))
          (return :any))
        (dolist (c (nth 3 meta)) (setq names (cons c names)))))))

(defun %gf-keys-known-p (keys known)
  "True when every keyword of the plist KEYS, of even length, is in KNOWN by EQ."
  (loop
    (when (null keys) (return t))
    (let ((k (%ucar keys)) (c known))
      (loop
        (when (null c) (return-from %gf-keys-known-p nil))
        (when (eq (%ucar c) k) (return nil))
        (setq c (%ucdr c))))
    (setq keys (cdr (%ucdr keys)))))

(defun %gf-key-checked-plan (gf applicable args fn)
  "FN, behind the check of the keyword arguments a call like ARGS has (%GF-CHECK-KEYS).  How many
   there are is the entry's; a keyword not known by EQ is that function's to judge.  NIL: an odd
   number of them, its error to signal."
  (let* ((ll (%gf-lambda-list gf)) (shape (%gf-ll-shape gf ll))
         (skip (+ (nth 0 shape) (nth 1 shape))) (n (- (length args) skip)))
    (cond ((<= n 0) fn)
          ((oddp n) nil)
          (t (let ((names (%gf-accepted-keys gf ll applicable)) (known nil))
               (if (eq names :any)
                   fn
                   (progn
                     (dolist (nm names)
                       (let ((k (find-symbol nm "KEYWORD"))) (when k (setq known (cons k known)))))
                     (lambda (&rest args)
                       (unless (%gf-keys-known-p (nthcdr skip args) known)
                         (%gf-check-keys gf args applicable))
                       (%gf-call-direct fn args)))))))))

(defun %gf-make-plan (gf applicable &optional args)
  "The plan of a cache entry for APPLICABLE: %GF-MAKE-PRIMARY-PLAN's, or for a GF with a
   combination, qualified methods or keywords to check, (:DIRECT . FUNCTION) or :GENERAL."
  (let* ((ll (%gf-lambda-list gf))
         (keys (let ((sh (and ll (%gf-ll-shape gf ll)))) (and (nth 3 sh) (not (nth 4 sh)))))
         ;; APPLICABLE is :%NONE for a call no method applies to
         (qualified (and (consp applicable)
                         (dolist (m applicable nil) (when (%method-qualifier m) (return t))))))
    (if (or (not (consp applicable)) (not (consp args)) (%has-default-primary-p (%gf-name gf))
            (not (or keys qualified (%gf-combination gf))))
        (%gf-make-primary-plan gf applicable args)
        (let ((fn (cond ((%gf-combination gf) (%gf-combination-plan gf applicable))
                        (qualified (%gf-standard-plan gf applicable))
                        ((%gf-methods-cnm-free-p (list (car applicable)))
                         (%method-fn (car applicable)))
                        (t (lambda (&rest args) (%gf-run-chain gf args applicable))))))
          (when (and fn keys) (setq fn (%gf-key-checked-plan gf applicable args fn)))
          (if fn (cons :direct fn) :general)))))

(defun %gf-make-primary-plan (gf applicable &optional args)
  "How a cache hit for APPLICABLE runs: %GF-RUN-CHAIN's closure when every method
   is a primary of the STANDARD combination, the GF checks no keywords and has
   no system default primary -- the call is then the first method with the
   rest as its CALL-NEXT-METHOD chain -- else :GENERAL.  All of that is fixed
   for a cache entry: the entry dies with the method list, the combination or
   a class change.

   When the one applicable method is a DEFCLASS reader or writer and the
   instance's slot is an instance slot, the plan is (:SLOT-READ INDEX .
   METHODS) or (:SLOT-WRITE INDEX . METHODS): the entry is keyed by the
   instance's class, whose slot layout cannot change without the epoch bump
   that empties every cache.  (An accessor call went through the chain, three
   special writes, APPLY and SLOT-VALUE's own lookup: 1.1 us.)"
  (cond
    ((or (not (consp applicable)) (%gf-combination gf)) :general)
    ((%has-default-primary-p (%gf-name gf)) :general)
    ((let ((ll (%gf-lambda-list gf)))
       (and ll (nth 3 (%gf-ll-shape gf ll))))
     :general)
    ((let ((m applicable) (q nil))
       (loop (when (null m) (return q))
         (when (%method-qualifier (car m)) (setq q t) (return q))
         (setq m (cdr m))))
     :general)
    ((and (null (cdr applicable)) (consp args)
          (let ((info (%accessor-method-info (car applicable))))
            (and info
                 (let* ((writer (eq (car info) ':writer))
                        (obj (if writer (and (consp (cdr args)) (car (cdr args))) (car args))))
                   (and (%clos-instance-p obj)
                        (if writer (and (consp (cdr args)) (null (cdr (cdr args))))
                            (null (cdr args)))
                        (let ((loc (%slot-locate-scan (%inst-key obj) (cdr info))))
                          (and (fixnump loc)
                               (cons (if writer :slot-write :slot-read)
                                     (cons loc applicable))))))))))
    ((and (null (cdr applicable)) (consp args)
          (let ((info (%accessor-method-info (car applicable))))
            (and info
                 (let* ((writer (eq (car info) ':writer))
                        (obj (if writer (and (consp (cdr args)) (car (cdr args))) (car args))))
                   (and (%fin-p obj)
                        (if writer (null (cdr (cdr args))) (null (cdr args)))
                        (%gf-fin-accessor-plan info obj)))))))
    ;; The first method cannot reach the next-method state: call it, with
    ;; none of %GF-RUN-CHAIN's three special saves and restores.
    ((%cnm-free-p (%method-fn (car applicable)))
     (cons :direct (%method-fn (car applicable))))
    (t (cons :direct (lambda (&rest args) (%gf-run-chain gf args applicable))))))

(defun %gf-run-chain (gf args methods)
  "Run METHODS (all primary) as an effective method: the first, with the rest
   as its CALL-NEXT-METHOD chain -- what %GF-DISPATCH-STANDARD's general path
   does for primaries alone, without its closure, partition and value list."
  (let ((saved-gf *%current-gf*)
        (saved-nm *%next-methods*)
        (saved-args *%current-gf-args*))
    (setq *%current-gf* gf)
    (setq *%next-methods* (cdr methods))
    (setq *%current-gf-args* args)
    (multiple-value-prog1
        ;; One or two arguments by FUNCALL: APPLY's spread was an eighth of a
        ;; generic call.
        (let ((fn (%method-fn (car methods))))
          (cond ((and (consp args) (null (cdr args))) (funcall fn (car args)))
                ((and (consp args) (consp (cdr args)) (null (cdr (cdr args))))
                 (funcall fn (car args) (car (cdr args))))
                (t (apply fn args))))
      (setq *%current-gf* saved-gf)
      (setq *%next-methods* saved-nm)
      (setq *%current-gf-args* saved-args))))

;;; THE DISPATCH FRONT.  %FIND-GF and %GF-CACHE-ENTRY answer every call, but
;;; as chains of small calls (the epoch, ARRAY-LENGTH, NTHCDR, %GF-ARG-KEY,
;;; LENGTH, a generic AREF on the symbol): 25 + 58 ns of a 164 ns generic call.
;;; These two read the same structures with direct slot loads for the common
;;; shapes -- a native symbol name already in the direct-mapped front, one
;;; specialised position, the first argument -- and answer NIL for anything
;;; else, which then takes the general readers unchanged.
(defun %gf-dm-get (name)
  "NAME's GF from the direct-mapped front (*%GF-DM*), or NIL."
  (let ((dm *%gf-dm*))
    (when (%prim-simple-vector-p dm)
      (let ((st (obj-subtag name)))              ; 0 for NIL, T, a list, ...
        (when (or (eq st #x50) (eq st #x53))
          (let ((h (%slot-ref name 0)))
            (when (fixnump h)
              (let ((e (svref dm (logand (the fixnum h) 255))))
                (and (consp e) (eq (%ucar e) name) (%ucdr e))))))))))

(defun %gf-pos-key (x specs)
  "The cache key of argument X at a position whose EQL specialisers are SPECS
   (see %GF-CACHE-KEYS): the matching specialiser, else X's class key."
  (let ((sp specs))
    (loop
      (when (null sp)
        (return
          (if (and (eq (obj-subtag x) #x32)
                   (>= (%prim-array-length x) 4)
                   (eq (%slot-ref x 0) '%clos-instance))
              (%slot-ref x 1)
              (%gf-arg-key x))))
      ;; SPECS is the cache's own list of (EQL value) specialisers
      (when (eql x (%ucar (%ucdr (%ucar sp)))) (return (%ucar sp)))
      (setq sp (%ucdr sp)))))

(defun %gf-fast-entry (gf args)
  "The cache entry for ARGS when GF's cache has one or two specialised
   positions and ARGS matches an entry; else NIL (%GF-CACHE-ENTRY decides).
   GF has at least ten slots (the caller checks).  The cache cell and its
   entries are this file's own conses -- (EPOCH POSITIONS . ENTRIES), entry
   (KEYS NARGS APPLICABLE . PLAN) -- so they are read unchecked."
  (let ((c (%slot-ref gf 9)) (ep *gf-cache-epoch*))
    (and (consp c)
         (eq (%ucar c) (if (fixnump ep) ep 0))
         (consp args)
         (let ((pos (%ucar (%ucdr c))))
           (and (consp pos)
                (let* ((more (%ucdr pos))
                       (p1 (%ucar pos))
                       (i1 (%ucar p1))
                       (a1 (if (eq i1 0) args (nthcdr i1 args)))
                       (k1 (and (consp a1) (%gf-pos-key (%ucar a1) (%ucdr p1))))
                       (p2 (and (consp more) (null (%ucdr more)) (%ucar more)))
                       (a2 (and p2 (nthcdr (%ucar p2) args)))
                       (k2 (and p2 (consp a2) (%gf-pos-key (%ucar a2) (%ucdr p2))))
                       (r (%ucdr args))
                       (n (cond ((null r) 1) ((null (cdr r)) 2) (t (length args))))
                       (e (%ucdr (%ucdr c))))
                  (and k1 (or (null more) k2)
                       (loop
                         (when (null e) (return nil))
                         (let* ((x (%ucar e)) (ks (%ucar x)))
                           (when (and (eq (%ucar ks) k1) (eq (%ucar (%ucdr x)) n)
                                      (or (null more) (eq (%ucar (%ucdr ks)) k2)))
                             (return x)))
                         (setq e (%ucdr e))))))))))

(defun %gf-call-direct (fn args)
  "A :DIRECT plan: FN on ARGS (a non-empty list).  Returned in tail position,
   so every value FN returns is the generic function's."
  (let ((r (%ucdr args)))
    (cond ((null r) (funcall fn (%ucar args)))
          ((null (cdr r)) (funcall fn (%ucar args) (%ucar r)))
          ;; three, as stage's draw GFs (backend, thing, frame): APPLY spreads a list each call
          ((null (cddr r)) (funcall fn (%ucar args) (%ucar r) (%ucar (%ucdr r))))
          (t (apply fn args)))))

(defun %gf-slot-read (plan args)
  "A (:SLOT-READ INDEX . METHODS) plan on ARGS: the slot's value, or the symbol
   %GF-MISS for another arity, an obsolete instance or an unbound slot (the
   general path then updates or signals)."
  (if (%ucdr args)
      '%gf-miss
      (let* ((obj (%ucar args)) (l (%slot-ref obj 3)))
        (if (and (consp l) (null (cdr l)))
            '%gf-miss
            (let ((v (svref (%slot-ref obj 2) (%ucar (%ucdr plan)))))
              (if (eq v -999) '%gf-miss v))))))

(defun %gf-ic-empty-p (gf)
  "GF's inline cache is to be filled: there is none, or it is of an epoch gone by.  That one
   answers no call again, and stayed for good: after the next DEFMETHOD of anything, every GF
   called before it went through its cache's entries."
  (let ((ic (%slot-ref gf 10)))
    (or (null ic)
        (and (%prim-simple-vector-p ic)
             (not (eq (%slot-ref ic 3) (let ((ep *gf-cache-epoch*)) (if (fixnump ep) ep 0))))))))

(defun %gf-ic-fill (gf entry plan args)
  "Make ENTRY's PLAN GF's inline cache, when GF's cache has one specialised
   position and it is the first: #(KEY NARGS PLAN EPOCH EQL-SPECS), one
   object stored by one write so a reader on another thread sees all of it
   or none.  :%NO-IC instead when GF's cache does not have that shape."
  (when (%gf-cache-writable-p)
    (let* ((c (%slot-ref gf 9)) (pos (%ucar (%ucdr c))))
      (if (not (and (consp pos) (null (%ucdr pos)) (eq (%ucar (%ucar pos)) 0)))
        ;; not eligible: say so, until the cache is cleared, so the front
        ;; stops asking on every call
        (aset gf 10 :%no-ic)
        (let ((ic (make-array 5)) (ep *gf-cache-epoch*))
          (setf (svref ic 0) (%ucar (%ucar entry)))
          (setf (svref ic 1) (%ucar (%ucdr entry)))
          (setf (svref ic 2) plan)
          (setf (svref ic 3) (if (fixnump ep) ep 0))
          (setf (svref ic 4) (%ucdr (%ucar pos)))
          (aset gf 10 ic))))))

(defun %gf-dispatch (name args &optional gf0)
  "Dispatch generic function NAME with ARGS.  The front: the GF's one-entry
   inline cache (slot 10, its last :DIRECT or :SLOT-READ call), then the
   dispatch cache's own entries; everything else -- a miss, another plan, an
   error -- is %GF-DISPATCH-GENERAL's.  Kept small and flat: the dispatcher's
   cost was the chain of dependent loads through the cache's conses, each
   through a frame slot, and the whole dispatcher in one function made every
   call pay its prologue."
  (let ((gf (or gf0 (%gf-dm-get name))))
    (when (and gf (consp args) (>= (%prim-array-length gf) 11))
      (let ((ic (%slot-ref gf 10)))
        (when (%prim-simple-vector-p ic)
          (let* ((x (%ucar args))
                 (specs (%slot-ref ic 4))
                 (k (if (and (null specs) (eq (obj-subtag x) #x32)
                             (>= (%prim-array-length x) 4)
                             (eq (%slot-ref x 0) '%clos-instance))
                        (%slot-ref x 1)
                        (%gf-pos-key x specs)))
                 (r (%ucdr args))
                 (ep *gf-cache-epoch*))
            (when (and (eq k (%slot-ref ic 0))
                       (eq (%slot-ref ic 1) (cond ((null r) 1) ((null (cdr r)) 2) (t (length args))))
                       (eq (%slot-ref ic 3) (if (fixnump ep) ep 0)))
              (let ((plan (%slot-ref ic 2)))
                (if (eq (%ucar plan) :direct)
                    (return-from %gf-dispatch (%gf-call-direct (%ucdr plan) args))
                    (let ((v (%gf-slot-read plan args)))
                      (unless (eq v '%gf-miss) (return-from %gf-dispatch v)))))))))
      (let ((entry (%gf-fast-entry gf args)))
        (when entry
          (let ((plan (%ucdr (%ucdr (%ucdr entry)))))
            (when (and (consp plan)
                       (or (eq (%ucar plan) :direct) (eq (%ucar plan) :slot-read)))
              ;; Filled ONCE (until the cache is cleared): refilled on every
              ;; miss, a GF that alternates between keys -- EQL-FIB's 0, 1 and
              ;; fixnum -- allocated a fresh vector per call.
              (when (%gf-ic-empty-p gf)
                (%gf-ic-fill gf entry plan args))
              (if (eq (%ucar plan) :direct)
                  (return-from %gf-dispatch (%gf-call-direct (%ucdr plan) args))
                  (let ((v (%gf-slot-read plan args)))
                    (unless (eq v '%gf-miss) (return-from %gf-dispatch v)))))))))
    (%gf-dispatch-general name args gf0)))

(defun %gf-ic-key (gf ic x)
  "The inline-cache key of first argument X (see %GF-DISPATCH)."
  (let ((specs (%slot-ref ic 4)))
    (if (and (null specs) (eq (obj-subtag x) #x32)
             (>= (%prim-array-length x) 4)
             (eq (%slot-ref x 0) '%clos-instance))
        (%slot-ref x 1)
        ;; A FUNCALLABLE INSTANCE, as %GF-FIN-KEY keys it, without the five calls to there and its
        ;; class asked thrice what it is: every slot read of a TI flavor instance comes here.
        (if (and (null specs) (eql (%lowtag x) 9) (eql (obj-subtag x) #x52)
                 *%fin-code* (eq (%prim-aref x 0) *%fin-code*))
            (let ((c (%slot-ref (%ucdr (%ucar (%prim-aref x 1))) 1)))
              (if (and (%prim-simple-vector-p c) (>= (%prim-array-length c) 5) (consp (%slot-ref c 4)))
                  (%slot-ref c 4)
                  (%gf-pos-key x specs)))
            (%gf-pos-key x specs)))))

;;; SPREAD ENTRY POINTS.  A generic function of one or two required
;;; parameters gets a fixed-arity stub (%GF-INSTALL-STUB) that calls these with
;;; its arguments in registers: an inline-cache hit then conses nothing.
;;; Anything else builds the list and takes %GF-DISPATCH.
(defun %gf-dispatch-1 (name a)
  (%gf-dispatch-1g (%gf-dm-get name) name a))

(defun %gf-dispatch-1g (gf name a)
  "%GF-DISPATCH-1 with NAME's GF object GF already in hand (a stub carries it:
   one GF object per name for the life of the image), or NIL."
  (progn
    (when (and gf (>= (%prim-array-length gf) 11))
      (let ((ic (%slot-ref gf 10)))
        (when (%prim-simple-vector-p ic)
          (let ((ep *gf-cache-epoch*))
            (when (and (eq (%slot-ref ic 1) 1)
                       (eq (%slot-ref ic 3) (if (fixnump ep) ep 0))
                       (eq (%gf-ic-key gf ic a) (%slot-ref ic 0)))
              (let ((plan (%slot-ref ic 2)))
                (if (eq (%ucar plan) :direct)
                    (return-from %gf-dispatch-1g (funcall (%ucdr plan) a))
                    (when (eq (%ucar plan) :slot-read)
                      (let ((l (%slot-ref a 3)))
                        (unless (and (consp l) (null (cdr l)))
                          (let ((v (svref (%slot-ref a 2) (%ucar (%ucdr plan)))))
                            (unless (eq v -999)
                              (return-from %gf-dispatch-1g v))))))))))))
      ;; inline-cache miss: the cache entries, still without a list
      (let ((entry (%gf-fast-entry-1 gf a)))
        (when entry
          (let ((plan (%ucdr (%ucdr (%ucdr entry)))))
            (when (and (consp plan)
                       (or (eq (%ucar plan) :direct) (eq (%ucar plan) :slot-read))
                       (%gf-ic-empty-p gf))
              (%gf-ic-fill gf entry plan nil))
            (when (and (consp plan) (eq (%ucar plan) :direct))
              (return-from %gf-dispatch-1g (funcall (%ucdr plan) a)))
            ;; a reader of the class this entry is for, as the inline cache's
            ;; hit above: the IC holds the first class only, so a reader of a
            ;; slot several subclasses share (a component's ENABLED) consed a
            ;; list and went through %GF-DISPATCH's IC and entries again
            (when (and (consp plan) (eq (%ucar plan) :slot-read))
              (let ((l (%slot-ref a 3)))
                (unless (and (consp l) (null (cdr l)))
                  (let ((v (svref (%slot-ref a 2) (%ucar (%ucdr plan)))))
                    (unless (eq v -999)
                      (return-from %gf-dispatch-1g v))))))))))
    (%gf-dispatch name (list a) gf)))

(defun %gf-fast-entry-1 (gf a)
  "%GF-FAST-ENTRY for the one argument A, consing no list."
  (let ((c (%slot-ref gf 9)) (ep *gf-cache-epoch*))
    (and (consp c)
         (eq (%ucar c) (if (fixnump ep) ep 0))
         (let ((pos (%ucar (%ucdr c))))
           (and (consp pos) (null (%ucdr pos)) (eq (%ucar (%ucar pos)) 0)
                (let ((k (%gf-pos-key a (%ucdr (%ucar pos)))) (e (%ucdr (%ucdr c))))
                  (and k
                       (loop
                         (when (null e) (return nil))
                         (let ((x (%ucar e)))
                           (when (and (eq (%ucar (%ucar x)) k) (eq (%ucar (%ucdr x)) 1))
                             (return x)))
                         (setq e (%ucdr e))))))))))

(defun %gf-dispatch-2 (name a b)
  (%gf-dispatch-2g (%gf-dm-get name) name a b))

(defun %gf-dispatch-2g (gf name a b)
  "%GF-DISPATCH-2 with NAME's GF object GF already in hand, or NIL."
  (progn
    (when (and gf (>= (%prim-array-length gf) 11))
      (let ((ic (%slot-ref gf 10)))
        (when (%prim-simple-vector-p ic)
          (let ((ep *gf-cache-epoch*))
            (when (and (eq (%slot-ref ic 1) 2)
                       (eq (%slot-ref ic 3) (if (fixnump ep) ep 0))
                       (eq (%gf-ic-key gf ic a) (%slot-ref ic 0)))
              (let ((plan (%slot-ref ic 2)))
                (when (eq (%ucar plan) :direct)
                  (return-from %gf-dispatch-2g (funcall (%ucdr plan) a b))))))))
      ;; no inline cache (two specialised positions, say): the cache entries,
      ;; still without a list
      (let ((entry (%gf-fast-entry-2 gf a b)))
        (when entry
          (let ((plan (%ucdr (%ucdr (%ucdr entry)))))
            (when (and (consp plan) (eq (%ucar plan) :direct) (%gf-ic-empty-p gf))
              (%gf-ic-fill gf entry plan nil))
            (when (and (consp plan) (eq (%ucar plan) :direct))
              (return-from %gf-dispatch-2g (funcall (%ucdr plan) a b)))
            ;; a DEFCLASS writer (new-value, instance): the slot, as %GF-DISPATCH-GENERAL's
            ;; :SLOT-WRITE does and %GF-DISPATCH-1G's :SLOT-READ reads -- the inline cache keys
            ;; on the FIRST argument, the new value, so a writer never hits it and every
            ;; (SETF (ACCESSOR obj) v) consed a list and went round %GF-DISPATCH
            (when (and (consp plan) (eq (%ucar plan) :slot-write))
              (let ((l (%slot-ref b 3)))
                (unless (and (consp l) (null (cdr l)))
                  (setf (svref (%slot-ref b 2) (%ucar (%ucdr plan))) a)
                  (return-from %gf-dispatch-2g a))))))))
    (%gf-dispatch name (list a b) gf)))

(defun %gf-fast-entry-2 (gf a b)
  "%GF-FAST-ENTRY for the two arguments A and B, consing no list."
  (let ((c (%slot-ref gf 9)) (ep *gf-cache-epoch*))
    (and (consp c)
         (eq (%ucar c) (if (fixnump ep) ep 0))
         (let ((pos (%ucar (%ucdr c))))
           (and (consp pos)
                (let* ((more (%ucdr pos))
                       (p1 (%ucar pos))
                       (i1 (%ucar p1))
                       (p2 (and (consp more) (null (%ucdr more)) (%ucar more)))
                       (i2 (and p2 (%ucar p2))))
                  (and (or (eq i1 0) (eq i1 1))
                       (or (null more) (eq i2 1))
                       (let ((k1 (%gf-pos-key (if (eq i1 0) a b) (%ucdr p1)))
                             (k2 (and p2 (%gf-pos-key b (%ucdr p2))))
                             (e (%ucdr (%ucdr c))))
                         (and k1 (or (null more) k2)
                              (loop
                                (when (null e) (return nil))
                                (let* ((x (%ucar e)) (ks (%ucar x)))
                                  (when (and (eq (%ucar ks) k1) (eq (%ucar (%ucdr x)) 2)
                                             (or (null more) (eq (%ucar (%ucdr ks)) k2)))
                                    (return x)))
                                (setq e (%ucdr e))))))))))))

(defun %gf-nargs-error (name n)
  "A fixed-arity stub of generic function NAME was called with N arguments:
   the PROGRAM-ERROR %GF-CHECK-ARITY signals for the &rest stub."
  (let ((gf (%find-gf name)))
    (when gf (%gf-check-arity gf (make-list n)))
    (%signal-program-error)))

(defun %gf-dispatch-general (name args &optional gf0)
  "Dispatch generic function NAME with ARGS.
   The combination slot holds either a bare combination name (symbol)
   or (NAME . :MOST-SPECIFIC-LAST) when the defgeneric supplied the
   ordering option — primaries then run least-specific-first per
   CLHS 7.6.6.4 (the :around chain ordering is NOT affected)."
  ;; GF0: the GF object itself, when the caller holds it (a stub, FUNCALL of
  ;; the object) -- after FMAKUNBOUND the name may name another GF, or none.
  (let ((gf (or gf0 (%gf-dm-get name) (%find-gf name))))
    (when (null gf)
      ;; Name it, like "no applicable method for generic function ~S" below:
      ;; a bare "undefined generic function" is unactionable when a library
      ;; defines dozens of GFs (found while baking the quicklisp client).
      (error "undefined generic function ~S" name))
    ;; CLHS 7.6.4: validate the supplied arg count against the GF's
    ;; required-parameter count BEFORE method selection — too few/many
    ;; required args is a program-error, not a no-applicable-method.
    ;; A cache hit was filled by a call with the same argument count, which
    ;; passed this same arity check (THE DISPATCH CACHE).
    ;; THE PLANNED FAST PATH: a cache hit whose entry has a :CHAIN plan runs
    ;; it directly (see %GF-MAKE-PLAN); the first hit computes the plan.
    (let ((entry (or (and (>= (%prim-array-length gf) 10) (%gf-fast-entry gf args))
                     (%gf-cache-entry gf args))))
      (when entry
        (let ((plan (cdr (cdr (cdr entry)))))
          (when (null plan)
            (setq plan (%gf-make-plan gf (car (cdr (cdr entry))) args))
            ;; a worker's into an entry of its own, not one of main's that has no plan yet
            (when (or (%gf-cache-writable-p)
                      (let ((c (%gf-own-cell gf nil))) (and c (member entry (cdr (cdr c)) :test #'eq))))
              (setf (cdr (cdr (cdr entry))) plan)))
          (cond
            ((eq plan :general) nil)
            ;; A DEFCLASS accessor: the slot itself (an unbound slot takes the
            ;; method, which signals through SLOT-UNBOUND).
            ((eq (car plan) :slot-read)
             (let* ((obj (car args)) (v (aref (%inst-slots obj) (car (cdr plan)))))
               (return-from %gf-dispatch-general
                 (if (and (fixnump v) (= v -999))
                     (%gf-run-chain gf args (cdr (cdr plan)))
                     v))))
            ((eq (car plan) :slot-write)
             (let ((nv (car args)))
               (aset (%inst-slots (car (cdr args))) (car (cdr plan)) nv)
               (return-from %gf-dispatch-general nv)))
            ((eq (car plan) :direct)
             (return-from %gf-dispatch-general
               (let ((fn (cdr plan)))
                 (cond ((null (cdr args)) (funcall fn (car args)))
                       ((null (cdr (cdr args))) (funcall fn (car args) (car (cdr args))))
                       (t (apply fn args))))))))))
    (let ((applicable (%gf-cache-get gf args)))
      (cond ((eq applicable :%none) (setq applicable nil))
            ((null applicable)
             (%gf-check-arity gf args)
             (setq applicable (%gf-collect-and-cache gf args))))
      ;; No USER method applies, but the GF has a system primary (the
      ;; standard-object method of SHARED-INITIALIZE, CHANGE-CLASS, ...):
      ;; that method is always applicable, so run it.  The default-primary
      ;; splice in %GF-DISPATCH-STANDARD only runs when SOME method applied,
      ;; so a user :AFTER method on one class used to leave every OTHER class
      ;; with "no applicable method" (upstream shared-initialize.1.x,
      ;; change-class.1.x: the suite specialises these GFs on its own classes).
      (when (and (null applicable) (%has-default-primary-p name))
        (return-from %gf-dispatch-general (%dispatch-default-primary name args)))
      ;; DOCUMENTATION and (SETF DOCUMENTATION) are standard generic
      ;; functions whose system methods cover every documented object.  A
      ;; program's own method (environment/documentation.lsp defines one on
      ;; its class) turns the image's plain function into a GF with only
      ;; that method, so fall back to the registry for everything else
      ;; (upstream DOCUMENTATION.*: "no applicable method for (SETF
      ;; DOCUMENTATION)").
      (when (and (null applicable) (%documentation-gf-name-p name))
        (return-from %gf-dispatch-general
          (if (symbolp name)
              (%documentation-default (car args) (cadr args))
              (%set-documentation-default (cadr args) (caddr args) (car args)))))
      (when (null applicable)
        ;; Name the generic function.  A bare "no applicable method" is
        ;; unactionable when a library defines dozens of GFs — say which
        ;; one, as every other CL does.
        (error "no applicable method for generic function ~S" name))
      ;; CLHS 7.6.5 keyword validity (no-op unless the GF declares &KEY).
      (%gf-check-keys gf args applicable)
      (let* ((comb-raw (%gf-combination gf))
             (comb-name (if (consp comb-raw) (car comb-raw) comb-raw))
             (msl (and (consp comb-raw)
                       (let ((o (cdr comb-raw)))
                         (and (symbolp o)
                              (string= (symbol-name o) "MOST-SPECIFIC-LAST"))))))
        (if comb-name
          ;; Custom method combination
          (let ((mc (%find-mc comb-name)))
            (cond
              ((null mc)
               ;; Unknown combination — fall through to standard
               (%gf-dispatch-standard gf args applicable))
              ;; Long-form combination: route to the long dispatcher, which
              ;; partitions APPLICABLE into method groups and runs the body.
              ((%mc-long-p mc)
               (%gf-dispatch-custom-long gf args applicable mc))
              (t
               (%gf-dispatch-custom gf args applicable mc msl))))
          ;; Standard method combination
          (%gf-dispatch-standard gf args applicable))))))

;;; ============================================================
;;; Runtime GF stub — for (eval `(defgeneric ...)) and friends.
;;;
;;; Build-time defgeneric expands to (defun NAME (&rest args)
;;; (%gf-dispatch 'NAME args)), creating a real compiled defun for the
;;; gf.  Runtime defgeneric (via eval) doesn't have the build-time
;;; compiler, so we instead install a closure that captures the gf-name
;;; in its env-list.  set-symbol-function on that closure makes
;;; (funcall sym ...) dispatch correctly through compile-funcall's
;;; native-sym-resolve → closure subtag #x52 path.
;;;
;;; 8-arg fixed arity (no &rest) avoids the documented
;;; captured-fn + &rest miscompile.  %get-nargs tells us how many
;;; were actually passed; we build an args list of that length and
;;; hand it to %gf-dispatch.
;;; ============================================================

;;; Registry of "anything that should typep as 'generic-function".
;;; Holds whatever objects (typically closures or raw fn-addrs) live in
;;; the symbol-function table for known GF names.  Without this,
;;; (typep #'foo 'generic-function) returns NIL because %generic-function-p
;;; only recognizes the underlying gf-object (4-slot array, %generic-function
;;; marker), not the dispatch wrapper that #'foo actually resolves to.
(defvar *gf-stub-closures* nil)
;; Reverse-lookup alist for COMPUTE-APPLICABLE-METHODS / FIND-METHOD
;; when called with #'name — maps fn-pointer → gf-name symbol so the
;; GF object can be resolved via %find-gf.
(defvar *gf-fn-to-name* nil)

(defun %register-gf-fn (val &optional gf-name)
  "Add VAL (a closure or raw fn-addr) to *gf-stub-closures* so
   %generic-function-p recognises it.  Idempotent — won't add duplicates.
   When GF-NAME is supplied (or recoverable from a closure's body),
   also record the fn → name mapping for reverse lookup."
  (unless (member val *gf-stub-closures*)
    (setq *gf-stub-closures* (cons val *gf-stub-closures*))
    ;; Same reason as the *generic-functions* site.  Only GF-NAME's entry can
    ;; change; with no name we cannot be precise, so fall back to a full clear.
    (when (and (boundp (quote *e2-gf-name-memo*)) *e2-gf-name-memo*)
      (if gf-name
          (remhash gf-name *e2-gf-name-memo*)
          (setq *e2-gf-name-memo* nil))))
  (when gf-name
    (let ((existing (assoc val *gf-fn-to-name*)))
      (when (null existing)
        (setq *gf-fn-to-name* (cons (cons val gf-name) *gf-fn-to-name*)))))
  val)

(defun %fn-to-gf (fn)
  "Resolve a function pointer / closure to its underlying GF object,
   or NIL if FN is not a registered GF dispatch stub."
  (let ((entry (assoc fn *gf-fn-to-name*)))
    (when entry
      (%find-gf (cdr entry)))))

(defvar *gf-stub-reuse-fbound* nil
  "When T, %make-gf-stub reuses an already-fbound definition of a symbol GF
   name as the dispatch stub instead of eval'ing a fresh defun.  Set by
   %clos-maybe-accessor-method, whose DEFCLASS expansion installs the
   dispatcher just before creating the GF.")

;;; An image whose compiler is a module (mvm/build-compiler-module.lisp) starts without it, and
;;; replaces these by last-defun-wins.  Until it has one a runtime generic function
;;; dispatches through a closure, and stays with it.
(declaim (overridable %compiler-ready-p %compiler-loading-p %require-compiler %when-compiler-ready
                      %with-compiler))
(defun %compiler-ready-p () "The compiler is in this image." t)
(defun %compiler-loading-p () "The compiler's module is being loaded." nil)
(defun %require-compiler () "Load the compiler, if it is not here." t)
(defun %with-compiler (fn)
  "Call FN with the compiler here, and no other thread using or loading it."
  (funcall fn))
(defun %when-compiler-ready (fn) "Call FN, now or once the compiler is here." (funcall fn))

(defun %make-gf-stub (gf-name)
  "Build a runtime gf-dispatch closure that captures GF-NAME.  Returns
   a closure (subtag #x52) suitable for set-symbol-function.

   Uses &rest because we need variable arity; this mirrors the
   build-time defgeneric expansion (defun NAME (&rest args)
   (%gf-dispatch 'NAME args)).  The build-time form embeds NAME as a
   literal — no capture — so it dodges the captured-fn + &rest
   miscompile that bites pure closures.  At runtime we have to capture
   GF-NAME, so we accept the slight risk; the dispatch is one bare
   funcall with no other captured-var reads in the body, which is the
   minimal exposure to that miscompile.

   Registers the stub in *gf-stub-closures* so %generic-function-p
   recognizes (typep #'gf-name 'generic-function) → T.

   Also records the reverse stub → gf-name mapping in *gf-fn-to-name*
   so COMPUTE-APPLICABLE-METHODS / FIND-METHOD / ADD-METHOD /
   REMOVE-METHOD can resolve the dispatch closure back to its GF
   (defgeneric.35 / find-method.lsp etc.)."
  ;; Install a NATIVE dispatch DEFUN (GF-NAME spliced as a LITERAL, exactly like
  ;; the build-time DEFGENERIC expansion) rather than a capturing closure.  A
  ;; closure callee cannot be baked by the JIT, so every call to a runtime GF
  ;; paid ~9 us of per-call resolution -- HALF the dispatch cost, and 2x what a
  ;; build-time GF costs (measured Pi5: `(mm x)` 18 us vs funcall-the-closure
  ;; 9 us; a runtime DEFUN call is 0.09 us).  A native defun with the name as a
  ;; literal resolves free, so this halves runtime-GF call cost -- the root of
  ;; the board's CLOS-heavy (cabstack) slowness.  The defun sets GF-NAME's
  ;; symbol-function itself; we return that fn (registered so
  ;; typep 'generic-function still holds).
  ;; SETF-named GFs -- (setf preference), (setf documentation) -- keep the
  ;; closure: a list is not a symbol, `(defun (setf x) ...)' registers under
  ;; the normalized SETF-X key and SYMBOL-FUNCTION of the list then signals
  ;; UNDEFINED-FUNCTION (SETF PREFERENCE), aborting the whole load that
  ;; defined it.  Found baking quicklisp's dist.lisp; the native-defun fast
  ;; path only ever mattered for the symbol case anyway.
  (if (not (symbolp gf-name))
      (let ((stub (lambda (&rest args) (%gf-dispatch gf-name args))))
        (%register-gf-fn stub gf-name)
        stub)
      (if (and *gf-stub-reuse-fbound* (fboundp gf-name))
          ;; DEFCLASS accessor path: the expansion already installed a
          ;; (fixed-arity) dispatcher for GF-NAME -- reuse it rather than
          ;; EVAL+JIT a redundant one per accessor per class (that eval made
          ;; class-heavy loads ~4x slower: quicklisp's progress.lisp 8.6 s).
          (let ((fn (fdefinition gf-name)))
            (%register-gf-fn fn gf-name)
            fn)
      (progn
        ;; In the shape its lambda list calls for, when that is known already.
        (let* ((gf (%find-gf gf-name))
               (shape (if gf (%gf-stub-shape-for (%gf-lambda-list gf)) :rest)))
          (if (%compiler-ready-p)
              (eval (%gf-stub-form gf-name shape gf))
              (setf (symbol-function gf-name) (lambda (&rest args) (%gf-dispatch gf-name args))))
          (%gf-note-stub gf-name (if (%compiler-ready-p) shape :rest)))
        (let ((fn (symbol-function gf-name)))
          (%register-gf-fn fn gf-name)
          fn)))))

;;; FIXED-ARITY STUBS.  The &rest stub conses its argument list on every call
;;; (about 20 cycles of a 125-cycle cached call).  A GF whose lambda list is
;;; one or two required parameters gets
;;;   (defun NAME (a) (if (eq (%get-nargs) 1) (%gf-dispatch-1 'NAME a)
;;;                       (%gf-nargs-error 'NAME (%get-nargs))))
;;; instead -- the argument-count check is the stub's own, because a runtime
;;; fixed-arity DEFUN does not check its arguments.  Only a stub this file
;;; EVAL'd is replaced (*%GF-STUB-SHAPES*): never an image GF's compiled DEFUN
;;; or a DEFCLASS accessor's closure.
(defvar *%gf-stub-shapes* nil
  "EQ table NAME -> the shape of the stub %MAKE-GF-STUB / %GF-INSTALL-STUB last
   EVAL'd for it: :REST, 1 or 2.")

(defun %gf-note-stub (name shape)
  (when (and (symbolp name) (%gf-cache-writable-p))
    (unless *%gf-stub-shapes*
      (setq *%gf-stub-shapes* (make-hash-table :test (quote eq))))
    (puthash name *%gf-stub-shapes* shape)))

(defun %gf-stub-shape-for (ll)
  "1 or 2 for a lambda list of that many required parameters and nothing else,
   else :REST."
  (let ((n 0) (l ll))
    (loop
      (when (null l) (return (if (or (eql n 1) (eql n 2)) n :rest)))
      (when (or (not (consp l)) (not (symbolp (car l)))
                (member (symbol-name (car l))
                        (quote ("&OPTIONAL" "&REST" "&KEY" "&AUX" "&ALLOW-OTHER-KEYS" "&BODY" "&WHOLE" "&ENVIRONMENT"))
                        :test (function string=)))
        (return :rest))
      (setq n (+ n 1))
      (setq l (cdr l)))))

(defun %gf-install-stub (name ll &optional gf)
  "Give NAME the stub shape LL calls for, if NAME's stub is one of ours and
   its shape differs."
  (let ((tbl *%gf-stub-shapes*))
    (when (and tbl (symbolp name) (%gf-cache-writable-p))
      (let ((cur (gethash name tbl)) (want (%gf-stub-shape-for ll)))
        (when (and cur (not (eql cur want)) (%compiler-ready-p))
          (%gf-swap-dispatcher name (%gf-stub-form name want (or gf (%find-gf name))))
          (puthash name tbl want)
          (%register-gf-fn (symbol-function name) name))))))

(defun %gf-stub-form (name shape &optional gf)
  "The DEFUN of NAME's dispatch stub of SHAPE (1, 2 or :REST).  A 1- or 2-
   argument stub carries NAME's GF object GF as a constant when it is known:
   there is one GF object per name for the life of the image (%DEFGENERIC
   creates one only for a name with none, nothing removes one, every
   redefinition updates it in place), so the per-call lookup by name -- a
   quarter of a cached call -- is unnecessary."
  (let ((q (list (quote quote) name)) (g (list (quote quote) gf)))
    (cond
      ((eql shape 1)
       (list (quote defun) name (list (quote %gfs-a))
             (list (quote if) (list (quote eq) (list (quote %get-nargs)) 1)
                   (if gf
                       (list (quote %gf-dispatch-1g) g q (quote %gfs-a))
                       (list (quote %gf-dispatch-1) q (quote %gfs-a)))
                   (list (quote %gf-nargs-error) q (list (quote %get-nargs))))))
      ((eql shape 2)
       (list (quote defun) name (list (quote %gfs-a) (quote %gfs-b))
             (list (quote if) (list (quote eq) (list (quote %get-nargs)) 2)
                   (if gf
                       (list (quote %gf-dispatch-2g) g q (quote %gfs-a) (quote %gfs-b))
                       (list (quote %gf-dispatch-2) q (quote %gfs-a) (quote %gfs-b)))
                   (list (quote %gf-nargs-error) q (list (quote %get-nargs))))))
      (t
       (list (quote defun) name (list (quote &rest) (quote %gfdsp-args))
             (list (quote %gf-dispatch) q (quote %gfdsp-args)))))))

(defun %gf-promote-accessor (name shape)
  "A runtime DEFCLASS accessor's closure has been called often enough:
   replace it, while it is still NAME's function, with a native stub of SHAPE.
   A closure callee cannot be baked into a native caller, so every call went
   through the JIT bridge; installing the native stub for every accessor up
   front is the EVAL per accessor per class that made class-heavy loads ~4x
   slower, hence only once one is hot."
  (when (and (symbolp name) (%gf-cache-writable-p) (fboundp name) (%compiler-ready-p)
             *%accessor-closures*
             (eq (symbol-function name) (gethash name *%accessor-closures*)))
    (%gf-swap-dispatcher name (%gf-stub-form name shape (%find-gf name)))
    (%gf-note-stub name shape)
    (%register-gf-fn (symbol-function name) name)))

(defun %gf-promote-setter (name target)
  "%GF-PROMOTE-ACCESSOR for a legacy SET-NAME (obj nv): a native two-argument
   stub calling the (SETF NAME) GF TARGET, its object a constant, with the
   arguments the other way round.  Not a GF stub: not noted (%GF-INSTALL-STUB
   would remake it as NAME's own dispatcher) nor registered as a GF."
  (when (and (symbolp name) (%gf-cache-writable-p) (fboundp name) (%compiler-ready-p)
             *%accessor-closures*
             (eq (symbol-function name) (gethash name *%accessor-closures*)))
    (let ((gf (%find-gf target)))
      (when gf
        (eval (list (quote defun) name (list (quote %gfs-a) (quote %gfs-b))
                    (list (quote if) (list (quote eq) (list (quote %get-nargs)) 2)
                          (list (quote %gf-dispatch-2g) (list (quote quote) gf) (list (quote quote) target)
                                (quote %gfs-b) (quote %gfs-a))
                          (list (quote %gf-nargs-error) (list (quote quote) name) (list (quote %get-nargs))))))))))

;;; ============================================================
;;; call-next-method / next-method-p
;;; ============================================================

(defun %applicable-sets-eq (a b)
  "True if applicable-method lists A and B are the same ordered set of
   method records (element-wise EQ, same length).  Used to enforce CLHS
   7.6.6.2 in CALL-NEXT-METHOD."
  (let ((ca a) (cb b))
    (loop
      (cond
        ((and (null ca) (null cb)) (return t))
        ((or (null ca) (null cb))  (return nil))
        ((not (eq (car ca) (car cb))) (return nil))
        (t (setq ca (cdr ca)) (setq cb (cdr cb)))))))

(defun %call-next-method-checked (&rest new-args)
  "CALL-NEXT-METHOD in a method declared (SAFETY 3).  CLHS 7.6.6.2: when it is
   given replacement arguments, the ordered set of applicable methods for them
   must be the one for the original arguments, an error otherwise.  Both sets
   are recomputed from the GF the dispatcher recorded (*%current-gf*) and
   compared as ordered method-record lists (EQ: the same GF's method table)."
  (when (and new-args *%current-gf* (%gf-p *%current-gf*))
    (let ((orig-set (%collect-applicable-methods *%current-gf* *%current-gf-args*))
          (new-set  (%collect-applicable-methods *%current-gf* new-args)))
      (unless (%applicable-sets-eq orig-set new-set)
        (error "call-next-method: changed arguments yield a different set of applicable methods"))))
  (apply #'call-next-method new-args))

(defun call-next-method (&rest new-args)
  "Call the next method in the applicable method list.
   Uses setq+save/restore around the inner call so the rebinding
   of *%next-methods* is visible to the called method's body
   (bare-metal LET on a defvar doesn't create dynamic scope).

   multiple-value-prog1 preserves the next method's MV state so
   (call-next-method) inside a chain of methods returning (values …)
   produces those values, not just the primary."
  ;; Replacement arguments are not checked here (CLHS 7.6.6.2 "is an error"):
  ;; %CALL-NEXT-METHOD-CHECKED checks them, and DEFMETHOD calls it in place of
  ;; this in safe code only (compiler.lisp %CNM-CHECKED-BODY).
  (let ((next *%next-methods*))
    (if (null next)
      (error "no next method")
      (let ((m (car next))
            (remaining (cdr next))
            (saved-nm *%next-methods*)
            (saved-args *%current-gf-args*))
        (let ((actual-args (if new-args new-args *%current-gf-args*)))
          (setq *%next-methods* remaining)
          (setq *%current-gf-args* actual-args)
          (multiple-value-prog1 (apply (%method-fn m) actual-args)
            (setq *%next-methods* saved-nm)
            (setq *%current-gf-args* saved-args)))))))

(defun %cnm-with-state (next args gf new-args)
  "CALL-NEXT-METHOD for a method's own #'CALL-NEXT-METHOD closure: run it with
   the dispatch state the method was entered with."
  (let ((s-nm *%next-methods*) (s-args *%current-gf-args*) (s-gf *%current-gf*))
    (setq *%next-methods* next)
    (setq *%current-gf-args* args)
    (setq *%current-gf* gf)
    (multiple-value-prog1 (apply (function call-next-method) new-args)
      (setq *%next-methods* s-nm)
      (setq *%current-gf-args* s-args)
      (setq *%current-gf* s-gf))))

(defun next-method-p (&rest args)
  "True if there is a next method available.  NEXT-METHOD-P takes no
   arguments (CLHS 7.6.6.2); calling it with any is a program-error
   (next-method-p.error.1)."
  (when args (%signal-program-error))
  (not (null *%next-methods*)))

;;; ============================================================
;;; ensure-generic-function
;;; ============================================================

(defun %egf-plist-get (args key-name)
  "Scan keyword-arg plist ARGS for the keyword whose symbol-name is
   KEY-NAME (string), returning its value or NIL.  Keyword comparison is
   by symbol-name so it is robust regardless of symbol-object identity."
  (let ((cur args) (result nil) (found nil))
    (loop
      (when (or (null cur) (null (cdr cur))) (return nil))
      (let ((k (car cur)))
        (when (and (not found) (symbolp k) (not (null k))
                   (string= (symbol-name k) key-name))
          (setq result (car (cdr cur)))
          (setq found t)))
      (setq cur (cdr (cdr cur))))
    result))

(defun %egf-plist-has-p (args key-name)
  "True iff the keyword named KEY-NAME (string) appears in plist ARGS."
  (let ((cur args) (found nil))
    (loop
      (when (or (null cur) (null (cdr cur))) (return found))
      (let ((k (car cur)))
        (when (and (symbolp k) (not (null k))
                   (string= (symbol-name k) key-name))
          (setq found t) (return found)))
      (setq cur (cdr (cdr cur))))))

(defun ensure-generic-function (name &rest args)
  "Ensure generic function NAME exists.  ANSI: signals an error if NAME
   names a special operator, macro, or ordinary (non-generic) function.
   Returns the GF object.

   When NAME has no current GF, also installs a runtime dispatch stub
   via set-symbol-function so `(funcall (symbol-function NAME) …)` and
   `(typep #'NAME 'generic-function)` both work — EGF tests .4 and up
   probe `(symbol-function f)` after a fresh EGF call and expect a
   generic-function.

   Honors the :lambda-list and :argument-precedence-order keyword args:
   - On an EXISTING gf that already has methods, an incongruent
     :lambda-list (different required-arg count) signals an error
     (EGF.5/.6).
   - :argument-precedence-order is applied to the gf's dispatch order
     (EGF.8)."
  ;; an odd keyword list is a PROGRAM-ERROR (ENSURE-GENERIC-FUNCTION.ERROR.2)
  (when (oddp (length args)) (%signal-program-error))
  (let ((ll (%egf-plist-get args "LAMBDA-LIST"))
        (apo (%egf-plist-get args "ARGUMENT-PRECEDENCE-ORDER"))
        (gf-class (%egf-plist-get args "GENERIC-FUNCTION-CLASS"))
        (ll-given (%egf-plist-has-p args "LAMBDA-LIST")))
    (let ((existing (%find-gf name)))
      (when existing
        ;; CLHS: a supplied :lambda-list must be congruent with the
        ;; existing gf (same required-arg count) when methods exist.
        (when ll-given
          (let ((decl-ll (%gf-lambda-list existing))
                (methods (%gf-methods existing)))
            (when (and decl-ll methods)
              (unless (= (%lambda-list-required-count ll)
                         (%lambda-list-required-count decl-ll))
                (%signal-program-error)))
            ;; Adopt the supplied lambda-list (CLHS allows reconfiguring).
            (%gf-set-lambda-list existing ll)))
        ;; Apply :argument-precedence-order to dispatch ordering.
        (when apo
          (let ((eff-ll (if ll ll (%gf-lambda-list existing))))
            (when eff-ll
              (%gf-set-arg-precedence name apo eff-ll))))
        ;; Return the same callable a DEFGENERIC for NAME returned (the
        ;; registered dispatch fn / stub) so (eqlt (defgeneric ...)
        ;; (ensure-generic-function name)) holds — EGF.7/9/10/12/13
        ;; compare with EQL.  Falls back to the GF struct when no
        ;; callable was registered.
        (when gf-class (%gf-set-class name gf-class))
        (return-from ensure-generic-function (%dg-gf-callable name)))
      ;; No GF yet — refuse if NAME is already bound to a non-GF function,
      ;; macro, or special operator.
      (cond
        ((and (symbolp name) (macro-function name))
         (error "ensure-generic-function: ~S names a macro" name))
        ((and (symbolp name) (special-operator-p name))
         (error "ensure-generic-function: ~S names a special operator" name))
        ((and (fboundp name)
              (not (%generic-function-p (fdefinition name))))
         (error "ensure-generic-function: ~S already names a non-generic function" name)))
      (let ((gf (%defgeneric name nil nil)))
        (set-symbol-function name (%make-gf-stub name))
        ;; Record a supplied :lambda-list so a later incongruent EGF call
        ;; (once methods exist) can be detected (EGF.5/.6).
        (when ll-given (%gf-set-lambda-list gf ll))
        (when (and apo ll) (%gf-set-arg-precedence name apo ll))
        (%gf-note-dispatcher name)
        (when gf-class (%gf-set-class name gf-class))
        ;; Same callable-return contract as the existing-GF branch.
        (let ((callable (%dg-gf-callable name)))
          (if callable callable gf))))))

;;; ============================================================
;;; find-method / remove-method / add-method
;;; ============================================================

(defun %spec-name (spec)
  "Resolve a specializer designator to its underlying name (or list for
   eql).  Accepts a class proxy, a CLOS class descriptor, or the bare
   name/list form."
  (cond
    ((%clos-class-p spec) (aref spec 1))
    ((%class-proxy-p spec) (aref spec 1))
    (t spec)))

(defun %spec-equal (a b)
  "Compare two method specializer designators by their resolved name."
  (let ((na (%spec-name a)) (nb (%spec-name b)))
    (cond
      ((eq na nb) t)
      ;; (eql VAL) specializers compare by val (eql)
      ((and (consp na) (consp nb)
            (eq (car na) 'eql) (eq (car nb) 'eql))
       (eql (cadr na) (cadr nb)))
      ;; Cross-file symbol identity dodge
      ((and (symbolp na) (symbolp nb)
            (not (null na)) (not (null nb))
            (not (eq na t)) (not (eq nb t))
            (= (aref na 0) (aref nb 0))) t)
      (t nil))))

(defun %find-method-builtin (gf qualifiers specializers &rest args)
  "Find a method on GF.  ARGS is (errorp); when non-nil and no method
   matches, signal an error.  Accepts either the GF-array or the
   dispatch closure (#'name shape) — the latter resolves through
   *gf-fn-to-name*.

   CLHS: specializers length must match GF's required-parameter count.
   Validate against the GF's stored lambda-list when available
   (find-method.lsp 27115/27116)."
  ;; CLHS lambda-list is (gf qualifiers specializers &optional errorp): a
  ;; second trailing argument is a program-error (find-method.error.4).
  (when (and (consp args) (consp (cdr args)))
    (%signal-program-error))
  (let ((errorp (if args (car args) t)))
    ;; Resolve fn-pointer to real gf-array if needed.
    (unless (%gf-p gf)
      (let ((real (%fn-to-gf gf)))
        (when real (setq gf real))))
    (when (%gf-p gf)
      (let ((decl-ll (%gf-lambda-list gf)))
        (when decl-ll
          (let ((req-count (%lambda-list-required-count decl-ll)))
            (unless (= (length specializers) req-count)
              (%signal-program-error))))))
    (if (%gf-p gf)
      (let ((methods (%gf-methods gf))
            (result nil))
        (let ((cur methods))
          (loop
            (when (null cur) (return nil))
            (let ((m (car cur)))
              (let ((mq (%method-qualifier m))
                    (ms (%method-specializers m)))
                (let ((q-match (eq mq (if qualifiers (car qualifiers) nil)))
                      (s-match t))
                  (let ((s1 ms) (s2 specializers))
                    (loop
                      (when (and (null s1) (null s2)) (return nil))
                      (when (or (null s1) (null s2))
                        (setq s-match nil) (return nil))
                      (unless (%spec-equal (car s1) (car s2))
                        (setq s-match nil) (return nil))
                      (setq s1 (cdr s1))
                      (setq s2 (cdr s2))))
                  (when (and q-match s-match)
                    (setq result m)
                    (return nil)))))
            (setq cur (cdr cur))))
        (if (and (null result) errorp)
          (error "find-method: no matching method")
          result))
      (if errorp (error "find-method: not a generic function") nil))))

(defun find-method (gf qualifiers specializers &rest args)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'find-method (list* gf qualifiers specializers args))))
    (if %r (car %r) (apply (function %find-method-builtin) gf qualifiers specializers args))))

(defun %remove-method-builtin (gf method)
  "Remove METHOD from GF.  Accepts either a GF-array or the dispatch
   closure / fn (#'name) via *gf-fn-to-name* reverse-lookup.  Returns
   the GF AS PASSED (CLHS: returns the generic function) — callers like
   remove-method.1 compare the return value with EQ against the
   designator they passed in."
  (let ((orig gf))
    (unless (%gf-p gf)
      (let ((real (%fn-to-gf gf)))
        (when real (setq gf real))))
    (when (%gf-p gf)
      (let ((new-methods nil)
            (cur (%gf-methods gf)))
        (loop
          (when (null cur) (return nil))
          (when (not (eq (car cur) method))
            (setq new-methods (cons (car cur) new-methods)))
          (setq cur (cdr cur)))
        (%gf-set-methods gf (nreverse new-methods))))
    orig))

(defun remove-method (gf method)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'remove-method (list gf method))))
    (if %r (car %r) (%remove-method-builtin gf method))))

(defun %method-meta-anywhere (method)
  "Find the key-acceptance meta (has-key has-rest aok keynames) for
   METHOD on ANY registered GF (the method may have been REMOVE-METHOD'd
   from its original GF, but its meta entry survives there).  Returns
   the meta list or NIL if unknown."
  (let ((cur *generic-functions*))
    (loop
      (when (null cur) (return nil))
      (let* ((gf (cdr (car cur)))
             (meta (%gf-method-meta-for gf method)))
        (when meta (return meta)))
      (setq cur (cdr cur)))))

(defun %add-method-builtin (gf method)
  "Add METHOD to GF.  Accepts either a GF-array or the dispatch
   closure / fn (#'name) via *gf-fn-to-name* reverse-lookup.  Returns
   the GF AS PASSED (same contract as REMOVE-METHOD).

   CLHS ADD-METHOD signals an error when:
   - METHOD is already attached to another generic function
     (add-method.error.1);
   - METHOD's lambda-list is not congruent with GF's (CLHS 7.6.4):
     the specializer count must equal GF's required-parameter count
     (add-method.error.2/.3/.7), and if GF has neither &rest nor &key
     then METHOD must accept no &key either (add-method.error.8)."
  (let ((orig gf))
    (unless (%gf-p gf)
      (let ((real (%fn-to-gf gf)))
        (when real (setq gf real))))
    (when (%gf-p gf)
      ;; 1. Already on another GF?  method-generic-function walks the
      ;;    registry; if it finds a *different* GF holding METHOD, error.
      (let ((owner (method-generic-function method)))
        (when (and owner (not (eq owner gf)))
          (error "add-method: method already belongs to a generic function")))
      ;; 2. Congruence: specializer count must equal GF required count.
      (let ((decl-ll (%gf-lambda-list gf)))
        (when decl-ll
          (let ((req-count (%lambda-list-required-count decl-ll))
                (spec-count (length (%method-specializers method))))
            (unless (= spec-count req-count)
              (error "add-method: lambda lists not congruent (specializer count)"))
            ;; If GF accepts no &rest/&key, the method must not accept &key.
            (unless (%lambda-list-has-rest-or-key decl-ll)
              (let ((meta (%method-meta-anywhere method)))
                ;; meta = (has-key has-rest aok keynames)
                (when (and meta (or (nth 0 meta) (nth 1 meta)))
                  (error "add-method: lambda lists not congruent (&key/&rest)")))))))
      ;; CLHS ADD-METHOD: a method with the same specializers and
      ;; qualifiers is REPLACED, not shadowed (ADD-METHOD.2 kept the old
      ;; one, which dispatch still chose).
      (let ((q (%method-qualifier method)) (sp (%method-specializers method)) (kept nil))
        (dolist (m (%gf-methods gf))
          (unless (%same-method-key-p m q sp)
            (setq kept (cons m kept))))
        (%gf-set-methods gf (cons method (nreverse kept)))))
    orig))

(defun add-method (gf method)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'add-method (list gf method))))
    (if %r (car %r) (%add-method-builtin gf method))))

;;; Generic-function metaobject accessors (AMOP).  The data has always been in
;;; the GF descriptor (%GF-NAME / %GF-METHODS / %GF-LAMBDA-LIST); these are the
;;; portable names for it.  Each accepts either the GF descriptor array, the
;;; dispatch closure (#'name shape), or the name — the same three designators
;;; COMPUTE-APPLICABLE-METHODS already takes, so a caller need not know which
;;; one it is holding.
(defun %gf-designator (gf who)
  "Resolve GF to a %generic-function descriptor, or signal naming WHO."
  (cond ((%gf-p gf) gf)
        ((symbolp gf) (or (%find-gf gf)
                          (error "~a: no generic function named ~s" who gf)))
        (t (or (%fn-to-gf gf)
               (error "~a: ~s is not a generic function" who gf)))))

(defun generic-function-name (gf)
  "AMOP: the name of GF."
  (%gf-name (%gf-designator gf 'generic-function-name)))

(defun generic-function-methods (gf)
  "AMOP: the list of methods installed on GF."
  (%gf-methods (%gf-designator gf 'generic-function-methods)))

(defun generic-function-lambda-list (gf)
  "AMOP: the lambda list GF was declared with."
  (%gf-lambda-list (%gf-designator gf 'generic-function-lambda-list)))

(defun %method-qualifiers-builtin (m)
  "Return qualifiers of METHOD M."
  (let ((q (%method-qualifier m)))
    (if q (list q) nil)))

(defun method-qualifiers (m)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'method-qualifiers (list m))))
    (if %r (car %r) (%method-qualifiers-builtin m))))

(defun method-specializers (m)
  "Return specializer class objects for METHOD M.

   FIND-CLASS is the fallback, not the bare symbol: for a built-in specializer
   like INTEGER, %FIND-CLOS-CLASS finds nothing and the name alone came back,
   so CLASS-NAME on it answered NIL — the caller got a list that was class
   objects in some positions and symbols in others.  FIND-CLASS hands out the
   CACHED %CLASS-PROXY for built-in and condition types, which is what CLASS-OF
   returns for them and what CLASS-NAME understands.  A designator that is no
   class at all (an EQL specializer) still passes through untouched."
  (mapcar (lambda (s)
            (or (%find-clos-class s)
                (and (symbolp s) (find-class s nil))
                s))
          (%method-specializers m)))

;;; MOP-ish method accessors that ANSI tests probe.
(defun method-function (m)
  "Return the function implementing METHOD M."
  (%method-fn m))

(defun method-generic-function (m)
  "Return the GF on which METHOD M is installed.  We don't store a
   back-pointer per method, so walk the GF registry looking for one
   whose method list contains M."
  (let ((cur *generic-functions*))
    (loop
      (when (null cur) (return nil))
      (let ((gf (cdr (car cur))))
        (when (member m (%gf-methods gf))
          (return (%gf-callable (%gf-name gf) gf))))
      (setq cur (cdr cur)))))

(defun method-lambda-list (m)
  "Return the lambda-list for METHOD M.  We don't separately track
   the lambda-list; reconstruct it from specializers."
  (let ((specs (%method-specializers m))
        (i 0))
    (mapcar (lambda (s)
              (declare (ignore s))
              (let ((sym (cond ((= i 0) 'arg0) ((= i 1) 'arg1)
                               ((= i 2) 'arg2) (t 'argn))))
                (setq i (+ i 1))
                sym))
            specs)))

;;; ============================================================
;;; compute-applicable-methods (public API)
;;; ============================================================

(defun %compute-applicable-methods-builtin (gf args)
  "Return applicable methods for GF called with ARGS.
   Accepts either the gf-array (4-slot %generic-function descriptor)
   or the dispatch closure (#'gf-name shape) — the latter is resolved
   via *gf-fn-to-name* set up by %register-gf-fn."
  (cond
    ((%gf-p gf) (%collect-applicable-methods gf args))
    (t (let ((real-gf (%fn-to-gf gf)))
         (if real-gf
             (%collect-applicable-methods real-gf args)
             nil)))))

(defun compute-applicable-methods (gf args)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'compute-applicable-methods (list gf args))))
    (if %r (car %r) (%compute-applicable-methods-builtin gf args))))

;;; ============================================================
;;; typep support for generic-function / standard-method
;;; ============================================================

(defun %generic-function-p (x)
  "True if X is a generic function — either the underlying gf-object
   (4-slot array, %generic-function marker in slot 0) or a registered
   gf-stub (closure or raw fn-addr in *gf-stub-closures*).

   The member check goes BEFORE any type-shape filtering: raw native
   function addresses end in even bits (NOP-aligned per CLAUDE.md to
   dodge funcall-tag collisions), so fixnump returns T on them and an
   earlier (not (fixnump x)) gate wrongly excluded all #'NAME results.
   Eq on the registry is safe regardless of type — for fixnum-shaped
   addresses it's just a value comparison."
  (cond
    ((%gf-p x) t)
    ((null x) nil)
    ;; AN ARRAY IS NEVER A REGISTERED STUB (those are closures, conses and raw
    ;; fn-addrs; a real gf-object is an array but %GF-P took it above), so it
    ;; does not walk the registry -- one entry per generic function ever made.
    ;; FUNCTIONP asks this of every array it sees, and LENGTH asks FUNCTIONP of
    ;; every vector since it refuses non-sequences: each LENGTH cost a walk as
    ;; long as the number of GFs, and a library defining many GFs loaded in
    ;; quadratic time (80 DEFGENERICs: 10.7 s, 19.6 s, 28.9 s against a flat
    ;; 0.5 s; quicklisp's setup 17 s -> 60 s).
    ((%raw-arrayp x) nil)
    ;; Nor is a symbol or a character: TYPE-OF asks about every one of them
    ;; (TI Explorer's pathname hashing, of keywords: 7 s of a launch).
    ((or (symbolp x) (characterp x)) nil)
    ((member x *gf-stub-closures*) t)
    (t nil)))

(defun %standard-method-p (x)
  "True if X is a method record, (7770007 qualifier specializers . fn) -- see
   %MAKE-METHOD.  Raw CONSP: this is image code, which sees tagged conses."
  (and (consp x) (eq (car x) (%marker :method))))

;;; ============================================================
;;; Method-combination API + error signalers
;;; ============================================================

(defun find-method-combination (gf type-name options)
  "Look up the method-combination object named TYPE-NAME.  ANSI takes
   a GF arg (used to scope short-form lookups); we ignore it since
   method-combinations are stored in a single global registry."
  (declare (ignore gf options))
  (%find-mc type-name))

(defun method-combination-error (format-string &rest format-args)
  "Signal an error from inside a method-combination body.  Per CLHS,
   this is only meaningful inside DEFINE-METHOD-COMBINATION; outside
   it just signals a simple-error.  We accept it everywhere."
  (declare (ignore format-args))
  (error format-string))

(defun invalid-method-error (method format-string &rest format-args)
  "Signal an error indicating METHOD is invalid for its method
   combination."
  (declare (ignore method format-args))
  (error format-string))

(defun compute-applicable-methods-using-classes (gf classes)
  "AMOP variant of compute-applicable-methods that takes a list of
   class objects (or class names) instead of argument values.
   Returns (values methods definitive-p).  Modus matches by class
   name through the specializer; definitive-p is always T."
  (unless (%gf-p gf)
    (let ((real (%fn-to-gf gf)))
      (when real (setq gf real))))
  (if (%gf-p gf)
      (let* ((proxies (mapcar (lambda (c)
                                (let ((cls (cond ((symbolp c) (%find-clos-class c))
                                                 ((%clos-class-p c) c)
                                                 (t nil))))
                                  (if cls
                                      ;; Build a fake instance whose class slot is the class name
                                      ;; so %obj-cpl returns the right CPL.  We just need the
                                      ;; same shape — a 2-slot array with %clos-instance marker.
                                      (let ((fake (make-array 2)))
                                        (aset fake 0 '%clos-instance)
                                        (aset fake 1 (aref cls 1))
                                        fake)
                                      c)))
                              classes)))
        (values (%collect-applicable-methods gf proxies) t))
      (values nil t)))

;;; MAKE-METHOD / CALL-METHOD — used inside DEFINE-METHOD-COMBINATION
;;; bodies.  We support a minimal interpretation: MAKE-METHOD wraps a
;;; form into a method record; CALL-METHOD invokes one.

(defun make-method (form)
  "Wrap FORM in a method record that, when CALL-METHOD-invoked,
   evaluates FORM (no specialization).  ANSI uses this inside
   DEFINE-METHOD-COMBINATION body to fabricate methods."
  (cons nil (cons '(t) (lambda (&rest args)
                         (declare (ignore args))
                         (eval form)))))

(defun call-method (method &optional next-methods)
  "Invoke METHOD with no args, in a context where the next-methods
   chain is NEXT-METHODS.  Modus doesn't carry a method-context dynvar
   here, so call-next-method may not see the next chain — best-effort."
  (declare (ignore next-methods))
  (let ((fn (%method-fn method)))
    (funcall fn)))

(defun %function-keywords-builtin (method)
  "Return (values keywords allow-other-keys-p) for METHOD's
   keyword-arg signature.  We don't track per-method keyword
   signatures, so report empty + NIL."
  (declare (ignore method))
  (values nil nil))

(defun function-keywords (method)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'function-keywords (list method))))
    (if %r (car %r) (%function-keywords-builtin method))))

;;; MOP slot-access wrappers — read/write via class+slot-name.  Modus
;;; doesn't store slot-definition objects separately from slot-name
;;; symbols, so SLOT-NAME-OR-DEFINITION here is just the slot name.

(defun slot-value-using-class (class instance slot-name)
  "MOP entry point for slot read; defaults to %slot-value."
  (declare (ignore class))
  (%slot-value instance slot-name))

(defun (setf slot-value-using-class) (new-val class instance slot-name)
  (declare (ignore class))
  (set-slot-value instance slot-name new-val))

(defun slot-boundp-using-class (class instance slot-name)
  (declare (ignore class))
  (%slot-boundp instance slot-name))

(defun slot-makunbound-using-class (class instance slot-name)
  (declare (ignore class))
  (%slot-makunbound instance slot-name))

(defun slot-exists-p-using-class (class instance slot-name)
  (declare (ignore class))
  (%slot-exists-p instance slot-name))

;;; Slot-definition accessors — modus uses bare symbols as slot
;;; definitions, so most of these return the symbol unchanged.

(defun slot-definition-name (slot)         slot)
(defun slot-definition-allocation (slot)
  "Always :INSTANCE, and this is a limitation of the representation rather than
   a claim about SLOT.  Modus DOES track :ALLOCATION :CLASS slots, per class, in
   *CLOS-CLASS-SLOTS* (%CLASS-SLOTS-FOR) — but a slot definition here is a bare
   SYMBOL, which names no owning class, so this function cannot reach that
   registry.  Ask the class instead: (member name (%class-slots-for class-name))."
  (declare (ignore slot))
  :instance)
(defun slot-definition-initargs (slot)     (declare (ignore slot)) nil)
(defun slot-definition-initform (slot)     (declare (ignore slot)) nil)
(defun slot-definition-initfunction (slot) (declare (ignore slot)) nil)
(defun slot-definition-readers (slot)      (declare (ignore slot)) nil)
(defun slot-definition-writers (slot)      (declare (ignore slot)) nil)
(defun slot-definition-type (slot)         (declare (ignore slot)) t)
(defun slot-definition-location (slot)
  "Return the integer location of SLOT in its class — modus doesn't
   precompute these, so callers that need a constant location must
   look it up via %clos-slot-index themselves."
  (declare (ignore slot))
  nil)

(defun nstring-parse-start-end (args len)
  "Parse :start/:end keyword args from ARGS plist. Returns (start . end).
   Per CLHS §3.4.1.4: an odd-length plist, an unknown keyword (with
   :allow-other-keys NIL/absent), or :end with a NIL-trailing pair
   signals PROGRAM-ERROR.  ANSI tests like NSTRING-UPCASE.ERROR.5
   call (NSTRING-UPCASE str :BAD T) expecting that to signal."
  (let ((start 0) (end len)
        (allow-other-keys nil) (aok-set nil))
    ;; First pass: probe for :allow-other-keys (CLHS §3.4.1.4.1.1.2:
    ;; leftmost wins).
    (let ((p args))
      (loop (when (null p) (return))
        (when (and (not aok-set) (eq (car p) :allow-other-keys))
          (setq allow-other-keys (and (consp (cdr p)) (cadr p)))
          (setq aok-set t))
        (setq p (cdr p))))
    (let ((cur args))
      (loop
        (when (null cur) (return nil))
        ;; Odd plist — keyword with no value.
        (when (null (cdr cur)) (%signal-program-error))
        (let ((key (car cur)) (val (cadr cur)))
          (cond
            ((eq key :start) (when val (setq start val)))
            ((eq key :end)   (when val (setq end val)))
            ((eq key :allow-other-keys) nil)
            (t (unless allow-other-keys (%signal-program-error)))))
        (setq cur (cddr cur))))
    (cons start end)))

(defun nstring-upcase-raw (str start end)
  "Internal: upcase chars in STR from START to END."
  (let ((i start))
    (loop
      (when (>= i end) (return str))
      (let ((ch (%ensure-char-code (aref str i))))   ; AREF→char; want raw code
        (when (lower-case-p (code-char ch))
          (aset str i (%code-upcase ch))))
      (setq i (+ i 1)))))

(defun nstring-downcase-raw (str start end)
  "Internal: downcase chars in STR from START to END."
  (let ((i start))
    (loop
      (when (>= i end) (return str))
      (let ((ch (%ensure-char-code (aref str i))))   ; AREF→char; want raw code
        (when (upper-case-p (code-char ch))
          (aset str i (%code-downcase ch))))
      (setq i (+ i 1)))))

(defun nstring-capitalize-raw (str start end)
  "Internal: capitalize chars in STR from START to END."
  (let ((i start) (in-word nil))
    (loop
      (when (>= i end) (return str))
      (let ((ch (%ensure-char-code (aref str i))))   ; AREF→char; want raw code
        (if (alphanumericp (code-char ch))
            (if in-word
                (when (upper-case-p (code-char ch))
                  (aset str i (%code-downcase ch)))
                (progn
                  (when (lower-case-p (code-char ch))
                    (aset str i (%code-upcase ch)))
                  (setq in-word t)))
            (setq in-word nil)))
      (setq i (+ i 1)))))

(defun nstring-upcase (str &rest args)
  "Destructive upcase — modifies STR in place, with :start/:end support."
  (let ((len (array-length str)))
    (let ((bounds (nstring-parse-start-end args len)))
      (nstring-upcase-raw str (car bounds) (cdr bounds))
      str)))

(defun nstring-downcase (str &rest args)
  "Destructive downcase — modifies STR in place, with :start/:end support."
  (let ((len (array-length str)))
    (let ((bounds (nstring-parse-start-end args len)))
      (nstring-downcase-raw str (car bounds) (cdr bounds))
      str)))

(defun nstring-capitalize (str &rest args)
  "Destructive capitalize — modifies STR in place, with :start/:end support."
  (let ((len (array-length str)))
    (let ((bounds (nstring-parse-start-end args len)))
      (nstring-capitalize-raw str (car bounds) (cdr bounds))
      str)))
;;; ============================================================
;;; Native multi-dim array (MDA) header — Phase 1 foundation
;;;
;;; Subtag #x34, 7 slots: [rank dims fp displaced-to disp-offset etype data]
;;;
;;; Every multi-dimensional, adjustable, fill-pointer or displaced array is
;;; one of these; the cons-based wrappers it replaced are gone, and a cons
;;; is never an array.
;;;
;;; Probes 56400+ exercise %alloc-mda + the accessors + reader-fn
;;; recognition.
;;; ============================================================

(defun %mda-p (x)
  "True iff X is a native multi-dim array header (subtag #x34).
   Note: DON'T early-out on (stringp x) — my new compile-prim-stringp
   recognizes MDA-with-string-data as a string, which would create
   mutual recursion (%mda-p → stringp → %mda-stringp → %mda-p).  The
   subtag check is fast and unambiguous; the leading non-object filters
   are enough to keep it cheap on the hot common-non-object path."
  (cond
    ((null x) nil)
    ((eq x t) nil)
    ((fixnump x) nil)
    ((consp x) nil)
    ((characterp x) nil)
    (t (= (obj-subtag x) #x34))))

;; All MDA accessors use %prim-aref / %prim-aset directly — they read
;; the HEADER slots of the MDA object, not the underlying data vector.
;; The generic aref/aset operators have an MDA fast path that redirects
;; through %mda-data, so using them here would create a recursion:
;; (%mda-data m) → (aref m 6) → MDA fast path → (%mda-data m) again.
(defun %mda-rank      (m) (%prim-aref m 0))
(defun %mda-dims      (m) (%prim-aref m 1))
(defun %mda-fp        (m) (%prim-aref m 2))
(defun %mda-displaced (m) (%prim-aref m 3))
(defun %mda-offset    (m) (%prim-aref m 4))
(defun %mda-etype     (m) (%prim-aref m 5))
(defun %mda-data      (m) (%prim-aref m 6))

;;; A one-dimensional array of element type NIL (MAKE-ARRAY's NIL-ELT): an MDA
;;; header with etype NIL over string storage.  SIMPLE when it has no fill
;;; pointer and is neither displaced nor adjustable (offset slot :ADJUSTABLE).
(defun %mda-simple-p (a)
  "A, an array with a header, is a SIMPLE-ARRAY: no fill pointer, not displaced, and not made :ADJUSTABLE.
   A vector has a header only if it was one of those, but for the bit and NIL vectors, whose header says."
  (and (null (%mda-fp a)) (null (%mda-displaced a)) (not (eq (%mda-offset a) :adjustable))
       (or (not (eql (%mda-rank a) 1)) (%mda-bit-p a) (null (%mda-etype a)))))
(defun %nil-vector-p (x)
  (and (%mda-p x) (null (%mda-etype x)) (eql (%mda-rank x) 1)))
(defun %simple-nil-vector-p (x)
  (and (%nil-vector-p x) (null (%mda-fp x)) (null (%mda-displaced x))
       (not (eq (%mda-offset x) :adjustable))))

;;; PACKED BIT ARRAYS.  An array of element type BIT is an MDA header (etype
;;; slot = the symbol BIT) whose data is a simple-vector of FIXNUMS each
;;; holding 16 elements, LSB first, the unused high bits of the last word kept
;;; zero (16, not 32 or 62: every word is a fixnum on the 30-bit towers too, and
;;; the index split is a constant shift and mask).  Every element access on an
;;; MDA asks %MDA-BIT-P before the raw read.  It used to be a plain
;;; simple-vector of the fixnums 0 and 1 -- a word per bit, BIT-VECTOR-P
;;; decided by scanning the CONTENTS, so (vector 0 1) was a bit-vector and
;;; #*0101 printed as #(0 1 0 1) -- and the bit-wise operations ran 950x
;;; slower than SBCL's word-at-a-time ones.
(defun %mda-bit-p (m) (eq (%prim-aref m 5) 'bit))
(defun %bit-mask16 (k)
  (case k (0 1) (1 2) (2 4) (3 8) (4 16) (5 32) (6 64) (7 128)
          (8 256) (9 512) (10 1024) (11 2048) (12 4096) (13 8192) (14 16384) (t 32768)))
(defun %bit-store-ref (d i)
  (declare (optimize (speed 3)))
  (logand (ash (%word-aref d (ash i -4)) (- 0 (logand i 15))) 1))
(defun %bit-store-set (d i v)
  (declare (optimize (speed 3)))
  (let* ((j (ash i -4)) (m (ash 1 (logand i 15))) (w (%word-aref d j)))
    (setf (svref d j) (if (eql v 0) (logand w (logxor 65535 m)) (logior w m)))
    v))
(defun %make-bit-store (nbits)
  "A zeroed store for NBITS bits: one fixnum word per 16."
  (make-array (max 1 (ash (+ nbits 15) -4))))
(defun %pack-bits (src n)
  "A bit store holding elements 0 .. N-1 of the generic 0/1 vector SRC."
  (let ((d (%make-bit-store n)) (i 0))
    (loop (when (>= i n) (return d))
      (unless (eql (%prim-aref src i) 0) (%bit-store-set d i 1))
      (setq i (+ i 1)))))
(defun %bit-mda-unpack (m)
  "A simple-vector of the 0/1 elements of the rank-1 bit array M, to its
   fill pointer (the printer's and the test harness's view)."
  (let* ((n (length m)) (v (make-array n)) (i 0))
    (loop (when (>= i n) (return v))
      (aset v i (aref m i))
      (setq i (+ i 1)))))

(defun %mda-set-fp        (m v) (%prim-aset m 2 v))
(defun %mda-set-displaced (m v) (%prim-aset m 3 v))
(defun %mda-set-offset    (m v) (%prim-aset m 4 v))

(defun %mda-stringp (x)
  "Called from compile-stringp's emitted cond when the input is neither
   a cons nor a primitive string.  Returns T iff X is a
   native MDA whose data slot is a string (char-element-typed).  This
   function is only called on guaranteed non-cons inputs."
  ;; A DISPLACED MDA's storage is its target, which may itself be an MDA
  ;; (a character array displaced to a character array) -- follow the chain,
  ;; or (stringp displaced-string) was NIL (upstream SXHASH.21).
  (cond
    ((%mda-p x)
     (let ((d (%mda-data x)))
       (cond ((null d) (let ((tg (%mda-displaced x))) (and tg (stringp tg))))
             ((%prim-stringp d) t)
             ((%mda-p d) (%mda-stringp d))
             (t nil))))
    (t nil)))

(defun %array-raw-length (arr)
  "Like array-length but ignores fill-pointer — returns the underlying
   storage capacity.  Used by array-in-bounds-p which per CLHS checks
   against the array's full dimension, not the fp-truncated length.
   For MDA, walks the dim list (NOT data slot — displaced MDAs share
   data with a larger underlying)."
  (cond
    ((%mda-p arr) (%array-raw-length-mda arr))
    ((consp arr) (%signal-type-error arr 'array))
    (t (%prim-array-length arr))))

(defun %array-in-bounds-multi (arr indices)
  "Multi-subscript array-in-bounds-p.  For native MDA, walks dims
   against indices: each index must be a non-negative integer < its
   corresponding dimension.  For non-MDA, returns T (per the prior
   stub behavior — multi-sub on non-MDA isn't really meaningful)."
  (cond
    ((%mda-p arr)
     (let ((dims (%mda-dims arr))
           (subs indices)
           (ok t))
       (loop
         (when (or (null dims) (null subs) (not ok)) (return ok))
         (let ((sub (car subs)) (d (car dims)))
           (when (or (not (integerp sub)) (< sub 0) (>= sub d))
             (setq ok nil)))
         (setq dims (cdr dims))
         (setq subs (cdr subs)))
       ;; both dims and subs must be exhausted together
       (and ok (null dims) (null subs))))
    (t t)))

(defun %mda-array-length (x)
  "MDA-aware replacement for raw %prim-array-length called from
   compile-array-length on non-cons inputs.  For an MDA: fp first,
   else the MDA's own dim product (NOT the data slot's length —
   displaced MDAs share data with a larger underlying, so data
   length would over-iterate).  Non-MDA arrays return
   %prim-array-length verbatim."
  (cond
    ((%mda-p x)
     (let ((fp (%mda-fp x)))
       (cond
         (fp fp)
         (t (let ((dims (%mda-dims x)) (total 1))
              (loop (when (null dims) (return total))
                (setq total (* total (car dims)))
                (setq dims (cdr dims))))))))
    (t (%prim-array-length x))))

(defun %array-raw-length-mda (x)
  "Like %array-raw-length but resolves MDA dims (NOT fp, NOT data)
   — used inside %array-raw-length so that array-in-bounds-p sees
   the array's declared dim, not the underlying displaced storage."
  (let ((dims (%mda-dims x)) (total 1))
    (loop (when (null dims) (return total))
      (setq total (* total (car dims)))
      (setq dims (cdr dims)))))

(defun %alloc-mda (rank dims fp displaced offset etype data)
  "Allocate a native multi-dim array header object and fill all 7
   slots.  RANK is a non-negative integer (0 for scalar arrays), DIMS
   is the list of dimensions (NIL for 0-dim), FP is a fill-pointer or
   NIL, DISPLACED is the underlying array we're displaced to or NIL,
   OFFSET is the displacement offset (0 if not displaced), ETYPE is
   the element-type designator (T for general), DATA is the underlying
   1-D vector holding the flat storage in row-major order.

   Slot writes use %prim-aset to bypass the MDA fast path in
   compile-aset — otherwise this would recurse: the fast path checks
   (%mda-displaced m) which reads slot 3, but slot 3 is uninitialized
   here until our own aset writes it."
  (let ((m (%alloc-mda-raw)))
    (%prim-aset m 0 rank)
    (%prim-aset m 1 dims)
    (%prim-aset m 2 fp)
    (%prim-aset m 3 displaced)
    (%prim-aset m 4 offset)
    (%prim-aset m 5 etype)
    (%prim-aset m 6 data)
    m))

(defun %mda-row-major-index (dims subs)
  "Compute row-major linear index for SUBS against DIMS.  Returns
   the integer slot index in the underlying data vector.  Both DIMS
   and SUBS are lists of equal length; this is the inner of
   `(array-row-major-index a s1 s2 …)` and the helper that drives
   multi-subscript AREF/ASET on an MDA.

   Algorithm: for dims (D0 D1 D2 …), subs (s0 s1 s2 …), the index is
       s0 * (D1*D2*…) + s1 * (D2*…) + … + sN-1.
   Computed by walking dims and subs in parallel, with `tail-product`
   recomputed from a pass that pre-sums dim products."
  (let ((idx 0) (cur-d dims) (cur-s subs) (axis 0))
    (loop
      (when (null cur-d) (return idx))
      ;; each subscript within its own dimension (only the row-major index was
      ;; ever checked, against the data's length: (aref a 0 4) of a 3x4 array
      ;; read element (1 0))
      (unless (and (integerp (car cur-s)) (>= (car cur-s) 0) (< (car cur-s) (car cur-d)))
        (error "Invalid index ~s for axis ~d of an array of dimensions ~s, should be a non-negative integer below ~d."
               (car cur-s) axis dims (car cur-d)))
      (setq axis (+ axis 1))
      ;; tail-product = product of dims AFTER the current one
      (let ((tail 1) (rest (cdr cur-d)))
        (loop (when (null rest) (return nil))
          (setq tail (* tail (car rest)))
          (setq rest (cdr rest)))
        (setq idx (+ idx (* (car cur-s) tail))))
      (setq cur-d (cdr cur-d))
      (setq cur-s (cdr cur-s)))))

;; A single-subscript element access that also knows the packed
;; single-float vector (#x12).  compile-prim-aref stays lean (u8/word only,
;; every struct-slot access goes through it), so the #x12 case lives here,
;; on the MDA / displaced / multi-subscript path where a packed vector is
;; reached as raw data.  (%prim-aref of a #x12 vector would read a lane as
;; a word — a displaced view onto a single-float array read 0.)
(defun %elt-ref1 (a i)
  (if (and (not (consp a)) (not (%mda-p a)) (eq (obj-subtag a) #x12))
      (%f32-aref a i)
      (%prim-aref a i)))
(defun %elt-set1 (a i v)
  (if (and (not (consp a)) (not (%mda-p a)) (eq (obj-subtag a) #x12))
      (%f32-aset a i v)
      (%prim-aset a i v)))

(defun %aref-multi (a &rest subs)
  "Multi-subscript AREF.  For an MDA (subtag #x34), compute row-major
   index from SUBS + the MDA's dims, then ref the underlying data
   vector (honouring displaced-to + offset if set).  Falls back to
   the single-sub path (%elt-ref1) for non-MDA inputs."
  (cond
    ((%mda-p a)
     (let* ((dims (%mda-dims a))
            (idx (cond
                   ((null dims) 0)             ; 0-dim — single slot
                   ((null (cdr subs)) (car subs))  ; 1-D fast path
                   (t (%mda-row-major-index dims subs))))
            (disp (%mda-displaced a)))
       (if disp
           (let ((off (%mda-offset a)))
             (if (%mda-p disp)
                 (apply #'%aref-multi disp (+ idx off) nil)
                 (%elt-ref1 disp (+ idx off))))
           (if (%mda-bit-p a)
               (%bit-store-ref (%mda-data a) idx)
               (%elt-ref1 (%mda-data a) idx)))))
    ((consp a) (%signal-type-error a 'array))
    ;; Non-MDA — single-sub semantic only.
    ((null (cdr subs)) (%elt-ref1 a (car subs)))
    ;; Multi-sub on a non-MDA: shouldn't normally happen.  Take the
    ;; first sub as the index (matches the historical pre-MDA
    ;; behavior where multi-sub forms got the trailing subs dropped).
    (t (%elt-ref1 a (car subs)))))

;;; The rank-2 / rank-3 fast paths read the MDA's header slots with %SLOT-REF
;;; (one unchecked load; %MDA-P has just proved the header) rather than
;;; %PRIM-AREF, whose u8/word dispatch and length check cost ~35 x64
;;; instructions a slot: 2-D AREF was ~530 instructions an element, 36x
;;; SBCL on cl-bench 2D-ARRAYS.  Served in place: a non-displaced MDA of the
;;; right rank whose data is a general (#x32) vector and whose element type
;;; is not BIT (bit data is #x32 too, packed 16 to a word).  Everything else --
;;; displaced, bits, strings, u8 or single-float data, a non-fixnum subscript
;;; -- takes %AREF-MULTI-PUBLIC / %ASET-MULTI unchanged.
;;; Slots: 0 rank, 1 dims, 3 displaced-to, 5 element type, 6 data (%ALLOC-MDA).
;;; (Spelled out in each function: image sources define no macros.)
;;; EACH SUBSCRIPT IN ITS OWN DIMENSION: the fast paths checked only the row-major
;;; index against the data's length, so (aref a 0 4) of a 3x4 array read element
;;; (1 0) where it must signal.  Out of range goes to the general path, which does.
(defun %subscripts-in-p (dims i j k)
  (and (>= i 0) (< i (car dims))
       (>= j 0) (< j (car (cdr dims)))
       (or (null k) (and (>= k 0) (< k (car (cdr (cdr dims))))))))

;;; Bits, displaced arrays and the other packed kinds: the same index, then the
;;; element where it lives.  They took the &REST path -- a list, APPLY, a walk of
;;; the dimensions, and all of it again for the array displaced to -- 206 ns to
;;; read a pixel of cortez's screen and 177 to write one.
(defun %mda-elt (a idx)
  "Element IDX, row-major and already within A, of the MDA A as %AREF-MULTI gives it."
  (loop
    (let ((disp (%slot-ref a 3)))
      (when (null disp)
        (return (if (eq (%slot-ref a 5) 'bit)
                    (%bit-store-ref (%slot-ref a 6) idx)
                    (%elt-ref1 (%slot-ref a 6) idx))))
      (setq idx (+ idx (%mda-offset a)))
      (unless (%mda-p disp) (return (%elt-ref1 disp idx)))
      (setq a disp))))

(defun %mda-elt-set (a idx val)
  "Store VAL as %ASET-MULTI does: a character goes into a string's store as its code."
  (let ((v val))
    (loop
      (when (and (characterp v) (%prim-stringp (%slot-ref a 6))) (setq v (char-code v)))
      (let ((disp (%slot-ref a 3)))
        (when (null disp)
          (if (eq (%slot-ref a 5) 'bit)
              (%bit-store-set (%slot-ref a 6) idx v)
              (%elt-set1 (%slot-ref a 6) idx v))
          (return val))
        (setq idx (+ idx (%mda-offset a)))
        (unless (%mda-p disp) (%elt-set1 disp idx v) (return val))
        (setq a disp)))))

(defun %mda-elt-public (a idx)
  "%MDA-ELT, a string's element as a character (%AREF-MULTI-PUBLIC)."
  (let ((raw (%mda-elt a idx)))
    (if (and (integerp raw) (%prim-stringp (%slot-ref a 6))) (code-char raw) raw)))

(defun %aref2 (a i j)
  "Two-subscript AREF without &rest/APPLY: a rank-2 MDA on the fast path above
   is served in place, everything else goes through %aref-multi-public."
  (if (and (fixnump i) (fixnump j) (%mda-p a) (eq (%slot-ref a 0) 2) (null (%slot-ref a 3))
           (%prim-simple-vector-p (%slot-ref a 6)) (not (eq (%slot-ref a 5) 'bit))
           (%subscripts-in-p (%slot-ref a 1) i j nil))
      (%word-aref (%slot-ref a 6) (+ (* i (car (cdr (%slot-ref a 1)))) j))
      (if (and (fixnump i) (fixnump j) (%mda-p a) (eq (%slot-ref a 0) 2)
               (%subscripts-in-p (%slot-ref a 1) i j nil))
          (%mda-elt-public a (+ (* i (car (cdr (%slot-ref a 1)))) j))
          (%aref-multi-public a i j))))

(defun %aset2 (a val i j)
  "Two-subscript ASET counterpart of %aref2; returns VAL."
  (if (and (fixnump i) (fixnump j) (%mda-p a) (eq (%slot-ref a 0) 2) (null (%slot-ref a 3))
           (%prim-simple-vector-p (%slot-ref a 6)) (not (eq (%slot-ref a 5) 'bit))
           (%subscripts-in-p (%slot-ref a 1) i j nil))
      (progn (%word-aset (%slot-ref a 6) (+ (* i (car (cdr (%slot-ref a 1)))) j) val) val)
      (if (and (fixnump i) (fixnump j) (%mda-p a) (eq (%slot-ref a 0) 2)
               (%subscripts-in-p (%slot-ref a 1) i j nil))
          (%mda-elt-set a (+ (* i (car (cdr (%slot-ref a 1)))) j) val)
          (%aset-multi a val i j))))

(defun %aref3 (a i j k)
  "Three-subscript AREF without &rest/APPLY, as %AREF2.  (Rank 3 went through
   the &rest path, APPLY, NREVERSE and a dims walk per access: 400 ns,
   cl-bench 3D-ARRAYS 162x.)"
  (if (and (fixnump i) (fixnump j) (fixnump k) (%mda-p a) (eq (%slot-ref a 0) 3) (null (%slot-ref a 3))
           (%prim-simple-vector-p (%slot-ref a 6)) (not (eq (%slot-ref a 5) 'bit))
           (%subscripts-in-p (%slot-ref a 1) i j k))
      (let ((dims (cdr (%slot-ref a 1))))
        (%word-aref (%slot-ref a 6) (+ (* (+ (* i (car dims)) j) (car (cdr dims))) k)))
      (if (and (fixnump i) (fixnump j) (fixnump k) (%mda-p a) (eq (%slot-ref a 0) 3)
               (%subscripts-in-p (%slot-ref a 1) i j k))
          (let ((dims (cdr (%slot-ref a 1))))
            (%mda-elt-public a (+ (* (+ (* i (car dims)) j) (car (cdr dims))) k)))
          (%aref-multi-public a i j k))))

(defun %aset3 (a val i j k)
  "Three-subscript ASET counterpart of %AREF3; returns VAL."
  (if (and (fixnump i) (fixnump j) (fixnump k) (%mda-p a) (eq (%slot-ref a 0) 3) (null (%slot-ref a 3))
           (%prim-simple-vector-p (%slot-ref a 6)) (not (eq (%slot-ref a 5) 'bit))
           (%subscripts-in-p (%slot-ref a 1) i j k))
      (let ((dims (cdr (%slot-ref a 1))))
        (%word-aset (%slot-ref a 6) (+ (* (+ (* i (car dims)) j) (car (cdr dims))) k) val)
        val)
      (if (and (fixnump i) (fixnump j) (fixnump k) (%mda-p a) (eq (%slot-ref a 0) 3)
               (%subscripts-in-p (%slot-ref a 1) i j k))
          (let ((dims (cdr (%slot-ref a 1))))
            (%mda-elt-set a (+ (* (+ (* i (car dims)) j) (car (cdr dims))) k) val))
          (%aset-multi a val i j k))))

(defun %aref-multi-public (a &rest subs)
  "Public multi-subscript AREF: like %aref-multi but lifts a string-typed
   element (raw char-CODE in the u8 store) to a CHARACTER, matching the
   single-subscript public AREF.  Used by compile-aref-form for the 0-sub
   and ≥2-sub cases.  Non-string arrays return the raw element unchanged."
  (let ((raw (apply #'%aref-multi a subs))
        ;; String-ness: native MDA with string data, or a plain string
        ;; passed straight through %aref-multi.
        (str-p (cond
                 ((%mda-p a) (%prim-stringp (%mda-data a)))
                 ((consp a) nil)
                 ((not (fixnump a)) (%prim-stringp a))
                 (t nil))))
    (if (and str-p (integerp raw)) (code-char raw) raw)))

(defun %aset-multi (a val &rest subs)
  "Multi-subscript ASET.  Value-first (val before subs) to make the
   &rest binding clean.  Compile-time dispatcher rearranges
   `(aset a i j val)` into `(%aset-multi a val i j)`.

   Returns VAL (matching aset's convention)."
  (cond
    ((%mda-p a)
     (let* ((dims (%mda-dims a))
            (idx (cond
                   ((null dims) 0)
                   ((null (cdr subs)) (car subs))
                   (t (%mda-row-major-index dims subs))))
            (disp (%mda-displaced a))
            ;; (setf (aref STRING-MDA …) ch): coerce a CHARACTER to its
            ;; char-CODE before the u8 store (mirrors single-sub ASET).
            (sto (if (and (characterp val) (%prim-stringp (%mda-data a)))
                     (char-code val) val)))
       (if disp
           (let ((off (%mda-offset a)))
             (if (%mda-p disp)
                 (apply #'%aset-multi disp sto (+ idx off) nil)
                 (%elt-set1 disp (+ idx off) sto)))
           (if (%mda-bit-p a)
               (%bit-store-set (%mda-data a) idx sto)
               (%elt-set1 (%mda-data a) idx sto)))
       val))
    ((consp a) (%signal-type-error a 'array))
    ;; Non-MDA: single-sub semantic only.
    (t
     (%elt-set1 a (car subs) (%aset-store-val a val))
     val)))

(defun array-dimension (a n)
  (cond
    ;; Native MDA: rank/dims are in the header.
    ((%mda-p a)
     (let ((dims (%mda-dims a)) (i 0))
       (loop
         (when (null dims) (return 0))
         (when (= i n) (return (car dims)))
         (setq dims (cdr dims))
         (setq i (+ i 1)))))
    ((not (arrayp a)) (%signal-type-error a 'array))
    ((= n 0) (array-length a))
    (t (%signal-type-error n '(integer 0 0)))))
(defun array-total-size (a)
  ;; CLHS: signal TYPE-ERROR on non-array.
  (cond
    ((%mda-p a)
     ;; Walk dims (NOT data length — for displaced MDAs data slot
     ;; holds the displaced-to target which may be larger).
     (let ((dims (%mda-dims a)) (total 1))
       (loop (when (null dims) (return total))
         (setq total (* total (car dims)))
         (setq dims (cdr dims)))))
    ((stringp a) (array-length a))
    ((arrayp a) (array-length a))
    (t (error 'type-error :datum a :expected-type 'array))))
(defun array-rank (a)
  ;; CLHS: signal TYPE-ERROR if A is not an array (CLHS array-rank).
  ;; Without this guard, (array-rank NIL) silently returned 1 — defeats
  ;; the (handler-case ... (error (c) t)) tests in array-rank.lsp 19851/2.
  (cond
    ((%mda-p a) (%mda-rank a))
    ((stringp a) 1)
    ((arrayp a) 1)
    (t (error 'type-error :datum a :expected-type 'array))))
(defun adjustable-array-p (a)
  "True iff A is adjustable.
   Native MDA #x34: per CL we can return T (adjustability is allowed)
   but to match the suite's expectations we only return T for MDAs that
   have a fp or were created with explicit adjustable hint.  Pragmatic:
   any MDA is adjustable by construction (slot setters can mutate).

   CLHS: signals TYPE-ERROR on non-array input (adjustable-array-p.lsp
   tests 19722/3)."
  (cond
    ;; a bit array is only "adjustable" when it carries a fill pointer or a
    ;; displacement: every bit-vector is an MDA, and a plain one is simple
    ((%mda-p a) (if (%mda-bit-p a)
                    (if (or (%mda-fp a) (%mda-displaced a) (eq (%mda-offset a) :adjustable)) t nil)
                    t))
    ((stringp a) nil)
    ((arrayp a) nil)
    (t (error 'type-error :datum a :expected-type 'array))))


(defun %check-array (a)
  (if (arrayp a) a (error 'type-error :datum a :expected-type 'array)))

(defun array-displacement (a)
  "Return (values displaced-to displaced-index-offset) or (values nil 0)."
  (%check-array a)
  ;; Native MDA: read displaced-to + offset from header slots.
  (cond
    ((%mda-p a) (if (%mda-displaced a)
                    (values (%mda-displaced a) (%mda-offset a))
                    (values nil 0)))
    (t (values nil 0))))

(defun %mda-nd-total (dims)
  "Product of DIMS (a dimension list)."
  (let ((total 1) (cur dims))
    (loop (when (null cur) (return total))
      (setq total (* total (car cur)))
      (setq cur (cdr cur)))))

(defun %mda-nd-index-in-bounds (subs dims)
  "T iff every sub in SUBS is < its corresponding dim in DIMS."
  (let ((s subs) (d dims) (ok t))
    (loop (when (or (null s) (null d) (not ok)) (return ok))
      (when (>= (car s) (car d)) (setq ok nil))
      (setq s (cdr s)) (setq d (cdr d)))))

(defun %mda-nd-next-subs (subs dims)
  "Increment the multi-subscript SUBS (a list) odometer-style against DIMS.
   Returns the next subs list, or NIL when the odometer wraps (done).
   Both SUBS and DIMS are same-length lists; least-significant is rightmost."
  (let ((rsubs (reverse subs)) (rdims (reverse dims))
        (carry 1) (out nil))
    (loop (when (null rsubs) (return nil))
      (let ((v (+ (car rsubs) carry)) (d (car rdims)))
        (if (>= v d)
            (progn (setq out (cons 0 out)) (setq carry 1))
            (progn (setq out (cons v out)) (setq carry 0))))
      (setq rsubs (cdr rsubs)) (setq rdims (cdr rdims)))
    (if (= carry 1) nil out)))

(defun %adjust-mda-nd (a new-dims args)
  "Adjust a rank≥2 MDA to NEW-DIMS, in place (eq holds — MDA headers are
   mutable).  Per CLHS, elements at multi-subscripts in-bounds for BOTH the
   old and new arrays are retained; the rest get :initial-element (or are
   left default).  Honors :initial-contents (row-major flatten) and
   :initial-element.  Displacement/fill-pointer on rank≥2 not handled."
  (let ((init-elem :unset) (init-contents :unset) (etype :unset)
        (cur args))
    (loop (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (cond
          ((eq k :initial-element)  (setq init-elem v))
          ((eq k :initial-contents) (setq init-contents v))
          ((eq k :element-type)     (setq etype v))))
      (setq cur (cddr cur)))
    (let* ((old-dims (%mda-dims a))
           (old-data (%adjust-old-data a))
           (str-data (stringp old-data))
           (new-total (%mda-nd-total new-dims))
           (sz (if (= new-total 0) 1 new-total))
           (new-data (cond
                       ((and (not (eq etype :unset))
                             (or (eq etype 'character) (eq etype 'base-char)))
                        (%make-string-array sz))
                       (str-data (%make-string-array sz))
                       ;; a packed double store stays one (#x18)
                       ((%f64-bare-p old-data) (%make-f64-vector sz))
                       (t (make-array sz)))))
      (cond
        ;; :initial-contents — flatten nested lists row-major into new-data.
        ((not (eq init-contents :unset))
         (%mda-fill-contents-flat new-data init-contents new-dims))
        (t
         ;; Walk every new multi-subscript; copy old value when in-bounds for
         ;; old, else fill with init-elem (when given).
         (let ((subs nil) (nd new-dims))
           ;; initialise subs to all-zeros of new rank
           (loop (when (null nd) (return nil))
             (setq subs (cons 0 subs)) (setq nd (cdr nd)))
           (setq subs (reverse subs))
           (when (> new-total 0)
             (let ((ni 0))
               (loop
                 (let ((val (cond
                              ((%mda-nd-index-in-bounds subs old-dims)
                               (apply #'%aref-multi a subs))
                              ((not (eq init-elem :unset))
                               (if (and str-data (characterp init-elem))
                                   (char-code init-elem) init-elem))
                              (t (if str-data 0 nil)))))
                   (aset new-data ni val))
                 (setq ni (+ ni 1))
                 (let ((nxt (%mda-nd-next-subs subs new-dims)))
                   (when (null nxt) (return nil))
                   (setq subs nxt))))))))
      ;; Commit: data ← new-data, dims ← new-dims, rank ← length, drop
      ;; displacement (we materialised fresh storage).
      (%prim-aset a 6 (%adjust-new-data a new-data sz))
      (%prim-aset a 1 new-dims)
      (%prim-aset a 0 (length new-dims))
      (%prim-aset a 3 nil)
      (%prim-aset a 4 0)
      a)))

(defun %check-displacement (to n offset)
  "An array of N elements displaced to TO at OFFSET lies within it (CLHS MAKE-ARRAY,
   ADJUST-ARRAY); without this the first access past the end said so, or nothing did."
  (when (> (+ n offset) (array-total-size to))
    (error 'simple-error :format-control "The :DISPLACED-TO array is too small: ~D element~:P at offset ~D of ~D"
                         :format-arguments (list n offset (array-total-size to)))))

(defun %displace-mda (a dims to offset)
  "Point the header A at TO from OFFSET on, as an array of dimensions DIMS.  The data slot is TO
   as well, as %ALLOC-MDA's caller makes it: left as it was, the next ADJUST-ARRAY copied A's
   elements out of the storage before this."
  (%check-displacement to (%mda-nd-total dims) offset)
  (%prim-aset a 0 (length dims))
  (%prim-aset a 1 dims)
  (%prim-aset a 3 to)
  (%prim-aset a 4 offset)
  (%prim-aset a 6 to)
  a)

(defun %adjust-mda-0d (a args)
  "ADJUST-ARRAY of a rank-0 MDA to rank 0 (see ADJUST-ARRAY)."
  (let ((displaced-to nil) (displaced-offset 0)
        (init-contents :unset) (cur args))
    (loop (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (cond
          ((eq k :displaced-to)            (setq displaced-to v))
          ((eq k :displaced-index-offset)  (setq displaced-offset v))
          ((eq k :initial-contents)        (setq init-contents v))))
      (setq cur (cddr cur)))
    (if displaced-to
        (%displace-mda a nil displaced-to displaced-offset)
        (let ((new-data (make-array 1)))
          (aset new-data 0 (if (eq init-contents :unset) (aref a) init-contents))
          (%prim-aset a 6 new-data)
          (%prim-aset a 3 nil) (%prim-aset a 4 0)))
    (%prim-aset a 1 nil)
    a))

(defun %adjust-mda-1d (a new-size args)
  "Adjust a rank-1 MDA in place: realloc data when growing, copy old
   contents, honor :initial-element / :initial-contents / :fill-pointer
   / :displaced-to.  Returns A (eq holds — MDAs are always adjustable
   in our impl since the header is mutable)."
  ;; NEW-SIZE bounds every fill loop below: a non-integer here is an overrun
  ;; of new-data, not a wrong answer, so refuse it outright.
  (unless (and (integerp new-size) (>= new-size 0))
    (%signal-type-error new-size 'unsigned-byte))
  (let ((displaced-to nil) (displaced-offset 0)
        (fp-arg :unset) (init-elem :unset) (init-contents :unset)
        (cur args))
    (loop (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (cond
          ((eq k :displaced-to)            (setq displaced-to v))
          ((eq k :displaced-index-offset)  (setq displaced-offset v))
          ((eq k :fill-pointer)            (setq fp-arg v))
          ((eq k :initial-element)         (setq init-elem v))
          ((eq k :initial-contents)        (setq init-contents v))))
      (setq cur (cddr cur)))
    ;; :INITIAL-CONTENTS may be any sequence (a string, a bit vector) --
    ;; walked as a list below (upstream ADJUST-ARRAY.BIT-VECTOR.3/.4).
    (when (and (not (eq init-contents :unset)) (vectorp init-contents))
      (setq init-contents (coerce init-contents 'list)))
    (let* ((old-data (%adjust-old-data a))
           ;; Logical length / displacement offset of the array's CURRENT
           ;; view.  For a displaced source, old-data is the displaced-to
           ;; target and we must apply %mda-offset when copying, reading at
           ;; most the source array's own declared dim-0 (not the larger
           ;; target's length).  adjust-array.11 / .adjustable.11.
           (old-off  (if (%mda-displaced a) (%mda-offset a) 0))
           (old-dim0 (let ((d (%mda-dims a))) (if (consp d) (car d) (array-length old-data))))
           (old-len  (array-length old-data))
           (str-data (or (stringp old-data)
                         (and (%mda-displaced a) (stringp (%mda-displaced a)))))
           ;; Allocate new data of exactly new-size (preserve elt type).  A byte
           ;; vector keeps a byte store: it used to get a word per element on its
           ;; first grow, and then missed every byte fast path (cram's window).
           (new-data (cond
                       (displaced-to nil)
                       (str-data (%make-string-array new-size))
                       ((%prim-u8-vector-p old-data)
                        (make-array new-size :element-type '(unsigned-byte 8)))
                       ;; ... and a packed double store a packed double store (#x18)
                       ((%f64-bare-p old-data) (%make-f64-vector new-size))
                       (t (make-array new-size)))))
      (cond
        (displaced-to
         (%displace-mda a (list new-size) displaced-to displaced-offset))
        ((not (eq init-contents :unset))
         (let ((i 0) (lst init-contents))
           (loop (when (>= i new-size) (return))
             (when (consp lst)
               (aset new-data i (car lst))
               (setq lst (cdr lst)))
             (setq i (+ i 1))))
         (%prim-aset a 6 (%adjust-new-data a new-data new-size))
         (%prim-aset a 3 nil) (%prim-aset a 4 0))
        ((not (eq init-elem :unset))
         (let ((i 0)
               (store (if (and str-data (characterp init-elem))
                          (char-code init-elem) init-elem)))
           (loop (when (>= i new-size) (return))
             (if (< i old-dim0)
                 (aset new-data i (aref old-data (+ old-off i)))
                 (aset new-data i store))
             (setq i (+ i 1))))
         (%prim-aset a 6 (%adjust-new-data a new-data new-size))
         (%prim-aset a 3 nil) (%prim-aset a 4 0))
        (t
         (let ((n (if (< old-dim0 new-size) old-dim0 new-size)))
           (cond ((%bulk-copy-u8-ok-p new-data old-data)
                  (%bulk-copy-u8 new-data 0 old-data old-off n))
                 ((%bulk-copy-ok-p new-data old-data)
                  (%bulk-copy new-data 0 old-data old-off n))
                 (t (let ((i 0))
                      (loop (when (>= i n) (return))
                        (aset new-data i (aref old-data (+ old-off i)))
                        (setq i (+ i 1)))))))
         (%prim-aset a 6 (%adjust-new-data a new-data new-size))
         (%prim-aset a 3 nil) (%prim-aset a 4 0)))
      ;; Update dims slot to reflect the new size (rank stays 1).
      (%prim-aset a 1 (list new-size))
      ;; Update fp per CLHS adjust-array.  :fill-pointer nil / unsupplied
      ;; RETAINS the array's existing fill pointer (clamped to new size) —
      ;; it does NOT clear it.  t sets fp to new size.  An integer sets it
      ;; explicitly.  adjust-array.6 / .adjustable.6: (adjust-array fp3-array
      ;; 4 :fill-pointer nil) keeps fp = 3.
      (let ((old-fp (%mda-fp a)))
        (cond
          ((eq fp-arg t) (%mda-set-fp a new-size))
          ((or (eq fp-arg :unset) (null fp-arg))
           ;; Retain existing fp, clamped so it never exceeds new size.
           (when old-fp
             (%mda-set-fp a (if (> old-fp new-size) new-size old-fp))))
          (t (%mda-set-fp a fp-arg))))
      a)))

(defun %adjust-old-data (a)
  "The data ADJUST-ARRAY copies from: a non-displaced BIT array's elements
   unpacked to one per slot (its store is packed bytes), else the data slot."
  (if (and (%mda-bit-p a) (null (%mda-displaced a)))
      (let* ((d (%mda-dims a)) (n (if (consp d) (%mda-nd-total d) 1))
             (v (make-array (max n 1))) (i 0))
        (loop (when (>= i n) (return v))
          (aset v i (aref a i))
          (setq i (+ i 1))))
      (%mda-data a)))

(defun %adjust-new-data (a new-data n)
  "NEW-DATA as A's store: packed again when A is a BIT array."
  (if (and new-data (%mda-bit-p a)) (%pack-bits new-data n) new-data))

(defvar *%bit-adjust-in-place* nil
  "Bound to T while ADJUST-ARRAY adjusts an :ADJUSTABLE bit array in place.")

(defun %copy-bit-array (a)
  "A fresh, undisplaced bit array with A's dimensions, fill pointer and
   elements."
  (let* ((dims (array-dimensions a))
         (n (array-total-size a))
         (b (make-array dims :element-type 'bit))
         (i 0))
    (loop (when (>= i n) (return nil))
      (unless (eql (aref a i) 0) (setf (aref b i) 1))
      (setq i (+ i 1)))
    (when (%mda-fp a) (%mda-set-fp b (%mda-fp a)))
    b))

(defun %adjust-array-check-keys (args)
  "ADJUST-ARRAY's keyword list: an odd length or, unless the FIRST
   :ALLOW-OTHER-KEYS is true, an unknown keyword is a PROGRAM-ERROR
   (CLHS 3.4.1.4; ADJUST-ARRAY.ERROR.3-5)."
  (when (oddp (length args)) (%signal-program-error))
  (unless (getf args :allow-other-keys)
    (do ((p args (cddr p))) ((null p))
      (unless (member (car p) '(:element-type :initial-element :initial-contents
                                :fill-pointer :displaced-to :displaced-index-offset
                                :allow-other-keys))
        (%signal-program-error)))))

(defun adjust-array (a new-size &rest args)
  "Return an array of NEW-SIZE with elements from A.
   A simple vector or string is not adjustable: a fresh array is returned.
   Handles :displaced-to, :displaced-index-offset, :initial-element,
   :initial-contents; :fill-pointer only for an array that has one (an MDA).

   Native MDA: always-adjustable.  Rank 0/1 → %adjust-mda-1d; rank ≥ 2 →
   %adjust-mda-nd (reshape dims, preserve common multi-indices per CLHS).
   "
  ;; Multi-dim MDA: NEW-SIZE is a dims list with length ≥ 2 — must be
  ;; handled BEFORE the (car new-size) collapse below (which would drop
  ;; all but dim 0).  adjust-array.21/22/23.
  ;; A bit array that is not adjustable (no fill pointer, not displaced):
  ;; CLHS returns a NEW array and leaves A alone; the MDA paths below
  ;; resize in place, so give them a copy.
  ;; BIT arrays.  One that is not adjustable is copied first (CLHS: a NEW
  ;; array, the original untouched -- the MDA paths below resize in place).
  ;; An adjustable one is adjusted in place and stays adjustable: the result
  ;; is undisplaced, so it carries the :ADJUSTABLE mark in its offset slot.
  ;; SETQ + UNWIND-PROTECT for the re-entry flag, not a LET: a compiled LET
  ;; of a special is not a reliable dynamic binding in image code.
  (unless *%bit-adjust-in-place*
    (%adjust-array-check-keys args)
    (when (arrayp a)
      (let ((rank (array-rank a)) (new (if (listp new-size) (length new-size) 1)))
        (unless (= rank new)
          (error 'simple-error :format-control "ADJUST-ARRAY: ~D dimension~:P given for an array of rank ~D"
                               :format-arguments (list new rank)))
        (when (and (/= rank 1) (getf args :fill-pointer))
          (error 'simple-error :format-control "ADJUST-ARRAY: only a vector has a fill pointer, not an array of rank ~D"
                               :format-arguments (list rank))))))
  (when (and (%mda-p a) (%mda-bit-p a) (not *%bit-adjust-in-place*))
    (if (not (adjustable-array-p a))
        ;; a header to displace needs none of A's elements
        (setq a (if (and (getf args :displaced-to) (null (%mda-fp a)))
                    (%alloc-mda (%mda-rank a) (%mda-dims a) nil nil 0 'bit (%mda-data a))
                    (%copy-bit-array a)))
        (progn
          (when (eq (%mda-offset a) :adjustable) (%prim-aset a 4 0))
          (let ((r (progn
                     (setq *%bit-adjust-in-place* t)
                     (unwind-protect (apply (function adjust-array) a new-size args)
                       (setq *%bit-adjust-in-place* nil)))))
            (when (and (%mda-p r) (null (%mda-displaced r))) (%prim-aset r 4 :adjustable))
            (return-from adjust-array r)))))
  (when (and (%mda-p a) (consp new-size) (consp (cdr new-size))
             (>= (%mda-rank a) 2))
    ;; :DISPLACED-TO NIL is no displacement.  (It, and any other, went on to the
    ;; rank-1 code below: a TV screen of 754 x 1024 bits became a vector of 754.)
    (return-from adjust-array
      (let ((to (getf args :displaced-to)))
        (if to
            (%displace-mda a (copy-list new-size) to (getf args :displaced-index-offset 0))
            (%adjust-mda-nd a new-size args)))))
  ;; Rank 0 -> rank 0 (NEW-SIZE is the empty dimension list).  One element:
  ;; kept, or replaced by :INITIAL-CONTENTS (for rank 0 that IS the element),
  ;; or displaced.  It used to reach the rank-1 path with a NIL size and loop
  ;; on (>= i nil) forever -- the upstream ansi-test hung at ADJUST-ARRAY.17.
  (when (and (%mda-p a) (null new-size) (= (%mda-rank a) 0))
    (return-from adjust-array (%adjust-mda-0d a args)))
  (when (consp new-size) (setq new-size (car new-size)))
  (when (%mda-p a)
    (let ((rank (%mda-rank a)))
      (when (or (= rank 0) (= rank 1))
        (return-from adjust-array (%adjust-mda-1d a new-size args)))))
  (let* ((displaced-to nil)
         (displaced-offset 0)
         (fp-arg :unset)
         (init-elem :unset)
         (init-contents :unset)
         (cur args))
    ;; Parse keyword args
    (loop
      (when (null cur) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (cond
          ((eq k :displaced-to)            (setq displaced-to v)       (setq cur (cddr cur)))
          ((eq k :displaced-index-offset)  (setq displaced-offset v)   (setq cur (cddr cur)))
          ((eq k :fill-pointer)            (setq fp-arg v)             (setq cur (cddr cur)))
          ((eq k :initial-element)         (setq init-elem v)          (setq cur (cddr cur)))
          ((eq k :initial-contents)        (setq init-contents v)      (setq cur (cddr cur)))
          (t                               (setq cur (cddr cur))))))
    (when (and (not (eq init-contents :unset)) (vectorp init-contents))
      (setq init-contents (coerce init-contents 'list)))
    (%check-array a)
    ;; A plain (simple) vector displaced elsewhere: a REAL displaced array
    ;; of the same element type (upstream ADJUST-ARRAY.12/.13, .STRING.12/.13).
    (when displaced-to
      (return-from adjust-array
        (if (or (eq fp-arg :unset) (null fp-arg))
            (make-array new-size :element-type (array-element-type a)
                        :displaced-to displaced-to
                        :displaced-index-offset displaced-offset)
            (make-array new-size :element-type (array-element-type a)
                        :displaced-to displaced-to
                        :displaced-index-offset displaced-offset
                        :fill-pointer (if (eq fp-arg t) new-size fp-arg)))))
    ;; CLHS: a non-NIL :FILL-POINTER needs an array that has one.
    (when (and fp-arg (not (eq fp-arg :unset)))
      (error 'simple-error :format-control "ADJUST-ARRAY: ~S has no fill pointer"
                           :format-arguments (list a)))
    (let* ((src-arr a)
           (src-offset 0)
           (src-len (array-length src-arr))
           (string-elt (stringp src-arr)))
      ;; Build the new flat array contents.
      (let ((new-arr (cond
                       ((and (eq init-contents :unset) (eq init-elem :unset))
                        ;; Copy first min(new-size, src-len) from src
                        (let ((nb (cond (string-elt (%make-string-array new-size))
                                        ;; a packed double vector adjusts to one (SBCL)
                                        ((%f64-bare-p src-arr) (%make-f64-vector new-size))
                                        (t (make-array new-size))))
                              (i 0))
                          (loop
                            (when (>= i new-size) (return nb))
                            (let ((si (+ src-offset i)))
                              (when (< si src-len)
                                (aset nb i (aref src-arr si))))
                            (setq i (+ i 1)))))
                       ((not (eq init-elem :unset))
                        (let ((nb (cond (string-elt (%make-string-array new-size))
                                        ;; a packed double vector adjusts to one (SBCL)
                                        ((%f64-bare-p src-arr) (%make-f64-vector new-size))
                                        (t (make-array new-size))))
                              (i 0))
                          (loop
                            (when (>= i new-size) (return nb))
                            (let ((si (+ src-offset i)))
                              (if (< si src-len)
                                  (aset nb i (aref src-arr si))
                                  (aset nb i init-elem)))
                            (setq i (+ i 1)))))
                       ((not (eq init-contents :unset))
                        (let ((nb (cond (string-elt (%make-string-array new-size))
                                        ;; a packed double vector adjusts to one (SBCL)
                                        ((%f64-bare-p src-arr) (%make-f64-vector new-size))
                                        (t (make-array new-size)))))
                          ;; Walk init-contents and aset
                          (let ((i 0) (cur init-contents))
                            (loop
                              (when (>= i new-size) (return nb))
                              (when (consp cur)
                                (aset nb i (car cur))
                                (setq cur (cdr cur)))
                              (setq i (+ i 1)))
                            nb))))))
        new-arr))))

(defun row-major-aref (a idx) (aref a idx))
(defun set-row-major-aref (a idx val) (aset a idx val) val)
(defun char-type-error-check (fn x) nil)
;;; THE OUT-OF-LINE ARMS OF A GENERIC AREF / ASET (compiler.lisp COMPILE-AREF /
;;; COMPILE-ASET).  An AREF on an array of unknown shape used to inline the WHOLE
;;; dispatch -- simple string, simple vector, u8, MDA (displaced or not),
;;; primitive string, f32 -- and most arms carried their own bounds
;;; check and its cold error call: ~6 %AREF-INDEX-ERROR sites and ~6 runtime
;;; calls at every site.  Measured on a Zero core: 18,853 inline index-error
;;; calls, a quarter of all call sites.  The site now keeps the common shapes
;;; (simple string, simple vector, u8) and calls these for the rest.  Each is
;;; the COMPLETE former dispatch, in the former order, so any array is right
;;; here.  Written in primitives: an AREF in this body would call itself.
(defun %register-setf-functions (ht)
  "#'(SETF CAR) and the rest that SBCL has as functions: what (SETF (CAR X) V) does, for code
   that passes the writer on.  SETF itself never calls these."
  ;; the new value first (it was #'PUTHASH, which takes it last)
  (puthash "SETF-GETHASH" ht (lambda (v k h &optional default) default (setf (gethash k h) v)))
  (puthash "SETF-AREF" ht (lambda (v a &rest subs) (setf (apply (function aref) a subs) v)))
  (puthash "SETF-BIT" ht (lambda (v a &rest subs) (setf (apply (function bit) a subs) v)))
  (puthash "SETF-CAAAAR" ht (lambda (v x) (setf (caaaar x) v)))
  (puthash "SETF-CAAADR" ht (lambda (v x) (setf (caaadr x) v)))
  (puthash "SETF-CAAAR" ht (lambda (v x) (setf (caaar x) v)))
  (puthash "SETF-CAADAR" ht (lambda (v x) (setf (caadar x) v)))
  (puthash "SETF-CAADDR" ht (lambda (v x) (setf (caaddr x) v)))
  (puthash "SETF-CAADR" ht (lambda (v x) (setf (caadr x) v)))
  (puthash "SETF-CAAR" ht (lambda (v x) (setf (caar x) v)))
  (puthash "SETF-CADAAR" ht (lambda (v x) (setf (cadaar x) v)))
  (puthash "SETF-CADADR" ht (lambda (v x) (setf (cadadr x) v)))
  (puthash "SETF-CADAR" ht (lambda (v x) (setf (cadar x) v)))
  (puthash "SETF-CADDAR" ht (lambda (v x) (setf (caddar x) v)))
  (puthash "SETF-CADDDR" ht (lambda (v x) (setf (cadddr x) v)))
  (puthash "SETF-CADDR" ht (lambda (v x) (setf (caddr x) v)))
  (puthash "SETF-CADR" ht (lambda (v x) (setf (cadr x) v)))
  (puthash "SETF-CAR" ht (lambda (v x) (setf (car x) v)))
  (puthash "SETF-CDAAAR" ht (lambda (v x) (setf (cdaaar x) v)))
  (puthash "SETF-CDAADR" ht (lambda (v x) (setf (cdaadr x) v)))
  (puthash "SETF-CDAAR" ht (lambda (v x) (setf (cdaar x) v)))
  (puthash "SETF-CDADAR" ht (lambda (v x) (setf (cdadar x) v)))
  (puthash "SETF-CDADDR" ht (lambda (v x) (setf (cdaddr x) v)))
  (puthash "SETF-CDADR" ht (lambda (v x) (setf (cdadr x) v)))
  (puthash "SETF-CDAR" ht (lambda (v x) (setf (cdar x) v)))
  (puthash "SETF-CDDAAR" ht (lambda (v x) (setf (cddaar x) v)))
  (puthash "SETF-CDDADR" ht (lambda (v x) (setf (cddadr x) v)))
  (puthash "SETF-CDDAR" ht (lambda (v x) (setf (cddar x) v)))
  (puthash "SETF-CDDDAR" ht (lambda (v x) (setf (cdddar x) v)))
  (puthash "SETF-CDDDDR" ht (lambda (v x) (setf (cddddr x) v)))
  (puthash "SETF-CDDDR" ht (lambda (v x) (setf (cdddr x) v)))
  (puthash "SETF-CDDR" ht (lambda (v x) (setf (cddr x) v)))
  (puthash "SETF-CDR" ht (lambda (v x) (setf (cdr x) v)))
  (puthash "SETF-CHAR" ht (lambda (v a i) (setf (char a i) v)))
  (puthash "SETF-COMPILER-MACRO-FUNCTION" ht (lambda (v name &optional env) env (setf (compiler-macro-function name) v)))
  (puthash "SETF-DOCUMENTATION" ht (lambda (v x type) (set-documentation x type v)))
  (puthash "SETF-EIGHTH" ht (lambda (v x) (set-eighth x v)))
  (puthash "SETF-ELT" ht (lambda (v a i) (setf (elt a i) v)))
  (puthash "SETF-FIFTH" ht (lambda (v x) (set-fifth x v)))
  (puthash "SETF-FILL-POINTER" ht (lambda (v x) (set-fill-pointer x v)))
  (puthash "SETF-FIND-CLASS" ht (lambda (v name &optional errorp env) errorp env (set-find-class name v)))
  (puthash "SETF-FIRST" ht (lambda (v x) (setf (first x) v)))
  (puthash "SETF-FOURTH" ht (lambda (v x) (set-fourth x v)))
  (puthash "SETF-LOGICAL-PATHNAME-TRANSLATIONS" ht (lambda (v x) (set-logical-pathname-translations x v)))
  (puthash "SETF-NINTH" ht (lambda (v x) (set-ninth x v)))
  (puthash "SETF-NTH" ht (lambda (v n l) (setf (nth n l) v)))
  (puthash "SETF-READTABLE-CASE" ht (lambda (v x) (set-readtable-case x v)))
  (puthash "SETF-REST" ht (lambda (v x) (set-rest x v)))
  (puthash "SETF-ROW-MAJOR-AREF" ht (lambda (v a i) (setf (row-major-aref a i) v)))
  (puthash "SETF-SBIT" ht (lambda (v a &rest subs) (setf (apply (function sbit) a subs) v)))
  (puthash "SETF-SCHAR" ht (lambda (v a i) (set-schar a i v)))
  (puthash "SETF-SECOND" ht (lambda (v x) (setf (second x) v)))
  (puthash "SETF-SEVENTH" ht (lambda (v x) (set-seventh x v)))
  (puthash "SETF-SIXTH" ht (lambda (v x) (set-sixth x v)))
  (puthash "SETF-SLOT-VALUE" ht (lambda (v o s) (set-slot-value o s v)))
  (puthash "SETF-SVREF" ht (lambda (v a i) (setf (svref a i) v)))
  (puthash "SETF-SYMBOL-PLIST" ht (lambda (v x) (setf (symbol-plist x) v)))
  (puthash "SETF-SYMBOL-VALUE" ht (lambda (v x) (setf (symbol-value x) v)))
  (puthash "SETF-TENTH" ht (lambda (v x) (set-tenth x v)))
  (puthash "SETF-THIRD" ht (lambda (v x) (setf (third x) v))))

(defun %mda-check-index (a i)
  "I, a row-major index of array header A, or a TYPE-ERROR.  The store's own bounds are not A's: a
   displaced array's is another array, read and WRITTEN past A's ends, and a bit array's last
   word holds bits past its last."
  (let* ((dims (%word-aref a 1))      ; %MDA-DIMS
         (n (if (and (consp dims) (null (cdr dims)))
                (car dims)
                (let ((total 1))
                  (loop
                    (when (null dims) (return total))
                    (setq total (* total (car dims)))
                    (setq dims (cdr dims)))))))
    (if (and (fixnump i) (>= i 0) (< i n))
        i
        (%signal-type-error i (list 'mod n)))))

(defun %aref-slow (a i)
  "An undisplaced array header over a byte vector, a general vector, a bit store or a narrow
   string: the header is read once.  All else is %AREF-SLOW-1's."
  (if (and (%mda-p a) (null (%word-aref a 3)))
      (let ((d (%word-aref a 6)))
        (cond ((%prim-u8-vector-p d) (%u8-ref d i))
              ((%prim-simple-vector-p d)
               (if (eq (%word-aref a 5) 'bit)
                   (%bit-store-ref d (%mda-check-index a i))
                   (%word-aref d i)))
              ((%prim-base-string-p d) (code-char (%u8-ref d i)))
              (t (%aref-slow-1 a i))))
      (%aref-slow-1 a i)))

(defun %aref-slow-1 (a i)
  (cond
    ;; AN UNDISPLACED BYTE VECTOR BEHIND A HEADER FIRST -- an adjustable or fill-pointer
    ;; (unsigned-byte 8) vector, read a byte at a time by cram's LZ77 and every stream
    ;; buffer -- before the five type tests the inline arms already failed.  The header
    ;; words are read with %WORD-AREF: %PRIM-AREF is the whole generic dispatch again,
    ;; ~40 instructions a slot.  Measured on a Pi 5: this read was 57% of DEFLATE.
    ((and (%mda-p a) (null (%word-aref a 3)) (%prim-u8-vector-p (%word-aref a 6)))
     (%u8-ref (%word-aref a 6) i))
    ;; AND A GENERAL VECTOR BEHIND ONE (cram's LZ77 token list, any adjustable vector of T):
    ;; the general MDA arm below read the data slot twice and asked %MDA-BIT-P per element --
    ;; a quarter of DEFLATE on hosted x64.  A BIT array's store is a general vector too (16
    ;; bits a word), so it is excluded by its element type.
    ((and (%mda-p a) (null (%word-aref a 3)) (%prim-simple-vector-p (%word-aref a 6))
          (not (eq (%word-aref a 5) 'bit)))
     (%word-aref (%word-aref a 6) i))
    ;; AND A NARROW STRING BEHIND ONE -- a fill-pointer or adjustable string on
    ;; an image whose strings are narrow (the bare Mac's): the reader's token
    ;; buffer, a string-output stream.  The general MDA arm below took several
    ;; calls a character.
    ((and (%mda-p a) (null (%word-aref a 3)) (%prim-base-string-p (%word-aref a 6)))
     (code-char (%u8-ref (%word-aref a 6) i)))
    ((%prim-simple-string-p a) (code-char (%word-aref a i)))
    ((%prim-simple-vector-p a) (%word-aref a i))
    ((%prim-u8-vector-p a) (%u8-ref a i))
    ((%prim-base-string-p a) (code-char (%u8-ref a i)))
    ((%prim-string32-p a) (code-char (%c32-ref a i)))
    ((%mda-p a)
     ;; the store first: an adjustable byte vector (cram's window, a stream buffer) is
     ;; read here on every element, and the general arm below costs five calls a read
     (let ((disp (%prim-aref a 3)) (d (%prim-aref a 6)))
       (if (and (null disp) (%prim-u8-vector-p d))
           (%u8-ref d i)
       (let ((raw (if disp
                      (%mda-elt a (%mda-check-index a i))
                      ;; a BIT array's data is a packed byte store
                      (if (%mda-bit-p a)
                          (%bit-store-ref (%mda-data a) (%mda-check-index a i))
                          (%prim-aref (%mda-data a) i)))))
         (if (%prim-stringp (%mda-data a)) (code-char raw) raw)))))
    ((%raw-consp a) (%signal-type-error a 'array))
    ((%prim-stringp a) (code-char (%prim-aref a i)))
    ((eq (obj-subtag a) #x12) (%f32-aref a i))
    (t (%prim-aref a i))))

(defun %aset-slow (a i val)
  ;; A GENERAL VECTOR BEHIND AN UNDISPLACED HEADER, as %AREF-SLOW's second arm: a fill-pointer or
  ;; adjustable vector of T (stage's particle array, sorted in place every frame).  The arm below
  ;; read the header twice through %PRIM-AREF and asked %ASET-STORE-VAL, %MDA-BIT-P and %MDA-DATA
  ;; per element; the store is the same %PRIM-ASET.  A BIT array's store is a general vector too.
  (if (and (%mda-p a) (null (%word-aref a 3)) (%prim-simple-vector-p (%word-aref a 6))
           (not (eq (%word-aref a 5) 'bit)))
      (progn (%prim-aset (%word-aref a 6) i val) val)
  (if (and (%mda-p a) (null (%word-aref a 3)) (%prim-u8-vector-p (%word-aref a 6)))
      (progn (%u8-set (%word-aref a 6) i val) val)     ; as %AREF-SLOW's first arm
  (if (and (%mda-p a) (null (%word-aref a 3)) (eq (%word-aref a 5) 'bit) (or (eq val 0) (eq val 1)))
      (%bit-store-set (%word-aref a 6) (%mda-check-index a i) val)
  (let ((sto (%aset-store-val a val)))
    (cond
      ;; A NARROW string holds a byte per character: a code that does not fit
      ;; is refused, never truncated.  (Narrow strings are literals and names,
      ;; which CL leaves immutable; MAKE-STRING's strings are wide.)
      ((%prim-base-string-p a)
       (let ((c (%ensure-char-code sto)))
         (if (and (fixnump c) (< c 256))
             (progn (%u8-set a i c) val)
             (error "~S cannot be stored in a narrow (base) string" val))))
      ;; A 32-bit string holds any character's code, and nothing else.
      ((%prim-string32-p a)
       (let ((c (%ensure-char-code sto)))
         (if (fixnump c)
             (progn (%c32-set a i c) val)
             (error 'type-error :datum val :expected-type 'character))))
      ;; a narrow string behind an undisplaced header (see %AREF-SLOW)
      ((and (%mda-p a) (null (%word-aref a 3)) (%prim-base-string-p (%word-aref a 6)))
       (let ((c (%ensure-char-code sto)))
         (if (and (fixnump c) (< c 256))
             (progn (%u8-set (%word-aref a 6) i c) val)
             (error "~S cannot be stored in a narrow (base) string" val))))
      ((%mda-p a)
       (let ((disp (%prim-aref a 3)) (d (%prim-aref a 6)))
         (if disp
             (%mda-elt-set a (%mda-check-index a i) sto)
           (if (%prim-u8-vector-p d)
               (%prim-aset d i sto)
             (if (%mda-bit-p a)
                 (%bit-store-set (%mda-data a) (%mda-check-index a i) sto)
                 (%prim-aset (%mda-data a) i sto)))))
       val)
      ((%raw-consp a) (%signal-type-error a 'array) val)
      ((eq (obj-subtag a) #x12) (%f32-aset a i val))
      (t (%prim-aset a i sto) val)))))))

(defun copy-seq (seq)
  (when (%tagged-object-p seq) (%signal-type-error seq 'sequence))
  (cond
    ((null seq) nil)
    ((consp seq) (copy-list seq))
    ;; NOTE: this SHADOWS prelude.lisp's copy-seq (cl-clos.lisp assembles
    ;; later → last-defun-wins), so the bulk fast path has to be here too.
    ;; Wiring only the prelude copy left copy-seq at its old cost while
    ;; set-subseq and replace dropped to ~0 — the giveaway was one function
    ;; in the family not moving.
    ((stringp seq)
     (let* ((r (%make-string-array (length seq)))
            ;; a header (a fill pointer, an adjustable string) over a plain string: that one's
            ;; characters at once.  A generic AREF for each was 4 us for a name of 18.
            (data (and (%mda-p seq) (null (%mda-displaced seq)) (%mda-data seq))))
       (cond ((and data (%prim-stringp data) (not (%mda-p data))
                   (if (%bulk-copy-ok-p r data)
                       (progn (%bulk-copy r 0 data 0 (length seq)) t)
                       (%string-bulk-copy r 0 data 0 (length seq))))
              r)
             ((%bulk-copy-ok-p r seq) (%bulk-copy r 0 seq 0 (length seq)) r)
             ((%string-bulk-copy r 0 seq 0 (length seq)) r)
             (t (dotimes (i (length seq) r) (aset r i (aref seq i)))))))
    ;; packed (unsigned-byte 8) vector (subtag #x11) copies to a packed one.
    ;; It fell through to the generic MAKE-ARRAY below and came back a #x32
    ;; simple-vector: equal-looking, but a caller that DECLARES the copy
    ;; (simple-array (unsigned-byte 8) (*)) -- natrium's BYTES= does -- takes
    ;; the packed-byte fast path and reads the word vector as bytes.
    ((and (not (%mda-p seq)) (eql (obj-subtag seq) #x11))
     (let ((r (%make-u8-vector (length seq))))
       (%bulk-copy-u8 r 0 seq 0 (length seq))
       r))
    ;; packed double-float vector (subtag #x18): the lanes, as raw bits
    ((%f64-bare-p seq)
     (let ((r (%make-f64-vector (length seq))))
       (%bulk-copy-f64 r 0 seq 0 (length seq))))
    ;; packed single-float vector (subtag #x12) copies to a packed one
    ((and (not (%mda-p seq)) (eql (obj-subtag seq) #x12))
     (let ((r (%make-f32-vector (length seq))))
       (%bulk-copy-f32 r 0 seq 0 (length seq))
       r))
    ;; a SPECIALIZED vector copies to one of the same element type: a byte
    ;; vector used to come back as a general vector (element type T)
    ((and (vectorp seq) (not (eq (array-element-type seq) t)))
     (let ((r (make-array (length seq) :element-type (array-element-type seq))))
       (dotimes (i (length seq) r) (setf (aref r i) (aref seq i)))))
    (t (let ((r (make-array (length seq))))
         (if (%bulk-copy-ok-p r seq)
             (progn (%bulk-copy r 0 seq 0 (length seq)) r)
             (dotimes (i (length seq) r) (aset r i (aref seq i))))))))

(defun %aset-store-val (arr val)
  "Compute the raw value to store via ASET for destination array ARR.
   Public (setf (aref STRING i) ch) accepts a CHARACTER; the underlying
   u8 store holds char-CODES, so coerce a character VAL to its code when
   ARR is string-typed (plain, or native MDA with string data).  Non-string destinations — and non-character values (raw codes
   from internal callers) — store unchanged.  Mirror of compile-aref's
   code→char lift on the read side."
  (if (characterp val)
      (cond
        ((consp arr) val)
        ((%mda-p arr) (if (%prim-stringp (%mda-data arr)) (char-code val) val))
        ((%prim-stringp arr) (char-code val))
        (t val))
      val))

(defun set-char (str idx ch) (aset str idx (char-code ch)) ch)
(defun set-subseq (seq start &rest rest)
  "Destructively replace seq[start..end] with val.  Returns val.
   Per CLHS, this is the SETF expansion of subseq with two arities:
     (set-subseq seq start val)         ; SETF (SUBSEQ seq start)
     (set-subseq seq start end val)     ; SETF (SUBSEQ seq start end)
   The compiler's SETF macro emits the longer form for compound place
   but the shorter form for 2-arg place — handle both via &rest."
  (let* ((end (if (null (cdr rest)) nil (car rest)))
         (val (if (null (cdr rest)) (car rest) (cadr rest)))
         (seq-len (length seq))
         (effective-end (if end (if (< end seq-len) end seq-len) seq-len))
         (val-len (length val))
         (copy-len (min (- effective-end start) val-len))
         (i 0))
    ;; Fast path: both plain word-slot arrays of the same element kind, so
    ;; the elements can be copied slot-to-slot.  The generic loop below
    ;; goes through ELT, which on a string lifts each stored char CODE to a
    ;; CHARACTER only for the setter to convert it straight back — two
    ;; dispatched calls and a redundant round trip PER CHARACTER (measured
    ;; 122 ns/char before this).  %bulk-copy-ok-p hoists all the type tests
    ;; out of the loop; anything it rejects falls through unchanged.
    ;; SETF of SUBSEQ returns the new value, not the sequence.
    (cond ((%bulk-copy-ok-p seq val) (%bulk-copy seq start val 0 copy-len) val)
          ((%string-bulk-copy seq start val 0 copy-len) val)
          (t (loop
               (when (>= i copy-len) (return val))
               (setf (elt seq (+ start i)) (elt val i))
               (setq i (+ i 1)))))))
(defun is-ordered-by (pred) (lambda (x y) (funcall pred x y)))
;; NTH-VALUE — compile-time macro at compiler.lisp:847 handles direct
;; call; this runtime defun is for #'NTH-VALUE / funcall-on-symbol.
;; Reads N'th MV slot via mem-ref.
(defun nth-value (n form)
  (cond
    ((= n 0) form)
    ;; FORM has already been evaluated, MV slots populated.  Read from
    ;; the MV-values area at 0x10000098+.
    ((<= n 15)
     (let ((mv-count (ash (mem-ref +mv-count-addr+ :u64) -1)))
       (if (>= n mv-count)
           nil
           (let ((bits (mem-ref (+ +mv-values-addr+ (* n 8)) :u64)))
             (ash bits -1)))))
    (t nil)))

(defun float (n &optional proto)
  "Convert N to a float (CLHS).  With no PROTO: an existing float is
   returned unchanged, otherwise N becomes a SINGLE-FLOAT (the CLHS
   default).  With PROTO: the result has PROTO's float format."
  ;; (FLOAT fixnum <double>): one :ITOF, as %TO-DOUBLE does inside a double
  ;; tree.  The general path builds the double from its 32-bit halves, which
  ;; are bignums on the 30-bit tower: ~29 us a call on i386 (qemu), the
  ;; whole cost of a declared double loop.
  (when (and (fixnump n) proto (%ieee-float-p proto) (= (obj-subtag proto) #x60))
    (return-from float (%float-from-int n)))
  ;; A float already in PROTO's format (or any float, with no PROTO): itself, before the general path's
  ;; %COERCE-FLOAT-TO-TYPE.  (FLOAT X 1.0) on a single-float was ~85 ns of a game engine's every vector.
  (when (and (%ieee-float-p n) (or (null proto) (and (%ieee-float-p proto) (= (obj-subtag proto) (obj-subtag n)))))
    (return-from float n))
  ;; A fixnum to a single-float: one :ITOF and one rounding.  Below 2^53 the double is exact, so the one rounding
  ;; is the only one (above it, int -> double -> single could round twice: the general path).
  (when (and (fixnump n) (< -9007199254740992 n 9007199254740992)
             (or (null proto) (and (%ieee-float-p proto) (= (obj-subtag proto) #x64))))
    (return-from float (%round-to-single (%float-from-int n))))
  (let ((f (cond
             ((%ieee-float-p n) n)
             ;; %bignum-to-float (cl-types): cvtsi2sd on a bignum POINTER
             ;; yields garbage magnitude — broke (float 2^70 1d0) round-trip.
             ;; An integer to a single (or short) float: rounded once (%INTEGER-TO-DOUBLE-FOR-SINGLE)
             ((and (integerp n)
                   (or (null proto)
                       (and (%ieee-float-p proto) (member (%float-declared-type proto) '(single-float short-float)))))
              (%integer-to-double-for-single n))
             ((integerp n) (%bignum-to-float n))
             ((ratiop n) (%ratio-to-double n))
             ;; anything else is not a REAL (CLHS FLOAT): it came back unchanged, so a symbol
             ;; stored into a single-float vector went in as its bits
             (t (error 'type-error :datum n :expected-type 'real)))))
    (cond
      ((not (%ieee-float-p f)) f)
      ;; Prototype supplied: result has PROTO's exact float format
      ;; (short/single/double/long) at the right precision.
      (proto (%coerce-float-to-type f (%float-declared-type proto)))
      ;; No prototype: keep an existing float's format; coerce others to single.
      ((%ieee-float-p n) n)
      (t (%round-to-single f)))))

;;; ============================================================
;;; CLOS MOP Stubs
;;; ============================================================
(defun %allocate-instance-builtin (class &rest initargs)
  "Allocate a new instance of CLASS (a class object or class name).
   All slots are unbound; initforms are NOT applied (per ANSI: that
   happens in initialize-instance, not allocate-instance)."
  ;; A STRUCTURE-CLASS: a fresh structure of that type, slots NIL
  ;; (ALLOCATE-INSTANCE.5 got NIL).  Same layout as a constructor's:
  ;; [%STRUCT-INSTANCE type-name slot...].
  (let* ((sname (cond ((symbolp class) class)
                      ((%class-proxy-p class) (%class-proxy-name class))
                      (t nil)))
         (sdesc (and sname (%find-struct-type sname))))
    (when sdesc
      (let ((obj (make-array (+ 2 (length (aref sdesc 3))))))
        (aset obj 0 '%struct-instance)
        (aset obj 1 (aref sdesc 1))
        (return-from %allocate-instance-builtin obj))))
  (let ((class-name (cond
                      ((symbolp class) class)
                      ((%clos-class-p class) (aref class 1))
                      (t nil))))
    (when (null class-name) (return-from %allocate-instance-builtin nil))
    (%make-instance class-name)))

(defun allocate-instance (class &rest initargs)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'allocate-instance (cons class initargs))))
    (if %r (car %r) (apply (function %allocate-instance-builtin) class initargs))))

(defun %slot-name-member (nm slot-names)
  "Name-robust membership of slot-name NM in the list SLOT-NAMES.  Uses
   %clos-sym-name-eq (slot-0 hash) rather than EQL: SLOT-NAMES arriving
   from an mvm-eval-evaluated test body (e.g. (shared-initialize obj '(a c)))
   are interned by mvm-eval's in-image %INTERN-SYMBOL into objects that are
   NOT eql to the class's natively-registered slot-name symbols, so the
   old plain (member nm slot-names) silently missed every slot under
   mvm-eval — shared-initialize then applied no initforms (slots stayed
   -999, the shared-initialize mvm-eval divergence cluster)."
  (let ((cur slot-names))
    (loop
      (when (null cur) (return nil))
      (when (%clos-sym-name-eq nm (car cur)) (return t))
      (setq cur (cdr cur)))))

(defun %shared-initialize-default (instance slot-names &rest initargs)
  "Default method body for SHARED-INITIALIZE.
   Per ANSI:
     - For each slot-name in INSTANCE's class:
       1. If an initarg in INITARGS names this slot, set to its value (leftmost wins).
       2. Else if (eq slot-names t) or (member slot-name slot-names),
          and slot is currently unbound, apply initform if present.
       3. Else leave slot alone.
   Returns INSTANCE."
  (when (%fin-p instance)
    (apply (function %shared-initialize-default) (%fin-instance instance) slot-names initargs)
    (return-from %shared-initialize-default instance))
  (when (or (null instance) (not (%clos-instance-p instance)))
    (return-from %shared-initialize-default instance))
  (let* ((class-name (%inst-key instance))
         (cls (%find-clos-class class-name)))
    (when (null cls) (return-from %shared-initialize-default instance))
    (let* ((slot-list (aref cls 2))
           (sv (%inst-slots instance))
           (inst-len (array-length sv))
           (set-slots nil))
      ;; 1. Apply initargs first (leftmost wins).
      (let ((cur initargs))
        (loop
          (when (null cur) (return nil))
          (when (null (cdr cur)) (return nil))
          (let* ((key (car cur))
                 (val (car (cdr cur)))
                 ;; CLHS 7.1.4: one initarg may name several slots.
                 (slots (%clos-initarg-to-slots class-name key)))
            (let ((sc slots))
              (loop
                (when (null sc) (return nil))
                (let ((slot-nm (car sc)))
                  (when (not (member slot-nm set-slots))
                    (let ((idx (%clos-slot-index cls slot-nm)))
                      ;; idx is -1 (not found) or 0..n-1 — use `(>= idx 0)`
                      ;; to filter not-found.  See %clos-slot-index docstring
                      ;; for the AArch64 rationale (the previous nil sentinel
                      ;; collided with fixnum 0 on slot 0).
                      (when (and (>= idx 0) (< idx inst-len))
                        (aset sv idx val)
                        (setq set-slots (cons slot-nm set-slots))))))
                (setq sc (cdr sc)))))
          (setq cur (cdr (cdr cur)))))
      ;; 2. Then apply initforms for slots in slot-names that are still unbound.
      (let ((sn slot-list) (idx 0))
        (loop
          (when (null sn) (return nil))
          (when (< idx inst-len)
            (let* ((nm (car sn))
                   (already-set (member nm set-slots))
                   (covered (cond ((eq slot-names t) t)
                                  ((null slot-names) nil)
                                  (t (%slot-name-member nm slot-names))))
                   (cur-val (aref sv idx))
                   (was-unbound (and (fixnump cur-val) (= cur-val -999))))
              (when (and (not already-set) covered was-unbound)
                (let ((thunk (%clos-initform-thunk class-name nm)))
                  (when thunk
                    (aset sv idx (funcall thunk)))))))
          (setq idx (+ idx 1))
          (setq sn (cdr sn))))
      instance)))

(defun %dispatch-shared-init (args)
  "Inline dispatch for SHARED-INITIALIZE.  Direct call to default fn
   when no user methods exist on the GF (cheap path); GF dispatch when
   they do.  funcall on a quoted symbol would require the symbol-function
   table to know about the default, which it doesn't for our internal
   helpers — so we call the bare defun by name in the fast path."
  (let ((gf (%find-gf 'shared-initialize)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (%shared-init-default-spread args)))
        (%shared-init-default-spread args))))

(defun %shared-init-apply-initargs (instance class-name initargs set-slots-acc)
  "Apply initargs list to INSTANCE.  Avoids %shared-initialize-default's
   funcall+&rest path (which loses trailing args).  Returns the
   updated set-slots accumulator (alist of slot-name → t)."
  (let ((cur initargs) (acc set-slots-acc))
    (loop
      (when (or (null cur) (null (cdr cur))) (return acc))
      (let* ((key (car cur))
             (val (car (cdr cur)))
             ;; CLHS 7.1.4: one initarg may name several slots; set ALL of
             ;; them (leftmost initarg wins per slot via the acc guard).
             (slots (%clos-initarg-to-slots class-name key)))
        (let ((sc slots))
          (loop
            (when (null sc) (return nil))
            (let ((slot-nm (car sc)))
              (when (null (member slot-nm acc :test #'eq))
                (set-slot-value instance slot-nm val)
                (setq acc (cons slot-nm acc))))
            (setq sc (cdr sc)))))
      (setq cur (cdr (cdr cur))))))

(defun %shared-init-default-spread (args)
  "ARGS is (instance slot-names &rest initargs) as a list.  Apply the
   initargs and initforms directly, bypassing the &rest re-pack path
   that loses trailing args.  Mirrors %shared-initialize-default's
   semantics.

   Per CLHS 7.1.2, MAKE-INSTANCE produces a 'defaulted initialization
   argument list' = the explicit initargs PLUS any default-initargs whose
   keys aren't already supplied.  Default-initarg thunks are eval'd here
   (CLHS 7.1.4 requires re-evaluation per call).  Default-initargs that
   map to slots also suppress those slots' :initform (per CLHS 7.1.4)."
  (when (or (null args) (null (cdr args)))
    (return-from %shared-init-default-spread nil))
  (let* ((instance   (car args))
         (slot-names (car (cdr args)))
         (initargs   (cdr (cdr args))))
    (when (%fin-p instance)
      (%shared-init-default-spread (cons (%fin-instance instance) (cdr args)))
      (return-from %shared-init-default-spread instance))
    (when (or (null instance) (not (%clos-instance-p instance)))
      (return-from %shared-init-default-spread instance))
    (let* ((class-name (%inst-key instance))
           (cls        (%find-clos-class class-name)))
      (when (null cls)
        (return-from %shared-init-default-spread instance))
      ;; Under MAKE-INSTANCE, for every slot: the class's plan, when it has a
      ;; FILL (see THE INSTANTIATION PLAN) and the instance has its layout.
      (when (and (eq slot-names t) *clos-applying-defaults* (symbolp class-name))
        (let ((plan (%clos-instance-plan class-name)))
          (when (and plan (svref plan 7)
                     (= (array-length (%inst-slots instance)) (svref plan 2)))
            (return-from %shared-init-default-spread
              (%clos-plan-init plan class-name instance initargs)))))
      ;; Step 1: apply explicit initargs (leftmost wins).
      (let ((set-slots (%shared-init-apply-initargs
                        instance class-name initargs nil)))
        ;; Step 2: walk default-initargs for the class (CPL-merged, most-
        ;; specific first).  For each key NOT explicitly supplied in
        ;; initargs, eval the thunk and apply it.  Default-initargs whose
        ;; key maps to a slot suppress that slot's :initform via the
        ;; set-slots accumulator.
        ;;
        ;; CLHS 7.1.4: default-initargs are part of MAKE-INSTANCE's
        ;; "defaulted initialization argument list" — they are NOT applied
        ;; by a bare SHARED-INITIALIZE / REINITIALIZE-INSTANCE call.  Only
        ;; the make-instance entry paths bind *clos-applying-defaults* to T
        ;; (shared-initialize.2.1: (shared-initialize obj t) must leave slot
        ;; c — whose only initform source is (:default-initargs :c 100) —
        ;; UNBOUND).
        (when *clos-applying-defaults*
          (let ((di-entries (%clos-default-initargs-for-class class-name)))
            (let ((cur di-entries))
              (loop
                (when (null cur) (return nil))
                (let* ((entry (car cur))
                       (k (car entry))
                       (thunk (cdr entry))
                       (explicit-supplied (%initargs-has-key-p initargs k)))
                  (unless explicit-supplied
                    (let ((val (funcall thunk))
                          ;; CLHS 7.1.4: a default-initarg's key may name
                          ;; several slots; set ALL still-unset ones.
                          (slots (%clos-initarg-to-slots class-name k)))
                      (let ((sc slots))
                        (loop
                          (when (null sc) (return nil))
                          (let ((slot-nm (car sc)))
                            (when (null (member slot-nm set-slots :test #'eq))
                              (set-slot-value instance slot-nm val)
                              (setq set-slots (cons slot-nm set-slots))))
                          (setq sc (cdr sc)))))))
                (setq cur (cdr cur))))))
        ;; Step 3: apply initforms for slots in slot-names still unbound.
        (let ((sn (aref cls 2)) (idx 0))
          (loop
            (when (null sn) (return nil))
            (let* ((nm (car sn))
                   (already-set (member nm set-slots :test #'eq))
                   (covered (cond ((eq slot-names t) t)
                                  ((null slot-names) nil)
                                  (t (%slot-name-member nm slot-names))))
                   ;; Class-allocated slot? Check via per-class storage.
                   (class-slot (%slot-class-owner class-name nm))
                   (was-unbound
                    (if class-slot
                        (not (%class-slot-bound-p class-name nm))
                        (let ((cur-val (aref (%inst-slots instance) idx)))
                          (and (fixnump cur-val) (= cur-val -999))))))
              (when (and (null already-set) covered was-unbound)
                (let ((thunk (%clos-initform-thunk class-name nm)))
                  (when thunk
                    (set-slot-value instance nm (funcall thunk))))))
            (setq idx (+ idx 1))
            (setq sn (cdr sn))))
        instance))))

(defun %initargs-has-key-p (initargs key)
  "True iff INITARGS plist contains KEY.  Uses %clos-initarg-key-equal
   so the cl-symbol and native-MVM-symbol shapes for :foo both compare
   correctly (cross-file identity has historical fragility)."
  (let ((cur initargs))
    (loop
      (when (or (null cur) (null (cdr cur))) (return nil))
      (when (%clos-initarg-key-equal (car cur) key) (return t))
      (setq cur (cdr (cdr cur))))))

(defun %clos-initarg-key-equal (a b)
  "Compare two initarg keys (keyword/symbols) per the same rules used
   internally by %clos-initarg-lookup-1.  Robust against native-MVM
   vs CL-symbol identity drift on the same name."
  (cond
    ((eq a b) t)
    ((and (%native-mvm-sym-p a) (%native-mvm-sym-p b))
     (= (%native-mvm-sym-hash a) (%native-mvm-sym-hash b)))
    ((and (%cl-sym-p a) (%cl-sym-p b))
     (string-equal (%cl-sym-name a) (%cl-sym-name b)))
    (t nil)))

(defun shared-initialize (&rest %sh-args)
  "SHARED-INITIALIZE generic function entry.  Falls through to
   %shared-initialize-default unless user methods were defined.
   CLHS: requires at least 2 args (instance + slot-names)."
  (when (or (null %sh-args) (null (cdr %sh-args)))
    (%signal-program-error))
  ;; CLHS: the second argument is the slot-names designator — either T (all
  ;; slots), NIL (no slots), or a proper list of slot-name symbols.  A
  ;; non-T, non-list atom (e.g. the keyword :A in shared-initialize.error.3)
  ;; is a type-error.  Also reject an improper / non-symbol-keyed initargs
  ;; plist (odd length, etc.) per shared-initialize.error.4.
  (let ((slot-names (car (cdr %sh-args)))
        (initargs (cdr (cdr %sh-args))))
    (when (and slot-names (not (eq slot-names t)) (not (consp slot-names)))
      (%signal-type-error))
    ;; initargs must form a proper, even-length plist whose keys are symbols
    ;; (keywords or symbols).  A non-symbol key like the list (A B C) in
    ;; shared-initialize.error.4 is a PROGRAM-ERROR (CLHS 7.1.2).
    (let ((cur initargs))
      (loop
        (when (null cur) (return nil))
        (when (not (consp cur)) (%signal-program-error))
        (when (null (cdr cur)) (%signal-program-error))  ; odd-length
        (let ((key (car cur)))
          (when (not (or (symbolp key) (%cl-sym-p key)))
            (%signal-program-error)))
        (setq cur (cdr (cdr cur))))))
  (%dispatch-shared-init %sh-args))

(defun %change-class-validate-initargs (new-name initargs)
  "CLHS 7.1.2-style initarg validity check for CHANGE-CLASS.
   Signals PROGRAM-ERROR on a malformed plist (odd length, non-symbol
   key) and ERROR on an initarg that doesn't initialize any slot of
   NEW-NAME, unless :allow-other-keys is true (LEFTMOST occurrence
   wins per CLHS 7.1.4 — change-class.1.10)."
  (let ((aok-seen nil) (aok nil) (bad-key nil) (bad-key-p nil) (cur initargs))
    (loop
      (when (null cur) (return nil))
      (when (null (cdr cur)) (%signal-program-error))
      (let ((key (car cur)) (val (car (cdr cur))))
        (when (not (or (symbolp key) (%cl-sym-p key)))
          (%signal-program-error))
        (cond
          ((%clos-initarg-key-equal key ':allow-other-keys)
           (when (not aok-seen)
             (setq aok-seen t)
             (setq aok val)))
          (t
           ;; CLHS 7.2.2: the valid set is the slot :initargs of the NEW
           ;; class UNIONED with the &key parameter names of the applicable
           ;; UPDATE-INSTANCE-FOR-DIFFERENT-CLASS / SHARED-INITIALIZE
           ;; methods — NOT initialize-instance, which change-class never
           ;; calls.  Checking slot initargs alone rejected the standard
           ;; shape of passing data to a u-i-f-d-c :after method.
           (when (null (%clos-change-class-initarg-valid-p new-name key))
             (setq bad-key key)
             (setq bad-key-p t)))))
      (setq cur (cdr (cdr cur))))
    ;; An applicable method with &ALLOW-OTHER-KEYS accepts any keyword.
    (when (and bad-key-p (not aok)
               (%clos-change-class-methods-aok-p new-name))
      (setq aok t))
    (when (and bad-key-p (not aok))
      (error 'simple-program-error
             :format-control "change-class: invalid initarg ~S for class ~S"
             :format-arguments (list bad-key new-name)))
    nil))

(defun %change-class-impl (instance new-class initargs)
  "Standard primary method body for CHANGE-CLASS (CLHS 7.2.1/7.2.2).
   INITARGS is a proper list (not &rest) so arbitrary-length initarg
   lists arrive untruncated.  Mutates INSTANCE in place (preserves EQ
   identity).

   Per CLHS 7.2.1:
   - slots local in the new class that existed in the old class
     (local OR shared) retain their values by NAME
   - slots not in the new class disappear
   - newly added local slots start unbound; their initforms run via
     the UPDATE-INSTANCE-FOR-DIFFERENT-CLASS default primary
     (shared-initialize semantics on the added slots)
   - slots shared in the new class are left to per-class storage
   - a copy of the original instance is passed as PREVIOUS to
     UPDATE-INSTANCE-FOR-DIFFERENT-CLASS, dispatched as a real GF so
     user methods (primary / :before / :after) run

   The instance's slot vector is replaced by one for NEW-CLASS (see INSTANCES
   AND THEIR LAYOUT), so a new class with more slots keeps all of them."
  (when (null instance) (return-from %change-class-impl instance))
  (when (not (%clos-instance-p instance)) (return-from %change-class-impl instance))
  ;; Resolve new-class to a class object
  (let ((new-cls (cond
                   ((symbolp new-class) (%find-clos-class new-class))
                   ((%clos-class-p new-class) new-class)
                   (t nil))))
    (when (null new-cls) (return-from %change-class-impl instance))
    (let* ((new-name (aref new-cls 1))
           (new-slot-names (aref new-cls 2))
           (old-name (%inst-key instance))
           (old-cls (%find-clos-class old-name))
           (old-slot-names (if old-cls (aref old-cls 2) nil))
           (old-sv (%inst-slots instance))
           (inst-len (array-length old-sv)))
      ;; ---- 1. Validate the initarg plist (before any mutation) ----
      (%change-class-validate-initargs new-name initargs)
      ;; ---- 2. Snapshot PREVIOUS: copy with the old class + values ----
      (let ((previous (%clos-alloc-instance old-name inst-len (aref instance 3))))
        (let ((i 0) (psv (aref previous 2)))
          (loop
            (when (>= i inst-len) (return nil))
            (let ((dummy (aset psv i (aref old-sv i))))
              dummy)
            (setq i (+ i 1))))
        ;; ---- 3. Snapshot old slot values keyed by name ----
        ;; Entry: (name . (bound . value)).  Shared-in-old slots read
        ;; through the old class's storage — CLHS 7.2.1: values of slots
        ;; shared in Cfrom and local in Cto are retained.
        (let ((old-values nil))
          (let ((sn old-slot-names) (idx 0))
            (loop
              (when (null sn) (return nil))
              (let* ((nm (car sn))
                     (owner (%slot-class-owner old-name nm)))
                (cond
                  (owner
                   (if (%class-slot-bound-p old-name nm)
                       (setq old-values
                             (cons (cons nm (cons t (%class-slot-get old-name nm nil)))
                                   old-values))
                       (setq old-values
                             (cons (cons nm (cons nil nil)) old-values))))
                  ((< idx inst-len)
                   (let* ((v (aref old-sv idx))
                          (unbound (and (fixnump v) (= v -999))))
                     (if unbound
                         (setq old-values
                               (cons (cons nm (cons nil nil)) old-values))
                         (setq old-values
                               (cons (cons nm (cons t v)) old-values)))))
                  (t nil)))
              (setq idx (+ idx 1))
              (setq sn (cdr sn))))
          ;; ---- 4. Mutate instance to its new class + remap values ----
          (aset instance 1 new-cls)
          (aset instance 2 (make-array (length new-slot-names)))
          (aset instance 3 (%clos-layout new-cls))
          (let ((sn new-slot-names) (idx 0) (nsv (aref instance 2)))
            (loop
              (when (null sn) (return nil))
              (progn
                (let* ((nm (car sn))
                       (shared-new (%slot-class-owner new-name nm))
                       (pair (let ((cur old-values) (found nil))
                               (loop
                                 (when (null cur) (return found))
                                 (when (eq (car (car cur)) nm)
                                   (setq found (car cur))
                                   (return found))
                                 (setq cur (cdr cur))))))
                  (cond
                    ;; Shared in the new class: value lives in per-class
                    ;; storage; the instance cell is unused.  Old local
                    ;; value is NOT transferred (CLHS 7.2.1 — only
                    ;; local-in-new slots retain values).
                    (shared-new
                     (aset nsv idx -999))
                    ;; Local in new + existed bound in old: retain.
                    ((and pair (car (cdr pair)))
                     (aset nsv idx (cdr (cdr pair))))
                    ;; Existed-but-unbound or newly added: unbound.
                    ;; Added slots get initforms in %uifdc-default.
                    (t
                     (aset nsv idx -999)))))
              (setq idx (+ idx 1))
              (setq sn (cdr sn))))
          ;; ---- 5. UPDATE-INSTANCE-FOR-DIFFERENT-CLASS (real GF) ----
          (%dispatch-uifdc (cons previous (cons instance initargs)))
          instance)))))

(defun %change-class-default (instance new-class &rest initargs)
  "Default method body for CHANGE-CLASS — thin &rest wrapper over
   %change-class-impl (which takes the initargs as a list)."
  (%change-class-impl instance new-class initargs))

(defun %dispatch-change-class (args)
  "Inline dispatch for CHANGE-CLASS — direct call to default unless GF
   has user methods (cheap path)."
  (let ((gf (%find-gf 'change-class)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (%change-class-default-spread args)))
        (%change-class-default-spread args))))

(defun %change-class-default-spread (args)
  "ARGS is (instance new-class &rest initargs) as a list.  Pass the
   initargs tail straight through to %change-class-impl — the previous
   by-arity ladder capped at 5 elements and silently truncated longer
   initarg lists (change-class.1.10 passes 8)."
  (cond
    ((or (null args) (null (cdr args))) (%signal-program-error))
    (t (%change-class-impl (car args) (car (cdr args)) (cdr (cdr args))))))

(defun change-class (&rest %cc-args)
  "CHANGE-CLASS generic function entry.  Falls through to
   %change-class-default unless user methods were defined.
   CLHS: requires at least 2 args (instance + new-class) —
   change-class.error.1/.2 expect PROGRAM-ERROR."
  (when (or (null %cc-args) (null (cdr %cc-args)))
    (%signal-program-error))
  ;; Neither side may be a built-in class (CLHS 7.2: CHANGE-CLASS applies to
  ;; STANDARD-OBJECT instances and standard classes; upstream
  ;; CHANGE-CLASS.ERROR.5/.6).  A new class given by NAME is resolved first.
  (let* ((inst (car %cc-args))
         (nc (cadr %cc-args))
         (ncls (if (symbolp nc) (find-class nc nil) nc)))
    (when (or (%builtin-class-p (class-of inst)) (%builtin-class-p ncls))
      (error "CHANGE-CLASS: ~S cannot be changed to ~S -- a built-in class is involved."
             inst nc)))
  (%dispatch-change-class %cc-args))

;;; ============================================================
;;; FIND-METHOD, ADD-METHOD, REMOVE-METHOD (CLOS MOP stubs)
;;; ============================================================

;; find-method / add-method / remove-method / method-qualifiers /
;; compute-applicable-methods all live in cl-clos.lisp; the stubs here
;; were shadowing them via last-defun-wins.

;; ensure-generic-function lives in cl-clos.lisp now; the stub here
;; was shadowing it via last-defun-wins.
(defun reinitialize-instance (instance &rest initargs)
  "Per ANSI, REINITIALIZE-INSTANCE calls SHARED-INITIALIZE with the
   instance, slot-names = NIL (so no initforms re-apply), and the
   passed initargs.  Returns INSTANCE.

   Bypass APPLY+&rest through SHARED-INITIALIZE (which truncates
   trailing initargs when modus's funcall passes >4 args through
   the dispatch closure's &rest).  Call %shared-init-default-spread
   directly with the args list, the same way make-instance does.

   CLHS 7.3: the initargs are validated first — against the slot :initarg
   names plus the &key parameter names of the applicable
   REINITIALIZE-INSTANCE / SHARED-INITIALIZE methods.  This used to do NO
   validation at all, so (reinitialize-instance i :totally-bogus 2)
   returned quietly."
  (when (%clos-instance-p (%fin-unwrap instance))
    (%clos-validate-reinit-initargs (%inst-key (%fin-unwrap instance)) initargs))
  (let ((gf (%find-gf 'shared-initialize)))
    (cond
      ((and gf (%gf-methods gf))
       (let* ((sa-args (cons instance (cons nil initargs)))
              (applicable (%collect-applicable-methods gf sa-args)))
         (if applicable
             (%gf-dispatch-standard gf sa-args applicable)
             (%shared-init-default-spread sa-args))))
      (t
       (%shared-init-default-spread (cons instance (cons nil initargs))))))
  instance)

;;; Class obsolescence tracking.  When (make-instances-obsolete C)
;;; runs, we increment a counter on C's descriptor.  Each instance
;;; carries a stamp it was created with; if (instance-stamp ≠
;;; class-stamp) on slot access, we run update-instance-for-redefined-class
;;; once and refresh the stamp.  This is the AMOP redefinition protocol.
(defvar *%class-stamps* nil
  "Alist (class-name . stamp).  Incremented by make-instances-obsolete.")

(defun %class-stamp (class-name)
  (let ((entry (assoc class-name *%class-stamps* :test #'eq)))
    (if entry (cdr entry) 0)))

(defun (setf %class-stamp) (new-val class-name)
  (let ((entry (assoc class-name *%class-stamps* :test #'eq)))
    (if entry
        (set-cdr entry new-val)
        (setq *%class-stamps*
              (cons (cons class-name new-val) *%class-stamps*))))
  new-val)

(defun %make-instances-obsolete-builtin (class)
  "Make every instance of CLASS (and of its subclasses) obsolete: each is
   updated through UPDATE-INSTANCE-FOR-REDEFINED-CLASS at its next slot
   access (see INSTANCES AND THEIR LAYOUT).  Returns CLASS."
  (let ((name (cond ((symbolp class) class)
                    ((%clos-class-p class) (aref class 1))
                    (t nil))))
    (when name
      (let ((entry (assoc name *%class-stamps* :test #'eq)))
        (if entry
            (set-cdr entry (+ (cdr entry) 1))
            (setq *%class-stamps* (cons (cons name 1) *%class-stamps*))))
      (dolist (e *clos-classes*)
        (let ((c (cdr e)))
          (when (and (%clos-class-p c) (>= (array-length c) 6)
                     (or (eq (car e) name) (member name (aref c 4) :test #'eq)))
            (%clos-invalidate-layout c)
            (aset c 5 (cons (aref c 2) t)))))
      (%clos-reg-memo-drop)))
  class)

(defun make-instances-obsolete (class)
  ;; A standard generic function: user methods first, then the built-in
  ;; (%BUILTIN-GF-TRY; %INIT-CLOS-PROTOCOL makes the GF).
  (let ((%r (%builtin-gf-try 'make-instances-obsolete (list class))))
    (if %r (car %r) (%make-instances-obsolete-builtin class))))

;;; ============================================================
;;; MAKE-LOAD-FORM — GF with default error-signaling methods
;;; ============================================================
;;;
;;; Per CLHS 4.3.5 / 21.1, MAKE-LOAD-FORM is a generic function.  The
;;; system-supplied methods on STANDARD-OBJECT, STRUCTURE-OBJECT, and
;;; CONDITION all signal an error; users override per class.  Tests in
;;; make-load-form.lsp probe both branches:
;;;  - (compute-applicable-methods #'make-load-form (list obj)) → non-NIL
;;;  - (handler-case (make-load-form obj) (error nil :good)) → :good
;;; Without the GF registered, the test bodies error on #'make-load-form
;;; (UNDEFINED-FUNCTION), the outer handler-case catches, and the whole
;;; file crash-fails.
(defun %make-load-form-default (obj &optional env)
  (declare (ignore env))
  (error "no MAKE-LOAD-FORM method defined for ~S" obj))

(defun make-load-form (obj &optional env)
  "Generic function — dispatches via %gf-dispatch."
  (%gf-dispatch 'make-load-form (list obj env)))

(defun %init-make-load-form ()
  "Register the MAKE-LOAD-FORM GF and its default error-signaling
   methods on STANDARD-OBJECT, STRUCTURE-OBJECT, and CONDITION.
   Top-level forms don't auto-run on bare-metal builds, so this has
   to be called explicitly from kernel-main."
  ;; Keep the image's own MAKE-LOAD-FORM (it dispatches by name already):
  ;; letting %MAKE-GF EVAL a dispatch stub this early in boot compiled the
  ;; stub's quoted name as an unrelated string, and every MAKE-LOAD-FORM
  ;; call then signalled "undefined generic function
  ;; \"%MVM-EVAL-THUNK$$LAMBDA2\"" (upstream MAKE-LOAD-FORM.13-15).
  (let ((saved (and (boundp '*gf-stub-reuse-fbound*) *gf-stub-reuse-fbound*)))
    (setq *gf-stub-reuse-fbound* t)
    (%defgeneric 'make-load-form '(object &optional environment) nil)
    (setq *gf-stub-reuse-fbound* saved))
  (%defmethod 'make-load-form nil '(standard-object)
              #'%make-load-form-default)
  (%defmethod 'make-load-form nil '(structure-object)
              #'%make-load-form-default)
  (%defmethod 'make-load-form nil '(condition)
              #'%make-load-form-default)
  (handler-case (%register-gf-fn #'make-load-form 'make-load-form)
                (t (c) nil)))

(defun make-load-form-saving-slots (object &key slot-names environment)
  "Per CLHS 7.1: return (values creation-form initialization-form)
   that, when evaluated, reconstructs OBJECT with the named slots.

   Returns two forms:
     creation-form     = (allocate-instance (find-class 'CLASS-NAME))
     initialization-form =
       (progn
         (setf (slot-value <obj> 'slot1) (load-time-value …))
         …)

   The caller (a binary FASL emitter, normally) walks these forms.
   Modus doesn't have a FASL emitter, but tests probe the SHAPE of
   the return values, and the values themselves must be valid forms."
  (declare (ignore environment))
  ;; DEFSTRUCT instances use a positional array representation (slot-0 =
  ;; '%struct-instance, slot-1 = type-name, slots 2+ = field values).  The
  ;; creation-form reconstructs the whole struct in one shot via
  ;; %ALLOC-STRUCT — which when EVAL'd yields a fresh struct whose CLASS-OF
  ;; is EQ to the original's (both resolve to the same struct class proxy
  ;; keyed by type-name).  Because every slot value is embedded in the
  ;; creation-form, the initialization-form is an empty (PROGN); the test's
  ;; SUBST NEWOBJ OBJECT then has nothing to rewrite, which is fine.
  (when (%struct-instance-p object)
    (let* ((type-name (%struct-type-name object))
           (n-slots (- (array-length object) 2))   ; slots 2+ are fields
           ;; Read field values straight out of the instance array (slots
           ;; 2..len-1, in effective-slot order — same order %ALLOC-STRUCT
           ;; writes them back).  Build the positional value list literally
           ;; so the creation-form is (%alloc-struct 'NAME '(v0 v1 ...)) —
           ;; a single QUOTE survives runtime EVAL cleanly (a (LIST …) form
           ;; depends on runtime LIST + nested QUOTE, which proved fragile).
           (vals
             (let ((acc nil) (i (- n-slots 1)))
               (loop
                 (when (< i 0) (return acc))
                 (setq acc (cons (aref object (+ 2 i)) acc))
                 (setq i (- i 1)))))
           (creation-form
             (list '%alloc-struct (list 'quote type-name) (list 'quote vals)))
           (init-form (list 'progn)))
      (return-from make-load-form-saving-slots
        (values creation-form init-form))))
  ;; Only standard CLOS instances reach the slot-by-slot path below.
  (when (or (null object) (not (%clos-instance-p object)))
    (return-from make-load-form-saving-slots (values nil nil)))
  (let* ((class-name (%inst-key object))
         (cls (%find-clos-class class-name))
         (slots (cond
                  ;; explicit :slot-names list (and not T) → use as given
                  ((and slot-names (not (eq slot-names t))) slot-names)
                  ;; CLOS: all slots from the class slot list
                  (cls (aref cls 2))
                  (t nil)))
         (creation-form
           (list 'allocate-instance (list 'find-class (list 'quote class-name))))
         ;; Per CLHS 3.2.4.4 / make-load-form-saving-slots: the init-form
         ;; references the OBJECT directly so the FASL emitter (here, the
         ;; ANSI test via SUBST NEWOBJ OBJECT) can rewrite it to operate on
         ;; the freshly-created instance.  Only BOUND slots get a setter —
         ;; unbound slots must stay unbound after reconstruction.  Use a
         ;; direct SET-SLOT-VALUE call rather than the SETF macro: runtime-
         ;; EVAL of (setf (slot-value …) …) doesn't take effect, whereas the
         ;; direct setter does.
         (init-pairs
           (let ((acc nil) (cur slots))
             (loop
               (when (null cur) (return (nreverse acc)))
               (let ((sname (car cur)))
                 (when (handler-case (%slot-boundp object sname) (t (c) nil))
                   (let ((val (handler-case (%slot-value object sname) (t (c) nil))))
                     (setq acc (cons (list 'set-slot-value
                                           object (list 'quote sname) (list 'quote val))
                                     acc)))))
               (setq cur (cdr cur)))))
         (init-form (cons 'progn init-pairs)))
    (values creation-form init-form)))

;; NOTE: set-find-class is implemented in cl-conditions.lisp (it mutates
;; *clos-classes*).  An earlier stub HERE shadowed it via last-defun-wins,
;; silently dropping every (setf (find-class NAME) …).  Removed so the real
;; one wins.
(defun set-class-name (cls new-name)
  "(setf (class-name CLS) NEW-NAME) per CLHS 4.3.6.  Mutate the class
   object's name slot in place and return NEW-NAME.  The SETF macro's
   generic fallback rewrites (setf (class-name c) v) → (set-class-name c v).
   (SETF CLASS-NAME) is a standard generic function: user methods first."
  (let ((%r (%builtin-gf-try '(setf class-name) (list new-name cls))))
    (if %r
        (car %r)
        (progn
          (when (%clos-class-p cls)
            (%set-class-name cls new-name))
          new-name))))

;; #'(SETF CLASS-NAME) as a function object (upstream SETF-CLASS-NAME.1).
;; Installed by %INIT-CLOS-PROTOCOL through SET-FDEFINITION, and made a generic
;; function there: an image (DEFUN (SETF X) ...) is not in the runtime's
;; function tables, so (FBOUNDP '(SETF X)) would still be NIL.
(defun %setf-class-name-fn (new-name cls)
  (set-class-name cls new-name))

;;; GET-INTERNAL-REAL-TIME lives with GET-INTERNAL-RUN-TIME and
;;; INTERNAL-TIME-UNITS-PER-SECOND, up at "THE INTERNAL CLOCKS ARE CLOCKS".
;;; The copy that used to be here was LAST, so it was the one that won, and
;;; it was a call counter for two reasons at once:
;;;
;;;   (let ((t (handler-case (syscall3 201 0 0 0) (t (c) 0)))) …)
;;;
;;; (1) it BOUND T.  T is a constant; a reference to `t' in the body reads
;;; the constant, so `(integerp t)' asked whether TRUE is an integer, said
;;; NO, and fell through to the counter on EVERY call regardless of what
;;; the syscall returned.  (2) Even had it worked, syscall 201 is `time(2)'
;;; — WHOLE SECONDS since the epoch — reported as if it were the 1000ths
;;; INTERNAL-TIME-UNITS-PER-SECOND promised, and 201 is `listen(2)' on the
;;; AArch64 generic ABI, so this was never portable either.

;;; CLASS-OF — strict 1-arg arity.  Every object has a class (CLHS 4.3.1).
;;; It used to answer NIL for everything but a CLOS instance -- conditions,
;;; structs, 5, "s".  Non-CLOS objects get FIND-CLASS's canonical proxy, so
;;; (eq (class-of c) (find-class (type-of c))) holds.
(defun %class-of-builtin-name (x)
  "The CLHS 4.3.7 built-in class name for a non-CLOS, non-struct object."
  (let ((ty (type-of x)))
    (cond
      ;; Tagged conses underneath: test before TYPE-OF says CONS.
      ((packagep x) 'package)
      ((streamp x)
       (if (member ty '(broadcast-stream concatenated-stream echo-stream
                        file-stream string-stream synonym-stream two-way-stream))
           ty 'stream))
      ((member ty '(symbol null cons string character hash-table package
                    pathname logical-pathname readtable random-state
                    single-float double-float ratio complex function
                    broadcast-stream concatenated-stream echo-stream
                    file-stream string-stream synonym-stream two-way-stream
                    stream bit-vector))
       ty)
      ((or (eq ty 'boolean) (eq ty 'keyword)) 'symbol)
      ;; LONG-FLOAT is DOUBLE-FLOAT's format here and SHORT-FLOAT is
      ;; SINGLE-FLOAT's (as SBCL): one class each (PRINT.ARRAY.0.11 read a
      ;; long 0.0 back as a double of another class)
      ((eq ty 'long-float) 'double-float)
      ((eq ty 'short-float) 'single-float)
      ((integerp x) 'integer)
      (t (let ((d (%type-of-for-dispatch x)))
           (if (eq d 'boolean) 'symbol d))))))

(defun %class-metaclass-name (c)
  "The name of the class C, a class, is an instance of.  CLASS-OF, TYPE-OF, TYPEP, method
   dispatch and the printer all ask here; each had its own answer, and (CLASS-OF
   (FIND-CLASS 'ERROR)) was STANDARD-OBJECT, its TYPE-OF BUILT-IN-CLASS."
  (if (%clos-class-p c)
      (cond ((%builtin-class-p c) 'built-in-class)
            ((%class-funcallable-p (aref c 1)) 'funcallable-standard-class)
            (t 'standard-class))
      (let ((n (%class-proxy-name c)))
        (cond ((or (%find-struct-type n) (eq n 'structure-object)) 'structure-class)
              ((%cond-reg-find n) 'condition-class)
              ((%builtin-class-proxy-p c) 'built-in-class)
              ;; generic functions are called: a program's class of them needs this metaclass
              ((and (member n '(generic-function standard-generic-function))
                    (%find-clos-class 'funcallable-standard-class))
               'funcallable-standard-class)
              (t 'standard-class)))))       ; STANDARD-OBJECT and the other metaobject classes

(defun %builtin-descriptor-name-p (name)
  "NAME is one of the built-in classes that have a class object like a DEFCLASS's: pathnames are
   made as instances."
  (or (eq name 'pathname) (eq name 'logical-pathname)))

(defun %builtin-class-p (c)
  "C is a built-in class, in either form: what DEFCLASS, MAKE-INSTANCE and CHANGE-CLASS refuse."
  (or (%builtin-class-proxy-p c)
      (and (%clos-class-p c) (%builtin-descriptor-name-p (aref c 1)))))

(defun %builtin-class-proxy-p (x)
  "True when X is the class of a BUILT-IN type (CLHS 4.3.7): a class proxy
   that is not a DEFSTRUCT's, not a condition type's, and not
   STANDARD-OBJECT / STRUCTURE-OBJECT.  CLASS-OF, TYPEP and DEFCLASS agree
   on this through one predicate."
  (and (%class-proxy-p x)
       (let ((n (%class-proxy-name x)))
         (not (or (%find-struct-type n)
                  (%cond-reg-find n)
                  (eq n 'standard-object)
                  (eq n 'structure-object)
                  ;; the metaclasses are STANDARD-CLASS instances, not
                  ;; built-in classes (upstream BUILT-IN-CLASS-CPL)
                  (member n '(class built-in-class standard-class structure-class
                              condition-class funcallable-standard-class metaobject
                              generic-function standard-generic-function
                              method standard-method method-combination)))))))

(defun %class-of-common-name (x)
  "%CLASS-OF-BUILTIN-NAME's answer for the commonest kinds of object, found
   without TYPE-OF (which builds a type) -- NIL for any other.  None of these
   is an instance, a class, a condition or a structure."
  (cond ((null x) 'null)
        ((fixnump x) 'integer)
        ((characterp x) 'character)
        ((symbolp x) 'symbol)
        ;; a method record is a cons, of its own class
        ((%rt-consp x) (if (%standard-method-p x) nil 'cons))
        ((stringp x) 'string)
        ((floatp-impl x)
         (let ((ty (%float-declared-type x)))
           (cond ((eq ty 'long-float) 'double-float)
                 ((eq ty 'short-float) 'single-float)
                 (t ty))))
        ((bignump x) 'integer)
        ((hash-table-p x) 'hash-table)
        (t nil)))

(defun class-of (x &rest extra)
  (if extra
      (%program-error "class-of requires exactly 1 argument")
      ;; an instance first: SLOT-VALUE asks
      (if (%clos-instance-p x)
          (%inst-class x)
          (%class-of-1 x (%class-of-common-name x)))))

(defun %class-of-1 (x common)
  "CLASS-OF of X, not an instance; COMMON is %CLASS-OF-COMMON-NAME's answer."
  (cond
    ;; FIND-CLASS of a built-in name, which is known to be one
    (common (or (%find-clos-class common) (%get-class-proxy common)))
    ((%fin-p x)           (%inst-class (%fin-instance x)))
    ((or (%clos-class-p x) (%class-proxy-p x)) (find-class (%class-metaclass-name x)))
    ((%condition-p x)     (find-class (%condition-type-name x)))
    ;; Not FIND-CLASS: a struct compiled into the image has no runtime
    ;; type descriptor for it to find ("class not found").
    ((%struct-instance-p x)
     (let ((n (%struct-type-name x)))
       (or (%find-clos-class n) (%get-class-proxy n))))
    (t (find-class (%class-of-builtin-name x)))))

;;; SLOT-VALUE — strict 2-arg arity
(defun slot-value (obj slot-name &rest extra)
  (if extra
      (%program-error "slot-value requires exactly 2 arguments")
      (if (null slot-name)
          (%program-error "slot-value requires a slot name")
          (progn
            (when (and (not (%plain-instance-p obj)) (%builtin-instance-p obj))
              (%slot-of-builtin-error 'slot-value obj slot-name))
            (%slot-value obj slot-name)))))

;;; ============================================================
;;; CLOS protocol completion
;;; ============================================================
;;;
;;; Six generic functions that ANSI requires but that modus had
;;; previously stubbed as no-ops: INITIALIZE-INSTANCE,
;;; UPDATE-INSTANCE-FOR-DIFFERENT-CLASS, UPDATE-INSTANCE-FOR-REDEFINED-
;;; CLASS, NO-APPLICABLE-METHOD, NO-NEXT-METHOD, and SLOT-MISSING (the
;;; user-callable entry on top of the internal %dispatch-slot-missing).
;;;
;;; Each follows the same pattern as SHARED-INITIALIZE: a
;;; %default-NAME defun holding the system-supplied behaviour, a
;;; %dispatch-NAME(args) that consults the GF registry for user
;;; methods, and the user-facing NAME (&rest args) entry that calls
;;; the dispatcher.  Init at boot via %init-clos-protocol.

;;; ---- INITIALIZE-INSTANCE -----------------------------------------
;;; Per CLHS 7.1.1, INITIALIZE-INSTANCE invokes SHARED-INITIALIZE with
;;; the instance, slot-names = T (apply all initforms for unbound
;;; slots), and the initargs.  Returns the instance.
(defun %initialize-instance-default-1 (instance slot-names initargs)
  "List-form initialize-instance default — takes initargs as a list,
   not a &rest tail.  Modus's funcall-with-&rest collapses arguments
   when nargs > +max-reg-args+, so the apply'd chain
   IIdefault → shared-initialize → %dispatch → %shared-init-default
   silently drops trailing initargs.  Bypass that whole stack: build
   the same effect inline by directly calling %shared-initialize-default
   through the list-spread helper that already handles this shape."
  ;; Check for user methods on shared-initialize; fall through to default
  ;; with the args list.  (initialize-instance methods would have already
  ;; dispatched higher up; this is the default body.)
  (let* ((sa-args (cons instance (cons slot-names initargs)))
         (gf (%find-gf 'shared-initialize)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%collect-applicable-methods gf sa-args)))
          (if applicable
              (%gf-dispatch-standard gf sa-args applicable)
              (%shared-init-default-spread sa-args)))
        (%shared-init-default-spread sa-args)))
  instance)

(defun %initialize-instance-default (instance &rest initargs)
  "Same as -1 but exposed for the &rest signature used by methods."
  (%initialize-instance-default-1 instance t initargs))

(defun %dispatch-initialize-instance (args)
  "ARGS is (instance &rest initargs).  Calling the default needs the
   list-form helper because modus' funcall+&rest loses trailing args
   when nargs > +max-reg-args+."
  (let ((gf (%find-gf 'initialize-instance)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (%initialize-instance-default-1 (car args) t (cdr args))))
        (%initialize-instance-default-1 (car args) t (cdr args)))))

(defun initialize-instance (&rest %ii-args)
  (%dispatch-initialize-instance %ii-args))

;;; ---- NO-APPLICABLE-METHOD / NO-NEXT-METHOD -----------------------
;;; CLHS 7.6.6.2 / 7.6.6.3.  Both are GFs whose default behaviour is to
;;; signal an error.  Letting them be regular functions means a user
;;; can shadow the error by adding their own method (used by some
;;; test files to swallow expected misses).
(defun %no-applicable-method-default (gf &rest args)
  (declare (ignore args))
  (error "no applicable method for generic function ~S" gf))

(defun %dispatch-no-applicable-method (args)
  (let ((gf (%find-gf 'no-applicable-method)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (apply #'%no-applicable-method-default args)))
        (apply #'%no-applicable-method-default args))))

(defun no-applicable-method (&rest %nam-args)
  (%dispatch-no-applicable-method %nam-args))

(defun %no-next-method-default (gf method &rest args)
  (declare (ignore args))
  (error "call-next-method: no next method on ~S after ~S" gf method))

(defun %dispatch-no-next-method (args)
  (let ((gf (%find-gf 'no-next-method)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (apply #'%no-next-method-default args)))
        (apply #'%no-next-method-default args))))

(defun no-next-method (&rest %nnm-args)
  (%dispatch-no-next-method %nnm-args))

;;; ---- SLOT-MISSING -------------------------------------------------
;;; Existing internal %dispatch-slot-missing exists but there's no
;;; user-callable entry.  Real default: signal an error.
(defun %slot-missing-default (class instance slot-name operation &optional new-value)
  (declare (ignore class instance new-value))
  (error "slot-missing: ~S has no slot ~S during ~S"
         instance slot-name operation))

(defun slot-missing (class instance slot-name operation &rest new-value-arg)
  "Default implementation signals an error; user methods on
   SLOT-MISSING can override via DEFMETHOD.  NEW-VALUE is passed on only
   when supplied, so a method's &optional supplied-p sees the difference
   (upstream SLOT-MISSING.1/.4/.5)."
  (let* ((gf (%find-gf 'slot-missing))
         (new-value (car new-value-arg))
         (args (list* class instance slot-name operation
                      (if new-value-arg (list new-value) nil))))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (%slot-missing-default class instance slot-name operation new-value)))
        (%slot-missing-default class instance slot-name operation new-value))))

;;; ---- UPDATE-INSTANCE-FOR-* (real GFs, default = no-op) -----------
;;; The default methods are no-ops so old behaviour (returning the
;;; instance) is preserved, but registering them as GFs means users
;;; can add methods that CHANGE-CLASS / class redefinition will pick
;;; up.  ANSI requires these to be GFs.
(defun %uifdc-default (previous current &rest initargs)
  "Default primary for UPDATE-INSTANCE-FOR-DIFFERENT-CLASS (CLHS 7.7.2):
   equivalent to (apply #'shared-initialize current added-slots initargs)
   where added-slots are the local slots of CURRENT's class that did not
   exist in PREVIOUS's class.  Implemented directly (initarg application
   leftmost-wins + initforms for still-unbound added slots) rather than
   through the shared-initialize spread path, which also runs
   :default-initargs — those must NOT apply on change-class."
  (when (or (null current) (not (%clos-instance-p current)))
    (return-from %uifdc-default current))
  (let* ((new-name (%inst-key current))
         (new-cls (%find-clos-class new-name))
         (old-name (if (and previous (%clos-instance-p previous))
                       (%inst-key previous)
                       nil))
         (old-cls (if old-name (%find-clos-class old-name) nil))
         (old-slot-names (if old-cls (aref old-cls 2) nil)))
    (when (null new-cls) (return-from %uifdc-default current))
    ;; Added slots: local in the new class, absent from the old class.
    (let ((added nil))
      (let ((sn (aref new-cls 2)))
        (loop
          (when (null sn) (return nil))
          (let ((nm (car sn)))
            (when (and (null (member nm old-slot-names :test #'eq))
                       (null (%slot-class-owner new-name nm)))
              (setq added (cons nm added))))
          (setq sn (cdr sn))))
      ;; 1. Apply initargs (leftmost wins) — they may set ANY slot of
      ;;    the new class, not just added ones (change-class.1.5).
      (let ((set-slots (%shared-init-apply-initargs
                        current new-name initargs nil)))
        ;; 2. Initforms for added slots still unbound + not initarg-set.
        (let ((cur added))
          (loop
            (when (null cur) (return nil))
            (let* ((nm (car cur))
                   (already (member nm set-slots :test #'eq))
                   (idx (%clos-slot-index new-cls nm))
                   (unbound (if (>= idx 0)
                                (let ((v (aref (%inst-slots current) idx)))
                                  (and (fixnump v) (= v -999)))
                                nil)))
              (when (and (null already) unbound)
                (let ((thunk (%clos-initform-thunk new-name nm)))
                  (when thunk
                    (set-slot-value current nm (funcall thunk))))))
            (setq cur (cdr cur))))))
    current))

(defun %dispatch-uifdc (args)
  (let ((gf (%find-gf 'update-instance-for-different-class)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (apply #'%uifdc-default args)))
        (apply #'%uifdc-default args))))

(defun update-instance-for-different-class (&rest %u-args)
  (%dispatch-uifdc %u-args))

(defun %uifrc-default (instance added-slots discarded-slots plist &rest initargs)
  "The standard UPDATE-INSTANCE-FOR-REDEFINED-CLASS method (CLHS 4.3.6.2):
   SHARED-INITIALIZE on the ADDED slots, so their initforms (and any
   INITARGS) fill them."
  (declare (ignore discarded-slots plist))
  (%dispatch-shared-init (cons instance (cons added-slots initargs)))
  instance)

(defun %dispatch-uifrc (args)
  (let ((gf (%find-gf 'update-instance-for-redefined-class)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (apply #'%uifrc-default args)))
        (apply #'%uifrc-default args))))

(defun update-instance-for-redefined-class (&rest %u-args)
  (%dispatch-uifrc %u-args))

;;; ---- PRINT-OBJECT -------------------------------------------------
;;; Default method: write something readable.  Tests in print-object.lsp
;;; just probe that the GF exists and is dispatchable; full ~S-equivalent
;;; output isn't required.
(defun %print-object-default (object stream)
  "The standard method: what the printer prints when no user method applies.
   (It used to print nothing, so a user method's CALL-NEXT-METHOD lost the
   default output.)"
  (cond ((%clos-instance-p object) (%print-instance-default object stream))
        ((%fin-p object) (%print-instance-default (%fin-instance object) stream))
        ((%struct-instance-p object) (%print-struct-default object stream nil *print-escape*))
        (t (%write-obj object stream nil *print-escape*)))
  object)

(defun %dispatch-print-object (args)
  (let ((gf (%find-gf 'print-object)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (apply #'%print-object-default args)))
        (apply #'%print-object-default args))))

(defun print-object (object stream)
  (%dispatch-print-object (list object stream)))

;;; ---- DESCRIBE-OBJECT ---------------------------------------------
(defun %describe-object-default (object stream)
  "The system DESCRIBE-OBJECT method: the object, its type, and for a
   symbol its value and function.  It used to print nothing at all, so
   DESCRIBE wrote nothing for anything (upstream DESCRIBE.1-4)."
  (let ((*print-readably* nil))
    (format stream "~&~S~%  [~S]~%" object (type-of object))
    (when (symbolp object)
      (when (boundp object)
        (format stream "  Value: ~S~%" (symbol-value object)))
      (when (fboundp object)
        (format stream "  Function: ~S~%"
                (if (macro-function object) :macro (fdefinition object))))))
  (values))

(defun %dispatch-describe-object (args)
  (let ((gf (%find-gf 'describe-object)))
    (if (and gf (%gf-methods gf))
        (let ((applicable (%gf-applicable-cached gf args)))
          (if applicable
              (%gf-dispatch-standard gf args applicable)
              (apply #'%describe-object-default args)))
        (apply #'%describe-object-default args))))

(defun describe-object (object stream)
  (%dispatch-describe-object (list object stream)))

;;; ---- Initialization -----------------------------------------------
;;; A standard GF whose built-in function already consults its own GF
;;; (%GF-SELF-DISPATCHING-BUILTIN-P): make the GF object, but keep the
;;; built-in as the function -- a plain dispatcher in its place would skip the
;;; built-in's own work (CHANGE-CLASS's argument checks, the printer's
;;; *PRINT-LEVEL*).
(defun %builtin-defgeneric (name lambda-list)
  ;; The function binding is never touched: with *%GF-SKIP-STUB* %MAKE-GF
  ;; installs no stub (%MAKE-GF-STUB does it by EVAL of a DEFUN, and this runs
  ;; in kernel-main, where EVAL is not safe -- the JS MVM image faulted), and
  ;; nothing else in %DEFGENERIC sets it.  Nor may this restore it: at boot
  ;; SET-SYMBOL-FUNCTION runs the JIT's invalidation hook before the kernel
  ;; is up (the JS MVM faulted there too).
  (unless (%find-gf name)
    (let ((*%gf-skip-stub* t))
      (declare (special *%gf-skip-stub*))
      (%defgeneric name lambda-list nil))))

;;; A system-supplied default method, recorded so the dispatchers can tell it
;;; from a user's (%BUILTIN-GF-TRY, %USER-PRINT-OBJECT-P).
(defun %builtin-default-method (name specializers fn)
  (setq *%builtin-gf-default-fns* (cons fn *%builtin-gf-default-fns*))
  (%defmethod name nil specializers fn))

(defun %gf-applicable-non-default-p (gf args)
  "Some method other than a system default (%BUILTIN-DEFAULT-METHOD) applies."
  (let ((cur (%collect-applicable-methods gf args)) (found nil))
    (loop
      (when (or found (null cur)) (return found))
      (unless (member (%method-fn (car cur)) *%builtin-gf-default-fns*)
        (setq found t))
      (setq cur (cdr cur)))))

(defun %init-clos-protocol ()
  "Register the CLOS GFs that have system-supplied default methods.
   Called once from kernel-main after %init-make-load-form."
  ;; INITIALIZE-INSTANCE — register the GF but DON'T install a default
  ;; method on standard-object.  %dispatch-initialize-instance falls
  ;; through to %initialize-instance-default-1 directly when no
  ;; user-defined methods apply.  Installing a default method whose
  ;; body uses &rest+apply hits the funcall+&rest truncation that
  ;; loses trailing initargs.
  (%ensure-funcallable-classes)
  (%builtin-defgeneric 'initialize-instance '(instance &rest initargs))
  ;; NO-APPLICABLE-METHOD / NO-NEXT-METHOD
  (%builtin-defgeneric 'no-applicable-method '(gf &rest args))
  (%builtin-default-method 'no-applicable-method '(t)
              (lambda (&rest args) (apply #'%no-applicable-method-default args)))
  (%builtin-defgeneric 'no-next-method '(gf method &rest args))
  (%builtin-default-method 'no-next-method '(t)
              (lambda (&rest args) (apply #'%no-next-method-default args)))
  ;; SLOT-MISSING / SLOT-UNBOUND
  (%builtin-defgeneric 'slot-missing '(class instance slot-name operation &optional new-value))
  (%builtin-default-method 'slot-missing '(t)
              (lambda (&rest args) (apply #'%slot-missing-default args)))
  ;; UPDATE-INSTANCE-FOR-*
  (%builtin-defgeneric 'update-instance-for-different-class '(previous current &rest initargs))
  (%builtin-default-method 'update-instance-for-different-class '(standard-object standard-object)
              (lambda (&rest args) (apply #'%uifdc-default args)))
  (%builtin-defgeneric 'update-instance-for-redefined-class
              '(instance added-slots discarded-slots plist &rest initargs))
  (%builtin-default-method 'update-instance-for-redefined-class '(standard-object)
              (lambda (&rest args) (apply #'%uifrc-default args)))
  ;; PRINT-OBJECT / DESCRIBE-OBJECT
  (%builtin-defgeneric 'print-object '(object stream))
  (%builtin-default-method 'print-object '(t)
              (lambda (obj s) (%print-object-default obj s)))
  (%builtin-defgeneric 'describe-object '(object stream))
  (%builtin-default-method 'describe-object '(t)
              (lambda (obj s) (%describe-object-default obj s)))
  ;; Register all fn-pointers for #'name → GF lookup.
  (handler-case (%register-gf-fn #'initialize-instance 'initialize-instance) (t (c) nil))
  (handler-case (%register-gf-fn #'no-applicable-method 'no-applicable-method) (t (c) nil))
  (handler-case (%register-gf-fn #'no-next-method 'no-next-method) (t (c) nil))
  (handler-case (%register-gf-fn #'slot-missing 'slot-missing) (t (c) nil))
  (handler-case (%register-gf-fn #'update-instance-for-different-class
                                 'update-instance-for-different-class) (t (c) nil))
  (handler-case (%register-gf-fn #'update-instance-for-redefined-class
                                 'update-instance-for-redefined-class) (t (c) nil))
  (handler-case (%register-gf-fn #'print-object 'print-object) (t (c) nil))
  (handler-case (%register-gf-fn #'describe-object 'describe-object) (t (c) nil))
  ;; SHARED-INITIALIZE, CHANGE-CLASS, REINITIALIZE-INSTANCE, MAKE-LOAD-FORM
  ;; are registered elsewhere — but their fn-pointer→name mapping wasn't.
  (handler-case (%register-gf-fn #'shared-initialize 'shared-initialize) (t (c) nil))
  (handler-case (%register-gf-fn #'change-class 'change-class) (t (c) nil))
  (handler-case (%register-gf-fn #'reinitialize-instance 'reinitialize-instance) (t (c) nil))
  ;; The standard GFs implemented as built-ins that consult their own GF
  ;; (%BUILTIN-GF-TRY, CLASS-NAME): a GF object with NO default method, and the
  ;; function registered, so each is a GENERIC-FUNCTION (upstream
  ;; ALL-STANDARD-GENERIC-FUNCTIONS-ARE-INSTANCES-OF-THAT-CLASS).
  ;; No lambda list, as when a first DEFMETHOD makes one: a declared list
  ;; would hold user methods to congruence they were never checked for.
  ;; Each gets a default T method that runs the built-in (see
  ;; %BUILTIN-GF-TRY for why it must exist).
  (handler-case (set-fdefinition '(setf class-name) #'%setf-class-name-fn)
    (t (c) nil))
  (dolist (e (list (list #'add-method 'add-method 2 (lambda (g m) (%add-method-builtin g m)))
                   (list #'remove-method 'remove-method 2 (lambda (g m) (%remove-method-builtin g m)))
                   (list #'find-method 'find-method 3
                         (lambda (g q s &rest r) (apply #'%find-method-builtin g q s r)))
                   (list #'allocate-instance 'allocate-instance 1
                         (lambda (c &rest r) (apply #'%allocate-instance-builtin c r)))
                   (list #'compute-applicable-methods 'compute-applicable-methods 2
                         (lambda (g a) (%compute-applicable-methods-builtin g a)))
                   (list #'function-keywords 'function-keywords 1 (lambda (m) (%function-keywords-builtin m)))
                   (list #'make-instances-obsolete 'make-instances-obsolete 1
                         (lambda (c) (%make-instances-obsolete-builtin c)))
                   (list #'method-qualifiers 'method-qualifiers 1 (lambda (m) (%method-qualifiers-builtin m)))
                   (list #'class-name 'class-name 1 (lambda (c) (%class-name-builtin c)))
                   (list #'slot-unbound 'slot-unbound 3 (lambda (c o s) (%slot-unbound-builtin c o s)))
                   (list #'%setf-class-name-fn '(setf class-name) 2
                         (lambda (n c)
                           (when (%clos-class-p c) (%set-class-name c n))
                           n))))
    (handler-case
        ;; (#'NAME NAME N DEFAULT): the image's #'NAME is the object runtime
        ;; code sees; FDEFINITION here, at boot, is not EQ to it.
        (let ((name (cadr e)) (fn (cadddr e)) (specs nil))
          (dotimes (i (caddr e)) (setq specs (cons t specs)))
          (%builtin-defgeneric name nil)
          (%builtin-default-method name specs fn)
          (%register-gf-fn (car e) name))
      (t (c) nil)))
  nil)

;; %EXPAND-DEFTYPE has NO definition in this file (WS3 STEP 4): the
;; evaluator engine provides it — tree-walker.lisp in the fork builds,
;; mvm-eval.lisp in the production images.  Consumers here (typep/subtypep)
;; resolve to the build's engine via whole-program last-defun-wins.  Do
;; NOT add a stub defun: a third same-name copy re-triggers the
;; duplicate-defun by-name ambiguity (CHUNK-CRASH regression class).
(defun %clos-cpl-has-p (obj name)
  "True iff NAME is EQ to a class name in the CPL of the CLOS instance OBJ."
  (let ((c (%obj-cpl obj)))
    (loop
      (when (null c) (return nil))
      (when (eq (car c) name) (return t))
      (setq c (cdr c)))))
