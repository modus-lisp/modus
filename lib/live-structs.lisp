;;;; live-structs.lisp -- structures that outlive their DEFSTRUCT, for code replaced while it runs.
;;;;
;;;; A structure instance names its type, not its layout: a vector of the marker, the type's name and
;;;; the slots.  A DEFSTRUCT evaluated again with other slots leaves every instance there is with the
;;;; old ones.  One too short is refused by the new accessors; one whose slots only moved is READ
;;;; WRONG, and nothing says so.  (Classes need none of this: CLOS brings an instance up to date.)
;;;;
;;;;   (let ((before (live-structs-begin)))
;;;;     ... load the new code ...
;;;;     (live-structs-finish before))
;;;;
;;;; BEGIN remembers the types there are and every instance.  FINISH makes, for each instance of a type
;;;; whose slots changed, a new one -- the slots of the same name copied, a new slot as the type's
;;;; constructor leaves it -- and then the old one BECOMES the new one: every reference there is to it,
;;;; in the heap, in closures, on the stacks, in registers saved, is to the new one.
;;;;
;;;; THE COLLECTOR DOES THAT.  A copying collector leaves a forward in the first word of what it has
;;;; copied, and changes each reference it meets to where the forward points.  x86-64's follows a forward
;;;; into the space it is emptying (EMIT-X64-GEN-COPY-OBJECT, for the second phase of a major).  So
;;;; %BECOME writes such forwards itself, old to new, and collects once.  Between the first forward and
;;;; that collection an old object has no header: nothing may look at one, or allocate.
;;;;
;;;; Both must be in region 0's semispace: an old space is given up first (GC-UNTENURE) and made again
;;;; after.  Elsewhere (%BECOME-P) FINISH refuses, before it has changed anything.
;;;;
;;;; Between BEGIN and FINISH no other thread may run code that is being replaced.  An instance made in
;;;; between by old code is found if the old and the new layout differ in length, not if the slots only moved.
;;;;
;;;; CODE COMPILED AGAINST THE OLD LAYOUT IS NOT CHANGED.  A compiled call of an accessor is the slot's
;;;; position, not a call (COMPILE-CALL), so what was compiled against the old DEFSTRUCT and is not
;;;; replaced in the same step reads the wrong slot of a new instance, silently.  A pea names what it
;;;; was built against for this reason: every pea that reaches a changed one is replaced with it
;;;; (PEA-DEPENDENTS).

(in-package :modus-int)

(defun %become-p ()
  "Whether this image's collector follows a forward into the space it empties: x86-64 with
   generational GC built in."
  (and (member :x86-64 *features*) (> most-positive-fixnum #x3FFFFFFF)
       (= 1 (%gc-meta-scale)) (/= 0 (%census-cons-bitmap))
       (= (%gc-region) (%gc-region-0))))

(defun %become-span ()
  "(values START END) of region 0's semispace in use, raw."
  (let* ((r (%gc-region-0)) (k (%gc-meta-scale)) (from (%gc-meta-read r k)))
    (values from (+ from (%gc-meta-read (+ r #x10) k)))))

(defun %become (olds news)
  "Every reference to the object (SVREF OLDS I) is one to (SVREF NEWS I) from now on, these two vectors'
   too.  Not conses.  No old space (GC-UNTENURE)."
  (when (%gc-old-space-p) (error "%BECOME: there is an old space"))
  (let ((n (length olds)) (i 0))
    (declare (fixnum n i))
    (multiple-value-bind (from end) (%become-span)
      (flet ((raw (x)
               (let ((w (%val->word x)))
                 (unless (and (= 9 (logand w 15)) (<= from w) (< w end))
                   (error "%BECOME: object ~D of ~D is not in region 0" i n))
                 (- w 9))))
        ;; first a look at all: after the first forward there is no way back
        (loop (when (>= i n) (return nil))
              (when (eq (svref olds i) (svref news i)) (error "%BECOME: object ~D is itself" i))
              (raw (svref olds i)) (raw (svref news i))
              (setq i (+ i 1)))
        (setq i 0)
        (loop (when (>= i n) (return nil))
              (let ((o (- (%val->word (svref olds i)) 9)) (w (+ (%val->word (svref news i)) 6)))   ; raw | 15
                (%gc-write64 o w))
              (setq i (+ i 1)))))
    (%gc-collect-here)
    n))

;;; ---- the instances ------------------------------------------------------------------------------------

(defun %live-structs-walk (into)
  "How many structure instances region 0 holds; those that fit are put in the vector INTO.  Allocates
   nothing, so nothing moves."
  (let* ((cbm (%census-cons-bitmap)) (page (%gc-meta-read (%conv-addr #x10000E00) (%gc-meta-scale)))
         (span (%census-span (%gc-region-0))) (a (car span)) (end (cdr span))
         (room (length into)) (k 0))
    (declare (fixnum a end room k))
    (loop
      (when (>= a end) (return k))
      (if (%census-cons-p a page cbm)
          (setq a (+ a 16))
          (multiple-value-bind (st n) (%census-header a)
            (when (and (= st #x32) (>= n 2))
              (let ((x (%word->val (+ a 9))))
                (when (eq (%prim-aref x 0) '%struct-instance)
                  (when (< k room) (setf (svref into k) x))
                  (setq k (+ k 1)))))
            (setq a (+ a (%census-size st n))))))))

(defun %live-structs-all ()
  "Every structure instance there is, a vector (its end may hold 0s)."
  (%gc-collect-here)
  (let ((size (+ 1024 (%live-structs-walk (vector)))))
    (loop
      (let* ((v (make-array size :initial-element 0)) (n0 (%gc-count)) (n (%live-structs-walk v)))
        (cond ((/= n0 (%gc-count)) nil)          ; a collection came between: again
              ((<= n size) (return v))
              (t (setq size (+ n 1024))))))))

(defstruct (live-structs (:constructor %make-live-structs (types all tenured)))
  types all tenured)

(defun live-structs-begin ()
  "What LIVE-STRUCTS-FINISH needs to know of the structures as they are now."
  (unless (%become-p) (error "live-structs: this image's collector cannot replace an object by another"))
  (let ((tenured (%gc-old-space-p)))
    (when tenured (gc-untenure))
    (%make-live-structs *struct-types* (%live-structs-all) tenured)))

;;; ---- the new instances --------------------------------------------------------------------------------

(defun %live-struct-changes (types)
  "((NAME OLD-SLOTS NEW-SLOTS) ...) of the types in the registry TYPES that have other slots now."
  (let ((out nil))
    (dolist (e types (nreverse out))
      (let* ((old (cdr e)) (new (%find-struct-type (%struct-type-desc-name old))))
        (when (and new (not (eq new old))
                   (not (equal (%struct-type-desc-slots old) (%struct-type-desc-slots new))))
          (push (list (%struct-type-desc-name old) (%struct-type-desc-slots old) (%struct-type-desc-slots new)) out))))))

(defun %live-struct-stale-child (changes)
  "A type that includes a changed one and was not itself defined again, or NIL: its instances and its
   accessors have the old slots, its parent's accessors the new ones."
  (dolist (e *struct-types* nil)
    (let* ((d (cdr e)) (p (%struct-type-desc-parent d)) (c (and p (find p changes :key #'first))))
      (when (and c (let ((want (third c)) (have (%struct-type-desc-slots d)))
                     (or (< (length have) (length want))
                         (not (every (lambda (a b) (string= (symbol-name a) (symbol-name b))) want have)))))
        (return (%struct-type-desc-name d))))))

(defun %live-struct-blank (name slots)
  "A new instance of NAME as its keyword constructor makes one with no arguments, or NIL: it has none
   under a usual name, or needs arguments."
  (dolist (prefix '("MAKE-" "%MAKE-") nil)
    (let ((f (and (symbol-package name)
                  (find-symbol (concatenate 'string prefix (symbol-name name)) (symbol-package name)))))
      (when (and f (or (fboundp f) (macro-function f)))
        (let ((x (ignore-errors (eval (list f)))))        ; a keyword constructor may be a macro
          (when (and (%struct-instance-p x) (eq (%struct-type-name x) name)
                     (= (array-length x) (+ 2 (length slots))))
            (return x)))))))

(defun %live-struct-plan (change)
  "(NAME NEW-LENGTH COPY . BLANK): COPY (TO . FROM) pairs of vector positions."
  (destructuring-bind (name old new) change
    (let ((copy nil) (to 2))
      (dolist (s new)
        (let ((from (position s old :test (lambda (a b) (or (eq a b) (string= (symbol-name a) (symbol-name b)))))))
          (when from (push (cons to (+ 2 from)) copy)))
        (setq to (+ to 1)))
      (list* name (+ 2 (length new)) copy (%live-struct-blank name new)))))

(defun %live-struct-new (plan old)
  (destructuring-bind (name len copy . blank) plan
    (declare (ignore name))
    (let ((x (make-array len :initial-element nil)))
      (when blank (loop for i from 2 below len do (%prim-aset x i (%prim-aref blank i))))
      (%prim-aset x 0 '%struct-instance)
      (%prim-aset x 1 (%prim-aref old 1))
      (dolist (c copy) (%prim-aset x (car c) (%prim-aref old (cdr c))))
      x)))

(defun live-structs-finish (state)
  "Bring the instances STATE knows up to the types as they are now.  ((NAME COUNT NEW-SLOTS BLANK-P) ...)
   of the types that changed: BLANK-P says the new slots have their defaults, not NIL.  An error, and
   nothing done, when a type that includes a changed one was not defined again."
  (let* ((changes (%live-struct-changes (live-structs-types state)))
         (stale (%live-struct-stale-child changes))
         (report nil))
    (when stale (error "live-structs: ~S includes a structure with new slots and was not defined again" stale))
    (when changes
      (let ((plans (mapcar #'%live-struct-plan changes)) (all (live-structs-all state)) (olds nil) (news nil))
        (dotimes (i (length all))
          (let* ((x (svref all i)) (p (and (not (eql x 0)) (assoc (%prim-aref x 1) plans))))
            (when p (push x olds) (push (%live-struct-new p x) news))))
        ;; ... and what was made with the old slots since BEGIN, by old code: known by its length only
        (let ((seen (make-hash-table :test 'eq)))
          (dolist (x olds) (setf (gethash x seen) t))
          (dolist (x news) (setf (gethash x seen) t))
          (setq all (%live-structs-all))
          (dotimes (i (length all))
            (let* ((x (svref all i)) (p (and (not (eql x 0)) (not (gethash x seen)) (assoc (%prim-aref x 1) plans))))
              (when (and p (/= (array-length x) (second p))
                         (= (array-length x) (+ 2 (length (second (assoc (first p) changes))))))
                (push x olds) (push (%live-struct-new p x) news)))))
        (setf (live-structs-all state) nil)
        (dolist (c changes)
          (push (list (first c) (count (first c) news :key #'%struct-type-name)
                      (set-difference (third c) (second c) :test #'string= :key #'symbol-name)
                      (and (cdddr (assoc (first c) plans)) t))
                report))
        (setq all nil)
        (when olds
          (let ((o (coerce olds 'simple-vector)) (w (coerce news 'simple-vector)))
            (setq olds nil news nil)
            (%become o w)))))
    (setf (live-structs-all state) nil)
    (when (live-structs-tenured state) (gc-tenure))
    (nreverse report)))

;;; ---- functions held by themselves ---------------------------------------------------------------------
;;; A menu that keeps #'NOTES goes on opening the old one.  Before new code is loaded LIVE-FUNCTION-NAMES
;;; says what the functions held are called, and LIVE-FUNCTION-NOW after it what has the name.

(defun live-function-names (functions)
  "((FUNCTION . NAME) ...) for those of FUNCTIONS that are some name's now.  Reads the function tables: asking
   every symbol there is took 15 s of a desk."
  (let ((left (make-hash-table :test 'eq)) (out nil))
    (dolist (f functions) (when (functionp f) (setf (gethash f left) t)))
    (flet ((look (name f) (when (gethash f left) (remhash f left) (push (cons f name) out))))
      (when *fn-objects* (maphash (lambda (name p) (when (cdr p) (look name (cdr p)))) *fn-objects*))
      (maphash #'look *symbol-function-table*))
    out))

(defun live-function-now (name)
  "The function a name from LIVE-FUNCTION-NAMES has now, or NIL."
  (let ((f (%fn-entry (gethash name *symbol-function-table*)))) (and f (%fn-object name f))))
