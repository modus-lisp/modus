;;;; test/fp-spill-vectors.lisp -- a four-lane vector local survives a call: all four lanes.
;;;;   modus --script test/fp-spill-vectors.lisp   => FP-SPILL-VECTORS PASS
;;;;
;;;; FP locals live in FP registers, and a call made while they are live spills them to the frame
;;;; around it (FP LOCALS ACROSS CALLS).  A vector local was spilled as a single -- kind 0, lane 0 --
;;;; so after the call its lanes 1-3 came back as garbage.  The call that does it is a LET init past
;;;; the FP pool: the bindings that fit are vectors in registers, the next broadcast is a call.
;;;; mill's width-8 fused convolution is that shape (eight weights and eight broadcasts): three
;;;; outputs of every four were wrong, 196 cases of its conv gate.  Here thirteen broadcasts summed,
;;;; every lane 1+2+...+13 = 91.  The %F32V-* primitives are modus's; elsewhere there is nothing to
;;;; check, and the test says so.
#-modus (format t "~&FP-SPILL-VECTORS PASS (not modus: nothing to check)~%")

#+modus
(progn
  (defmacro sum-of-broadcasts (out x n)
    (let ((vs (loop for k below n collect (gensym "V"))))
      `(let (,@(loop for v in vs for k from 0
                     collect `(,v (modus-int::%f32v-broadcast (+ ,x ,(float k 1.0))))))
         (declare (type (simple-array single-float (4)) ,@vs))
         (setf (modus-int::%f32v-ref ,out 0)
               ,(let ((acc `(modus-int::%f32v-ref ,out 0)))
                  (dolist (v vs acc) (setq acc `(modus-int::%f32v+ ,acc ,v))))))))

  (defun thirteen (out x)
    (declare (type (simple-array single-float (*)) out) (single-float x)
             (optimize (speed 3) (safety 0)))
    (sum-of-broadcasts out x 13)
    out)

  (defun one-run ()
    (thirteen (make-array 4 :element-type 'single-float :initial-element 0.0) 1.0))

  (let ((cold (one-run)))
    (dotimes (i 100) (one-run))
    (let ((warm (one-run)) (want #(91.0 91.0 91.0 91.0)))
      (format t "~&cold ~s warm ~s~%" cold warm)
      (format t "~&FP-SPILL-VECTORS ~A~%"
              (if (and (equalp cold want) (equalp warm want)) "PASS" "FAIL")))))
