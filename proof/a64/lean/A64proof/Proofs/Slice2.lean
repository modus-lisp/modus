import A64proof.Proofs.Reads
import A64proof.Proofs.Slice1

/-!
# Slice 2: the heap reads and the type tests, in one statement

For each well-formed op of the slice the template implements `Mvmproof.step` (`ImplH`): the
result in Vd, the MVM's memory unchanged, and nothing written outside Vd, the free registers
and the spill slots.  The addresses the op reads must be outside the frame's two spill slots.
-/

namespace A64proof
open Mvmproof

variable [Loc]

def InSlice2 : Op → Bool
  | .car .. | .cdr .. | .objRef .. | .aref .. | .load .. | .objTag .. | .consp .. | .atom ..
  | .objSubtag .. | .arrayLen .. => true
  | _ => false

/-- The vregs a slice-2 op reads (VN, vreg 19, holds NIL), and the one it writes. -/
def srcs2 : Op → List Nat
  | .aref _ o i => [o, i]
  | .consp _ r | .atom _ r => [r, 19]
  | .car _ r | .cdr _ r | .objRef _ r _ | .load _ r _ | .objTag _ r | .objSubtag _ r | .arrayLen _ r => [r]
  | _ => []
def dst2 : Op → Nat
  | .car d _ | .cdr d _ | .objRef d _ _ | .aref d _ _ | .load d _ _ | .objTag d _ | .consp d _ | .atom d _
  | .objSubtag d _ | .arrayLen d _ => d
  | _ => 0

theorem slice2 (o : Op) (hs : InSlice2 o = true) (h : o.ok) : ImplH o (srcs2 o) (dst2 o) := by
  cases o with
  | car => exact car_impl h.1 h.2
  | cdr => exact cdr_impl h.1 h.2
  | objRef => exact objRef_impl h.1 h.2.1 h.2.2
  | aref => exact aref_impl h.1 h.2.1 h.2.2
  | load => exact load_impl h.1 h.2.1 h.2.2
  | objTag => exact objTag_impl h.1 h.2
  | consp => exact consp_impl h.1 h.2.1
  | atom => exact atom_impl h.1 h.2.1
  | objSubtag => exact objSubtag_impl h.1 h.2
  | arrayLen => exact arrayLen_impl h.1 h.2
  | _ => cases hs

end A64proof
