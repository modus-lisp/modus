import A64proof.Proofs.Call

/-!
# Registers an instruction does not name

`ov H r s` is the state `s` but for the vregs in `H`, which hold what `r` says.  An instruction that names none of them does the same
in both, and leaves them (`step_ov`).  The run-time translator keeps a function's busiest frame slots in the registers of V9-V13 that the function does
not name (`*a64-homes*`): that function's state is the one of the bytecode with those registers laid over it.
-/

namespace A64proof
open Mvmproof

/-- `s` with `r` over it on `H`. -/
def ov (H : Nat → Bool) (r : Nat → UInt64) (s : S) : S := { s with reg := fun v => if H v then r v else s.reg v }

def ovR (H : Nat → Bool) (r : Nat → UInt64) : Mvmproof.Res → Mvmproof.Res
  | .next s => .next (ov H r s)
  | .jump s => .jump (ov H r s)
  | .gc s => .gc (ov H r s)
  | .undef => .undef

variable {H : Nat → Bool} {r : Nat → UInt64} {s : S}

theorem ov_reg {v : Nat} (h : H v = false) : (ov H r s).reg v = s.reg v := by simp [ov, h]
theorem ov_home {v : Nat} (h : H v = true) : (ov H r s).reg v = r v := by simp [ov, h]
theorem ov_mem : (ov H r s).mem = s.mem := rfl
theorem ov_clobber : (ov H r s).clobber = ov H r s.clobber := rfl
theorem ov_flags (c : Option CC) (b : Option Bool) : { ov H r s with cc := c, v := b } = ov H r { s with cc := c, v := b } := rfl
theorem ov_setMem (M : Nat → UInt8) : { ov H r s with mem := M } = ov H r { s with mem := M } := rfl

theorem ov_set {d : Nat} (h : H d = false) (w : UInt64) : (ov H r s).set d w = ov H r (s.set d w) := by
  unfold S.set ov upd; congr 1; funext v
  by_cases e : v = d
  · subst e; simp [h]
  · simp [e]

theorem ov_alloc {d : Nat} (h : H d = false) (h17 : H 17 = false) (w : UInt64) (z : Nat) : (ov H r s).alloc d w z = ov H r (s.alloc d w z) := by
  unfold S.alloc; rw [ov_set h, ov_reg h17, ov_set h17]; rfl

theorem ov_branch (c : Option Bool) : branch (ov H r s) c = ovR H r (branch s c) := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

theorem ov_check (h : H 18 = false) (e : UInt64) : check (ov H r s) e = ovR H r (check s e) := by
  unfold check; rw [ov_reg h]; split <;> rfl

theorem step_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) (hd : ∀ v ∈ defs o, H v = false) : step (ov H r s) o = ovR H r (step s o) := by
  cases o <;> simp only [uses, defs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu hd <;>
    simp only [step, u8a, ov_reg, hu, hd, ov_set, ov_alloc, ov_mem, ov_branch, ov_check, ov_clobber]
  all_goals first
    | rfl
    | (split <;> rfl)

/-! ## The other families -/

/-- `B` with the vregs in `H` as `r` says and the frame slots as `sl` says. -/
def ovB (H : Nat → Bool) (r : Nat → UInt64) (sl : Nat → Option UInt64) (B : Act) : Act := { B with s := ov H r B.s, slot := sl }

variable {sl : Nat → Option UInt64} {B : Act}

theorem f64a_ov {a i : Nat} (ha : H a = false) (hi : H i = false) : f64a (ov H r s) a i = f64a s a i := by simp only [f64a, ov_reg ha, ov_reg hi]
theorem f32a_ov {a i : Nat} (ha : H a = false) (hi : H i = false) : f32a (ov H r s) a i = f32a s a i := by simp only [f32a, ov_reg ha, ov_reg hi]

theorem stepX_ov {fs : UInt64} {o : XOp} (hu : ∀ v ∈ o.uses, H v = false) (hd : ∀ d, o.dst = some d → H d = false) :
    stepX fs (ov H r s) o = ov H r (stepX fs s o) := by
  cases o with
  | tls o =>
    cases o <;> simp only [XOp.uses, TOp.uses, XOp.dst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true,
        Option.some.injEq, forall_eq', reduceCtorEq] at hu hd <;>
      simp only [stepX, stepT, cpuB, ov_reg, hu, hd, ov_set, ov_mem, ov_clobber] <;> rfl
  | _ =>
    simp only [XOp.uses, XOp.dst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true,
        Option.some.injEq, forall_eq', reduceCtorEq] at hu hd
    simp only [stepX, u8a, f32a, cvA, ov_reg, hu, hd, ov_set, ov_mem, ov_clobber] <;> rfl

theorem stepLane_ov {o : LaneOp} (hu : ∀ v ∈ o.uses, H v = false) : stepLane (ovB H r sl B) o = (stepLane B o).map (ovB H r sl) := by
  cases o <;> simp only [LaneOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu <;>
    simp only [stepLane, ovB, f64a, f32a, ov_reg, hu, ov_mem, ov_clobber, Option.map_map, Option.map_some] <;> rfl

theorem stepFpA_ov {o : FpOp} (hu : ∀ v ∈ o.uses, H v = false) (hd : ∀ d, dstF o = some d → H d = false) :
    stepFpA (ovB H r sl B) o = (stepFpA B o).map (ovB H r sl) := by
  cases o <;> simp only [FpOp.uses, dstF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true,
        Option.some.injEq, forall_eq', reduceCtorEq] at hu hd <;>
    simp only [stepFpA, ovB, ov_reg, hu, hd, ov_set, ov_mem, ov_clobber, Option.map_map, Option.map_some] <;>
    first | rfl | (split <;> rfl)

theorem stepBox_ov {o : BOp} (hu : ∀ v ∈ o.uses, H v = false) (hd : H o.dst = false) : stepB (ovB H r sl B) o = (stepB B o).map (ovB H r sl) := by
  have h17 : H 17 = false := hu 17 (by cases o <;> simp [BOp.uses])
  have hv : o.val (ovB H r sl B) = o.val B := by
    cases o <;> simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu <;>
      simp only [BOp.val, ovB, f32a, ov_reg, hu, ov_mem]
  have e : ∀ w : UInt64, { ovB H r sl B with s := { (ov H r B.s).alloc o.dst ((ov H r B.s).reg 17 + 9) o.size with mem := o.put (ov H r B.s).mem ((ov H r B.s).reg 17) w } } =
      ovB H r sl { B with s := { B.s.alloc o.dst (B.s.reg 17 + 9) o.size with mem := o.put B.s.mem (B.s.reg 17) w } } := fun w => by
    rw [ov_alloc hd h17, ov_reg h17]; rfl
  unfold stepB
  rw [hv, Option.map_map]
  exact congrArg (fun f => (o.val B).map f) (funext e)

theorem stepBoxM_ov {g : Nat → UInt8} {o : BOp} (hu : ∀ v ∈ o.uses, H v = false) (hd : H o.dst = false) : stepBM g (ovB H r sl B) o = (stepBM g B o).map (ovB H r sl) := by
  have h17 : H 17 = false := hu 17 (by cases o <;> simp [BOp.uses])
  have hv : o.val (ovB H r sl B) = o.val B := by
    cases o <;> simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu <;>
      simp only [BOp.val, ovB, f32a, ov_reg, hu, ov_mem]
  have e : ∀ w : UInt64, { ovB H r sl B with s := { (ov H r B.s).alloc o.dst ((ov H r B.s).reg 17 + 9) o.size with mem := o.put (markG g 0xE18 (ov H r B.s).mem ((ov H r B.s).reg 17)) ((ov H r B.s).reg 17) w } } =
      ovB H r sl { B with s := { B.s.alloc o.dst (B.s.reg 17 + 9) o.size with mem := o.put (markG g 0xE18 B.s.mem (B.s.reg 17)) (B.s.reg 17) w } } := fun w => by
    rw [ov_alloc hd h17, ov_reg h17]; rfl
  unfold stepBM
  rw [hv, Option.map_map]
  exact congrArg (fun f => (o.val B).map f) (funext e)

theorem stepBlk_ov {o : Mvmproof.BOp} (ho : okBlk o) (hu : ∀ v ∈ o.uses, H v = false) : Mvmproof.stepB (ov H r s) o = ov H r (Mvmproof.stepB s o) := by
  cases o with
  | kern => exact absurd ho (by simp [okBlk])
  | move d di q si n k =>
    simp only [Mvmproof.BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
    simp only [Mvmproof.stepB, Mvmproof.BOp.mem, Mvmproof.BOp.wr, Mvmproof.BOp.rd, ov_reg, hu, ov_mem]; rfl
  | fill a i n v k =>
    simp only [Mvmproof.BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
    simp only [Mvmproof.stepB, Mvmproof.BOp.mem, Mvmproof.BOp.wr, Mvmproof.BOp.rd, ov_reg, hu, ov_mem]; rfl

end A64proof
