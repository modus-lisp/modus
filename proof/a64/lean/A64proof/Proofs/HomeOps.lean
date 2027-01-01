import A64proof.Proofs.Overlay

/-!
# What `Runs` asks of an instruction, with other registers laid over the state

Every condition of a rule of `Runs` speaks of the registers the instruction names, so it holds of `ov H r s` as of `s` when `H` has none of them.
-/

namespace A64proof
open Mvmproof

variable {H : Nat → Bool} {r : Nat → UInt64} {s s' : S} {sl : Nat → Option UInt64} {B : Act}

theorem reads_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) : Mvmproof.reads (ov H r s) o = Mvmproof.reads s o := by
  cases o <;> simp only [uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [Mvmproof.reads, u8a, ov_reg, hu]

theorem writes_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) : Mvmproof.writes (ov H r s) o = Mvmproof.writes s o := by
  cases o <;> simp only [uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [Mvmproof.writes, u8a, ov_reg, hu]

theorem sizeA_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) : sizeA (ov H r s) o = sizeA s o := by
  cases o <;> simp only [uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [sizeA, ov_reg, hu]

theorem endC_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) (h17 : H 17 = false) : endC (ov H r s) o = endC s o := by
  cases o <;> simp only [uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [endC, ov_reg, hu, h17]

theorem objA_ov {o : Op} {g : Nat → UInt8} (hu : ∀ v ∈ uses o, H v = false) (h17 : H 17 = false) : objA (ov H r s) g o = objA s g o := by
  cases o <;> simp only [uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [objA, ov_reg, hu, h17]

theorem pairOf_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) : pairOf (ov H r s).reg o = pairOf s.reg o := by
  cases o <;> simp only [uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [pairOf, ov_reg, hu]

theorem outS_ov {o : Op} (hu : ∀ v ∈ uses o, H v = false) (h17 : H 17 = false) : outS o (ov H r s) (ov H r s') = ov H r (outS o s s') := by
  unfold outS; rw [ov_mem, objA_ov hu h17]
  split
  · rfl
  · split <;> rfl

theorem outM_ov {g : Nat → UInt8} {o : Op} (hu : ∀ v ∈ uses o, H v = false) (h17 : H 17 = false) : outM g o (ov H r s) (ov H r s') = ov H r (outM g o s s') := by
  unfold outM; rw [ov_mem, objA_ov hu h17, ov_reg h17]; rfl

theorem can_ov {E : Env} {K K' : Nat → Bool} {o : Op} (h : Can E K s o) (hu : ∀ v ∈ uses o, H v = false) (hk : ∀ v ∈ uses o, K' v = K v)
    (h17 : H 17 = false) (h18 : H 18 = false) : Can E K' (ov H r s) o where
  ok := h.ok
  cov := h.cov
  uses := fun v hv => (hk v hv).trans (h.uses v hv)
  rd := by rw [reads_ov hu]; exact h.rd
  wr := by rw [writes_ov hu]; exact h.wr
  new := by rw [ov_reg h17, sizeA_ov hu]; exact h.new
  chk := fun hi => by
    rw [endC_ov hu h17, ov_reg h18]
    obtain ⟨a, b, c⟩ := h.chk hi
    refine ⟨a, b, fun q kind ex e => ?_⟩
    rw [ov_reg (hu q (by subst e; simp [Mvmproof.uses]))]; exact c q kind ex e

theorem spanT_ov {o : TOp} {fs cb : UInt64} (hu : ∀ v ∈ o.uses, H v = false) : o.span fs cb (ov H r s) = o.span fs cb s := by
  cases o <;> simp only [TOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [TOp.span, ov_reg, hu]

theorem span_ov {o : XOp} {fs : UInt64} (hu : ∀ v ∈ o.uses, H v = false) : o.span fs (ov H r s) = o.span fs s := by
  cases o with
  | tls o => exact spanT_ov hu
  | _ =>
    simp only [XOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu
    first
      | rfl
      | simp only [XOp.span, u8a, f32a, cvA, ov_mem, ov_reg, hu]

theorem preX_ov {o : XOp} (hu : ∀ v ∈ o.uses, H v = false) : o.pre (ov H r s) = o.pre s := by
  cases o with
  | arith k d a b =>
    simp only [XOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
    cases k <;> simp only [XOp.pre, ov_reg, hu]
  | _ =>
    simp only [XOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu
    first
      | rfl
      | simp only [XOp.pre, ov_reg, hu, ov_mem]

theorem readsF_ov {o : FpOp} (hu : ∀ v ∈ o.uses, H v = false) : o.reads (ov H r s) = o.reads s := by
  cases o <;> simp only [FpOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at hu <;>
    simp only [FpOp.reads, ov_reg, hu]

theorem readsB_ov {o : BOp} (hu : ∀ v ∈ o.uses, H v = false) : o.reads (ov H r s) = o.reads s := by
  cases o <;> simp only [BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu <;>
    simp only [BOp.reads, f32a, ov_reg, hu]

theorem spansL_ov {o : LaneOp} (hu : ∀ v ∈ o.uses, H v = false) : o.spans (ov H r s) = o.spans s := by
  cases o <;> simp only [LaneOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu <;>
    simp only [LaneOp.spans, f32a, f64a, ov_reg, hu]

theorem blk_ov {o : Mvmproof.BOp} (ho : okBlk o) (hu : ∀ v ∈ o.uses, H v = false) : o.wr (ov H r s).reg = o.wr s.reg ∧ o.rd (ov H r s).reg = o.rd s.reg ∧
    (o.fine (ov H r s).reg ↔ o.fine s.reg) ∧ blkPairs (ov H r s).reg (ov H r s).mem o = blkPairs s.reg s.mem o := by
  cases o with
  | kern => exact absurd ho (by simp [okBlk])
  | move d di q si n k =>
    simp only [Mvmproof.BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
    simp only [Mvmproof.BOp.wr, Mvmproof.BOp.rd, Mvmproof.BOp.fine, blkPairs, ov_reg, hu, ov_mem, and_self]
  | fill a i n v k =>
    simp only [Mvmproof.BOp.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
    simp only [Mvmproof.BOp.wr, Mvmproof.BOp.rd, Mvmproof.BOp.fine, blkPairs, ov_reg, hu, ov_mem, and_self]

theorem clamp_ov {fs : UInt64} (h : H 18 = false) : clampS fs (ov H r s) = ov H r (clampS fs s) := by
  unfold clampS; rw [ov_reg h]; split
  · rfl
  · unfold ov upd; congr 1; funext v
    by_cases e : v = 18
    · subst e; simp [h]
    · simp [e]

end A64proof
