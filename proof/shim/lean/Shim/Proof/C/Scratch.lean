import Shim.Proof.C.Tw

namespace Shim.Proof.C
open Shim Snpfw

set_option autoImplicit false

def Pure (H : Hw) (next : UInt64) (ins : I) : Prop :=
  ∀ (s : S) (m : UInt64 → UInt8) (l : List Rec), exec H next (S.wm s m l) ins = (exec H next s ins).map (fun s' => S.wm s' m l)

theorem p_movR8 (H : Hw) (next : UInt64) (d : Nat) (v : UInt8) : Pure H next (.movR8 d v) := by
  intro s m l; simp only [exec]; split <;> rfl
theorem p_aluA (H : Hw) (next : UInt64) (k : Keyproof.Alu) (w : Keyproof.W) (v : UInt64) : Pure H next (.aluA k w v) := by
  intro s m l; simp only [exec, wm_reg]
  generalize Keyproof.aluVal _ _ _ _ _ = av; obtain ⟨res, f⟩ := av; cases res <;> rfl
theorem p_movzxR (H : Hw) (next : UInt64) (d q : Nat) : Pure H next (.movzx d (.reg q)) := by intro s m l; rfl
theorem p_movzxI (H : Hw) (next : UInt64) (d : Nat) (q : UInt64) : Pure H next (.movzx d (.imm q)) := by intro s m l; rfl
theorem p_rot (H : Hw) (next : UInt64) (b : Bool) (d n : Nat) : Pure H next (.rot b d n) := by
  intro s m l; simp only [exec, wm_reg, wm_fl]; split <;> rfl
theorem p_cli (H : Hw) (next : UInt64) : Pure H next .cli := by intro s m l; rfl
theorem p_cld (H : Hw) (next : UInt64) : Pure H next .cld := by intro s m l; rfl
theorem p_hlt (H : Hw) (next : UInt64) : Pure H next .hlt := by intro s m l; rfl
theorem p_rdcr (H : Hw) (next : UInt64) (d cr : Nat) : Pure H next (.rdcr d cr) := by
  intro s m l; simp only [exec, wm_reg, wm_cr0, wm_cr2, wm_cr3, wm_cr4, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_wrcr (H : Hw) (next : UInt64) (cr q : Nat) : Pure H next (.wrcr cr q) := by
  intro s m l; simp only [exec, wm_reg, wm_cr0, wm_cr4, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_wrmsr (H : Hw) (next : UInt64) : Pure H next .wrmsr := by
  intro s m l; simp only [exec, wm_reg, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_rdmsr (H : Hw) (next : UInt64) : Pure H next .rdmsr := by
  intro s m l; simp only [exec, wm_reg, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_vmgexit (H : Hw) (next : UInt64) : Pure H next .vmgexit := by
  intro s m l; simp only [exec]; rfl
theorem p_pvalidate (H : Hw) (next : UInt64) : Pure H next .pvalidate := by
  intro s m l
  simp only [exec, wm_reg, wm_npv, wm_st_shared, wm_st_rmp, wm_st_trace, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_jmpR (H : Hw) (next : UInt64) (q : Nat) : Pure H next (.jmpR q) := by intro s m l; rfl

end Shim.Proof.C
