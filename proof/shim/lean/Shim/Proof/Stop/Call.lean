import Shim.Proof.Stop.StepW

/-! # CALL and RET, whole: the step, `Base`, the stack, and what memory is kept -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

variable {H : Hw} {s0 s : S} {l : List Nat}

abbrev callS (s : S) (t next : UInt64) : S :=
  { s.after (stE (s.reg 4 - 8) 8 next.toNat) with rip := t, reg := fun q => if q = 4 then s.reg 4 - 8 else s.reg q }

theorem call_post (hb : Base H s0 s) (hk : Stk s l) (hl : l.length ≤ 2) (t next : UInt64) :
    exec H next s (.k (.call t)) = some (callS s t next) ∧ Base H s0 (callS s t next) ∧ Stk (callS s t next) (next.toNat :: l) ∧
      (∀ y, ¬ StackR y → y < 2 ^ 64 → (callS s t next).st.mem (.ofNat y) = s.st.mem (.ofNat y)) := by
  have hA := hb.armed
  have h0 := stk_ok hA hk (by omega) (k := 8) (by omega) 0 (by omega)
  simp only [Nat.zero_add] at h0
  obtain ⟨b, hb4, hr4⟩ := stk_rsp hk
  have e4 : s.reg 4 - 8 = .ofNat (b - 8 * l.length - 8) := by
    rw [hr4]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    · rfl
    · rw [UInt64.le_iff_toNat_le, u64_toNat_ofNat_lt (by omega)]; show 8 ≤ _; omega
  have hsafe := safe_priv hA (e1 := []) (fun _ h => nomatch h) (s := s) (a := b - 8 * l.length - 8) (n := 8) (v := next.toNat)
    (by omega) (fun i hi => ⟨notProt_low (by omega) (by omega), by unfold SharedRegion; omega⟩)
  rw [List.nil_append, ← e4] at hsafe
  have hm := after_st s [] (fun _ h => nomatch h) (s.reg 4 - 8) 8 next.toNat (by decide)
  rw [List.nil_append] at hm
  refine ⟨x_call h0, base_k hb hsafe (safeL_st _ _ _) _ _ _ _, stk_call hk hl (UInt64.toNat_lt _) (by simp) hm, fun y hy hy2 => ?_⟩
  show (s.after _).st.mem _ = _
  rw [hm, e4, wrM_out _ _ _ _ _ (by omega) hy2 (by unfold StackR at hy; omega)]

abbrev retS (s : S) (r : Nat) : S :=
  { s.after (ldE (s.reg 4) 8) with rip := .ofNat r, reg := fun q => if q = 4 then s.reg 4 + 8 else s.reg q }

theorem ret_post {r : Nat} (hb : Base H s0 s) (hk : Stk s (r :: l)) (hl : l.length ≤ 2) {next : UInt64} :
    exec H next s (.k .ret) = some (retS s r) ∧ Base H s0 (retS s r) ∧ Stk (retS s r) l ∧ (retS s r).st.mem = s.st.mem := by
  have hA := hb.armed
  obtain ⟨hrd, hk'⟩ := stk_ret hA hk hl
  have h0 := stk_ok hA hk (by simp; omega) (k := 0) (by omega) 0 (by omega)
  simp only [show (UInt64.ofNat 0) = 0 from rfl, UInt64.sub_zero, Nat.zero_add] at h0
  have hnh := stk_nh hk (by simp; omega) (k := 0) (by omega) 0 (by omega) (n := 8) (by omega)
  simp only [show (UInt64.ofNat 0) = 0 from rfl, UInt64.sub_zero, UInt64.add_zero] at hnh
  have hx := x_ret (H := H) (next := next) (s := s) (fun i hi => (h0 i hi).1)
  rw [hrd] at hx
  exact ⟨hx, base_k hb (safe_ld _ _ _ _) hnh _ _ _ _, hk' _ (by simp) (by simp), by simp⟩

theorem ek_keep {m m' : UInt64 → UInt8} {x : Nat → Keyproof.V} (h : EK m x) (hm : ∀ y, ¬ StackR y → y < 2 ^ 64 → m' (.ofNat y) = m (.ofNat y)) :
    EK m' x :=
  ⟨fun i hi => by rw [hm _ (by unfold StackR; omega) (by omega)]; exact h.1 i hi, h.2⟩

theorem ek'_keep {m m' : UInt64 → UInt8} {x : Nat → Keyproof.V} (h : EK' m x) (hm : ∀ y, ¬ StackR y → y < 2 ^ 64 → m' (.ofNat y) = m (.ofNat y)) :
    EK' m' x := by
  rcases h with h | h
  · left; rw [word_congr fun i hi => hm _ (by unfold StackR stoppingAt low; omega) (by unfold stoppingAt low; omega)]; exact h
  · exact .inr (ek_keep h hm)

end Shim.Stop
