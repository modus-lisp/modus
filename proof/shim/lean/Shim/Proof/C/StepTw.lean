import Shim.Proof.C.ExecTw

/-!
# C: one step of the model on twins

`known_tw`: a step with a rule, when what it reads avoids `X` (its bytes, the tables in force, its loads, the GDT for LTR);
`deliver_tw`: an event, when the gate, the GDT and the TSS are outside `X`.
-/

namespace Shim.Proof.C
open Shim Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {X : Nat → Prop}

/-- The walk of the tables at CR3 = `b` reads nothing in `X`: any memory that agrees but on `X` walks the same. -/
def WalkOK (X : Nat → Prop) (H : Hw) (mem : UInt64 → UInt8) (b : UInt64) : Prop :=
  ∀ m', Agr X mem m' → ∀ x : UInt64, x.toNat < 2 ^ 32 →
    Stage0.walk H.cpos m' (.ofNat (b.toNat % 2 ^ H.cpos)) x.toNat = Stage0.walk H.cpos mem (.ofNat (b.toNat % 2 ^ H.cpos)) x.toNat

/-- What a step at `s` reads that is not in its record, outside `X`: its bytes, the tables in force (and those a MOV CR3 loads),
the GDT. -/
structure StepOK (X : Nat → Prop) (H : Hw) (s : S) : Prop where
  fetch : ∀ i < 16, ¬ X (s.rip + .ofNat i).toNat
  dec : ∀ f, (∀ i < 16, f i = s.fetch i) → decode s.rip f = decode s.rip s.fetch
  walk : WalkOK X H s.st.mem s.cr3
  walk3 : ∀ q len, decode s.rip s.fetch = some (.wrcr 3 q, len) → WalkOK X H s.st.mem (s.reg q)
  gdt : ∀ q len, decode s.rip s.fetch = some (.ltr q, len) → GdtOK X s

theorem decode_wm {H : Hw} {s : S} (hs : StepOK X H s) {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) :
    decode (S.wm s m l).rip (S.wm s m l).fetch = decode s.rip s.fetch :=
  hs.dec _ fun i hi => (hm _ (hs.fetch i hi)).symm

theorem mapped_wm {H : Hw} {s : S} (hs : StepOK X H s) {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m)
    (h : Mapped H s) : Mapped H (S.wm s m l) := by
  intro x hx
  simp only [wm_cr3, wm_st_shared, wm_st_mem]
  rw [hs.walk m hm x hx]; exact h x hx

theorem tables_wm {H : Hw} {s : S} {b : UInt64} (hw : WalkOK X H s.st.mem b) {m : UInt64 → UInt8} {sh : UInt64 → Bool}
    (hm : Agr X s.st.mem m) (h : Tables H s.st.mem b sh) : Tables H m b sh := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun x hx => by rw [hw m hm x hx]; exact h5 x hx⟩

/-- **A step with a rule, on twins**, given what its instruction does on twins. -/
theorem known_gen {H : Hw} {s s' : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) (hl : LogEq s.log l)
    (hs : StepOK X H s) (hk : Known H (.run s) (.run s'))
    (hx : ∀ ins len, decode s.rip s.fetch = some (ins, len) → exec H (s.rip + .ofNat len) s ins = some s' →
      ∃ m' l', exec H (s.rip + .ofNat len) (S.wm s m l) ins = some (S.wm s' m' l') ∧ Agr X s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s') :
    ∃ m' l', Known H (.run (S.wm s m l)) (.run (S.wm s' m' l')) ∧ Agr X s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s' := by
  cases hk with
  | step hmap hd hp hf he =>
    obtain ⟨m', l', he', ha, hl', hx'⟩ := hx _ _ hd he
    exact ⟨m', l', .step (mapped_wm hs hm hmap) (by rw [decode_wm hs hm]; exact hd) hp hf he', ha, hl', hx'⟩
  | cr3 hmap hd hp ht =>
    refine ⟨m, l, ?_, hm, hl, [], by simp⟩
    exact .cr3 (mapped_wm hs hm hmap) (by rw [decode_wm hs hm]; exact hd) hp (tables_wm (hs.walk3 _ _ hd) hm ht)

/-- **A step with a rule, on twins**, its loads avoiding `X`. -/
theorem known_tw {H : Hw} {s s' : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) (hl : LogEq s.log l)
    (hs : StepOK X H s) (hk : Known H (.run s) (.run s')) (hld : LdNew X s s') :
    ∃ m' l', Known H (.run (S.wm s m l)) (.run (S.wm s' m' l')) ∧ Agr X s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s' :=
  known_gen hm hl hs hk fun ins len hd he => exec_tw H _ hm hl _ he hld fun q e => hs.gdt q len (by rw [hd, e])

/-- The bytes an event's delivery reads (the gate, the GDT, the TSS) are outside `X`, and below 2^63. -/
structure DelOK (X : Nat → Prop) (s : S) : Prop where
  bounds : s.idtr.base + s.idtr.limit < 2 ^ 63 ∧ s.gdtr.base + s.gdtr.limit < 2 ^ 63 ∧ s.tr.base + s.tr.limit < 2 ^ 63
  idt : ∀ x, s.idtr.base ≤ x → x ≤ s.idtr.base + s.idtr.limit → ¬ X x
  gdt : ∀ x, s.gdtr.base ≤ x → x ≤ s.gdtr.base + s.gdtr.limit → ¬ X x
  tss : ∀ x, s.tr.base ≤ x → x ≤ s.tr.base + s.tr.limit → ¬ X x

theorem ofNat_add8 (a : Nat) : UInt64.ofNat a + 8 = UInt64.ofNat (a + 8) := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']

/-- **An event's delivery, on twins.** -/
theorem deliver_tw {s s' : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) (hl : LogEq s.log l)
    (hd : DelOK X s) {v : Nat} {fr : List UInt64} (h : deliver s v fr = some s') :
    ∃ m' l', deliver (S.wm s m l) v fr = some (S.wm s' m' l') ∧ Agr X s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s' := by
  unfold deliver at h ⊢
  dsimp only at h ⊢
  obtain ⟨hc0, h⟩ := ite_none_some h
  simp only [wm_cs, wm_idtr, wm_gdtr, wm_tr]
  simp only [hc0, if_false]
  have hc0' := Classical.not_not.mp hc0
  have hx : ∀ j < 16, ¬ X (s.idtr.base + 16 * v + j) := fun j hj => hd.idt _ (by omega) (by omega)
  rw [pword_wm hm (by have := hd.bounds.1; omega) (fun i hi => hx i (by omega)), ofNat_add8,
    pword_wm hm (by have := hd.bounds.1; omega) (fun i hi => by have := hx (8 + i) (by omega); rwa [← Nat.add_assoc] at this),
    ← ofNat_add8]
  cases hlo : s.pword (UInt64.ofNat (s.idtr.base + 16 * v)) with
  | none => rw [hlo] at h; simp at h
  | some lo =>
    cases hhi : s.pword (UInt64.ofNat (s.idtr.base + 16 * v) + 8) with
    | none => rw [hlo, hhi] at h; simp at h
    | some hi =>
      simp only [hlo, hhi] at h ⊢
      obtain ⟨hc1, h⟩ := ite_none_some h
      simp only [hc1, if_false]
      have hc1' := hc1
      simp only [not_or, Classical.not_not, Nat.not_lt] at hc1'
      obtain ⟨-, hist, -, -, hsel, -, htr⟩ := hc1'
      rw [pword_wm hm (by have := hd.bounds.2.1; omega) (fun i hi => hd.gdt _ (by omega) (by omega)),
        pword_wm hm (by have := hd.bounds.2.2; omega) (fun i hi => hd.tss _ (by omega) (by omega))]
      cases hg : s.pword (UInt64.ofNat (s.gdtr.base + lo / 65536 % 65536)) with
      | none => rw [hg] at h; simp at h
      | some d =>
        cases hsp : s.pword (UInt64.ofNat (s.tr.base + 0x24 + 8 * (lo / 2 ^ 32 % 8 - 1))) with
        | none => rw [hg, hsp] at h; simp at h
        | some sp =>
          simp only [hg, hsp] at h ⊢
          obtain ⟨hc2, h⟩ := ite_none_some h
          simp only [hc2, if_false]
          obtain ⟨hc3, h⟩ := ite_none_some h
          simp only [wm_priv]
          simp only [hc3, if_false]
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨_, _, rfl, (tw_after hm hl _).1, (tw_after hm hl _).2, _, rfl⟩

end Shim.Proof.C
