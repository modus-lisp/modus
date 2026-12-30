import Shim.Proof.C.HCond

/-!
# C: host twins, one step

`gen_step`: an instruction at which the twins have the same RAX, RDX and flags, not RDMSR, VMGEXIT, PVALIDATE or MOV CR3, whose
loads are of private bytes, leaves them twins with the same RAX, RDX and flags.  `deliver_rw`: an event's delivery, from any
twins.  `cr3_step`: MOV CR3.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- The kinds that the same RAX, RDX and flags give. -/
def Kd.impl (k : Kd) : Bool := k != .eqM && k != .c1 && k != .c2 && k != .c3 && k != .c4

theorem impl_holds {k : Kd} (hk : k.impl = true) {s1 s2 : S} (h0 : s2.reg 0 = s1.reg 0) (h2 : s2.reg 2 = s1.reg 2)
    (hf : s2.fl = s1.fl) : k.holds s1 s2 :=
  holds_of_eq h0 h2 hf (fun e => by subst e; simp [Kd.impl] at hk)
    (fun e => by rcases e with rfl | rfl | rfl | rfl <;> simp [Kd.impl] at hk)

theorem fetch_ag {s1 s2 : S} (h : Ag s1 s2) : s2.fetch = s1.fetch := by
  funext i; unfold S.fetch; rw [h.rip, h.mem]

theorem decode_ag {s1 s2 : S} (h : Ag s1 s2) : decode s2.rip s2.fetch = decode s1.rip s1.fetch := by
  rw [fetch_ag h, h.rip]

/-- **The generic step.** -/
theorem gen_step {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} {i : I} {len : Nat} (hag : Ag t1 t2)
    (hk : (kindAt t1.rip.toNat).holds t1 t2) (hke : kindAt t1.rip.toNat = .eq)
    (hd : decode t1.rip t1.fetch = some (i, len)) (hi : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate)
    (hw : ∀ q, i ≠ .wrcr 3 q) (h1 : Known H (.run t1) (.run t1')) (h2 : Known (H.pv pv) (.run t2) (.run t2'))
    (hld : LdP t1 t1') (hsucc : (kindAt t1'.rip.toNat).impl = true ∨ (i = .wrmsr ∧ kindAt t1'.rip.toNat = .eqM)) :
    Ag t1' t2' ∧ (kindAt t1'.rip.toNat).holds t1' t2' := by
  rw [hke] at hk
  obtain ⟨h0, hr2, hf⟩ := hk
  have e2 := ag_rh hag h0 hr2 hf
  have hd2 : decode t2.rip t2.fetch = some (i, len) := by rw [decode_ag hag]; exact hd
  have x1 := known_exec hd hw h1
  have x2 := known_exec hd2 hw h2
  rw [e2] at x2
  rw [show (t1.rh t2.msr t2.st.host t2.st.hostMem).rip = t1.rip from rfl, exec_rh H pv _ _ _ _ i x1 hld hi] at x2
  simp only [Option.some.injEq] at x2
  subst x2
  refine ⟨rh_ag _ _ _ _, ?_⟩
  rcases hsucc with hs | ⟨rfl, hs⟩
  · exact impl_holds hs rfl rfl rfl
  · rw [hs]; exact ⟨rfl, rfl, rfl, by simp⟩

/-! ## An event -/

theorem rw_set4 (s : S) (v a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    (s.rw a b f q h hm).set 4 v = (s.set 4 v).rw a b f q h hm := by
  simp only [S.set, S.rw, S.rh, S.mk.injEq, and_true, true_and]
  funext r
  by_cases h4 : r = 4
  · subst h4; simp
  · by_cases h0 : r = 0
    · subst h0; simp
    · by_cases h2 : r = 2
      · subst h2; simp
      · simp [h4, h0, h2]

theorem pword_rw (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8)
    (x : UInt64) : (s.rw a b f q h hm).pword x = s.pword x := rfl

theorem after_rw (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8)
    (e : List Keyproof.Acc) : (s.rw a b f q h hm).after e = (s.after e).rw a b f q h hm := rfl

/-- **An event's delivery, on twins.** -/
theorem deliver_rw (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8)
    (v : Nat) (fr : List UInt64) : deliver (s.rw a b f q h hm) v fr = (deliver s v fr).map (·.rw a b f q h hm) := by
  unfold deliver
  simp only [pword_rw, show (s.rw a b f q h hm).cs = s.cs from rfl, show (s.rw a b f q h hm).idtr = s.idtr from rfl,
    show (s.rw a b f q h hm).gdtr = s.gdtr from rfl, show (s.rw a b f q h hm).tr = s.tr from rfl,
    show (s.rw a b f q h hm).priv = s.priv from rfl, after_rw, rw_set4]
  split
  · rfl
  · split
    · split
      · rfl
      · split
        · split
          · rfl
          · split
            · rfl
            · rfl
        · rfl
    · rfl

theorem ag_deliver {t1 t2 t1' t2' : S} (hag : Ag t1 t2) {v : Nat} {fr : List UInt64} (h1 : deliver t1 v fr = some t1')
    (h2 : deliver t2 v fr = some t2') : Ag t1' t2' := by
  rw [ag_rw hag, deliver_rw, h1] at h2
  simp only [Option.map_some, Option.some.injEq] at h2
  subst h2; exact rw_ag _ _ _ _ _ _ _

/-! ## MOV CR3 -/

theorem tables_uniq {H : Hw} {m : UInt64 → UInt8} {b : UInt64} {sh1 sh2 : UInt64 → Bool} (h1 : Tables H m b sh1)
    (h2 : Tables H m b sh2) : sh1 = sh2 := by
  funext x
  by_cases hx : x.toNat < 2 ^ 32
  · have e1 := h1.2.2.2.2 x hx; have e2 := h2.2.2.2.2 x hx
    rw [e1] at e2; simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_inj_iff] at e2; exact e2.2
  · rw [h1.2.2.2.1 x (by omega), h2.2.2.2.1 x (by omega)]

theorem known_cr3 {H : Hw} {s s' : S} {q len : Nat} (hd : decode s.rip s.fetch = some (.wrcr 3 q, len))
    (hk : Known H (.run s) (.run s')) :
    ∃ sh, Tables H s.st.mem (s.reg q) sh ∧ s' = { s with rip := s.rip + .ofNat len, cr3 := s.reg q, st := { s.st with shared := sh } } := by
  cases hk with
  | step _ hd' _ _ he =>
    rw [hd] at hd'; cases hd'
    simp [exec] at he
  | cr3 _ hd' _ ht => rw [hd] at hd'; cases hd'; exact ⟨_, ht, rfl⟩

/-- **MOV CR3, on twins** with the same RAX, RDX and flags (the register is RAX). -/
theorem cr3_step {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} {q len : Nat} (hag : Ag t1 t2) (hq : q ≠ 0 ∧ q ≠ 2 ∨ t2.reg q = t1.reg q)
    (hd : decode t1.rip t1.fetch = some (.wrcr 3 q, len)) (h1 : Known H (.run t1) (.run t1'))
    (h2 : Known (H.pv pv) (.run t2) (.run t2')) : Ag t1' t2' ∧ t2'.reg = t2.reg ∧ t1'.reg = t1.reg ∧ t2'.fl = t2.fl ∧
      t1'.fl = t1.fl ∧ t2'.msr = t2.msr ∧ t1'.msr = t1.msr := by
  have hq' : t2.reg q = t1.reg q := by
    rcases hq with ⟨a, b⟩ | e
    · exact hag.reg q a b
    · exact e
  obtain ⟨sh1, ht1, rfl⟩ := known_cr3 hd h1
  obtain ⟨sh2, ht2, rfl⟩ := known_cr3 (by rw [decode_ag hag]; exact hd) h2
  rw [hag.mem, hq'] at ht2
  have := tables_uniq ht1 ht2
  subst this
  exact ⟨⟨by simp [hag.rip], fun r a b => hag.reg r a b, hag.xmm, hag.intr, hag.df, hag.tf, hag.cr0, hag.cr2, hq', hag.cr4,
    hag.efer, hag.cs, hag.gdtr, hag.idtr, hag.tr, hag.nexit, hag.rmp, hag.trace, hag.mem, rfl, hag.nload, hag.seen, hag.log,
    hag.npv⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Shim.Proof.C
