import Mvmproof.Proofs.CoRow

/-!
# All 56 rows

`save_all`: the specials' words are in slots 116 to 171.  `bind_all`: the binding stack has the 56 keys.  `unbind_all`: it is empty again.
-/
namespace Mvmproof.Co.Entry
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind

/-- The rows `l` one after the other from `pc` to `e`, the first save's slot `k`. -/
def saveCh : Nat → Nat → List Row → Nat → Bool
  | pc, _, [], e => pc == e
  | pc, k, r :: l, e => r.p0 == pc && r.val == k && Nat.ble 60 r.cell && Nat.blt r.cell 116 && saveCh (r.p2 + 6) (k + 1) l e
def bindCh : Nat → List Row → Nat → Bool
  | pc, [], e => pc == e
  | pc, r :: l, e => r.p0 == pc && Nat.ble 60 r.cell && Nat.blt r.cell 116 && bindCh (r.p2 + 5) l e

/-- The specials `%co-entry` reads itself. -/
def kh : UInt64 := 496030038
def kf : UInt64 := 705815946
/-- The keys: those the coroutine binds, and the two. -/
def keys : List UInt64 := kh :: kf :: saves.map (·.key)

theorem ch_saves : saveCh 1021 116 saves 6846 = true := by decide +kernel
theorem ch_binds : bindCh 6849 binds 13770 = true := by decide +kernel
theorem ch_unbinds : bindCh 14874 unbinds 22187 = true := by decide +kernel
theorem k_binds : ∀ r ∈ binds, r.key ∈ keys := by decide +kernel
theorem k_unbinds : unbinds.map (·.key) = (binds.map (·.key)).reverse := by decide +kernel
theorem k_saves : ∀ r ∈ saves, r.key ∈ keys := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
theorem n_binds : (binds.map (·.key)).length = 56 := by decide +kernel
theorem n_saves : saves.length = 56 := by decide +kernel

/-- The shallow cells are NIL: on a coroutine there are none. -/
def Nils (sg : Nat → UInt64) : Prop := ∀ i, 60 ≤ i → i < 116 → sg i = nilWord

section
variable {al : List UInt64} {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {P : Prog} {F : Fn} {z : Nat} {va vl : UInt64}

theorem saves_go (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (H : Fns P) (hb : BFns P) (hz : 8000 ≤ z) {e : Nat} :
    ∀ (l : List Row) {fs : UInt64} {pc k : Nat} {A : Act} {K : Nat → Bool} {sg : Nat → UInt64}, saveCh pc k l e = true → 116 ≤ k → (∀ r ∈ l, r ∈ saves ∧ Holds F (saveP r) ∧ r.key ∈ al) →
      A.sb.fs = fs → Cx al E gc W G p c fs A.s.mem → Sks al E W fs A.s.mem → Bind.Stk al c A.s.mem [] → Fr A K k 0 sg va vl → Nils sg →
      ∃ sg' A' K', Fr A' K' (k + l.length) 0 sg' va vl ∧ (∀ i, i < k → sg' i = sg i) ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
        ∀ R, Runs E P gc coEntry e z A' K' R → Runs E P gc coEntry pc z A K R
  | [], fs, pc, k, A, K, sg, hc, _, _, _, _, _, _, h, _ => by
    obtain rfl : pc = e := by simpa [saveCh] using hc
    exact ⟨sg, A, K, h, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ h => h⟩
  | r :: l, fs, pc, k, A, K, sg, hc, hk, hl, hfs, cx, sk, s, h, hs => by
    subst hfs
    simp only [saveCh, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, c1⟩, c2⟩, hc⟩ := hc
    obtain ⟨h1, h2, h3⟩ := hl r (List.mem_cons_self ..)
    obtain ⟨v, A1, K1, f1, s1, m1, r1⟩ := save_row hF hn H hb h1 h2 hz cx sk s h (hs _ c1 c2) h3
    have m1' : ∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ W y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y h _ => m1 y h
    have hs' : Nils (upd sg r.val v) := fun i h1 h2 => by unfold upd; rw [if_neg (by omega)]; exact hs i h1 h2
    obtain ⟨sg', A2, K2, f2, g2, s2, m2, r2⟩ := saves_go hF hn H hb hz l hc (by omega) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (congrArg Bases.fs s1.sb) (cx.keep m1') (sk.keep m1')
      (stk_same s cx.bs cx.g (Nat.zero_le _) m1) f1 hs'
    refine ⟨sg', A2, K2, by rw [List.length_cons, show r.val + (l.length + 1) = r.val + 1 + l.length by omega]; exact f2, fun i hi => ?_, s1.trans s2, fun y hy => (m2 y hy).trans (m1 y hy), fun R h => r1 R (r2 R h)⟩
    rw [g2 i (by omega)]; unfold upd; rw [if_neg (by omega)]

theorem binds_go (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hb : BFns P) (hz : 8000 ≤ z) {e : Nat} {sg : Nat → UInt64} (hs : Nils sg) :
    ∀ (l : List Row) {fs : UInt64} {pc : Nat} {ks : List UInt64} {A : Act} {K : Nat → Bool}, bindCh pc l e = true → ks.length + l.length ≤ 100 → (∀ r ∈ l, r ∈ binds ∧ Holds F (bindP dynbindC r) ∧ r.key ∈ al) →
      A.sb.fs = fs → Cx al E gc W G p c fs A.s.mem → Bind.Stk al c A.s.mem ks → Fr A K 172 0 sg va vl →
      ∃ A' K', Fr A' K' 172 0 sg va vl ∧ Same A A' ∧ Bind.Stk al c A'.s.mem ((l.map (·.key)).reverse ++ ks) ∧ (∀ y : UInt64, ¬ CcW fs y → ¬ Zb al c y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
        ∀ R, Runs E P gc coEntry e z A' K' R → Runs E P gc coEntry pc z A K R
  | [], fs, pc, ks, A, K, hc, _, _, _, _, s, h => by
    obtain rfl : pc = e := by simpa [bindCh] using hc
    exact ⟨A, K, h, ⟨rfl, rfl, rfl, rfl, rfl⟩, s, fun _ _ _ => rfl, fun _ h => h⟩
  | r :: l, fs, pc, ks, A, K, hc, hk, hl, hfs, cx, s, h => by
    subst hfs
    simp only [bindCh, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨rfl, c1⟩, c2⟩, hc⟩ := hc
    rw [List.length_cons] at hk
    obtain ⟨h1, h2, h3⟩ := hl r (List.mem_cons_self ..)
    obtain ⟨A1, K1, f1, s1, t1, m1, r1⟩ := bind_row hF hn hb h1 h2 hz (by omega) cx s h (hs _ c1 c2) h3
    obtain ⟨A2, K2, f2, s2, t2, m2, r2⟩ := binds_go hF hn hb hz hs l hc (by rw [List.length_cons]; omega) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (congrArg Bases.fs s1.sb)
      (cx.keep fun y a b => m1 y a fun h => b (BsF.zw cx.bs h)) t1 f1
    exact ⟨A2, K2, f2, s1.trans s2, by simpa using t2, fun y a b => (m2 y a b).trans (m1 y a b), fun R h => r1 R (r2 R h)⟩

theorem unbinds_go (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hb : BFns P) (hz : 8000 ≤ z) {e : Nat} {sg : Nat → UInt64} (hs : Nils sg) :
    ∀ (l : List Row) {fs : UInt64} {pc : Nat} {ks : List UInt64} {A : Act} {K : Nat → Bool}, bindCh pc l e = true → ks.length + l.length ≤ 100 → (∀ r ∈ l, r ∈ unbinds ∧ Holds F (bindP dynunbindC r) ∧ r.key ∈ al) →
      A.sb.fs = fs → Cx al E gc W G p c fs A.s.mem → Bind.Stk al c A.s.mem (l.map (·.key) ++ ks) → Fr A K 172 6 sg va vl →
      ∃ A' K', Fr A' K' 172 6 sg va vl ∧ Same A A' ∧ Bind.Stk al c A'.s.mem ks ∧ (∀ y : UInt64, ¬ CcW fs y → ¬ Zb al c y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
        ∀ R, Runs E P gc coEntry e z A' K' R → Runs E P gc coEntry pc z A K R
  | [], fs, pc, ks, A, K, hc, _, _, _, _, s, h => by
    obtain rfl : pc = e := by simpa [bindCh] using hc
    exact ⟨A, K, h, ⟨rfl, rfl, rfl, rfl, rfl⟩, s, fun _ _ _ => rfl, fun _ h => h⟩
  | r :: l, fs, pc, ks, A, K, hc, hk, hl, hfs, cx, s, h => by
    subst hfs
    simp only [bindCh, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨rfl, c1⟩, c2⟩, hc⟩ := hc
    rw [List.length_cons] at hk
    obtain ⟨h1, h2, h3⟩ := hl r (List.mem_cons_self ..)
    obtain ⟨A1, K1, f1, s1, t1, m1, r1⟩ := unbind_row hF hn hb h1 h2 hz (ks := l.map (·.key) ++ ks) (by rw [List.length_append, List.length_map]; omega) cx s h (hs _ c1 c2) h3
    obtain ⟨A2, K2, f2, s2, t2, m2, r2⟩ := unbinds_go hF hn hb hz hs l hc (by omega) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (congrArg Bases.fs s1.sb)
      (cx.keep fun y a b => m1 y a fun h => b (BsF.zw cx.bs h)) t1 f1
    exact ⟨A2, K2, f2, s1.trans s2, t2, fun y a b => (m2 y a b).trans (m1 y a b), fun R h => r1 R (r2 R h)⟩

/-- The instructions of the rows. -/
def rowsP : List (Nat × List Ins) := saves.flatMap saveP ++ (binds.flatMap (bindP dynbindC) ++ unbinds.flatMap (bindP dynunbindC))

/-- **The saves.** -/
theorem save_all (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hr : Holds F rowsP) (H : Fns P) (hb : BFns P) (hz : 8000 ≤ z) {A : Act} {K : Nat → Bool} {sg : Nat → UInt64}
    (cx : Cx keys E gc W G p c A.sb.fs A.s.mem) (sk : Sks keys E W A.sb.fs A.s.mem) (s : Bind.Stk keys c A.s.mem []) (h : Fr A K 116 0 sg va vl) (hs : Nils sg) :
    ∃ sg' A' K', Fr A' K' 172 0 sg' va vl ∧ (∀ i, i < 116 → sg' i = sg i) ∧ Same A A' ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 6846 z A' K' R → Runs E P gc coEntry 1021 z A K R := by
  have := saves_go hF hn H hb hz saves ch_saves (Nat.le_refl _) (fun r hm => ⟨hm, hr.sub fun q hq => List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hm, hq⟩), k_saves r hm⟩) rfl cx sk s h hs
  rw [n_saves] at this; exact this

/-- **The bindings.** -/
theorem bind_all (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hr : Holds F rowsP) (hb : BFns P) (hz : 8000 ≤ z) {A : Act} {K : Nat → Bool} {sg : Nat → UInt64}
    (cx : Cx keys E gc W G p c A.sb.fs A.s.mem) (s : Bind.Stk keys c A.s.mem []) (h : Fr A K 172 0 sg va vl) (hs : Nils sg) :
    ∃ A' K', Fr A' K' 172 0 sg va vl ∧ Same A A' ∧ Bind.Stk keys c A'.s.mem (unbinds.map (·.key)) ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Zb keys c y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 13770 z A' K' R → Runs E P gc coEntry 6849 z A K R := by
  have := binds_go hF hn hb hz hs binds ch_binds (ks := []) (by have := n_binds; rw [List.length_map] at this; rw [this]; decide)
    (fun r hm => ⟨hm, hr.sub fun q hq => List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hm, hq⟩)), k_binds r hm⟩) rfl cx s h
  rw [List.append_nil, ← k_unbinds] at this; exact this

/-- **Their undoing.** -/
theorem unbind_all (hF : P.fn coEntry = some F) (hn : F.n = coEntryN) (hr : Holds F rowsP) (hb : BFns P) (hz : 8000 ≤ z) {A : Act} {K : Nat → Bool} {sg : Nat → UInt64}
    (cx : Cx keys E gc W G p c A.sb.fs A.s.mem) (s : Bind.Stk keys c A.s.mem (unbinds.map (·.key))) (h : Fr A K 172 6 sg va vl) (hs : Nils sg) :
    ∃ A' K', Fr A' K' 172 6 sg va vl ∧ Same A A' ∧ Bind.Stk keys c A'.s.mem [] ∧ (∀ y : UInt64, ¬ CcW A.sb.fs y → ¬ Zb keys c y → A'.s.mem y.toNat = A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 22187 z A' K' R → Runs E P gc coEntry 14874 z A K R := by
  have mk : ∀ r ∈ unbinds, r.key ∈ keys := fun r hm => by
    have : r.key ∈ unbinds.map (·.key) := List.mem_map_of_mem hm
    rw [k_unbinds, List.mem_reverse] at this
    obtain ⟨q, h1, h2⟩ := List.mem_map.mp this
    exact h2 ▸ k_binds q h1
  have ln : unbinds.length = 56 := by rw [← n_binds, ← List.length_map (f := (·.key)), k_unbinds, List.length_reverse]
  exact unbinds_go hF hn hb hz hs unbinds ch_unbinds (ks := []) (by rw [ln]; decide)
    (fun r hm => ⟨hm, hr.sub fun q hq => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hm, hq⟩)), mk r hm⟩) rfl cx (by rw [List.append_nil]; exact s) h
end
end Mvmproof.Co.Entry
