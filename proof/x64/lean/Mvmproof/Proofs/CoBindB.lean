import Mvmproof.Proofs.CoBind

/-!
# `%dynbind` on a coroutine
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- The `n` bytes from `a` on may be written. -/
def Wrs (E : Env) (gc : Bool) (fs a : UInt64) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (a + i.toUInt64 - c).toNat)

/-- The memory after the entry's two words, after `next` and `depth`, after the counter, after the cache. -/
def m1 (b : Bp) (M : Nat → UInt8) (key val : UInt64) : Nat → UInt8 := writeN (writeN M (shrW b.N 1) key 8) (shrW (b.N + 16) 1) val 8
def m2 (b : Bp) (M : Nat → UInt8) (key val : UInt64) : Nat → UInt8 := writeN (writeN (m1 b M key val) b.nx (b.N + 32) 8) b.dp (b.D + 2) 8
def m3 (b : Bp) (M : Nat → UInt8) (key val : UInt64) : Nat → UInt8 := writeN (m2 b M key val) b.fa (b.v + 1) 1
def m4 (b : Bp) (M : Nat → UInt8) (key val : UInt64) : Nat → UInt8 := writeN (m3 b M key val) (shrW b.ca 1) (sarW (b.D + 2) 1) 2

theorem Bk.m1 (h : Bk E gc W G p b fs M) (k v : UInt64) : Bk E gc W G p b fs (m1 b M k v) := (h.put h.ins.e1 (by decide) _).put h.ins.e2 (by decide) _
theorem Bk.m2 (h : Bk E gc W G p b fs M) (k v : UInt64) : Bk E gc W G p b fs (m2 b M k v) := ((h.m1 k v).put h.ins.nx (by decide) _).put h.ins.dp (by decide) _
theorem Bk.m3 (h : Bk E gc W G p b fs M) (k v : UInt64) : Bk E gc W G p b fs (m3 b M k v) := (h.m2 k v).put h.ins.fa (by decide) _
theorem Bk.m4 (h : Bk E gc W G p b fs M) (k v : UInt64) : Bk E gc W G p b fs (m4 b M k v) := (h.m3 k v).put h.ins.ca (by decide) _

/-- The areas apart, as addresses. -/
structure Away (b : Bp) : Prop where
  e1 : (shrW b.N 1).toNat = b.ex.toNat / 2 + 8 * b.D.toNat
  e2 : (shrW (b.N + 16) 1).toNat = b.ex.toNat / 2 + 8 * b.D.toNat + 8
  ca : (shrW b.ca 1).toNat = b.ex.toNat / 2 + 8 * b.cw.toNat + (b.key &&& 1022).toNat
theorem Nums.away (n : Nums b) : Away b := by
  have h1 := n.N; have h2 := n.ex0; have h3 := n.D0; have h4 := n.ex2; have h5 := n.D1; have h6 := n.cw2; have h7 := n.ca
  have e16 : (b.N + 16).toNat = b.N.toNat + 16 := nt_add (by show _ + 16 < _; omega)
  refine ⟨?_, ?_, ?_⟩ <;> rw [nt_shr1] <;> omega

theorem Bk.cnt2 (h : Bk E gc W G p b fs M) (hc : Cnt b M) (k v : UInt64) : Cnt b (Bind.m2 b M k v) := by
  have n := h.num.nums
  have a := n.away
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  obtain ⟨e1, e2, e3⟩ := a
  unfold Cnt Bind.m2 Bind.m1
  rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide),
    rd_away (by omega) (by omega) (by omega) (by decide)]
  exact hc

/-- After it, the stack is an entry deeper. -/
theorem Bk.done (h : Bk E gc W G p b fs M) (v : UInt64) : Post b (Bind.m4 b M b.key v) ∧ Cnt1 b (Bind.m4 b M b.key v) := by
  have n := h.num.nums
  have a := n.away
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  obtain ⟨e1, e2, e3⟩ := a
  unfold Post Cnt1 Bind.m4 Bind.m3 Bind.m2 Bind.m1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_same]
  · rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_same]
  · rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide),
      rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_same]
  · rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_byte _ (by rw [nt_add (by show _ + 1 < _; omega)]; show _ + 1 < _; omega)]

theorem cmp_nle {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : b.toNat < a.toNat) : ((CC.cmp a b).eq || (CC.cmp a b).lt) = false := by
  rw [cmp_ge ha hb (by omega), cmp_f (by omega)]; rfl

/-- The conditions of a way through `%dynbind`, as statements about words. -/
def bindCs (E : Env) (gc : Bool) (W : UInt64 → Prop) (G : Gc) (p : Gp) (b : Bp) (fs : UInt64) (M : Nat → UInt8) (x0 x1 : UInt64) : Prop :=
  Bk E gc W G p b fs M ∧ (!(CC.cmp b.bk 0).eq) = true ∧ True ∧ Bk E gc W G p b fs M ∧ Pre b M ∧ True ∧ Bk E gc W G p b fs M ∧ Pre b M ∧ True ∧ Bk E gc W G p b fs M ∧
  (!(CC.test (b.D ||| b.cw) 1).eq) = false ∧ (CC.cmp b.D b.cw).lt = true ∧ True ∧ Bk E gc W G p b fs M ∧ (!(CC.test b.cw 1).eq) = false ∧
  ((CC.cmp b.cw 128).eq || (CC.cmp b.cw 128).lt) = false ∧ True ∧ Bk E gc W G p b fs M ∧ (!(CC.test (b.cw ||| 128) 1).eq) = false ∧ subOv b.cw 128 = false ∧
  (!(CC.test (b.D ||| b.cw - 128) 1).eq) = false ∧ (!(CC.cmp b.D (b.cw - 128)).eq) = true ∧ Wrs E gc fs (shrW b.N 1) 8 ∧ (!(CC.test (b.N ||| 16) 1).eq) = false ∧ addOv b.N 16 = false ∧
  Wrs E gc fs (shrW (b.N + 16) 1) 8 ∧ (!(CC.test (b.N ||| 32) 1).eq) = false ∧ addOv b.N 32 = false ∧ (!(CC.test (b.D ||| 2) 1).eq) = false ∧ addOv b.D 2 = false ∧ True ∧
  Bk E gc W G p b fs (m1 b M x0 x1) ∧ True ∧ Bk E gc W G p b fs (m2 b M x0 x1) ∧ (!(CC.cmp b.wf 0).eq) = true ∧ True ∧ True ∧ x0 = b.key ∧ Bk E gc W G p b fs (m2 b M x0 x1) ∧
  Cnt b (m2 b M x0 x1) ∧ (!(CC.test (b.D ||| 2) 1).eq) = false ∧ addOv b.D 2 = false ∧ (!(CC.test (b.bk ||| 6336) 1).eq) = false ∧ addOv b.bk 6336 = false ∧
  (∀ i : Nat, i < 8 → E.O (shrW (b.bk + 6336) 1 + i.toUInt64) ∧ ¬ CcW fs (shrW (b.bk + 6336) 1 + i.toUInt64)) ∧ readZ (m3 b M x0 x1) (shrW (b.bk + 6336) 1) 8 = b.ex ∧
  x0 = b.key ∧ Bk E gc W G p b fs (m3 b M x0 x1) ∧ Wrs E gc fs (shrW b.ca 1) 2

/-- The conditions of `%dynbind`'s way, after the test of the CPU. -/
theorem bind_conds {x0 x1 : UInt64} (k : Bk E gc W G p b fs M) (q : Pre b M) (c : Cnt b M) (h0 : x0 = b.key) : bindCs E gc W G p b fs M x0 x1 := by
  subst h0
  have n := k.num.nums
  obtain ⟨g, g1, g2⟩ := n.at_ (d := 6336) (k := 268438624) (by decide) (by decide) (by decide)
  have g : _ = b.f0 + 268438624 := g
  have k2 := k.m2 b.key x1
  have k3 := k.m3 b.key x1
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  have n128 : (128 : UInt64).toNat = 128 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n2 : (2 : UInt64).toNat = 2 := rfl
  have e1 : (b.cw - 128).toNat = b.cw.toNat - 128 := nt_sub (by omega)
  have d1 : (!(CC.test (b.D ||| 2) 1).eq) = false := even_bne (or_even D0 rfl)
  have d2 : addOv b.D 2 = false := no_addOv (by omega)
  exact ⟨k, ne0 (by omega), trivial, k, q, trivial, k, q, trivial, k, even_bne (or_even D0 cw0), cmp_lt (by omega) (by omega) (by omega), trivial, k, even_bne cw0,
    cmp_nle (by omega) (by omega) (by omega), trivial, k, even_bne (or_even cw0 rfl), no_subOv (by omega) (by omega), even_bne (or_even D0 (by omega)), cmp_ne (by omega),
    k.wr k.ins.e1, even_bne (or_even (by omega) rfl), no_addOv (by omega), k.wr k.ins.e2, even_bne (or_even (by omega) rfl), no_addOv (by omega), d1, d2, trivial, k.m1 _ _,
    trivial, k2, ne0 wf1, trivial, trivial, rfl, k2, k.cnt2 c _ _, d1, d2, g1, g2, by rw [g]; exact k3.exw.rd, by rw [g]; exact k3.exw.eq, rfl, k3, k.wr k.ins.ca⟩

/-- A low half of 0: the high half is not. -/
theorem self_hi (c : GCo E W p fs M) (hp : (CC.cmp (shlW (readZ M (fs + 268438576) 4) 1) 0).eq = true) :
    (∀ i : Nat, i < 4 → E.O (fs + 268438576 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438576 + i.toUInt64)) ∧ (!(CC.cmp (shlW (readZ M (fs + 268438576) 4) 1) 0).eq) = false ∧
    (∀ i : Nat, i < 4 → E.O (fs + 268438580 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438580 + i.toUInt64)) ∧ (!(CC.cmp (shlW (readZ M (fs + 268438580) 4) 1) 0).eq) = true := by
  obtain ⟨s1, s2, s3, s4⟩ := c.self.half
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  have lo := c.lo; have hi := c.hi
  have h := nt_shl1 (a := readZ M (fs + 268438580) 4) (by omega)
  exact ⟨s1, by rw [hp]; rfl, s2, ne0 (by omega)⟩

theorem lb_ok (hP : ∀ x ∈ [(block, blockF), (bblk, bblkF), (depth, depthF), (next, nextF), (extCap, extCapF), (capacity, capacityF), (filter, filterF), (setTop, setTopF), (wideP, widePF),
      (filterCount, filterCountF), (cacheSlot, cacheSlotF)], P.fn x.1 = some x.2) : ∀ g S, sumOf lb g = some S → SumOk E P gc (Lb E gc W G p b) g S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hP
  refine sumOf_ok ?_
  simp only [lb, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨bblk_ok h1 h2, depth_ok h3, next_ok h4, capacity_ok h5 h6, filter_ok h7, setTop_ok h8, filterCount_ok h9 h10, cacheSlot_ok h5 h11⟩

theorem dynbind_ok (hP : ∀ x ∈ [(block, blockF), (bblk, bblkF), (depth, depthF), (next, nextF), (extCap, extCapF), (capacity, capacityF), (filter, filterF), (setTop, setTopF), (wideP, widePF),
      (filterCount, filterCountF), (cacheSlot, cacheSlotF)], P.fn x.1 = some x.2) (h : P.fn dynbind = some dynbindF) : SumOk E P gc (Lb E gc W G p b) dynbind dynbindS := by
  have r1 := SumOk.of_run (E := E) (gc := gc) h (lb_ok (W := W) (G := G) (p := p) (b := b) hP) (h := []) (m := 2) (fuel := 3000)
    (or := [true, false, true, true, false, true, false, false, false, false, true, false, false, false, true, false, false]) (S := dynbindR) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h (lb_ok (W := W) (G := G) (p := p) (b := b) hP) (h := []) (m := 2) (fuel := 3000)
    (or := [true, true, true, false, true, false, false, false, false, true, false, false, false, true, false, false]) (S := dynbindR2) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => (CC.cmp (shlW (readZ (ρ.m 0).2 (b.fs + 268438576) 4) 1) 0).eq = false) r2 r1 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynbindS.cs, c.holds ρ E gc b'.fs) → (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynbindR2, dynbindS]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := k.co.self.half
    exact ⟨⟨a1, by rw [a3]; rfl, s1, by rw [h0]; rfl, bind_conds k q c x0⟩, trivial, fun _ _ => trivial⟩
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynbindS.cs, c.holds ρ E gc b'.fs) → ¬ (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynbindR, dynbindS]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := self_hi k.co ((Bool.not_eq_false _).mp h0)
    exact ⟨⟨a1, by rw [a3]; rfl, s1, s2, s3, s4, bind_conds k q c x0⟩, trivial, fun _ _ => trivial⟩

/-- `(%dynbind-c key val slot)`. -/
theorem dynbindC_ok (h1 : SumOk E P gc (Lb E gc W G p b) dynbind dynbindS) (h : P.fn dynbindC = some dynbindCF) : SumOk E P gc (Lb E gc W G p b) dynbindC dynbindCS := by
  have hs : ∀ g S, sumOf [(dynbind, dynbindS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hs (h := []) (m := 3) (fuel := 3000) (or := [false, false, true]) (S := dynbindCR) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h hs (h := []) (m := 3) (fuel := 3000) (or := [false, true]) (S := dynbindCR2) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => (CC.cmp (shlW (readZ (ρ.m 0).2 (b.fs + 268438576) 4) 1) 0).eq = false) r2 r1 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynbindCS.cs, c.holds ρ E gc b'.fs) → (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynbindCR2, dynbindCS, dynbindS]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := k.co.self.half
    exact ⟨⟨a1, a3, s1, by rw [h0]; rfl, x0, k, q, c⟩, trivial, fun _ _ => trivial⟩
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynbindCS.cs, c.holds ρ E gc b'.fs) → ¬ (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynbindCR, dynbindCS, dynbindS]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := self_hi k.co ((Bool.not_eq_false _).mp h0)
    exact ⟨⟨a1, a3, s1, s2, s3, s4, x0, k, q, c⟩, trivial, fun _ _ => trivial⟩
end
end Mvmproof.Co.Bind
