import Mvmproof.Proofs.CoVal
import Mvmproof.Proofs.CoRow

/-!
# A special that is on the binding stack

`Stk.ent`: a key the stack `ks` has once is bound as the look-up asks (`Ent`).  `Stk.put`: a read or a write of the special (the index in the cache, the value in the entry)
leaves the stack of keys as it was.
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

/-- Entry `ix`'s value. -/
def Bc.vl (c : Bc) (M : Nat → UInt8) (ix : Nat) : UInt64 := readZ M (UInt64.ofNat (c.ex.toNat / 2 + 16 * ix + 8)) 8
/-- The look-up of `k`, bound by entry `ix` of `ks` to `v`. -/
def Bc.lk (c : Bc) (ks : List UInt64) (k : UInt64) (sg : Nat → UInt64) (ix : Nat) (v : UInt64) : Bp := { c.bp ks k sg with ix := ix, vv := v }
/-- `ks` has `k` once, as entry `ix`. -/
def Solo (ks : List UInt64) (k : UInt64) (ix : Nat) : Prop := ix < ks.length ∧ ∀ j, j < ks.length → (ks.reverse[j]? = some k ↔ j = ix)

/-- What the cache holds is as it was, or no 65535. -/
def Ck (c : Bc) (M M' : Nat → UInt8) : Prop := ∀ k, readZ M' (c.sl k) 2 = readZ M (c.sl k) 2 ∨ readZ M' (c.sl k) 2 ≠ 65535

section
variable {al : List UInt64} {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {c : Bc} {fs : UInt64} {M : Nat → UInt8} {ks : List UInt64} {k v : UInt64} {sg : Nat → UInt64} {ix : Nat}

theorem Ents.get : ∀ {ks : List UInt64}, Ents c M ks → ∀ {j : Nat} {k : UInt64}, ks.reverse[j]? = some k → readZ M (UInt64.ofNat (c.ex.toNat / 2 + 16 * j)) 8 = k
  | [], _, j, k, h => by simp at h
  | a :: t, h, j, k, hj => by
    rw [List.reverse_cons, List.getElem?_append] at hj
    split at hj
    · exact Ents.get h.2 hj
    · rename_i hl
      rw [List.length_reverse] at hj hl
      have e : j - t.length = 0 := by
        rcases Nat.eq_zero_or_pos (j - t.length) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
      rw [e] at hj
      have : a = k := by simpa using hj
      rw [show j = t.length by omega, ← this]; exact h.1

theorem cnt_pos : ∀ {ks : List UInt64}, k ∈ ks → 0 < cnt k ks
  | a :: t, h => by
    rw [cnt]; split
    · omega
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl ‹_›
      · exact cnt_pos h

theorem BsF.bkv (h : BsF al E W p c fs M) (g : GI E gc W G p fs M) (co : GCo E W p fs M) (hk : k ∈ al) (hl : ks.length < 100) : Bk E gc W G p (c.lk ks k sg ix v) fs M := by
  have b := h.bk (sg := sg) g co hk hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b.num
  exact ⟨b.fs_, b.g, b.co, b.wfe, b.exw, b.cap, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, b.w1, b.w2, b.w3, b.w4⟩

/-- **A key on the stack once is bound.** -/
theorem Stk.ent (s : Stk al c M ks) (h : BsF al E W p c fs M) (hk : k ∈ al) (hl : ks.length < 100) (ha : ∀ a ∈ ks, a ∈ al) (o : Solo ks k ix) :
    Pre (c.lk ks k sg ix (c.vl M ix)) M ∧ Cnt (c.lk ks k sg ix (c.vl M ix)) M ∧ Ent (c.lk ks k sg ix (c.vl M ix)) M := by
  obtain ⟨p1, p2⟩ := s.pre (sg := sg) h hk hl
  have eD : (c.lk ks k sg ix (c.vl M ix)).D.toNat / 2 = ks.length := by
    show (UInt64.ofNat (2 * ks.length)).toNat / 2 = _
    rw [ofN (by omega)]; omega
  have g : ∀ j, j < ks.length → ∃ a, ks.reverse[j]? = some a ∧ a ∈ ks := fun j hj => by
    have : j < ks.reverse.length := by rw [List.length_reverse]; exact hj
    exact ⟨_, List.getElem?_eq_getElem this, List.mem_reverse.mp (List.getElem_mem this)⟩
  refine ⟨⟨p1.1, p1.2⟩, p2, by rw [eD]; exact o.1, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [eD] at hj
    obtain ⟨a, h1, h2⟩ := g j hj
    show (readZ M (UInt64.ofNat (c.ex.toNat / 2 + 16 * j)) 8).toNat % 2 = 0
    rw [s.ents.get h1]; exact (h.ky a (ha a h2)).1
  · rw [eD] at hj
    obtain ⟨a, h1, h2⟩ := g j hj
    show readZ M (UInt64.ofNat (c.ex.toNat / 2 + 16 * j)) 8 = k ↔ j = ix
    rw [s.ents.get h1, ← o.2 j hj, h1, Option.some.injEq]
  · show readZ M (shrW (UInt64.ofNat (c.ex.toNat + 32 * ix + 16)) 1) 8 = c.vl M ix
    have := h.ex2; have := h.ex0; have := o.1
    unfold Bc.vl
    rw [show shrW (UInt64.ofNat (c.ex.toNat + 32 * ix + 16)) 1 = UInt64.ofNat (c.ex.toNat / 2 + 16 * ix + 8) from u64_eq (by rw [nt_shr1, ofN (by omega), ofN (by omega)]; omega)]
  · obtain ⟨a, h1, h2⟩ := g ix o.1
    have e : a = k := by have := (o.2 ix o.1).mpr rfl; rw [h1] at this; simpa using this
    subst e
    have := cnt_pos h2; have := cnt_le a ks
    show 0 < (UInt64.ofNat _).toNat
    rw [ofN (by omega)]; omega
  · obtain ⟨a, h1, h2⟩ := g ix o.1
    have e : a = k := by have := (o.2 ix o.1).mpr rfl; rw [h1] at this; simpa using this
    subst e
    show readZ M (shrW (c.bp ks a sg).ca 1) 2 = 65535 → readZ M (c.nk a) 8 ≠ a
    rw [h.ca_]; exact s.nm a h2

/-- **The stack of keys stays** when an index goes to the cache and a value to an entry. -/
theorem Stk.put (s : Stk al c M ks) (h : BsF al E W p c fs M) (hl : ks.length < 100) (hi : ix < ks.length) {M' : Nat → UInt8}
    (hM : ∀ y : UInt64, Entry.Zb al c y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → M' y.toNat = M y.toNat) (hc : Ck c M M') : Stk al c M' ks := by
  have x0 := h.ex0; have x1 := h.ex1; have x2 := h.ex2; have f2 := h.f2; have cw1 := h.cw1; have cw2 := h.cw2; have s1 := h.s1; have s3 := h.s3; have w2 := h.wf2
  have e1 : (c.f0 + 268438608).toNat = c.f0.toNat + 268438608 := nt_add (by show _ + 268438608 < _; omega)
  have e2 : (c.f0 + 268438616).toNat = c.f0.toNat + 268438616 := nt_add (by show _ + 268438616 < _; omega)
  have k : ∀ {a : UInt64} {n : Nat}, n ≤ 8 → a.toNat + n ≤ 2 ^ 64 → (∀ i : Nat, i < n → Entry.Zb al c (a + i.toUInt64)) → (a.toNat + n ≤ c.ex.toNat / 2 + 8 * c.cw.toNat ∨ c.ex.toNat / 2 + 8 * c.cw.toNat + 1024 ≤ a.toNat) →
      (a.toNat + n ≤ c.ex.toNat / 2 + 16 * ix + 8 ∨ c.ex.toNat / 2 + 16 * ix + 16 ≤ a.toNat) → readZ M' a n = readZ M a n := fun {a n} hn h0 hz h1 h2 => readZ_congr fun i hi => by
    have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]
    exact hM _ (hz i hi) (by unfold Rg; omega) (by unfold Rg; omega)
  refine ⟨(k (by decide) (by omega) (fun i hi => .inl (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)) (by omega) (by omega)).trans s.nx,
    (k (by decide) (by omega) (fun i hi => .inl (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)) (by omega) (by omega)).trans s.dp, s.ents.keep fun i hi' => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have e : (UInt64.ofNat (c.ex.toNat / 2 + 16 * i)).toNat = c.ex.toNat / 2 + 16 * i := ofN (by omega)
    exact k (by decide) (by omega) (fun j hj => .inr (.inl (rg (n := 8) (by omega) (by omega) (by omega) (by decide) j hj))) (by omega) (by omega)
  · obtain ⟨q1, q2⟩ := h.fa_ (h.ky a ha).1
    have z1 : ∀ i : Nat, i < 1 → Entry.Zb al c (c.fa a + i.toUInt64) := fun i hi => by
      obtain rfl : i = 0 := by omega
      exact .inr (.inr (.inl ⟨a, ha, UInt64.add_zero _⟩))
    exact (k (by decide) (by omega) z1 (by omega) (by omega)).trans (s.cnt a ha)
  · obtain ⟨t1, t2⟩ := h.nk_ a
    rcases hc a with e | e
    · rw [e, k (by decide) (by omega) (fun i hi => .inr (.inr (.inr (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)))) (by omega) (by omega)]
      exact s.nm a ha
    · exact fun q => absurd q e

/-- What a write of the special leaves: the bytes changed are the stack's. -/
theorem Bc.lk_ca (h : BsF al E W p c fs M) (hk : k ∈ al) : (shrW (c.lk ks k sg ix v).ca 1).toNat = c.ex.toNat / 2 + 8 * c.cw.toNat + (k &&& 1022).toNat ∧ (k &&& 1022).toNat ≤ 1022 := by
  have a := and_le k 1022
  have n : (1022 : UInt64).toNat = 1022 := rfl
  have := h.ex0; have := h.ex2; have := h.cw2
  refine ⟨?_, by omega⟩
  show (shrW (UInt64.ofNat (16 * c.cw.toNat + 2 * (k &&& 1022).toNat + c.ex.toNat)) 1).toNat = _
  rw [nt_shr1, ofN (by omega)]; omega
/-- A cache of which nothing was written, or the index of an entry. -/
theorem Ck.same (h : BsF al E W p c fs M) {M' : Nat → UInt8} (hM : ∀ y : UInt64, Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → M' y.toNat = M y.toNat) : Ck c M M' := fun k => .inl (by
  obtain ⟨q1, q2, -⟩ := h.sl_ k
  have := h.ex2; have := h.cw2
  exact readZ_congr fun i hi => hM _ (rg (n := 2) (by omega) (by omega) (by omega) (by decide) i hi))
theorem Ck.wr (h : BsF al E W p c fs M) (hi : ix < 100) {M' : Nat → UInt8}
    (hM : ∀ y : UInt64, Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → M' y.toNat = writeN M (shrW (c.lk ks k sg ix v).ca 1) (UInt64.ofNat (ix + 1)) 2 y.toNat) : Ck c M M' := fun k' => by
  obtain ⟨q1, q2, q3⟩ := h.sl_ k'
  obtain ⟨q4, q5, q6⟩ := h.sl_ k
  have := h.ex2; have := h.cw2
  have ca : shrW (c.lk ks k sg ix v).ca 1 = c.sl k := h.ca_ (ks := ks) (sg := sg)
  rw [ca] at hM
  have e : readZ M' (c.sl k') 2 = readZ (writeN M (c.sl k) (UInt64.ofNat (ix + 1)) 2) (c.sl k') 2 := readZ_congr fun i hi => hM _ (rg (n := 2) (by omega) (by omega) (by omega) (by decide) i hi)
  have en : (UInt64.ofNat (ix + 1)).toNat = ix + 1 := ofN (by omega)
  rw [e]
  by_cases same : k &&& 1022 = k' &&& 1022
  · right
    rw [show c.sl k' = c.sl k by unfold Bc.sl; rw [same], rd_half _ (by omega)]
    intro q
    rw [q] at en
    have : (65535 : UInt64).toNat = 65535 := rfl
    omega
  · left
    have ne : (k &&& 1022).toNat ≠ (k' &&& 1022).toNat := fun e => same (u64_eq e)
    exact rd_away (by omega) (by omega) (by omega) (by decide)
theorem Ck.trans {M' M'' : Nat → UInt8} (h1 : Ck c M M') (h2 : Ck c M' M'') : Ck c M M'' := fun k => by
  rcases h2 k with e | e
  · rw [e]; exact h1 k
  · exact .inr e
theorem Bc.lk_va (h : BsF al E W p c fs M) (hi : ix < 100) : shrW (c.lk ks k sg ix v).va 1 = UInt64.ofNat (c.ex.toNat / 2 + 16 * ix + 8) := by
  have := h.ex0; have := h.ex2
  show shrW (UInt64.ofNat (c.ex.toNat + 32 * ix + 16)) 1 = _
  exact u64_eq (by rw [nt_shr1, ofN (by omega), ofN (by omega)]; omega)
end
end Mvmproof.Co.Bind
