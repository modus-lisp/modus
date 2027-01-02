import Mvmproof.Proofs.CoInv

/-!
# Reading and writing the two globals
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof
section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- The word that says threads are armed. -/
theorem GI.armed (h : GI E gc W G p fs M) : (∀ i : Nat, i < 4 → E.O (268438968 + i.toUInt64) ∧ ¬ CcW fs (268438968 + i.toUInt64)) ∧
    (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ (CC.cmp (shlW (readZ M 268438968 4) 1) 0).eq = false := by
  obtain ⟨v, v0, h⟩ := h.arm
  have h1 := h.eq ▸ readZ4_lt M 268438968
  have h2 : v.toNat ≠ 0 := fun e => v0 (u64_eq e)
  have h3 := nt_shl1 (a := v) (by omega)
  rw [h.eq]
  exact ⟨h.rd, cmp_f h2, cmp_f (by rw [h3]; simp only [UInt64.reduceToNat]; omega)⟩

/-- **The way of a thread with a block above 4 GB**: the block's address from its first word, twice over, and the two words behind the filter and the entries. -/
theorem GCo.near (h : GCo E W p fs M) :
    ((∀ i : Nat, i < 8 → E.O (fs + 268438576 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438576 + i.toUInt64)) ∧ readZ M (fs + 268438576) 8 = fs) ∧
    ((∀ i : Nat, i < 4 → E.O (fs + 268438576 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438576 + i.toUInt64)) ∧ (∀ i : Nat, i < 4 → E.O (fs + 268438580 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438580 + i.toUInt64))) ∧
    (CC.cmp (shlW (readZ M (fs + 268438580) 4) 1) 0).eq = false ∧
    ∀ d : UInt64, d.toNat % 2 = 0 → d.toNat < 2 ^ 30 → shrW (d + (fs + fs)) 1 = fs + UInt64.ofNat (d.toNat / 2) := by
  obtain ⟨s1, s2, s3, s4⟩ := h.self.half
  have lo := h.lo; have hi := h.hi
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  refine ⟨⟨h.self.rd, h.self.eq⟩, ⟨s1, s2⟩, ?_, fun d d0 d1 => ?_⟩
  · revert s3 s4
    generalize readZ M (fs + 268438576) 4 = L
    generalize readZ M (fs + 268438580) 4 = H
    intro s3 s4
    have := nt_shl1 (a := H) (by omega)
    exact cmp_f (by simp only [UInt64.reduceToNat]; omega)
  · have n : (UInt64.ofNat (d.toNat / 2)).toNat = d.toNat / 2 := by simp; omega
    have f : (fs + fs).toNat = 2 * fs.toNat := by rw [nt_add (by omega)]; omega
    exact u64_eq (by rw [nt_shr1, nt_add (a := d) (by omega), f, nt_add (a := fs) (by omega), n]; omega)
theorem GCo.near' (h : GCo E W p fs M) : shrW (536877280 + (fs + fs)) 1 = fs + 268438640 ∧ shrW (536877248 + (fs + fs)) 1 = fs + 268438624 :=
  ⟨h.near.2.2.2 536877280 (by decide) (by decide), h.near.2.2.2 536877248 (by decide) (by decide)⟩

def orD : List Bool := [true, false, false, true, false, false]
def dynbA : Summ := sym_lit% Sy.summ [] (fun _ => none) dynbAddrF 1 3000 orD

/-- `(%dynb-value-addr k)` on a coroutine, for a global it does not bind. -/
def dynbS : Summ where
  n := 1
  res := .k 0
  cs := [.inv 5 (.mem 0) (.x 0), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0)]
  need := 344

/-- The filter counts nothing for the key `k`. -/
structure Nof (E : Env) (W : UInt64 → Prop) (p : Gp) (fs : UInt64) (M : Nat → UInt8) (k : UInt64) : Prop where
  k0 : k.toNat % 2 = 0
  f : (∀ i : Nat, i < 1 → E.O (shrW ((k &&& 8190) + p.wf) 1 + i.toUInt64) ∧ ¬ CcW fs (shrW ((k &&& 8190) + p.wf) 1 + i.toUInt64)) ∧ readZ M (shrW ((k &&& 8190) + p.wf) 1) 1 = 0

theorem dynb_un {Λ : Amb} (hN : ∀ {ρ : Val} {b : Bases}, Λ.Ok ρ b → (∀ c ∈ dynbS.cs, c.holds ρ E gc b.fs) →
      GI E gc W G p b.fs (ρ.m 0).2 ∧ GCo E W p b.fs (ρ.m 0).2 ∧ Nof E W p b.fs (ρ.m 0).2 (ρ.x 0).1) (h : P.fn dynbAddr = some dynbAddrF) :
    SumOk E P gc Λ dynbAddr dynbS := by
  have ha : SumOk E P gc Λ dynbAddr dynbA := SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 3000) (or := orD) (by kernel_rfl)
  refine ha.of_eq rfl (show dynbA.need ≤ 344 by decide) fun ρ b ok hc => ?_
  have hF := ok.fs
  obtain ⟨h1, h2, nf⟩ := hN ok hc
  obtain ⟨fs, gs⟩ := b
  dsimp only at h1 h2 nf hF ⊢
  simp only [dynbA, dynbS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, show (ρ.x 51).1 = fs from hF]
  generalize (ρ.m 0).2 = M at *
  generalize (ρ.x 0).1 = k at *
  obtain ⟨g1, g2, g3⟩ := h1.armed
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, b3, -⟩ := h2.near
  obtain ⟨c1, c2⟩ := h2.near'
  obtain ⟨e, e0, x1⟩ := h2.ext
  obtain ⟨w1, w2, w3⟩ := h2.wf
  obtain ⟨k0, f1, f2⟩ := nf
  rw [a2, c1, c2, x1.eq, h2.wide.eq, UInt64.add_comm p.wf, f2]
  exact ⟨⟨g1, by rw [g3]; rfl, b1, b2, b3, a1, h2.wide.rd, x1.rd, cmp_f (by simp only [UInt64.reduceToNat]; omega), by rw [CC.cmp_eq]; simp [e0], even_bne (or_even k0 rfl), f1, by decide⟩,
    trivial, fun _ _ => trivial⟩

/-- The two globals are not bound. -/
theorem GCo.nof {k : UInt64} (h : GCo E W p fs M) (hk : k = kc ∨ k = kv) : Nof E W p fs M k := by
  rcases hk with rfl | rfl
  · exact ⟨by decide, h.f1.rd, h.f1.eq⟩
  · exact ⟨by decide, h.f2.rd, h.f2.eq⟩

theorem dynb_ok (h : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) dynbAddr dynbS := by
  refine dynb_un (W := W) (G := G) (p := p) (fun {ρ b} ok hc => ?_) h
  have hI := ok.I
  simp only [dynbS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, hI, Lam] at hc
  obtain ⟨hk, h1, h2⟩ := hc
  exact ⟨h1, h2, h2.nof hk⟩

/-- The filter is asked first, here, so nothing is called. -/
def orR : List Bool := [false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true]
def refA : Summ := sym_lit% Sy.summ [] (fun _ => none) gvRefFillF 2 3000 orR

/-- `(%gv-ref-fill k slot)` on a coroutine: what the cell in the slot holds. -/
def refS (k slot : UInt64) (cell : Nat) : Summ where
  n := 2
  res := .ld (.mem 0) (.add (.x cell) (.k 7)) 8
  cs := [.eq (.x 0) (.k k), .eq (.x 1) (.k slot), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0), .rd (.add (.x cell) (.k 7)) 8,
    .jc .bne true (.ld (.mem 0) (.add (.x cell) (.k 7)) 8) (.k 195932341) true]
  need := refA.need

theorem ref_raw {Λ : Amb} (h : P.fn gvRefFill = some gvRefFillF) : SumOk E P gc Λ gvRefFill refA :=
  SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 2) (fuel := 3000) (or := orR) (by kernel_rfl)

/-- What a cell in slot `s` answers to the tests of a cache hit. -/
theorem Cell.hit {k c off : UInt64} (h : Cell E W p fs M off k c) : (c == 3735879681) = false ∧ (!(CC.cmp (shlW (c &&& 15) 1) 2).eq) = false ∧
    (!(CC.cmp (readZ M (c - 1) 8) k).eq) = false := by
  refine ⟨beq_false_of_ne h.nn, ?_, ?_⟩
  · rw [h.tag]; decide
  · rw [h.car.eq, CC.cmp_eq]; simp

theorem GI.long (h : GI E gc W G p fs M) {s : UInt64} (hs : s.toNat ≤ 872) :
    (∀ i : Nat, i < 8 → E.O (p.cv - 9 + i.toUInt64) ∧ ¬ CcW fs (p.cv - 9 + i.toUInt64)) ∧
    (!(CC.cmp s (shlW (shrW (readZ M (p.cv - 9) 8) 8) 1)).lt) = false ∧ (CC.cmp s 0).lt = false := by
  obtain ⟨L, h1, h2, h3, -⟩ := h.len
  refine ⟨h1.rd, ?_, cmp_ge (by omega) (by decide) (Nat.zero_le _)⟩
  rw [h1.eq, cmp_lt (by omega) h3 (by omega)]; rfl

/-- The conditions of `refA`, the cell `c` of the key being in the slot. -/
theorem ref_core {ρ : Val} {fs k s off c : UInt64} (hF : (ρ.x 51).1 = fs) (x0 : (ρ.x 0).1 = k) (x1 : (ρ.x 1).1 = s) (h1 : GI E gc W G p fs (ρ.m 0).2) (h2 : GCo E W p fs (ρ.m 0).2)
    (nf : Nof E W p fs (ρ.m 0).2 k) (cl : Cell E W p fs (ρ.m 0).2 off k c) (hs : s.toNat ≤ 872) (ho : shlW s 2 + 7 = off)
    (h3 : ∀ i : Nat, i < 8 → E.O (c + 7 + i.toUInt64) ∧ ¬ CcW fs (c + 7 + i.toUInt64)) (h4 : (!(CC.cmp (readZ (ρ.m 0).2 (c + 7) 8) 195932341).eq) = true) :
    (∀ q ∈ refA.cs, q.holds ρ E gc fs) ∧ refA.res.w ρ = readZ (ρ.m 0).2 (c + 7) 8 := by
  have e1 : p.cv + shlW s 2 + 7 = p.cv + off := by rw [UInt64.add_assoc, ho]
  obtain ⟨t1, t2, t3⟩ := cl.hit
  obtain ⟨l1, l2, l3⟩ := h1.long hs
  obtain ⟨g1, g2, g3⟩ := h1.armed
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, b3, -⟩ := h2.near
  obtain ⟨c1, -⟩ := h2.near'
  obtain ⟨w1, w2, w3⟩ := h2.wf
  obtain ⟨k0, f1, f2⟩ := nf
  simp only [refA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, x0, x1, hF, h1.cv.eq, e1, cl.at_.eq, a2, c1, h2.wide.eq, UInt64.add_comm p.wf, f2]
  exact ⟨⟨h1.cv.rd, g1, g3, b2, b3, a1, h2.wide.rd, cmp_f (by simp only [UInt64.reduceToNat]; omega), even_bne (or_even k0 rfl), f1, by decide,
    by rw [test1, h1.obj.2]; rfl, l3, l1, h1.obj.1, l2, cl.at_.rd, t1, t2, t1, t2, cl.car.rd, t3, t1, t2, h3, h4⟩, trivial⟩

theorem ref_ok (h : P.fn gvRefFill = some gvRefFillF) {k s off c : UInt64} {ci : Nat}
    (hk : k = kc ∨ k = kv) (hs : s.toNat ≤ 872) (ho : shlW s 2 + 7 = off) (hci : (Lam E gc W G p).X ci = c) (hc3 : 19 ≤ ci ∧ ci ≠ gsV ∧ ci ≠ fsV)
    (hcell : ∀ fs M, GI E gc W G p fs M → Cell E W p fs M off k c) : SumOk E P gc (Lam E gc W G p) gvRefFill (refS k s ci) := by
  refine (ref_raw h).of_eq rfl (Nat.le_refl _) fun ρ b ok hc => ?_
  have hI := ok.I; have hF := ok.fs; have hX := (ok.X ci hc3.1 hc3.2.1 hc3.2.2).trans hci
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF ⊢
  simp only [refS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, hI, hX, ccOf, ccV, Option.map_some,
    Option.some.injEq, ite_true] at hc
  obtain ⟨x0, x1, h1, h2, h3, h4⟩ := hc
  have h1' : GI E gc W G p fs (ρ.m 0).2 := h1
  have h2' : GCo E W p fs (ρ.m 0).2 := h2
  obtain ⟨q1, q2⟩ := ref_core hF x0 x1 h1' h2' (h2'.nof hk) (hcell _ _ h1') hs ho h3 h4
  exact ⟨q1, q2.trans (by simp only [refS, T.w, T.ev, hX]), fun _ _ => rfl⟩

theorem ref_kc (h : P.fn gvRefFill = some gvRefFillF) (_h1 : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) gvRefFill (refS kc 866 21) :=
  ref_ok h (.inl rfl) (by decide) rfl rfl (by decide) fun _ _ h => h.s1
theorem ref_kv (h : P.fn gvRefFill = some gvRefFillF) (_h1 : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) gvRefFill (refS kv 872 22) :=
  ref_ok h (.inr rfl) (by decide) rfl rfl (by decide) fun _ _ h => h.s2

/-! The conditions of an inline read or write of a global, up to the test of the cell's key. -/
abbrev Rd (E : Env) (fs a : UInt64) (n : Nat) : Prop := ∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64)

theorem hit_ {k c off : UInt64} {Q : Prop} (h : GI E gc W G p fs M) (cl : Cell E W p fs M off k c) (q : Q) :
    Rd E fs 268439456 8 ∧ (CC.test p.cv 1).eq = false ∧ Rd E fs (p.cv + off) 8 ∧ (c == 3735879681) = false ∧
      (!(CC.cmp (shlW (c &&& 15) 1) 2).eq) = false ∧ Rd E fs (c - 1) 8 ∧ (!(CC.cmp k k).eq) = false ∧ Q :=
  ⟨h.cv.rd, by rw [test1, h.obj.2]; rfl, cl.at_.rd, cl.hit.1, cl.hit.2.1, cl.car.rd, by rw [CC.cmp_eq]; simp, q⟩

/-- Main without a binding stack. -/
theorem pre0 {Q : Prop} (h : GI E gc W G p fs M) (hs : Wd E W fs M (fs + 268438576) 8 0) (hb : Wd E W fs M 268438880 8 0) (q : Q) :
    Rd E fs 268438968 4 ∧ (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ Rd E fs (fs + 268438576) 8 ∧
      (!(CC.cmp (readZ M (fs + 268438576) 8) 0).eq) = false ∧ Rd E fs 268438880 8 ∧ (CC.cmp (readZ M 268438880 8) 0).eq = true ∧ Q :=
  ⟨h.armed.1, h.armed.2.1, hs.rd, by rw [hs.eq]; decide, hb.rd, by rw [hb.eq]; decide, q⟩

/-- Main with one, at the filter's byte `a`. -/
theorem pre1 {Q : Prop} {v a : UInt64} (h : GI E gc W G p fs M) (hs : Wd E W fs M (fs + 268438576) 8 0) (v0 : v ≠ 0) (hb : Wd E W fs M 268438880 8 v)
    (hf : Wd E W fs M a 1 0) (q : Q) :
    Rd E fs 268438968 4 ∧ (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ Rd E fs (fs + 268438576) 8 ∧
      (!(CC.cmp (readZ M (fs + 268438576) 8) 0).eq) = false ∧ Rd E fs 268438880 8 ∧ (CC.cmp (readZ M 268438880 8) 0).eq = false ∧
      Rd E fs a 1 ∧ (!(CC.cmp (readZ M a 1) 0).eq) = false ∧ Q :=
  ⟨h.armed.1, h.armed.2.1, hs.rd, by rw [hs.eq]; decide, hb.rd, by rw [hb.eq]; exact cmp_f fun e => v0 (u64_eq e), hf.rd, by rw [hf.eq]; decide, q⟩

/-- A coroutine: its own segment base is not 0. -/
theorem pre2 {Q : Prop} (h : GI E gc W G p fs M) (hs : GCo E W p fs M) (q : Q) :
    Rd E fs 268438968 4 ∧ (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ Rd E fs (fs + 268438576) 8 ∧
      (!(CC.cmp (readZ M (fs + 268438576) 8) 0).eq) = true ∧ Q :=
  ⟨h.armed.1, h.armed.2.1, hs.self.rd, by rw [hs.self.eq]; have := hs.lo; exact cmp_ne (by simp only [UInt64.reduceToNat]; omega), q⟩

end
end Mvmproof.Co
