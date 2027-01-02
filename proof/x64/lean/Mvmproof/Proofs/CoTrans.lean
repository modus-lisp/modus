import Mvmproof.Proofs.CoEnter
import Mvmproof.Proofs.CoCell

/-!
# `coroutine-transfer`

Three stretches of its code: up to the `save-ctx`; on from there with 0, up to the call of `%co-enter`; and on from there with
the fixnum 1, when a switch comes back.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

def l9 : List (Nat × Summ) := (gvSetC, gsetCS) :: (gvRefFill, refS kv 872 22) :: l8
def s9 : Nat → Option Summ := sumOf l9

/-- What is known of the control page: `x` runs, and `y` can be entered. -/
structure CtlOk (G : Gc) (M : Nat → UInt8) (x y : UInt64) : Prop where
  ix : IdOk x
  iy : IdOk y
  cur : readZ M G.cur 8 = shrW x 1
  ne : y ≠ x
  st : readZ M (G.state y) 8 = 1 ∨ readZ M (G.state y) 8 = 2

def tA (l : List Bool) := Sy.run [] s9 coTransferF 3000 0 (Sy.enter coTransferF 2) l
def tC (l : List Bool) := Sy.run [] s9 coTransferF 3000 170 (syAt coTransferF [(4, .k 2)] 3) l
/-- The way of an inline access: main without a binding stack, main with one, a coroutine. -/
def a0 := [false, false, true, false, false, false, false]
def a1 := [false, false, false, false, false, false, false, false]
def a2 := [false, true]
def hd := [false, true, false, true, false, true, false, true, false, true]
def tA0 := seg_lit% tA (hd ++ a0 ++ [false, false])
def tA1 := seg_lit% tA (hd ++ a1 ++ [false, false])
def tA2 := seg_lit% tA (hd ++ a2 ++ [false, false])
def tB := seg_lit% Sy.run [] s9 coTransferF 3000 170 (syAt coTransferF [(4, .k 0)] 3) []
def tC0 := seg_lit% tC (a0 ++ [false] ++ a0)
def tC1 := seg_lit% tC (a1 ++ [false] ++ a1)
def tC2 := seg_lit% tC (a2 ++ [false, true] ++ a2)

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p p' : Gp} {b b' : Bases} {fs : UInt64} {M M' : Nat → UInt8} {va : UInt64} {P : Prog}

theorem l9_ok (H : Fns P) : ∀ q ∈ l9, SumOk E P gc (Lam E gc W G p) q.1 q.2 := by
  have f := fun q h => H q h
  have B : Base P := ⟨H (Co.read64, read64F) (by simp [Co.all]), H (Co.write64, write64F) (by simp [Co.all]), H (gvRefFill, gvRefFillF) (by simp [Co.all]), H (dynbAddr, dynbAddrF) (by simp [Co.all])⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact gsetC_ok (gset_ok (gvCell_ok (H (gvCell, gvCellF) (by simp [Co.all])) (H (htHash, htHashF) (by simp [Co.all]))) B.dyn (H (gvSet, gvSetF) (by simp [Co.all]))) (H (gvSetC, gvSetCF) (by simp [Co.all]))
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ref_kv B.ref B.dyn
  · exact l8_ok H q hq
theorem s9_ok (H : Fns P) : ∀ g S, s9 g = some S → SumOk E P gc (Lam E gc W G p) g S := sumOf_ok (l9_ok H)

theorem dbl {x : UInt64} (h : x.toNat % 2 = 0) : shlW (shrW x 1) 1 = x := by
  have := toNat_lt64 x
  exact u64_eq (by rw [nt_shl1 (by rw [nt_shr1]; omega), nt_shr1]; omega)

/-- Memory at the `save-ctx`: the value in flight, and who switched to `y` last. -/
def leave1 (G : Gc) (p : Gp) (x y v : UInt64) (M : Nat → UInt8) : Nat → UInt8 := writeN (writeN M (p.c2 + 7) v 8) (G.last y) (shrW x 1) 8

/-- The part all three ways begin with. -/
theorem pA {Q : Prop} {va y x : UInt64} (g : GA E gc W G p b M va) (c : CtlOk G M x y) (q : Q) :
    GI E gc W G p b.fs M ∧ GCpu E W b.fs M b.gs ∧ GI E gc W G p b.fs M ∧ Rd E b.fs G.cur 8 ∧ True ∧ True ∧ shrW (readZ M G.cur 8) 62 = 0 ∧
      (!(CC.test (y ||| x) 1).eq) = false ∧ (!(CC.cmp y x).eq) = true ∧ (!(CC.test y 1).eq) = false ∧ (!(CC.cmp y 0).lt) = true ∧
      (!(CC.test (y ||| 128) 1).eq) = false ∧ (CC.cmp y 128).lt = true ∧
      GI E gc W G p b.fs M ∧ Rd E b.fs (G.state y) 8 ∧ y &&& 1 = 0 ∧ shrW y 7 = 0 ∧ shrW (readZ M (G.state y) 8) 62 = 0 ∧
      (!(CC.test (shlW (readZ M (G.state y) 8) 1) 1).eq) = false ∧ (!(CC.cmp (shlW (readZ M (G.state y) 8) 1) 0).eq) = true ∧
      GI E gc W G p b.fs M ∧ Rd E b.fs (G.state y) 8 ∧ y &&& 1 = 0 ∧ shrW y 7 = 0 ∧ shrW (readZ M (G.state y) 8) 62 = 0 ∧
      (!(CC.test (shlW (readZ M (G.state y) 8) 1) 1).eq) = false ∧ (!(CC.cmp (shlW (readZ M (G.state y) 8) 1) 6).eq) = true ∧ Q := by
  obtain ⟨i1, i2⟩ := id0 c.iy
  have hs : shrW (readZ M (G.state y) 8) 62 = 0 ∧ (!(CC.test (shlW (readZ M (G.state y) 8) 1) 1).eq) = false ∧ (!(CC.cmp (shlW (readZ M (G.state y) 8) 1) 0).eq) = true ∧
      (!(CC.cmp (shlW (readZ M (G.state y) 8) 1) 6).eq) = true := by
    rcases c.st with h | h <;> rw [h] <;> decide
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have h2 := c.iy.2
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (128 : UInt64).toNat = 128 := rfl
  exact ⟨g.gi, g.cpu, g.gi, (g.gi.wr g.sw.cur).2, trivial, trivial, by rw [c.cur]; exact lt0 (by decide) (by rw [nt_shr1]; have := c.ix.2; omega),
    even_bne (or_even c.iy.1 c.ix.1), cmp_ne fun h => c.ne (u64_eq h), by rw [test1, c.iy.1]; rfl, by rw [cmp_ge (by omega) (by omega) (by omega)]; rfl,
    even_bne (or_even c.iy.1 rfl), cmp_lt (by omega) (by omega) (by omega),
    g.gi, (g.gi.wr (g.sw.state _ c.iy)).2, i1, i2, s1, s2, s3, g.gi, (g.gi.wr (g.sw.state _ c.iy)).2, i1, i2, s1, s2, s4, q⟩

/-- And end with. -/
theorem zA {va x y v : UInt64} (g : GA E gc W G p b M va) (c : CtlOk G M x y) :
    (!(CC.test (y ||| 16) 1).eq) = false ∧ mulOv (sarW y 1) 16 = false ∧ (!(CC.test (mulW y 16 ||| 21504) 1).eq) = false ∧ addOv (mulW y 16) 21504 = false ∧
      GI E gc W G p b.fs (writeN M (p.c2 + 7) v 8) ∧ In8 W (G.last y) ∧ mulW y 16 + 21504 &&& 1 = 0 ∧ shrW (mulW y 16 + 21504) 48 = 0 ∧ x &&& 1 = 0 ∧ shrW x 62 = 0 ∧
      GI E gc W G p b.fs (writeN (writeN M (p.c2 + 7) v 8) (G.last y) (shrW x 1) 8) ∧ x &&& 1 = 0 ∧ shrW x 7 = 0 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 16) (d := 21504) c.iy.1 c.iy.2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i1, i2⟩ := id0 c.ix
  have g1 := g.gi.put g.gi.v2 v
  exact ⟨l1, l2, l3, l4, g1, g.sw.last _ c.iy, ev0 l5, lt0 (by decide) (by omega), i1, lt0 (by decide) (by have := c.ix.2; omega), g1.put (g.sw.last _ c.iy) _, i1, i2⟩

theorem tA_cs {r : Nat → UInt64} {x : UInt64} (g : GA E gc W G p b M (r 17)) (c : CtlOk G M x (r 0)) :
    ∃ or t, tA or = t ∧ t.1 = 169 ∧ t.2.2.2 ≤ 5208 ∧ (∀ c ∈ t.2.2.1, c.holds (Λv (Lam E gc W G p) b r M) E gc b.fs) ∧
      t.2.1.m.mm (Λv (Lam E gc W G p) b r M) = leave1 G p x (r 0) (r 1) M ∧
      (∃ e, gr t.2.1.r 4 = some e ∧ e.w (Λv (Lam E gc W G p) b r M) = G.save x) ∧ gr t.2.1.r 17 = some (.x 17) ∧ gr t.2.1.r 18 = some (.x 18) ∧
      gr t.2.1.r 19 = some (.k nilWord) ∧ gr t.2.1.sl 0 = some (.x 0) ∧ gr t.2.1.sl 1 = some (.x 1) ∧
      (∃ e, gr t.2.1.sl 2 = some e ∧ e.w (Λv (Lam E gc W G p) b r M) = x) ∧ t.2.1.st = [] := by
  have G0 := g.gi
  have ex : shlW (readZ M (shrW (G.c + 16) 1) 8) 1 = x := by rw [show readZ M (shrW (G.c + 16) 1) 8 = _ from c.cur]; exact dbl c.ix.1
  have e7 : p.cv + 3488 + 7 = p.cv + 3495 := by rw [UInt64.add_assoc]; rfl
  have z := zA (v := r 1) g c
  obtain ⟨v1, v2⟩ := G0.cval (r 1)
  have r4 : (T.shr (T.add (T.x 20) (T.add (T.mul (T.shl (T.ld (T.mem 0) (T.shr (T.add (T.x 20) (T.k 16)) 1) 8) 1) (T.k 128)) (T.k 512))) 1).w (Λv (Lam E gc W G p) b r M) = G.save x := by
    show shrW (G.c + (mulW (shlW (readZ M (shrW (G.c + 16) 1) 8) 1) 128 + 512)) 1 = _
    rw [ex]; rfl
  rcases G0.me with ⟨hs, ⟨_, hb⟩ | ⟨_, ⟨v, v0, hb⟩, h1, h2⟩⟩ | hs
  · refine ⟨hd ++ a0 ++ [false, false], tA0, by kernel_rfl, rfl, by decide, ?_, ?_, ⟨_, rfl, r4⟩, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, ex⟩, rfl⟩
    · seg_prep [tA0, ex, G0.cv.eq, e7, G0.s2.at_.eq, G0.s2.car.eq]
      exact pA g c (pre0 G0 hs hb (hit_ G0 G0.s2 ⟨v1, v2, z⟩))
    · seg_prep [tA0, ex, G0.cv.eq, e7, G0.s2.at_.eq]; rfl
  · refine ⟨hd ++ a1 ++ [false, false], tA1, by kernel_rfl, rfl, by decide, ?_, ?_, ⟨_, rfl, r4⟩, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, ex⟩, rfl⟩
    · seg_prep [tA1, ex, G0.cv.eq, e7, G0.s2.at_.eq, G0.s2.car.eq]
      exact pA g c (pre1 G0 hs v0 hb h2 (hit_ G0 G0.s2 ⟨v1, v2, z⟩))
    · seg_prep [tA1, ex, G0.cv.eq, e7, G0.s2.at_.eq]; rfl
  · refine ⟨hd ++ a2 ++ [false, false], tA2, by kernel_rfl, rfl, by decide, ?_, ?_, ⟨_, rfl, r4⟩, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, ex⟩, rfl⟩
    · seg_prep [tA2, ex]
      exact pA g c (pre2 G0 hs ⟨trivial, G0, hs, z⟩)
    · seg_prep [tA2, ex]; rfl

/-- Memory with `x` marked parked, `sp` its stack pointer. -/
def park1 (G : Gc) (x sp : UInt64) (M : Nat → UInt8) : Nat → UInt8 :=
  writeN (writeN (writeN (writeN (writeN M (shrW (G.scan x + 16) 1) sp 8) (shrW (G.scan x + 32) 1) (G.top x) 8) (shrW (G.scan x + 48) 1) (shrW (G.dlt x) 1) 8)
    (shrW (G.scan x + 64) 1) 0 8) (shrW (G.scan x) 1) 1 8

theorem hlf {x : UInt64} (h : x.toNat < 2 ^ 63) : shrW (shlW x 1) 1 = x := u64_eq (by rw [nt_shr1, nt_shl1 h]; omega)

theorem tB_cs {r : Nat → UInt64} (g : GA E gc W G p b M (r 17)) (hx : IdOk (r 2)) (hs : (readZ M (G.save (r 2)) 8).toNat < 2 ^ 61) :
    (∀ c ∈ tB.2.2.1, c.holds (Λv (Lam E gc W G p) b r M) E gc b.fs) ∧
      tB.2.1.m.mm (Λv (Lam E gc W G p) b r M) = park1 G (r 2) (readZ M (G.save (r 2)) 8) M := by
  obtain ⟨i1, i2⟩ := id0 hx
  have G0 := g.gi
  obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 128) (d := 512) hx.1 hx.2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := G0.ctl
  have a := nt_add (a := G.c) (b := mulW (r 2) 128 + 512) (by omega)
  obtain ⟨s0, s1⟩ := g.sw.scan _ hx
  have w0 : In8 W (G.save (r 2)) := by have := g.sw.save _ hx 0 (by simp); rwa [UInt64.add_zero] at this
  have v := nt_shl1 (a := readZ M (G.save (r 2)) 8) (by omega)
  have t := (G0.top _ hx.1 hx.2).2
  constructor
  · seg_prep [tB]
    exact ⟨G0, i1, i2, (G0.wr w0).2, ev0 (by omega), lt0 (by decide) (by omega), lt0 (n := 62) (by decide) (by have := hs; show (readZ M (G.save (r 2)) 8).toNat < _; omega), G0,
      s1 16 (by simp), s1 32 (by simp), s1 48 (by simp), s1 64 (by simp), s0, i1, i2, ev0 (by show (shlW (readZ M (G.save (r 2)) 8) 1).toNat % 2 = 0; omega),
      lt0 (by decide) (by show (shlW (readZ M (G.save (r 2)) 8) 1).toNat < _; omega)⟩
  · seg_prep [tB]
    rw [show shrW (shlW (readZ M (shrW (G.c + (mulW (r 2) 128 + 512)) 1) 8) 1) 1 = readZ M (G.save (r 2)) 8 from hlf (by show (readZ M (G.save (r 2)) 8).toNat < _; omega),
      hlf (x := G.top (r 2)) (by omega)]
    rfl

theorem tC_cs {r : Nat → UInt64} (g : GA E gc W G p b M (r 17)) (hv : readZ M (p.c2 + 7) 8 ≠ 195932341) :
    ∃ or t, tC or = t ∧ t.1 = 305 ∧ t.2.2.2 ≤ 5208 ∧ (∀ c ∈ t.2.2.1, c.holds (Λv (Lam E gc W G p) b r M) E gc b.fs) ∧
      t.2.1.m.mm (Λv (Lam E gc W G p) b r M) = writeN M (p.c2 + 7) nilWord 8 ∧
      (∃ e, gr t.2.1.r 16 = some e ∧ e.w (Λv (Lam E gc W G p) b r M) = readZ M (p.c2 + 7) 8) ∧ gr t.2.1.r 17 = some (.x 17) ∧ gr t.2.1.r 18 = some (.x 18) ∧
      gr t.2.1.r 19 = some (.k nilWord) ∧ t.2.1.st = [] := by
  have G0 := g.gi
  have e7 : p.cv + 3488 + 7 = p.cv + 3495 := by rw [UInt64.add_assoc]; rfl
  obtain ⟨v1, v2⟩ := G0.cval nilWord
  have vr : Rd E b.fs (p.c2 + 7) 8 := fun i hi => ⟨(v1 i hi).1, (v1 i hi).2.1⟩
  have hv' : (CC.cmp (readZ M (p.c2 + 7) 8) 195932341).eq = false := by rw [CC.cmp_eq]; simp [hv]
  rcases G0.me with ⟨hs, ⟨_, hb⟩ | ⟨_, ⟨v, v0, hb⟩, h1, h2⟩⟩ | hs
  · have e16 : readZ M (readZ M (readZ M 268439456 8 + 3488 + 7) 8 + 7) 8 = readZ M (p.c2 + 7) 8 := by rw [G0.cv.eq, e7, G0.s2.at_.eq]
    refine ⟨a0 ++ [false] ++ a0, tC0, by kernel_rfl, rfl, by decide, ?_, ?_, ⟨_, rfl, e16⟩, rfl, rfl, rfl, rfl⟩
    · seg_prep [tC0, G0.cv.eq, e7, G0.s2.at_.eq, G0.s2.car.eq]
      exact pre0 G0 hs hb (hit_ G0 G0.s2 ⟨vr, hv', pre0 G0 hs hb (hit_ G0 G0.s2 ⟨v1, v2⟩)⟩)
    · seg_prep [tC0, G0.cv.eq, e7, G0.s2.at_.eq]; rfl
  · have e16 : readZ M (readZ M (readZ M 268439456 8 + 3488 + 7) 8 + 7) 8 = readZ M (p.c2 + 7) 8 := by rw [G0.cv.eq, e7, G0.s2.at_.eq]
    refine ⟨a1 ++ [false] ++ a1, tC1, by kernel_rfl, rfl, by decide, ?_, ?_, ⟨_, rfl, e16⟩, rfl, rfl, rfl, rfl⟩
    · seg_prep [tC1, G0.cv.eq, e7, G0.s2.at_.eq, G0.s2.car.eq]
      exact pre1 G0 hs v0 hb h2 (hit_ G0 G0.s2 ⟨vr, hv', pre1 G0 hs v0 hb h2 (hit_ G0 G0.s2 ⟨v1, v2⟩)⟩)
    · seg_prep [tC1, G0.cv.eq, e7, G0.s2.at_.eq]; rfl
  · refine ⟨a2 ++ [false, true] ++ a2, tC2, by kernel_rfl, rfl, by decide, ?_, ?_, ⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · seg_prep [tC2]
      exact pre2 G0 hs ⟨trivial, trivial, G0, hs, vr, by rw [hv']; rfl, pre2 G0 hs ⟨trivial, G0, hs⟩⟩
    · seg_prep [tC2]; rfl
end
end Mvmproof.Co
