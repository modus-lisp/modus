import Mvmproof.Proofs.CollMark
import Mvmproof.CollRuns

/-!
# Where the collector's things are, and a piece of it run

`Geo`: the space being left (`lo` to `hi`), the one being filled (`ts` to `te`), the lock arena (`la` to `lb`), the bitmaps.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

structure Geo extends Bm where
  (lo hi ts te la lb : Nat)
  /-- the thread's GS base; the word at 16 above it is the thread's number -/
  gs : UInt64 := 0
  /-- the objects that can be reached, or more: any set that has those the roots point to and, with an object, those its words point to (`Wf.cl`, `Rcx.Ok.rp`) -/
  P : Nat → Bool → Prop := fun _ _ => True

/-- Bytes objects live in. -/
def Geo.H (G : Geo) (y : Nat) : Prop := (G.lo ≤ y ∧ y < G.hi) ∨ (G.ts ≤ y ∧ y < G.te) ∨ (G.la ≤ y ∧ y < G.lb)
/-- Bytes of the bitmaps. -/
def Bm.In (G : Bm) (y : Nat) : Prop := (G.b ≤ y ∧ y < G.b + G.len) ∨ (G.c ≤ y ∧ y < G.c + G.len)
/-- The collector's own words in low memory. -/
def Low (y : Nat) : Prop := 0x10000000 ≤ y ∧ y < 0x10001000

/-- The word at 0x10000F08 is the region's block; 0 stands for the first one. -/
def rgn (M : Nat → UInt8) : UInt64 := if read64 M 0x10000F08 = 0 then 0x10000040 else read64 M 0x10000F08

/-- The words with the lock arena's bounds: in the thread table, whose address is at 0x10000DA8. -/
def arW (M : Nat → UInt8) : UInt64 := read64 M 0x10000DA8 + 77952

structure Geo.Ok (G : Geo) : Prop where
  bm : G.toBm.Ok
  cov : ∀ y, G.H y → G.pb ≤ y ∧ y < G.pe
  heap : ∀ y, G.H y → ¬ Low y ∧ ¬ G.In y
  nr : ∀ y, G.H y → ¬ G.rg y
  low : ∀ y, G.In y → ¬ Low y
  ft : G.hi ≤ G.ts ∨ G.te ≤ G.lo
  fl : G.hi ≤ G.la ∨ G.lb ≤ G.lo
  tl : G.te ≤ G.la ∨ G.lb ≤ G.ts
  al : 16 ∣ G.lo ∧ 16 ∣ G.hi ∧ 16 ∣ G.ts ∧ 16 ∣ G.te ∧ 16 ∣ G.la ∧ 16 ∣ G.lb ∧ 16 ∣ G.pb
  ne : G.lo ≤ G.hi ∧ G.ts ≤ G.te ∧ G.la ≤ G.lb
  lim : G.lo < 2 ^ 64 ∧ G.hi < 2 ^ 64 ∧ G.la < 2 ^ 64 ∧ G.lb < 2 ^ 64
  gsl : G.gs.toNat + 24 ≤ 2 ^ 64

/-- Memory says so.  The gate, the word at 0x10000FF8, is 0 when each thread's region is the first one; else the thread's number says which, and it is 0. -/
structure Geo.At (G : Geo) (M : Nat → UInt8) : Prop where
  bm : G.toBm.At M
  gate : readZ M 0x10000FF8 4 = 0 ∨ read64 M (G.gs + 16) = 0
  gsw : ∀ i : Nat, i < 8 → ¬ G.H (G.gs + 16 + i.toUInt64).toNat ∧ ¬ G.In (G.gs + 16 + i.toUInt64).toNat
  ts : read64 M (rgn M + 8) = UInt64.ofNat G.ts
  rgn : ∀ i : Nat, i < 8 → ¬ G.H (rgn M + 8 + i.toUInt64).toNat ∧ ¬ G.In (rgn M + 8 + i.toUInt64).toNat
  /-- the lock arena is being emptied (the word at 0x10000FC8 is not 0), or it is as good as empty; if nothing is in it its end is 0 -/
  ar : if read64 M 0x10000FC8 = 0 then G.la = G.lb else (read64 M (arW M) = UInt64.ofNat G.la ∧ read64 M (arW M + 8) = UInt64.ofNat G.lb) ∨ (G.la = G.lb ∧ read64 M (arW M + 8) = 0)
  arw : ∀ i : Nat, i < 16 → ¬ G.H (arW M + i.toUInt64).toNat ∧ ¬ G.In (arW M + i.toUInt64).toNat

/-- The words with the arena's bounds: between them is what is in the arena. -/
theorem Geo.At.arE {G : Geo} {M : Nat → UInt8} (h : G.At M) (c : ¬ read64 M 0x10000FC8 = 0) (l : G.la < 2 ^ 64 ∧ G.lb < 2 ^ 64) :
    ∃ a b : Nat, a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ read64 M (arW M) = UInt64.ofNat a ∧ read64 M (arW M + 8) = UInt64.ofNat b ∧ ((a = G.la ∧ b = G.lb) ∨ (G.la = G.lb ∧ b = 0)) := by
  have := h.ar; rw [ite_eq_right c] at this
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨_, _, l.1, l.2, e1, e2, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨(read64 M (arW M)).toNat, 0, toNat_lt64 _, by decide, UInt64.ofNat_toNat.symm, e2, .inr ⟨e1, rfl⟩⟩

/-- The bytes a piece may push into: none of anything else's. -/
structure Geo.Stk (G : Geo) (M : Nat → UInt8) (sp : UInt64) (cap : Nat) : Prop where
  fit : 8 * cap ≤ sp.toNat
  heap : ∀ y, G.H y → Off sp cap y
  bm : ∀ y, G.In y → Off sp cap y
  low : ∀ y, Low y → Off sp cap y
  rgn : ∀ i : Nat, i < 8 → Off sp cap (Gcp.rgn M + 8 + i.toUInt64).toNat
  arw : ∀ i : Nat, i < 16 → Off sp cap (arW M + i.toUInt64).toNat
  gsw : ∀ i : Nat, i < 8 → Off sp cap (G.gs + 16 + i.toUInt64).toNat
  /-- no other thread has to do with the stack, the objects or the marks; none writes the words that are read -/
  own : ∀ y, ¬ Off sp cap y → Oth.Free y := by exact fun _ _ => ⟨id, id⟩
  hbO : ∀ y, G.H y ∨ G.In y → Oth.Free y := by exact fun _ _ => ⟨id, id⟩
  lowO : ∀ y, Low y → ¬ Oth.D y := by exact fun _ _ => id
  rgnO : ∀ i : Nat, i < 8 → ¬ Oth.D (Gcp.rgn M + 8 + i.toUInt64).toNat := by exact fun _ _ => id
  arwO : ∀ i : Nat, i < 16 → ¬ Oth.D (arW M + i.toUInt64).toNat := by exact fun _ _ => id
  gswO : ∀ i : Nat, i < 8 → ¬ Oth.D (G.gs + 16 + i.toUInt64).toNat := by exact fun _ _ => id

section
variable {G : Geo} {M : Nat → UInt8} {sp : UInt64} {cap : Nat}
theorem Geo.Stk.F (h : G.Stk M sp cap) : Fit sp cap := ⟨h.fit, h.own⟩
theorem Geo.Stk.heapW (h : G.Stk M sp cap) {y : Nat} (q : G.H y) : Ofw sp cap y := ⟨h.heap y q, h.hbO y (.inl q)⟩
theorem Geo.Stk.bmW (h : G.Stk M sp cap) {y : Nat} (q : G.In y) : Ofw sp cap y := ⟨h.bm y q, h.hbO y (.inr q)⟩
theorem Geo.Stk.lowR (h : G.Stk M sp cap) {y : Nat} (q : Low y) : Ofr sp cap y := ⟨h.low y q, h.lowO y q⟩
theorem Geo.Stk.rgnR (h : G.Stk M sp cap) (i : Nat) (q : i < 8) : Ofr sp cap (Gcp.rgn M + 8 + i.toUInt64).toNat := ⟨h.rgn i q, h.rgnO i q⟩
theorem Geo.Stk.arwR (h : G.Stk M sp cap) (i : Nat) (q : i < 16) : Ofr sp cap (arW M + i.toUInt64).toNat := ⟨h.arw i q, h.arwO i q⟩
theorem Geo.Stk.gswR (h : G.Stk M sp cap) (i : Nat) (q : i < 8) : Ofr sp cap (G.gs + 16 + i.toUInt64).toNat := ⟨h.gsw i q, h.gswO i q⟩
end

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} {m : X} {z : Sgt} {pc : Nat}

/-- The words of a piece: its registers, what is on its stack. -/
def Vl.at (A : Nat) (sp : UInt64) (M : Nat → UInt8) (R : Nat → UInt64) (st : List UInt64) (m : X) : Vl where
  x i := if i = 4 then sp else if i < 16 then R i else if i = 40 then UInt64.ofNat A else if i = 41 then m.fs else st.getD (i - 60) 0
  m _ := M
  z := (m.gs, m.xmm, fun p => m.reg (p + 15))

omit [Gca] [Oth] in
theorem init_g {p : Nat} (h : p < 16) : Cs.init.g p = .x p := by
  show (((List.range 16).map Ex.x).getD p _) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

/-- The machine is at offset `pc`. -/
structure Pt (A : Nat) (sp : UInt64) (cap : Nat) (z : Sgt) (pc : Nat) (M : Nat → UInt8) (R : Nat → UInt64) (st : List UInt64) (m : X) : Prop where
  rip : m.rip = A + pc
  stk : Stk sp M cap st m
  reg : ∀ p, p < 16 → p ≠ 4 → m.reg p = R p
  sg : Sgs m = z

theorem at_ok (H : Pt A sp cap z pc M R st m) {n : Nat} (hn : st.length = n) : CxAt (Vl.at A sp M R st m) sp cap (Cs.at n) m := by
  refine ⟨?_, fun p h1 h2 => ?_, rfl, FgOk.none, rfl⟩
  · have e : (Cs.at n).st.map (·.w (Vl.at A sp M R st m)) = st := by
      subst hn
      apply List.ext_getElem (by simp)
      intro i h1 h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, Ex.w_x]
      show (if 60 + i = 4 then _ else if 60 + i < 16 then _ else if 60 + i = 40 then _ else if 60 + i = 41 then _ else st.getD (60 + i - 60) 0) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [e]; exact H.stk
  · rw [H.reg p h1 h2, show (Cs.at n).g p = .x p from init_g h1, Ex.w_x]
    show _ = if p = 4 then _ else if p < 16 then _ else _
    rw [ite_eq_right h2, ite_eq_left h1]

theorem at0_ok (H : Pt A sp cap z pc M R st m) {n : Nat} (hn : st.length = n) (h12 : R 12 = 0) (h14 : R 14 = 0) : CxAt (Vl.at A sp M R st m) sp cap (Cs.at0 n) m := by
  have h := at_ok H hn
  refine ⟨h.stk, fun p h1 h2 => ?_, rfl, FgOk.none, rfl⟩
  by_cases e : p = 12
  · subst e; rw [H.reg 12 h1 h2]; exact h12
  · by_cases e' : p = 14
    · subst e'; rw [H.reg 14 h1 h2]; exact h14
    · rw [h.reg p h1 h2]
      congr 1
      show (Cs.at n).r.getD p _ = (((Cs.at n).r.set 14 _).set 12 _).getD p _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), List.getElem?_set_ne (Ne.symm e')]

theorem goes_run {T : Rt} {stop : List Nat} {pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} {ρ : Vl} (hg : Cs.goes T cap stop pc s0 or = some (pc', s', cs))
    (hT : RtAt code base A T) (hF : Fit sp cap) (h4 : ρ.x 4 = sp) (hA : ρ.x 40 = UInt64.ofNat A) (hm : m.rip = A + pc) (H : CxAt ρ sp cap s0 m)
    (hcs : ∀ c ∈ cs, c.holds ρ sp cap) : Rch code base (fun m' => m'.rip = A + pc' ∧ CxAt ρ sp cap s' m') m := by
  unfold Cs.goes at hg
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp hg
  have tl := from_tail (Tail.start hT.ok) ht
  rw [Nat.zero_add] at tl
  have := run_ok hT hF h4 hA (stop := stop) 4000 pc t s0 or m tl hm H (by rw [e]; exact hcs)
  rwa [e] at this

/-- **A piece of a routine, run.** -/
theorem seg0 {T : Rt} {stop : List Nat} {pc' n : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} (hg : Cs.goes T cap stop pc (Cs.at0 n) or = some (pc', s', cs))
    (hT : RtAt code base A T) (hF : Fit sp cap) (hn : st.length = n) (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt A sp cap z pc M R st m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A sp M R st m) sp cap) :
    Rch code base (Pt A sp cap z pc' (s'.m.mm (Vl.at A sp M R st m)) (fun p => (s'.g p).w (Vl.at A sp M R st m)) (s'.st.map (·.w (Vl.at A sp M R st m)))) m := by
  refine (goes_run hg hT hF rfl rfl H.rip (at0_ok H hn h12 h14) hcs).mono fun m' ⟨h1, h2⟩ => ⟨h1, h2.stk, h2.reg, ?_⟩
  exact h2.fs.trans H.sg

/-- The same, for any registers. -/
theorem seg {T : Rt} {stop : List Nat} {pc' n : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} (hg : Cs.goes T cap stop pc (Cs.at n) or = some (pc', s', cs))
    (hT : RtAt code base A T) (hF : Fit sp cap) (hn : st.length = n) (H : Pt A sp cap z pc M R st m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A sp M R st m) sp cap) :
    Rch code base (Pt A sp cap z pc' (s'.m.mm (Vl.at A sp M R st m)) (fun p => (s'.g p).w (Vl.at A sp M R st m)) (s'.st.map (·.w (Vl.at A sp M R st m)))) m := by
  refine (goes_run hg hT hF rfl rfl H.rip (at_ok H hn) hcs).mono fun m' ⟨h1, h2⟩ => ⟨h1, h2.stk, h2.reg, ?_⟩
  exact h2.fs.trans H.sg
end
end Mvmproof.Gcp
