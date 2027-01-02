import Mvmproof.Proofs.CollAmong
import Mvmproof.Proofs.CollSweptEx

/-!
# A collection among other threads, tried

`Ex3.Am.among`: in the memory of `CollAllEx.lean` a thread is stopped; a coroutine's stack is its stack.  Here it goes on in the loop where it waits: it writes its record's state word, its stack below the SP it has published, and the counts of those that wait, and
reads the flag, where the thread table is, and the word of its stack above that SP, which is no pointer, as the way back from `park` is none (`Pk.may`, `parkW`).  Whatever it writes there before each step of the collector, the collector comes to where it gives the flag back, everything has been copied, and the thread's words are as the thread left them.
-/
namespace Mvmproof.Gcp.Ex3.Am
open Mvmproof Mvmproof.Gcp
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex (sp)

theorem f0 : C.Fin0 := fin_.toFin0
theorem e0' : EntR C mc := ent.toEntR

/-- Where others write: the state in the second's record; whether the collector sleeps, how many wait, how many have waited; the SP that the first one published when it waited itself; the second's stack below the SP that it has published. -/
def dw : List (Nat × Nat) := [(0x7B4655C001E8, 8), (0x7B4655C000C0, 48), (0x7B4655C00170, 8), (0x7B4655F20000, 0x1000)]
/-- Where it reads: the flag; where the tables are; the first thread's state; its CPU's number, its region, the count it has noted and the SP it has published; a word of its stack. -/
def rw : List (Nat × Nat) := [(0x10000FC8, 8), (0x10000DA8, 8), (0x10000FF8, 8), (0x7B4655C00050, 8), (0x7B4655C000F8, 8), (0x7B4655C00168, 8), (0x7B4620000010, 8), (0x10000F10, 8), (0x7B4630005010, 8), (0x7B4655C001F0, 8), (0x7B4655F21020, 8)]
def In (l : List (Nat × Nat)) (y : Nat) : Prop := ∃ p ∈ l, p.1 ≤ y ∧ y < p.1 + p.2
instance (l : List (Nat × Nat)) (y : Nat) : Decidable (In l y) := by unfold In; infer_instance
@[reducible] def oth : Oth where
  D := In dw
  R := In rw
  Z a := a = 0x7B4655C001E8
  zD := by rintro a rfl; decide +kernel
attribute [local instance] oth

theorem freeB {y : Nat} (h : ∀ p ∈ dw ++ rw, y < p.1 ∨ p.1 + p.2 ≤ y) : Oth.Free y :=
  ⟨fun ⟨p, hp, q⟩ => by have := h p (List.mem_append_left _ hp); omega, fun ⟨p, hp, q⟩ => by have := h p (List.mem_append_right _ hp); omega⟩
/-- The bytes from `a` to `e`. -/
theorem frees {a e y : Nat} (t : ∀ p ∈ dw ++ rw, e ≤ p.1 ∨ p.1 + p.2 ≤ a) (h1 : a ≤ y) (h2 : y < e) : Oth.Free y := freeB fun p hp => by have := t p hp; omega

/-- What is read and stays: not the state, nor the counts. -/
def kl' : List (Nat × Nat) := (0x7B4655C001F0, 16) :: kl.filter fun p => p.1 != 0x7B4655C001E8 && p.1 != 0x7B4655C000C0
def C' : Rcx := { C with K := In kl' }
theorem kk {a : Nat} (h : C'.K a) : C.K a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  obtain ⟨q, hq, q1, q2⟩ := (by decide +kernel : ∀ p ∈ kl', ∃ q ∈ kl, q.1 ≤ p.1 ∧ p.1 + p.2 ≤ q.1 + q.2) p hp
  exact ⟨q, hq, by omega, by omega⟩
theorem kw {a : UInt64} (h : ∃ p ∈ kl', p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C'.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by decide : ∀ p ∈ kl', p.1 + p.2 < 2 ^ 63) p hp
  intro i hi
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact ⟨p, hp, by rw [e]; omega, by rw [e]; omega⟩

theorem cok : C'.Ok where
  ok := ok
  rp _ _ _ _ _ := trivial
  wf := wf
  fit := (@Rcx.Ok.fit .none C Ex3.cok)
  kp a h := (@Rcx.Ok.kp .none C Ex3.cok) a (kk h)
  own a h := by
    have r1 : rgn M = 0x10000040 := by decide +kernel
    have r2 : arW M = 0x7B4655C00080 := by decide +kernel
    have h : Own G M a := h
    unfold Own at h
    rw [r1, r2] at h
    rcases h with ⟨w, hw, q⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨w, (by decide +kernel : ∀ w ∈ lowOwn, w ∈ kl') w hw, q⟩
    · exact ⟨(0x10000048, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 0x10000048 ≤ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat ∧ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat < 0x10000048 + 8) i hi⟩
    · exact ⟨(0x7B4655C00080, 16), by decide, (by decide +kernel : ∀ i : Nat, i < 16 → 0x7B4655C00080 ≤ ((0x7B4655C00080 : UInt64) + i.toUInt64).toNat ∧ ((0x7B4655C00080 : UInt64) + i.toUInt64).toNat < 0x7B4655C00080 + 16) i hi⟩
    · exact ⟨(16, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 16 ≤ ((0 : UInt64) + 16 + i.toUInt64).toNat ∧ ((0 : UInt64) + 16 + i.toUInt64).toNat < 16 + 8) i hi⟩
  gs := rfl
  rt c h := let r := (@Rcx.Ok.rt .none C Ex3.cok) c h; ⟨r.1, r.2.1, fun i hi => let q := r.2.2 i hi; ⟨q.1, q.2.1, fun k => q.2.2.1 (kk k), q.2.2.2⟩⟩
  xs := (@Rcx.Ok.xs .none C Ex3.cok)
  kO a := fun ⟨p, hp, q⟩ ⟨d, hd, e⟩ => by have := (by decide +kernel : ∀ p ∈ kl', ∀ d ∈ dw, p.1 + p.2 ≤ d.1 ∨ d.1 + d.2 ≤ p.1) p hp d hd; omega
  rO c h i hi := fun ⟨p, hp, q⟩ => by have := (by decide +kernel : ∀ c ∈ dl, ∀ p ∈ dw, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c) c (dL h) p hp; omega
  rR c h x k q i hi := fun ⟨p, hp, q'⟩ => by
    rcases (by decide +kernel : ∀ c ∈ dl, c = 0x7B4655F21020 ∨ ∀ p ∈ rw, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c) c (dL h) with rfl | d
    · have a := congrArg UInt64.toNat q.adr
      rw [show C'.M0 = M from rfl, show read64 M (UInt64.ofNat 0x7B4655F21020) = 0x1fe3dd9 by decide +kernel, on q.lt] at a
      have a : 0x1fe3dd0 = x := a
      have f : (0x2000000400 ≤ x ∧ x < 0x2038000000) ∨ (0x2070000000 ≤ x ∧ x < 0x2070100000) := q.src
      omega
    · have := d p hp; omega
  xO a h := by
    have h : 0x7FFC736FC018 ≤ a ∧ a < 0x7FFC736FC028 := h
    exact frees (a := 0x7FFC736FC018) (e := 0x7FFC736FC028) (by decide) h.1 h.2

theorem stk : G.Stk M sp 15 where
  fit := (@Geo.Stk.fit .none _ _ _ _ Ex3.stk)
  heap := (@Geo.Stk.heap .none _ _ _ _ Ex3.stk)
  bm := (@Geo.Stk.bm .none _ _ _ _ Ex3.stk)
  low := (@Geo.Stk.low .none _ _ _ _ Ex3.stk)
  rgn := (@Geo.Stk.rgn .none _ _ _ _ Ex3.stk)
  arw := (@Geo.Stk.arw .none _ _ _ _ Ex3.stk)
  gsw := (@Geo.Stk.gsw .none _ _ _ _ Ex3.stk)
  own y h := frees (a := 0x7FFC736FBF00) (e := 0x7FFC736FC000) (by decide) (by have := spn; unfold Off at h; omega) (by have := spn; unfold Off at h; omega)
  hbO y h := frees (a := 0x2000000400) (e := 0x2073100000) (by decide) (by rcases h with h | h <;> simp only [Geo.H, Bm.In, Bm.len, G, Ex.G] at h <;> omega)
    (by rcases h with h | h <;> simp only [Geo.H, Bm.In, Bm.len, G, Ex.G] at h <;> omega)
  lowO y h := fun ⟨p, hp, q⟩ => by
    simp only [Low] at h
    have := (by decide : ∀ p ∈ dw, 0x20000000 ≤ p.1) p hp; omega
  rgnO := by show ∀ i : Nat, i < 8 → ¬ In dw (Gcp.rgn M + 8 + i.toUInt64).toNat; decide +kernel
  arwO := by show ∀ i : Nat, i < 16 → ¬ In dw (arW M + i.toUInt64).toNat; decide +kernel
  gswO := by show ∀ i : Nat, i < 8 → ¬ In dw (G.gs + 16 + i.toUInt64).toNat; decide +kernel

theorem aok : C'.AOk bp where
  f1 _ := kw (by decide +kernel)
  f2 _ := kw (by decide +kernel)
  on _ := by decide +kernel
  se _ := kw (by decide +kernel)
  rs := ⟨kw (by decide +kernel), kw (by decide +kernel)⟩
  s0 := by rw [ite_eq_left (by decide +kernel)]; rfl
  w := kw (by decide +kernel)
  mv := kw (by decide +kernel)
  hf _ := ⟨fun _ => kw (by decide +kernel), fun h => absurd (by decide +kernel) h, fun h => absurd h (by decide +kernel)⟩

theorem gok : C'.GOk 0x2070200000 0x2070200030 where
  a8 := (@Rcx.GOk.a8 .none C _ _ Ex3.gok)
  e8 := (@Rcx.GOk.e8 .none C _ _ Ex3.gok)
  hi := (@Rcx.GOk.hi .none C _ _ Ex3.gok)
  cov := (@Rcx.GOk.cov .none C _ _ Ex3.gok)
  hd := (@Rcx.GOk.hd .none C _ _ Ex3.gok)
  cO x h1 h2 := (frees (a := 0x2070200000) (e := 0x2070200030) (by decide) (by have : (0x2070200000 : Nat) ≤ x := h1; exact this) (by have : x < (0x2070200030 : Nat) := h2; exact this)).1

/-- The stopped thread's state may be asked for, whether it is 0. -/
theorem kz : C'.Kz (C'.sl 1 + 104) := by
  rw [show C'.sl 1 + 104 = 0x7B4655C001E8 by decide +kernel]
  refine .inr ⟨rfl, by decide +kernel, fun i hi => ?_⟩
  have e : ((0x7B4655C001E8 : UInt64) + i.toUInt64).toNat = 0x7B4655C001E8 + i := an (a := 0x7B4655C001E8) (i := i) (by omega)
  rw [e]
  have o := out (a := 0x7B4655C001E8 + i) (by omega)
  exact ⟨o.1, o.2, fun q => by have q : 0x7FFC736FC018 ≤ 0x7B4655C001E8 + i ∧ 0x7B4655C001E8 + i < 0x7FFC736FC028 := q; omega, by show Off sp 15 _; have := spn; unfold Off; omega,
    fun c h q => by have := (by decide : ∀ c ∈ dl, c + 8 ≤ 0x7B4655C001E8 ∨ 0x7B4655C001F0 ≤ c) c (dL h); omega⟩

theorem bok : C'.BOk where
  tb := kw (by decide +kernel)
  me := kw (by decide +kernel)
  w := by show ∀ i : Nat, i < 8 → 0x7FFC736FC018 ≤ (bp + 18446744073709551584 + i.toUInt64).toNat ∧ (bp + 18446744073709551584 + i.toUInt64).toNat < 0x7FFC736FC028; decide +kernel
  w64 := by decide +kernel
  n := kw (by decide +kernel)
  n56 := by decide +kernel
  sl i hi := by
    rw [show C'.sN.toNat = 2 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨kz, .inr ⟨kw (by decide +kernel), .inr ⟨⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), fun _ => kw (by decide +kernel), kw (by decide +kernel),
        fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel)⟩,
        by show ∀ j : Nat, j < 8 → 0x7FFC736FC018 ≤ (bp + 18446744073709551576 + j.toUInt64).toNat ∧ (bp + 18446744073709551576 + j.toUInt64).toNat < 0x7FFC736FC028; decide +kernel, by decide +kernel⟩⟩⟩
  c := kw (by decide +kernel)
  c56 := by decide +kernel
  cb := kw (by decide +kernel)
  sc i hi := by
    rw [show (C'.r (C'.tb + 96)).toNat = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi
    exact ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), .inr (.inr (.inr gok))⟩
  ar := kw (by decide +kernel)
  on := .inl (by decide +kernel)

theorem eok : C'.EOk e0 where
  k := kw (by decide +kernel)
  s _ := ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel)⟩
  r _ _ := ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel)⟩
  b _ := kw (by decide +kernel)
  b' _ h := absurd h (by decide +kernel)
  h _ := ⟨fun h => absurd h (by decide +kernel), fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel)⟩

theorem dok : C'.DOk where
  t := kw (by decide +kernel)
  t64 := by decide +kernel
  e _ i hi := by
    rw [show C'.ct = e0 from ct]
    rcases free i hi with rfl | q
    · exact eok
    · have n : ¬ C'.r (e0 + UInt64.ofNat (48 * i)) ≠ 0 := fun h => h q
      exact ⟨kw ⟨(0x7B4655D00000, 3072), by decide, (by decide +kernel : ∀ i, i < 64 → 0x7B4655D00000 ≤ (e0 + UInt64.ofNat (48 * i)).toNat ∧ (e0 + UInt64.ofNat (48 * i)).toNat + 8 ≤ 0x7B4655D00000 + 3072) i hi⟩,
        fun h => absurd h n, fun h => absurd h n, fun h => absurd h n, fun h => absurd h n, fun h => absurd h n⟩

theorem all : C'.All bp := ⟨cok, at_, aok, fun _ => bok, fun _ => dok, kw (by decide +kernel), by decide +kernel, fun _ => ⟨Or.imp_right fun q => ⟨rfl, q⟩, Or.imp_right And.right⟩, fun _ h => h⟩

theorem fin0 : C'.Fin0 where
  k0 a h := by
    have := (by decide +kernel : ∀ a ∈ ar.dropLast, ∃ p ∈ kl', p.1 ≤ a ∧ a + 8 ≤ p.1 + p.2) a.toNat ((show C'.rd0.map UInt64.toNat = ar.dropLast by unfold Rcx.rd0; rw [show C'.tb = _ from tb_]; rfl) ▸ List.mem_map_of_mem h)
    exact ⟨kw this, ((@Rcx.Fin0.k0 _ .none C f0) a h).2⟩
  kw i hi := by
    have := (by decide +kernel : ∀ i, i < 44 → ∃ p ∈ kl', p.1 ≤ aw.getD i 0 ∧ aw.getD i 0 + 8 ≤ p.1 + p.2) i hi
    rw [← wdE i hi] at this
    exact ⟨kw this, ((@Rcx.Fin0.kw _ .none C f0) i hi).2⟩
  ap0 := (@Rcx.Fin0.ap0 _ .none C f0)
  dj := (@Rcx.Fin0.dj _ .none C f0)
  reg := (@Rcx.Fin0.reg _ .none C f0)
  d88 := (@Rcx.Fin0.d88 _ .none C f0)
  n := (@Rcx.Fin0.n _ .none C f0)
  te := (@Rcx.Fin0.te _ .none C f0)
  tm := (@Rcx.Fin0.tm _ .none C f0)
  big := (@Rcx.Fin0.big _ .none C f0)
  al := (@Rcx.Fin0.al _ .none C f0)
  cv := (@Rcx.Fin0.cv _ .none C f0)
  c88 := (@Rcx.Fin0.c88 _ .none C f0)
  arm := (@Rcx.Fin0.arm _ .none C f0)
  tb := (@Rcx.Fin0.tb _ .none C f0)
  fc := (@Rcx.Fin0.fc _ .none C f0)
  lb := (@Rcx.Fin0.lb _ .none C f0)
  fr := (@Rcx.Fin0.fr _ .none C f0)
  wO i hi hw y hy := freeB fun p hp => by
    have := (by decide +kernel : ∀ i, i < 44 → (i < 4 ∨ 10 ≤ i) → ∀ p ∈ dw ++ rw, aw.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ aw.getD i 0) i hi hw p hp
    have hy : Bw (C.wd i) y := hy
    unfold Bw at hy; rw [wdE i hi] at hy; omega

theorem ent0 : EntR C' mc where
  loc := ⟨loc.tp, loc.ap⟩
  em := ⟨(@EntR.em .none C _ e0').fr, (@EntR.em .none _ _ e0').v⟩
  dc := (@EntR.dc .none C _ e0')
  cb := (@EntR.cb .none C _ e0')
  ar := (@EntR.ar .none C _ e0')
  ft := (@EntR.ft .none C _ e0')
  lo := (@EntR.lo .none C _ e0')
  rO i hi hn y hy := fun ⟨p, hp, q⟩ => by
    have := (by decide +kernel : ∀ i, i < 41 → i ≠ 20 → ∀ p ∈ dw, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) i hi hn p hp
    have hy : Bw (C.ea i) y := hy
    unfold Bw at hy; rw [eaE i hi] at hy; omega
  wO i h1 h2 y hy := freeB fun p hp => by
    have := (by decide +kernel : ∀ i, i < 24 → 20 < i → ∀ p ∈ dw ++ rw, al.getD i 0 + 8 ≤ p.1 ∨ p.1 + p.2 ≤ al.getD i 0) i h2 h1 p hp
    have hy : Bw (C.ea i) y := hy
    unfold Bw at hy; rw [eaE i (by omega)] at hy; omega

/-! ## The machine -/

/-- Memory when it has seen that all are stopped: the entry has written those of its words that it writes before. -/
def N (l : List Nat) : Nat → UInt8 := l.foldr (fun i M => write64 M (C'.ea i) (C'.ev mc i)) Mb
theorem fill : ∀ {l : List Nat}, (∀ i ∈ l, i < 24) → Em C' mc.mem (C'.vat mc l) (N l)
  | [], _ => Em.start.eqv fun _ _ => rfl
  | i :: l, h => ((fill fun j hj => h j (List.mem_cons_of_mem _ hj)).wr ent0.loc (h i List.mem_cons_self) rfl (C'.ev mc i)).eqv fun j _ => by
    unfold set Rcx.vat
    by_cases e : j = i
    · subst e; rw [ite_eq_left rfl, ite_eq_left List.mem_cons_self]
    · rw [ite_eq_right e]; simp only [List.mem_cons, e, false_or]
/-- The collector's thread, at 0x5ff of the entry. -/
def ma : X where
  rip := gcA + 1535
  reg p := if p = 4 then sp else if p = 5 then bp else if p = 12 then mc.reg 12 else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := N S20
theorem mpt : Pt gcA C'.sp 15 C'.z 1535 ma.mem ma.reg [] ma where
  rip := rfl
  stk := ⟨fun _ _ => rfl, rfl, trivial, by decide, fun _ _ => rfl⟩
  reg _ _ _ := rfl
  sg := rfl
  kb h := Bool.noConfusion h

/-- **Whatever the stopped thread writes meanwhile, the collection comes to where the flag is given back.** -/
theorem among {g : Nat → UInt8} (hg : Oth.Ok g) :
    Among C'.code C'.base (fun m' => ∃ m1 g, Oth.Ok g ∧ ((∃ L S p M1, Ended C' L S p M1 ∧ p < C'.lim ∧ Tl C' M1 C'.G.Qz (Vy C' p) (Rd C' p) (C'.A - 699) 213 m1) ∧ ∀ y, Oth.D y ∨ Oth.R y → m1.mem y = ma.mem y) ∧ m' = m1.lay g) (ma.lay g) :=
  ((body_ok (R := ma.reg) ent0 all fin0 ⟨cod.lo, cod.a, cod.b, cod.d, cod.e, cod.f, cod.l⟩ ⟨codS.a, codS.b, codS.c, codS.x, codS.d, codS.e⟩ (entT.c rfl) rfl (@Cpx.tab _ .none _ _ _ _ _ _ _ _ cpx) stk (fill (by decide)) rfl rfl mpt).mono
    fun _ ⟨L, S, p, M1, e, h⟩ => ⟨L, S, p, M1, e, h.resolve_right fun q => fits_ ⟨L, p, e.inv.cps, q.1⟩⟩).kept.among g hg

/-- It may, for one: the state PARKED, and all ones elsewhere. -/
theorem ones : Oth.Ok fun y => if 0x7B4655C001E8 ≤ y ∧ y < 0x7B4655C001F0 then (if y = 0x7B4655C001E8 then 1 else 0) else 255 := by
  rintro a rfl; decide +kernel
end Mvmproof.Gcp.Ex3.Am
