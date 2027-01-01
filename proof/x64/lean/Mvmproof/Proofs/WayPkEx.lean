import Mvmproof.Proofs.WayPk
import Mvmproof.Proofs.WayCheckEx

/-!
# A second thread that parks, tried

`Ex19.back` and `Ex19.more`: the threads, the heap and the code of `WayEx.lean`, but the second thread stops the other way.  It runs when the first calls the collector, and it does not go into a safe region: it comes to the collector's entry itself, as one that allocates does when its limit is taken away, at once (`comes`) or at any later time;
it finds the flag taken, notes the count, publishes its SP and its frontier, says PARKED and waits (`WayPk.lean`).  Its registers are on its stack then, and the collector goes through them: they are the words that `CollAllEx.lean` has there.
If it comes before the flag is taken it is through with the entry's code at once; it counts as in its program then, and may come again.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

namespace Ex19
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex3 Mvmproof.Gcp.Ex3.Am Ex18
variable {κ : Nat → Ans}

/-- RSP when it has called the entry: the way back is there. -/
abbrev tp : UInt64 := 0x7B4655F21088
/-- Its registers when it comes. -/
def rg (i : Nat) : UInt64 := [0x2000001039, 8, 4, 0x2000001001, 0x7B4655F21088, 0x7B4655F21100, 0x2000001019, 5, 12, 10, 0, 0x246, 0x2070200030, 6, 0, 0].getD i 0
/-- What it does. -/
def G (hκ : ∀ j M, (κ j).put M = M) : Om κ L := Prk.om (tp := tp) (rg := rg) ok hκ (j := 1) (by decide) (by decide) (by decide)

/-- It is before the entry, at the call. -/
def en : En := ⟨cx kb, a0, E0, 0x7B4620000000, 0x7B4620000000, fun _ => ⟨0, 0⟩, 0x7B4655BED000, 2, 0x7B4655C1A000, 1, rg⟩
def x0 : Cf where
  w := ⟨(Gcp.called m0).mem, fun i => if i = 0 then Gcp.called m0 else { Gcp.called m0 with rip := E0, reg := rg, fs := 0x7B4620000000, gs := 0x7B4620000000, xmm := fun _ => ⟨0, 0⟩ }, fun _ => []⟩
  R _ := .prog
theorem start : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ (s.th 0).pc = .run ∧ s.count = 0 ∧ (s.th 1).pc = .run := by
  obtain ⟨s, e, p0, p1, fl, c⟩ : ∃ s, Ex17.run (Stw.init 2) [] = some s ∧ (s.th 0).pc = .run ∧ (s.th 1).pc = .run ∧ s.flag = none ∧ s.count = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨s, ⟨Ex17.run_reach (.init 2 (by decide) (by decide)) e, ⟨fun _ => by decide +kernel, fun _ => fl⟩, fun _ => by rw [c]; decide +kernel, by rw [c]; decide, fun i hi => ?_, fun h => ?_⟩, p0, c, p1⟩
  · rcases (by have : i < 2 := hi; omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨.inl p0, by rw [p0]; decide +kernel⟩
    · exact ⟨.inl p1, by rw [p1]; decide +kernel⟩
  · have h : (s.th 0).pc = .asleep := h
    rw [p0] at h; cases h
theorem en_ok : en.Ok :=
  have ⟨a, b⟩ := Ex16.apart (n := en.n) (f := en.w) (by decide +kernel)
  ⟨up entT, up parkT_, a, b, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem en_of : en.Of L 1 := by constructor <;> first | rfl | decide +kernel
theorem en_start : en.Start (x0.w.m 1) := by constructor <;> first | rfl | exact fun _ _ => rfl | decide +kernel | exact .inl (by decide +kernel)
/-- **It may come to the entry at once.** -/
theorem comes (hκ : ∀ j M, (κ j).put M = M) : (G hκ).St x0 ⟨x0.w, upt x0.R 1 (.en en)⟩ :=
  .come rfl (by decide +kernel) en_ok en_of en_start rfl fun _ _ _ _ => rfl
theorem inv0 : Prk.Inv L 1 (6 + 0) tp rg x0 := ⟨.inr (by decide +kernel), .inl ⟨rfl, by decide +kernel⟩⟩

/-- **What it has published is what the example has.** -/
theorem pub {M : Nat → UInt8} (P : Prk.Pb L 1 6 tp rg M) : Pub tp M := by
  refine ⟨⟨P.sp, P.fr, P.ct⟩, fun z h1 h2 => ?_⟩
  have h2 : z < 0x7B4655F21088 := h2
  have t : ∀ i, i < 17 → Prk.pv L rg i = read64 (N S20) (Prk.pa tp i) ∧ (Prk.pa tp i).toNat = 0x7B4655F21080 - 8 * i := by decide +kernel
  have i17 : (0x7B4655F21087 - z) / 8 < 17 := by omega
  have ⟨a, b⟩ := t _ i17
  exact by_word ((P.st _ i17).trans a) (by rw [b]; omega) (by unfold Bw; rw [b]; omega)

theorem sec (hκ : ∀ j M, (κ j).put M = M) : Sec (G hκ) tp x0 where
  w _ h := h
  u := rfl
  t := by decide
  hκ := hκ
  start := start
  cn := by decide +kernel
  m0 := rfl
  rest f A e :=
    have ⟨P, b, _⟩ := (Prk.inv_fro ok hκ _ _ (by decide) _ f inv0).rest ok (by decide) (by decide) A e
    ⟨pub P, b⟩

/-- **The collector is called while the second thread runs, which parks, and comes back**: what can be reached has been copied, from the registers of the second too; the first runs, one collection more is counted, and its machine is what the collector leaves, but for what is the second's to write; or the second goes on for ever. -/
theorem back (hκ : ∀ j M, (κ j).put M = M) : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ (s.th 1).pc = .run ∧ Wk κ L (G hκ) (fun y => ∃ s' L1 S p M1 N m5 f, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    Ended C3 L1 S p M1 ∧ Gcp.Ret (hiR C3 f) p M1 N m5 ∧ m5.reg 15 = m0.reg 15 ∧ y.w.m 0 = @X.lay (L.back (G hκ) oth) m5 y.w.mem) x0 := (sec hκ).back
/-- **And a check for 576 MB** is gone through, as in `Ex18.more`. -/
theorem more (hκ : ∀ j M, (κ j).put M = M) : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ Wk κ L (G hκ) (fun y => ∃ s' p, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    C3.lm p < p + 0x24000000 ∧ (y.w.m 0).rip = 0x1F00016 ∧ (y.w.m 0).reg 12 = UInt64.ofNat p ∧ (y.w.m 0).reg 14 = 0x206EFFFC00 ∧ p + 0x24000000 < 0x206EFFFC00) x0 := (sec hκ).more
end Ex19
end Mvmproof.Thr
