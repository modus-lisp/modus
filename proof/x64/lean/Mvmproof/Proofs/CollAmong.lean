import Mvmproof.Proofs.CollEntryAll

/-!
# A collection among other threads

`called_swept` (`CollCall.lean`) is about a machine whose memory nobody else writes.  When threads are stopped that is not so: each goes on, in the loop where it waits for the flag, writing its record's state word, the time it gives the kernel, and the counts of
those that wait.

`body_ok`: from where the collector has seen that all are stopped (0x5ff of its entry, where `Wt.next_ok` ends) to where it gives the flag back (0xd5 of `swD`, where `Rl` starts), or to where a heap that is too full ends the process, every instruction is `Tame`:
it does the same whatever others have written in their bytes (`Oth.D`), and writes none of these and none that they read (`Oth.R`).  `body_among`: so it gets there with others writing before each of its steps, and what they wrote is all that is different then.
-/
namespace Mvmproof.Gcp
open Mvmproof

variable [Gca] [Hosted] [Oth] {C : Rcx} {m0 m : X} {R : Nat → UInt64} {s0 : UInt64}

/-- **From where all are stopped to where the flag is given back.** -/
theorem body_ok (E : EntR C m0) (hC : C.All s0) (hf : C.Fin0) (hc : C.Code) (hc' : C.CodeS) (hT : CAt C.code C.base gcA none enT) (hG : gcA + 2017 = C.A - 8250) (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (h : Em C m0.mem (C.vat m0 S20) m.mem) (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1535 m.mem R [] m) :
    Rch C.code C.base (fun m' => ∃ L S p M1, Ended C L S p M1 ∧ C.Rlz M1 p m') m :=
  (E.first hC hf hT hG htab hstk h h5 h12 H).trans fun _ ⟨_, hx, h13, h5, H⟩ => (roots_ok hC hc hx h13 h5 H).trans fun _ ⟨L, S, p, M1, _, he, x1, e13, e10, e5, H1⟩ =>
    (mid_ok Hosted.no hC.ok hf hC.at_ hc' hc.lo he x1 e13 e10 e5 H1).mono fun _ h => ⟨L, S, p, M1, he, h⟩

/-- **The same, with others writing meanwhile.** -/
theorem body_among (E : EntR C m0) (hC : C.All s0) (hf : C.Fin0) (hc : C.Code) (hc' : C.CodeS) (hT : CAt C.code C.base gcA none enT) (hG : gcA + 2017 = C.A - 8250) (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (h : Em C m0.mem (C.vat m0 S20) m.mem) (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1535 m.mem R [] m) {g : Nat → UInt8} (hg : Oth.Ok g) :
    Among C.code C.base (fun m' => ∃ m1 g, Oth.Ok g ∧ ((∃ L S p M1, Ended C L S p M1 ∧ C.Rlz M1 p m1) ∧ ∀ y, Oth.D y ∨ Oth.R y → m1.mem y = m.mem y) ∧ m' = m1.lay g) (m.lay g) :=
  (body_ok E hC hf hc hc' hT hG htab hstk h h5 h12 H).kept.among g hg
end Mvmproof.Gcp
