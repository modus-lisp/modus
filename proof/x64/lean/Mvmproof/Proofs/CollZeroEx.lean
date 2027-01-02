import Mvmproof.Proofs.CollSweptEx
import Mvmproof.Proofs.CollRefillAll

/-!
# A collection from R14 = 0

A poll, or a thread that has collected, puts 0 in R14.  At the next comparison the entry puts the limit back if that lets the program go on (`limit_ok`).  Else it collects, as from any other call.  Nothing else that `Ent` and `Called`
ask depends on R14 (`Ent.zero`, `Called.zero`).  `zero_or`: a thread whose region is region 0 comes to one of the two.
-/
namespace Mvmproof.Gcp
open Mvmproof

/-- The machine with R14 = 0. -/
def zero (m0 : X) : X := { m0 with reg := upd m0.reg 14 0 }

section
variable [Gca] [Hosted]
variable {ι : Type} {C : Rcx} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} {m0 : X} {bp rw_ : UInt64}

theorem zero_reg {p : Nat} (h : p ≠ 14) : (zero m0).reg p = m0.reg p := upd_ne h _

theorem Ent.zero (E : Ent C m0) (h : read64 m0.mem 0x10000078 ≤ m0.reg 12 ∨ ((kin m0 ≠ szR ∧ kin m0 ≠ szK) ∧ Fre C.bp (bck m0 + 18446744073709551602) 8)) : Ent C (zero m0) where
  loc := E.loc
  em := E.em.eqv fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  sp := E.sp
  rsp := E.rsp
  sg := (Sgs.upd (m := m0) (m' := Gcp.zero m0) rfl fun p hp => zero_reg (by omega)).trans E.sg
  rip := E.rip
  r14 := .inr h
  da := E.da
  arm := E.arm
  fl := E.fl
  cnt := E.cnt
  sn := E.sn
  sl := E.sl
  dc := E.dc
  cb := E.cb
  ar := E.ar
  ft := E.ft
  lo := E.lo
  k := E.k

theorem Called.zero (T : Called C Y i H Ch m0) : Called C Y i H Ch (zero m0) := { T with
  np := fun p h => by
    by_cases c : p = 14
    · have z : (Gcp.zero m0).reg p = 0 := by rw [c]; rfl
      rw [z]; exact ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1 (by decide)⟩
    · rw [zero_reg c]; exact T.np p h }

/-- **With R14 = 0 the entry puts the limit back, or it collects**: what is asked at the call for the first (`Taken`), or what `Ent` asks of R14 for the second. -/
theorem zero_or (E : Ent0 m0 bp rw_ 0) (r14 : m0.reg 14 = 0) (f : Fre bp 0x10000078 8) :
    Taken m0 bp rw_ 0 ∨ read64 m0.mem 0x10000078 ≤ m0.reg 12 ∨ ((kin m0 ≠ szR ∧ kin m0 ≠ szK) ∧ Fre bp (bck m0 + 18446744073709551602) 8) := by
  by_cases c : read64 m0.mem 0x10000078 ≤ m0.reg 12
  · exact .inr (.inl c)
  by_cases k : kin m0 = szR ∨ kin m0 = szK
  · exact .inl ⟨E, r14, f, UInt64.not_le.mp c, k⟩
  · exact .inr (.inr ⟨not_or.mp k, E.fre _ (by simp)⟩)
end

namespace Ex3
attribute [local instance] Ex.gca Ex.hosted

/-- **The collection of `swept`, from R14 = 0**: the limit in region 0's block is 0 too, as when the thread left the region after the poll. -/
theorem swept0 : Reaches C.code C.base (fun m' => ∃ a, Yg.Coll false (zero mc) a ∧ m' = (zero mc).swept a m') (called (zero mc)) :=
  (called_swept all fin_ cod codS entT rfl cpx.tab stk (ent.zero (.inl (by decide +kernel))) call.zero
    fun _ _ _ _ _ h hm => ⟨_, ⟨h.fix, h.ptc, h.pto, h.slot, h.inj, h.root, h.rest, h.free, h.al, h.l8, h.room, h.top, h.lo, h.hi⟩, hm.mks⟩).sure fits_
end Ex3
end Mvmproof.Gcp
