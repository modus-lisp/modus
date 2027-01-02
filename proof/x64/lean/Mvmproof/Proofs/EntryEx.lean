import Mvmproof.Proofs.Entry
import Mvmproof.Proofs.TakeEx

/-! # What is asked of the entry can be had

The bytes of `Proofs/TakeEx.lean`, come to by a thread with a region of its own, and by one whose region is region 0. -/
namespace Mvmproof.Thr.En
open Mvmproof
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩

def exC (rb : UInt64) : En where
  code := Tk.exB
  base := 0x100000
  A := 0x100000
  fs := 0x20000000
  gs := 0x30000000
  xm := fun _ => ⟨0, 0⟩
  da := 0x50000000
  cpu := 2
  rb := rb
  gate := 1
  R0 := fun i => if i = 4 then 0x70000100 else UInt64.ofNat i
/-- The words that say RUNNING, where things are, and that there are threads. -/
def exM (rb : UInt64) : Nat → UInt8 := let C := exC rb
  write64 (write64 (write64 (write64 (write64 (write64 (fun _ => 0) (C.w 19) 3) (C.w 21) C.da) (C.w 22) C.gate) (C.w 23) C.cpu) (C.w 24) C.rb) (C.w 25) 1
def exX (rb : UInt64) : X where
  rip := 0x100000
  reg := (exC rb).R0
  zf := false
  sf := false
  cf := false
  of := false
  mem := exM rb
  fs := 0x20000000
  gs := 0x30000000
  xmm := fun _ => ⟨0, 0⟩

/-- The addresses. -/
def exL (rb : UInt64) : List UInt64 := (entW (exC rb).r0).map fun a => a.w (exC rb).v
theorem exL_w (rb : UInt64) (i : Nat) : (exC rb).w i = (exL rb).getD i 0 := by
  show ((entW (exC rb).r0).getD i (.k 0)).w (exC rb).v = _
  unfold exL
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (entW (exC rb).r0)[i]? <;> rfl
theorem exL_n (rb : UInt64) : (exC rb).n = (exL rb).length := (List.length_map ..).symm

theorem ex_ok (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC rb).Ok := by
  have q : Pk.apB (exL rb) = true := by rcases h with rfl | rfl <;> decide +kernel
  obtain ⟨q1, q2⟩ := Pk.apB_ok q
  refine ⟨Tk.ex_at, Tk.ex_park, fun i hi => ?_, fun i hi j hj hn => ?_, by show (0x50000000 : UInt64) ≠ 0; decide, ?_, by show (1 : UInt64) &&& 0xFFFFFFFF ≠ 0; decide⟩
  · rw [exL_w]; exact q1 i (exL_n rb ▸ hi)
  · rw [exL_w, exL_w]
    rcases Nat.lt_or_gt_of_ne hn with c | c
    · exact q2 i j c (exL_n rb ▸ hj)
    · exact (q2 j i c (exL_n rb ▸ hi)).elim .inr .inl
  · rcases h with rfl | rfl
    · show (0x40000000 : UInt64) ≠ 0; decide
    · show (0x10000040 : UInt64) ≠ 0; decide
theorem ex_start (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC rb).Start (exX rb) := by
  have ok := ex_ok rb h
  have r : ∀ {i j : Nat} {M : Nat → UInt8} {x : UInt64}, i < 34 → j < 34 → i ≠ j → read64 (write64 M ((exC rb).w j) x) ((exC rb).w i) = read64 M ((exC rb).w i) := fun hi hj hn =>
    rd_apart (ok.ln _ (n34 _ hj)) (ok.ln _ (n34 _ hi)) (ok.ap _ (n34 _ hi) _ (n34 _ hj) hn)
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, .inl ?_, ?_⟩ <;> dsimp only [exX, exM]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), read64_write64]
  · rw [read64_write64]; decide

/-- **So the examples are where the model's thread is** when it runs. -/
theorem ex_run (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC rb).At .run (exX rb) := start (ex_start rb h)
end Mvmproof.Thr.En
