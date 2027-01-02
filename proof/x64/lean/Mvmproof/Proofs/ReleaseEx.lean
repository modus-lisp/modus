import Mvmproof.Proofs.Release
import Mvmproof.Proofs.ParkEx

/-! # What is asked of the release can be had

The bytes of `swD` alone, at 0x100000, run by CPU 1's thread, which has the flag. -/
namespace Mvmproof.Thr.Rl
open Mvmproof
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩

def exC : Rl where
  code := swDB
  base := 0x100000
  A := 0x100000
  fs := 0x20000000
  gs := 0x30000000
  xm := fun _ => ⟨0, 0⟩
  da := 0x50000000
  tok := 4
  cnt := 7
  R0 := UInt64.ofNat
def exX : X where
  rip := 0x100000 + 0xd5
  reg := UInt64.ofNat
  zf := false
  sf := false
  cf := false
  of := false
  mem := write64 (write64 (write64 (fun _ => 0) (exC.w 2) 7) (exC.w 4) 4) (exC.w 5) 0x50000000
  fs := 0x20000000
  gs := 0x30000000
  xmm := fun _ => ⟨0, 0⟩

set_option maxRecDepth 100000 in
theorem swDB_ok : swD.bytes = swDB ∧ swDB.length < 1000 := by decide +kernel
theorem ex_at : RtAt swDB 0x100000 0x100000 swD :=
  ⟨Nat.le_refl _, ⟨[], by rw [swDB_ok.1, Nat.sub_self, List.append_nil]; rfl⟩, swD_ok, by rw [swDB_ok.1]; have := swDB_ok.2; omega, fun u _ h => by have h : 0x100000 + u = 0 := h; omega⟩

/-- The addresses. -/
def exL : List UInt64 := relW.map fun a => a.w exC.v
theorem exL_w (i : Nat) : exC.w i = exL.getD i 0 := by
  show (relW.getD i (.k 0)).w exC.v = _
  unfold exL
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases relW[i]? <;> rfl
theorem exL_n : relW.length = exL.length := (List.length_map ..).symm

theorem ex_ok : exC.Ok := by
  obtain ⟨q1, q2⟩ := Pk.apB_ok (l := exL) (by decide +kernel)
  refine ⟨ex_at, fun i hi => ?_, fun i hi j hj hn => ?_⟩
  · rw [exL_w]; exact q1 i (exL_n ▸ hi)
  · rw [exL_w, exL_w]
    rcases Nat.lt_or_gt_of_ne hn with c | c
    · exact q2 i j c (exL_n ▸ hj)
    · exact (q2 j i c (exL_n ▸ hi)).elim .inr .inl
theorem ex_start : exC.Start exX := by
  have ok := ex_ok
  have r : ∀ {i j : Nat} {M : Nat → UInt8} {x : UInt64}, i < 7 → j < 7 → i ≠ j → read64 (write64 M (exC.w j) x) (exC.w i) = read64 M (exC.w i) := fun hi hj hn =>
    rd_apart (ok.ln _ hj) (ok.ln _ hi) (ok.ap _ hi _ hj hn)
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · show read64 _ (exC.w 2) = _; dsimp only [exX]; rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]; rfl
  · show read64 _ (exC.w 4) = _; dsimp only [exX]; rw [r (by decide) (by decide) (by decide), read64_write64]; rfl
  · show read64 _ (exC.w 5) = _; dsimp only [exX]; rw [read64_write64]; rfl

/-- **So the example is where the model's thread is** when it is to write region 0's block. -/
theorem ex_front : exC.At .front exX := start ex_start
end Mvmproof.Thr.Rl
