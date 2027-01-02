import Mvmproof.Proofs.Take
import Mvmproof.Proofs.ParkEx

/-! # What is asked of the taking of the flag can be had

The bytes of the collector's entry at 0x100000 and those of `park` 9889 further on, run by CPU 1's thread. -/
namespace Mvmproof.Thr.Tk
open Mvmproof
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩

def exB : List UInt8 := enB ++ (List.replicate (9889 - enB.length) 0xCC ++ parkB)
def exC : Tk where
  code := exB
  base := 0x100000
  A := 0x100000
  fs := 0x20000000
  gs := 0x30000000
  xm := fun _ => ⟨0, 0⟩
  da := 0x50000000
  cpu := 2
  gate := 1
  R0 := fun i => if i = 0 then 0x50013000 else if i = 4 then 0x700000C0 else if i = 5 then 0x70000100 else UInt64.ofNat i
/-- The words that say RUNNING, where things are, and that the flag has not been taken: all but the last are not 0. -/
def exM : Nat → UInt8 := let C := exC
  write64 (write64 (write64 (write64 (write64 (write64 (fun _ => 0) (C.w 2) 0) (C.w 4) 3) (C.w 6) C.da) (C.w 14) C.gate) (C.w 15) C.cpu) (C.w 16) 0x10000040
def exX : X where
  rip := 0x100000 + 0x4b6
  reg := exC.R0
  zf := false
  sf := false
  cf := false
  of := false
  mem := exM
  fs := 0x20000000
  gs := 0x30000000
  xmm := fun _ => ⟨0, 0⟩

set_option maxRecDepth 100000 in
theorem enB_ok : enT.bytes = enB ∧ enB.length < 9889 := by decide +kernel
theorem ex_at : RtAt exB 0x100000 0x100000 enT :=
  ⟨Nat.le_refl _, ⟨_, by rw [enB_ok.1, Nat.sub_self]; rfl⟩, enT_ok, by rw [enB_ok.1]; have := enB_ok.2; omega, fun u _ h => by have h : 0x100000 + u = 0 := h; omega⟩
theorem ex_park : RtAt exB 0x100000 (0x100000 + 9889) parkT :=
  park_at (rest := []) (Nat.le_add_right ..) (by
    have l := enB_ok.2
    rw [List.append_nil, Nat.add_sub_cancel_left, exB, ← List.append_assoc, List.drop_left' (by rw [List.length_append, List.length_replicate]; omega)]) (by decide) fun u _ h => by have h : 0x100000 + 9889 + u = 0 := h; omega

/-- The addresses. -/
def exL : List UInt64 := takeW.map fun a => a.w exC.v
theorem exL_w (i : Nat) : exC.w i = exL.getD i 0 := by
  show (takeW.getD i (.k 0)).w exC.v = _
  unfold exL
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases takeW[i]? <;> rfl
theorem exL_n : takeW.length = exL.length := (List.length_map ..).symm

theorem ex_ok : exC.Ok := by
  obtain ⟨q1, q2⟩ := Pk.apB_ok (l := exL) (by decide +kernel)
  refine ⟨ex_at, ex_park, fun i hi => ?_, fun i hi j hj hn => ?_, by show (1 : UInt64) &&& 0xFFFFFFFF ≠ 0; decide, by show (2 : UInt64) + 2 ≠ 0; decide⟩
  · rw [exL_w]; exact q1 i (exL_n ▸ hi)
  · rw [exL_w, exL_w]
    rcases Nat.lt_or_gt_of_ne hn with c | c
    · exact q2 i j c (exL_n ▸ hj)
    · exact (q2 j i c (exL_n ▸ hi)).elim .inr .inl
theorem ex_start : exC.Start exX := by
  have ok := ex_ok
  have n22 : takeW.length = 22 := rfl
  have r : ∀ {i j : Nat} {M : Nat → UInt8} {x : UInt64}, i < 22 → j < 22 → i ≠ j → read64 (write64 M (exC.w j) x) (exC.w i) = read64 M (exC.w i) := fun hi hj hn =>
    rd_apart (ok.ln _ (n22 ▸ hj)) (ok.ln _ (n22 ▸ hi)) (ok.ap _ (n22 ▸ hi) _ (n22 ▸ hj) hn)
  refine ⟨rfl, rfl, by decide, by decide, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, .inl ?_⟩ <;> dsimp only [exX, exM]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), read64_write64]
  · rw [read64_write64]

/-- **So the example is where the model's thread is** when it is to take the flag. -/
theorem ex_cas : exC.At .cas exX := start ex_start
end Mvmproof.Thr.Tk
