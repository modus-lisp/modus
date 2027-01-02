import Mvmproof.Proofs.Safe
import Mvmproof.Proofs.ParkEx

/-! # What is asked of the two safe-region traps can be had

The bytes of either template alone, at 0x100000, run by a thread with a region of its own, and by one whose region is region 0. -/
namespace Mvmproof.Thr.Sf
open Mvmproof
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩

def exC (lv : Bool) (rb : UInt64) : Sf where
  lv := lv
  code := safeT lv
  base := 0x100000
  P := 0x100000
  fs := 0x20000000
  gs := 0x30000000
  xm := fun _ => ⟨0, 0⟩
  da := 0x50000000
  cpu := 2
  rb := rb
  gate := 1
  R0 := fun i => if i = 4 then 0x70000000 else if i = 5 then 0x70000100 else UInt64.ofNat i
/-- The words that say RUNNING or SAFE, where things are, and that there are threads. -/
def exM (lv : Bool) (rb : UInt64) : Nat → UInt8 := let C := exC lv rb
  write64 (write64 (write64 (write64 (write64 (write64 (fun _ => 0) (C.w 2) (if lv then 2 else 3)) (C.w 4) C.da) (C.w 15) C.gate) (C.w 16) C.cpu) (C.w 17) C.rb) (C.w 18) 1
def exX (lv : Bool) (rb : UInt64) : X where
  rip := 0x100000
  reg := (exC lv rb).R0
  zf := false
  sf := false
  cf := false
  of := false
  mem := exM lv rb
  fs := 0x20000000
  gs := 0x30000000
  xmm := fun _ => ⟨0, 0⟩

theorem ex_at (lv : Bool) (rb : UInt64) : RtAt (exC lv rb).code (exC lv rb).base (exC lv rb).P (safeRt lv) :=
  safe_at (rest := []) (Nat.le_refl _) (by rw [List.append_nil]; exact congrArg (List.drop · (safeT lv)) (Nat.sub_self 0x100000)) (by show 0x100000 + 500 < 2 ^ 64; decide) fun u _ h => by have h : 0x100000 + u = 0 := h; omega

/-- The addresses; they are the same in and out. -/
def exL (rb : UInt64) : List UInt64 := (safeW (exC false rb).r0).map fun a => a.w (exC false rb).v
theorem exL_w (lv : Bool) (rb : UInt64) (i : Nat) : (exC lv rb).w i = (exL rb).getD i 0 := by
  show ((safeW (exC false rb).r0).getD i (.k 0)).w (exC false rb).v = _
  unfold exL
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (safeW (exC false rb).r0)[i]? <;> rfl
theorem exL_n (lv : Bool) (rb : UInt64) : (exC lv rb).n = (exL rb).length := (List.length_map ..).symm
def exA : List UInt64 := [0x6FFFFFA0, 0x6FFFFFA8, 0x500131E8, 0x500131F0, 0x10000DA8, 0x6FFFFFB0, 0x6FFFFFB8, 0x6FFFFFC0, 0x6FFFFFC8, 0x6FFFFFD0, 0x6FFFFFD8, 0x6FFFFFE0, 0x6FFFFFE8, 0x6FFFFFF0, 0x6FFFFFF8,
  0x10000FF8, 0x30000010, 0x10000F10, 0x50013050, 0x30005010, 0x10000060, 0x10000FC8, 0x500130C0, 0x500130C8, 0x500130E0, 0x500130E8]
theorem exL_0 : exL 0x40000000 = exA ++ [0x40000030] := by decide +kernel
theorem exL_1 : exL 0x10000040 = exA ++ [0x10000070, 0x10000078] := by decide +kernel

theorem ex_ok (lv : Bool) (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC lv rb).Ok := by
  have q : Pk.apB (exL rb) = true := by
    rcases h with rfl | rfl
    · rw [exL_0]; decide +kernel
    · rw [exL_1]; decide +kernel
  obtain ⟨q1, q2⟩ := Pk.apB_ok q
  refine ⟨ex_at lv rb, fun i hi => ?_, fun i hi j hj hn => ?_, by show (0x50000000 : UInt64) ≠ 0; decide, ?_, by show (1 : UInt64) &&& 0xFFFFFFFF ≠ 0; decide⟩
  · rw [exL_w]; exact q1 i (exL_n lv rb ▸ hi)
  · rw [exL_w, exL_w]
    rcases Nat.lt_or_gt_of_ne hn with c | c
    · exact q2 i j c (exL_n lv rb ▸ hj)
    · exact (q2 j i c (exL_n lv rb ▸ hi)).elim .inr .inl
  · rcases h with rfl | rfl
    · show (0x40000000 : UInt64) ≠ 0; decide
    · show (0x10000040 : UInt64) ≠ 0; decide
theorem ex_start (lv : Bool) (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC lv rb).Start (exX lv rb) := by
  have ok := ex_ok lv rb h
  have r : ∀ {i j : Nat} {M : Nat → UInt8} {x : UInt64}, i < 27 → j < 27 → i ≠ j → read64 (write64 M ((exC lv rb).w j) x) ((exC lv rb).w i) = read64 M ((exC lv rb).w i) := fun hi hj hn =>
    rd_apart (ok.ln _ (n27 _ hj)) (ok.ln _ (n27 _ hi)) (ok.ap _ (n27 _ hi) _ (n27 _ hj) hn)
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, .inl ?_, ?_⟩ <;> dsimp only [exX, exM]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]; rfl
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), read64_write64]
  · rw [read64_write64]; decide

/-- **So the examples are where the model's thread is**, when it is to publish, and when it is to say RUNNING. -/
theorem ex_in (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC false rb).At .sPub (exX false rb) := start (ex_ok false rb h) (ex_start false rb h)
theorem ex_out (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC true rb).At .l3 (exX true rb) := start (ex_ok true rb h) (ex_start true rb h)
end Mvmproof.Thr.Sf
