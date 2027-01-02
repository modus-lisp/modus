import Mvmproof.Proofs.Park

/-! # What is asked of a call of `park` can be had

The bytes of `park` alone, at 0x100000, called by a thread with a region of its own, and by one whose region is region 0. -/
namespace Mvmproof.Thr.Pk
open Mvmproof
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩

def exC (rb : UInt64) : Pk where
  code := parkB
  base := 0x100000
  P := 0x100000
  fs := 0x20000000
  gs := 0x30000000
  xm := fun _ => ⟨0, 0⟩
  da := 0x50000000
  cpu := 2
  rb := rb
  gate := 1
  R0 := fun i => if i = 4 then 0x70000000 else if i = 9 then 0x60000000 else UInt64.ofNat i
/-- The words that say RUNNING and where things are. -/
def exM (rb : UInt64) : Nat → UInt8 := let C := exC rb
  write64 (write64 (write64 (write64 (write64 (fun _ => 0) (C.w 2) 3) (C.w 4) C.da) (C.w 10) C.gate) (C.w 11) C.cpu) (C.w 12) C.rb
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

theorem ex_at (rb : UInt64) : RtAt (exC rb).code (exC rb).base (exC rb).P parkT :=
  park_at (rest := []) (Nat.le_refl _) (by rw [List.append_nil]; exact congrArg (List.drop · parkB) (Nat.sub_self 0x100000)) (by show 0x100000 + 378 < 2 ^ 64; decide) fun u _ h => by have h : 0x100000 + u = 0 := h; omega

/-- The addresses. -/
def exL (rb : UInt64) : List UInt64 := (parkW (exC rb).r0).map fun a => a.w (exC rb).v
theorem exL_w (rb : UInt64) (i : Nat) : (exC rb).w i = (exL rb).getD i 0 := by
  show ((parkW (exC rb).r0).getD i (.k 0)).w (exC rb).v = _
  unfold exL
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (parkW (exC rb).r0)[i]? <;> rfl
theorem exL_n (rb : UInt64) : (exC rb).n = (exL rb).length := (List.length_map ..).symm
def exA : List UInt64 := [0x6FFFFFD0, 0x6FFFFFD8, 0x60000068, 0x60000070, 0x10000DA8, 0x6FFFFFE0, 0x6FFFFFE8, 0x6FFFFFF0, 0x6FFFFFF8, 0x70000000, 0x10000FF8, 0x30000010, 0x10000F10, 0x10000FC8, 0x500130C0, 0x500130C8, 0x500130E0, 0x500130E8]
theorem exL_0 : exL 0x40000000 = exA ++ [0x40000030] := by decide +kernel
theorem exL_1 : exL 0x10000040 = exA := by decide +kernel
/-- Numbers eight apart. -/
def apB : List UInt64 → Bool
  | [] => true
  | a :: l => decide (a.toNat + 8 ≤ 2 ^ 64) && l.all (fun b => decide (Ap a b)) && apB l
theorem apB_ok : ∀ {l : List UInt64}, apB l = true → (∀ i, i < l.length → (l.getD i 0).toNat + 8 ≤ 2 ^ 64) ∧ ∀ i j, i < j → j < l.length → Ap (l.getD i 0) (l.getD j 0)
  | [], _ => ⟨nofun, nofun⟩
  | a :: l, h => by
    unfold apB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨k1, k2⟩ := apB_ok h3
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · cases i with
      | zero => exact h1
      | succ i => exact k1 i (Nat.lt_of_succ_lt_succ hi)
    · cases j with
      | zero => omega
      | succ j =>
        have hj := Nat.lt_of_succ_lt_succ hj
        cases i with
        | zero =>
          have := List.all_eq_true.mp h2 (l.getD j 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj)
          exact of_decide_eq_true this
        | succ i => exact k2 i j (Nat.lt_of_succ_lt_succ hij) hj

theorem ex_ok (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC rb).Ok := by
  have q : apB (exL rb) = true := by
    rcases h with rfl | rfl
    · rw [exL_0]; decide +kernel
    · rw [exL_1]; decide +kernel
  obtain ⟨q1, q2⟩ := apB_ok q
  refine ⟨ex_at rb, fun i hi => ?_, fun i hi j hj hn => ?_, ?_, by show (1 : UInt64) &&& 0xFFFFFFFF ≠ 0; decide⟩
  · rw [exL_w]; exact q1 i (exL_n rb ▸ hi)
  · rw [exL_w, exL_w]
    rcases Nat.lt_or_gt_of_ne hn with c | c
    · exact q2 i j c (exL_n rb ▸ hj)
    · exact (q2 j i c (exL_n rb ▸ hi)).elim .inr .inl
  · rcases h with rfl | rfl <;> (show (_ : UInt64) ≠ 0; decide)
theorem ex_start (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC rb).Start (exX rb) := by
  have ok := ex_ok rb h
  have n18 : ∀ i, i < 18 → i < (exC rb).n := fun i hi => by
    rw [exL_n]; rcases h with rfl | rfl
    · rw [exL_0]; exact Nat.lt_of_lt_of_le hi (by decide)
    · rw [exL_1]; exact hi
  have r : ∀ {i j : Nat} {M : Nat → UInt8} {x : UInt64}, i < 18 → j < 18 → i ≠ j → read64 (write64 M ((exC rb).w j) x) ((exC rb).w i) = read64 M ((exC rb).w i) := fun hi hj hn =>
    rd_apart (ok.ln _ (n18 _ hj)) (ok.ln _ (n18 _ hi)) (ok.ap _ (n18 _ hi) _ (n18 _ hj) hn)
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, .inl ?_⟩ <;> show read64 (exM rb) _ = _ <;> unfold exM <;> dsimp only
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]
  · rw [r (by decide) (by decide) (by decide), read64_write64]
  · rw [read64_write64]

/-- **So the examples are where the model's thread is** when it is to publish. -/
theorem ex_at_pub (b : Bool) (rb : UInt64) (h : rb = 0x40000000 ∨ rb = 0x10000040) : (exC rb).At b (.pPub b) (exX rb) := start (ex_ok rb h) (ex_start rb h) b
end Mvmproof.Thr.Pk
