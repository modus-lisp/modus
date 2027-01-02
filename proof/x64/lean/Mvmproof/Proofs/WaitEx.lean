import Mvmproof.Proofs.Wait
import Mvmproof.Proofs.TakeEx

/-! # What is asked of the wait for the others can be had

CPU 1's thread has taken the flag and is at 0x50c, by the bytes of `Proofs/TakeEx.lean`; the table has the usual 16 records, or says that it has 5. -/
namespace Mvmproof.Thr.Wt
open Mvmproof
local instance : Gca := ⟨0, false⟩
local instance : Hosted := ⟨rfl⟩

def exC (c : UInt64) : Wt := .of Tk.exC 1 c
/-- The words that are not 0: where the table is, the token, the flag, the number of records. -/
def exM (c : UInt64) : Nat → UInt8 := let C := exC c
  write64 (write64 (write64 (write64 (fun _ => 0) (C.w 0 0) 0x50013000) (C.w 0 1) 4) (C.w 0 9) 4) (C.w 0 7) c
def exX (c : UInt64) : X := { Tk.exX with rip := 0x100000 + 0x50c, mem := exM c }

/-- The addresses. -/
def exL (j : Nat) : List UInt64 := waitW.map fun a => a.w ((exC 0).v j)
theorem exL_w (c : UInt64) (j i : Nat) : (exC c).w j i = (exL j).getD i 0 := by
  have e : ∀ x : Ex, x ∈ waitW ∨ x = .k 0 → x.w ((exC c).v j) = x.w ((exC 0).v j) := fun x h => by
    rcases h with h | rfl
    · simp only [waitW, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rfl
  show (waitW.getD i (.k 0)).w _ = _
  unfold exL
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : waitW[i]? with
  | none => rfl
  | some x => exact e x (.inl (List.mem_of_getElem? h))

theorem ex_ok (c : UInt64) (h : c = 0 ∨ c = 5) : (exC c).Ok := by
  have n16 : (exC c).n ≤ 16 ∧ 1 < (exC c).n := by rcases h with rfl | rfl <;> decide
  have l : ∀ j, j ≤ 16 → Pk.apB (exL j) = true := by decide +kernel
  have n : ∀ j, (exL j).length = waitW.length := fun _ => List.length_map ..
  refine ⟨Tk.ex_at, fun j hj i hi => ?_, fun j hj i hi k hk hn => ?_, by omega, n16.2⟩
  · rw [exL_w]; exact (Pk.apB_ok (l j (Nat.le_trans hj n16.1))).1 i ((n j).symm ▸ hi)
  · have q := (Pk.apB_ok (l j (Nat.le_trans hj n16.1))).2
    rw [exL_w, exL_w]
    rcases Nat.lt_or_gt_of_ne hn with c | c
    · exact q i k c ((n j).symm ▸ hk)
    · exact (q k i c ((n j).symm ▸ hi)).elim .inr .inl
theorem ex_start (c : UInt64) (h : c = 0 ∨ c = 5) : (exC c).Start (exX c) := by
  have ok := ex_ok c h
  have r : ∀ {i j : Nat} {M : Nat → UInt8} {x : UInt64}, i < 13 → j < 13 → i ≠ j → read64 (write64 M ((exC c).w 0 j) x) ((exC c).w 0 i) = read64 M ((exC c).w 0 i) := fun hi hj hn =>
    rd_apart (ok.ln 0 (Nat.zero_le _) _ hj) (ok.ln 0 (Nat.zero_le _) _ hi) (ok.ap 0 (Nat.zero_le _) _ hi _ hj hn)
  refine ⟨rfl, rfl, by show (0x700000C0 : UInt64) = 0x70000100 - 0x40; decide, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only [exX, exM]
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]; show (0x50013000 : UInt64) = 0x50000000 + 0x13000; decide
  · rw [r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide), read64_write64]; show (4 : UInt64) = UInt64.ofNat 2 + 2; decide
  · rw [read64_write64]; rfl
  · rw [r (by decide) (by decide) (by decide), read64_write64]; show (4 : UInt64) = UInt64.ofNat 2 + 2; decide

/-- **So the example is where the model's thread is** when it is to look at the first record. -/
theorem ex_wait (c : UInt64) (h : c = 0 ∨ c = 5) : (exC c).At (.wait 0) (exX c) := start (ex_start c h)
end Mvmproof.Thr.Wt
