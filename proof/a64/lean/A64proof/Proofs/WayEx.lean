import A64proof.Proofs.AmidEx
import A64proof.Proofs.WayAll

/-!
# What the way to the flag asks can be had

The threads of `AmidEx.lean`, before: the second one sleeps in a safe region, the first one runs, and calls the collector.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoAm
open DemoSt (s1 readyS1)
attribute [local instance] Gcr.anyLoc

def s0 : Stw.S := (Stw.steps Stw.old 16 (Stw.init 2) ((1, .sleep) :: Stw.go 1 3)).getD (Stw.init 2)
/-- The first thread at the collector's entry. -/
def m2 : A := { mc with pc := UInt64.ofNat (C.A + 4 * 1278) }
def w0 : Ws := ⟨s1.mem, fun i => if i = 0 then m2 else mc, fun _ => 0, fun _ => []⟩
def R0 : Nat → Rl := fun _ => .prog ⟨0, 0, 0⟩
theorem at0 : (s0.th 0).pc = .run ∧ (s0.th 1).pc = .asleep ∧ (∀ j, j < 16 → j ≠ 0 → j ≠ 1 → (s0.th j).pc = .out) ∧ s0.flag = none := by decide +kernel
theorem wd0 : (∀ i, i < 16 → read64 s1.mem (L.ad (.st i)) = UInt64.ofNat (s0.th i).pc.st) ∧ read64 s1.mem (L.ad (.sh 0)) = Tk.fv s0.flag ∧ read64 s1.mem (L.ad (.r0 0)) = UInt64.ofNat (2 * (0 + s0.count)) ∧ read64 s1.mem (L.ad (.mi 1 0)) = 0 := by decide +kernel

/-- All but the first one's stack. -/
def EL : List Lc := (List.range 3).map Lc.fix ++ (List.range 7).map Lc.sh ++ (List.range 2).map Lc.r0 ++ (List.range 16).flatMap (fun j => [.fi j 0, .fi j 1, .fi j 2, .fr j, .st j, .mi j 0, .mi j 1]) ++ ((List.range 16).drop 1).map Lc.sk
def DL : List Lc := (List.range 7).map Lc.sh ++ [.fr 0] ++ ((List.range 16).drop 1).flatMap (fun j => [.fr j, .st j, .mi j 0, .mi j 1, .sk j])
/-- With the words that all who collect use. -/
def DS : List (Nat × Nat) := DL.map L.iv ++ [(0x10000EE0, 0x10000EF0), (0x1000FF00, 0x1000FF30)]
theorem inE {y : Nat} (h : L.wE 0 y) : ∃ r ∈ EL.map L.iv, r.1 ≤ y ∧ y < r.2 := by
  obtain ⟨a, ha, n, h⟩ := h
  refine ⟨_, List.mem_map_of_mem ?_, Wl.has_iv h⟩
  cases a with
  | fix k => exact (by decide : ∀ k, k < 3 → Lc.fix k ∈ EL) k ha
  | fi j k => exact (by decide +kernel : ∀ j, j < 16 → ∀ k, k < 3 → Lc.fi j k ∈ EL) j ha.1 k ha.2
  | sh k => exact (by decide : ∀ k, k < 7 → Lc.sh k ∈ EL) k ha
  | r0 k => exact (by decide : ∀ k, k < 2 → Lc.r0 k ∈ EL) k ha
  | fr j => exact (by decide +kernel : ∀ k, k < 16 → Lc.fr k ∈ EL) j ha
  | st j => exact (by decide +kernel : ∀ k, k < 16 → Lc.st k ∈ EL) j ha
  | mi j k => exact (by decide +kernel : ∀ j, j < 16 → ∀ k, k < 2 → Lc.mi j k ∈ EL) j ha.1 k ha.2
  | sk j => exact (by decide +kernel : ∀ k, k < 16 → k ≠ 0 → Lc.sk k ∈ EL) j ha fun e => n (e ▸ rfl)
theorem inD0 {y : Nat} (h : L.wD 0 y) : ∃ r ∈ DL.map L.iv, r.1 ≤ y ∧ y < r.2 := by
  obtain ⟨j, p, a, hj, n, np, ha, w, h⟩ := h
  refine ⟨_, List.mem_map_of_mem ?_, Wl.has_iv h⟩
  cases a with
  | fix k => exact w.elim
  | fi j k => exact w.elim
  | sh k => exact (by decide : ∀ k, k < 7 → Lc.sh k ∈ DL) k ha
  | r0 k => exact absurd w.1 np
  | fr k => exact (by decide +kernel : ∀ k, k < 16 → Lc.fr k ∈ DL) k ha
  | st k => obtain rfl : k = j := w; exact (by decide +kernel : ∀ k, k < 16 → k ≠ 0 → Lc.st k ∈ DL) k ha n
  | mi k i => obtain rfl : k = j := w; exact (by decide +kernel : ∀ j, j < 16 → j ≠ 0 → ∀ k, k < 2 → Lc.mi j k ∈ DL) k hj n i ha.2
  | sk k => obtain rfl : k = j := w; exact (by decide +kernel : ∀ k, k < 16 → k ≠ 0 → Lc.sk k ∈ DL) k ha n
theorem inS {y : Nat} (h : L.wS 0 y) : ∃ r ∈ DS, r.1 ≤ y ∧ y < r.2 := by
  rcases h with h | h | h
  · obtain ⟨r, a, b⟩ := inD0 h; exact ⟨r, List.mem_append_left _ a, b⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩
/-- None of the handshake's words is one of those. -/
theorem nsh {y : Nat} (h : L.wE 0 y) : ¬ Shd y := fun q => by
  obtain ⟨r, hr, a, b⟩ := inE h
  have := (by decide +kernel : ∀ r ∈ EL.map L.iv, (r.2 ≤ 0x10000EE0 ∨ 0x10000EF0 ≤ r.1) ∧ (r.2 ≤ 0x1000FF00 ∨ 0x1000FF30 ≤ r.1)) r hr
  unfold Shd at q; omega
theorem aps : Aps L (L.wS 0) (L.wE 0) 0 := aps_least fun _ => nsh
theorem off_of {P : Nat → Prop} {l : List (Nat × Nat)} (hP : ∀ {y}, P y → ∃ r ∈ l, r.1 ≤ y ∧ y < r.2) {a : UInt64} (h : farw l a = true) {i : Nat} (hi : i < 8) : ¬ P (a + i.toUInt64).toNat := fun q => by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r, hr, a, b⟩ := hP q
  rw [byt (of_decide_eq_true h1) hi] at a b
  have := of_decide_eq_true (List.all_eq_true.mp h2 r hr); omega

theorem i1 : C.I1 (L.wS 0) (L.wE 0) where
  loc := (stops_of call readyS1 (code := code) (t := 0)).loc
  od i hi _ hj := off_of inS ((by decide +kernel : ∀ i, i < 28 → farw (DS) (C.ea i) = true) i hi) hj
  un i hi _ hj := off_of inE ((by decide +kernel : ∀ i, i < 28 → farw (EL.map L.iv) (C.ea i) = true) i hi) hj
  ap := by unfold Ap; decide +kernel
theorem i2 : @Rcx.I2 ⟨L.wS 0, L.wE 0, True⟩ C := @Rcx.I2.mk ⟨L.wS 0, L.wE 0, True⟩ C (by decide +kernel) (by unfold Ap; decide +kernel)
  (fun i hi _ hj => off_of inS ((by decide +kernel : ∀ i, i < 9 → farw (DS) (C.i2 i) = true) i hi) hj)
  (fun i hi _ hj => off_of inE ((by decide +kernel : ∀ i, i < 2 → farw (EL.map L.iv) (C.i2 i) = true) i hi) hj) fun _ => .inr
theorem now2 : C.Now2 s1.mem := ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- All are in the program or away from it, if the handshake's words say so. -/
theorem all_of {w : Ws} (wd : (∀ i, i < 16 → read64 w.mem (L.ad (.st i)) = UInt64.ofNat (s0.th i).pc.st) ∧ read64 w.mem (L.ad (.sh 0)) = Tk.fv s0.flag ∧ read64 w.mem (L.ad (.r0 0)) = UInt64.ofNat (2 * (0 + s0.count)) ∧ read64 w.mem (L.ad (.mi 1 0)) = 0) : All L 0 s0 w R0 where
  flag := wd.2.1
  cnt _ := wd.2.2.1
  cntB := by decide +kernel
  snapB := by decide +kernel
  is i hi := by
    have q : read64 w.mem (L.ad (.st i)) = _ := wd.1 i hi
    refine ⟨?_, q, fun e => ?_⟩
    · by_cases e : i = 0
      · subst e; exact .inl at0.1
      · by_cases e' : i = 1
        · subst e'; exact .inr (.inl at0.2.1)
        · exact .inr (.inr (by rw [at0.2.2.1 i hi e e']; rfl))
    · by_cases e0 : i = 0
      · subst e0; rw [at0.1] at e; cases e
      · by_cases e' : i = 1
        · subst e'; exact wd.2.2.2
        · rw [at0.2.2.1 i hi e0 e'] at e; cases e
  note i hi g h := by
    unfold R0 Rl.gh at h; dsimp only at h
    split at h
    · cases h
      exact (by decide +kernel : ∀ i, i < 16 → (0 : UInt64) = UInt64.ofNat (2 * (0 + (s0.th i).snap))) i hi
    · cases h
theorem all0 : All L 0 s0 w0 R0 := all_of wd0

/-- **What is asked can be had**: the first thread is in the first piece of its own. -/
theorem way {κ : Nat → Ans} : Solo L 0 (L.wS 0) (L.wE 0) (Und1 (L.wS 0) (L.wE 0) κ L.code L.base (C.Q1 (w0.m 0) (w0.lg 0)) 0) 0 0 s0 w0 R0 :=
  Solo.start all0 (by decide) rfl at0.1 aps rfl rfl (coll.all C rfl rfl rfl).1 i1 i2 rfl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
end DemoAm
end A64proof
