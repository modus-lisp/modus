import A64proof.Proofs.ParkExT

/-!
# A whole run in which another thread's cons moves, 4: memory when the first thread has waited for all

`mem_W`: after those steps memory is `W`: 104 words, written in what it was before both went on their way.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a

/-- The words that one of the two has written, or that are not as they were in `Instance20.lean`, and what they say. -/
def WL : List (Nat × Nat) := [
  (0x10000040, 0xA0000000), (0x10000048, 0xA0002000), (0x10000060, 0), (0x10000EE0, 1), (0x10000F10, 0x26001000), (0x10000FC8, 2), (0x10005628, 1), (0x1000FF00, 0), (0x1000FF08, 0), (0x1000FF10, 0),
  (0x1000FF18, 0), (0x1000FF20, 0), (0x1000FF28, 0), (0x10205010, 0), (0x1020FFE8, 0x21001000), (0x21001010, 2), (0x23013080, 0), (0x23013088, 0), (0x230130C0, 0), (0x230130C8, 1), (0x230131E8, 1),
  (0x230131F0, 0x24FFFE10), (0x24FFFE10, 0), (0x24FFFE18, 0), (0x24FFFE20, 0), (0x24FFFE28, 0), (0x24FFFE30, 0x50000001), (0x24FFFE38, 0), (0x24FFFE40, 0), (0x24FFFE48, 0), (0x24FFFE50, 0),
  (0x24FFFE58, 0), (0x24FFFE60, 0), (0x24FFFE68, 0), (0x24FFFE70, 0), (0x24FFFE78, 0), (0x24FFFE80, 0), (0x24FFFE88, 0), (0x24FFFE90, 0), (0x24FFFE98, 0), (0x24FFFEA0, 0), (0x24FFFEA8, 0x26001000),
  (0x24FFFEB0, 0x70000000), (0x24FFFEB8, 0), (0x24FFFEC8, 0), (0x24FFFED0, 0), (0x24FFFED8, 0), (0x24FFFEE0, 0), (0x24FFFEE8, 0), (0x24FFFEF0, 0x60000001), (0x24FFFEF8, 0), (0x24FFFF00, 0x24FFFF20),
  (0x24FFFF08, 0x4000EC), (0x24FFFF10, 0x400400), (0x24FFFF20, 0), (0x24FFFF28, 0x400004), (0x24FFFF70, 0), (0x24FFFF78, 0x400004), (0x24FFFF80, 0), (0x24FFFF88, 0), (0x24FFFF90, 0), (0x24FFFF98, 0),
  (0x24FFFFA0, 0), (0x24FFFFA8, 0), (0x24FFFFB0, 0), (0x24FFFFB8, 0), (0x24FFFFC0, 0), (0x24FFFFC8, 0), (0x24FFFFD0, 0), (0x24FFFFD8, 0), (0x26001030, 0xE0000000), (0x26001038, 0xE0002000),
  (0x4007FED0, 0x23013000), (0x4007FED8, 2), (0x4007FEE0, 1), (0x4007FEE8, 0x10), (0x4007FF10, 0), (0x4007FF18, 0), (0x4007FF20, 0), (0x4007FF28, 0), (0x4007FF30, 0), (0x4007FF38, 0), (0x4007FF40, 0),
  (0x4007FF48, 0), (0x4007FF50, 0), (0x4007FF58, 0), (0x4007FF60, 0), (0x4007FF68, 0), (0x4007FF70, 0), (0x4007FF78, 0), (0x4007FF80, 0), (0x4007FF88, 0), (0x4007FF90, 0), (0x4007FF98, 0),
  (0x4007FFA8, 0), (0x4007FFB0, 0), (0x4007FFB8, 0), (0x4007FFC0, 0), (0x4007FFC8, 0), (0x4007FFD0, 0), (0x4007FFD8, 0), (0x4007FFE0, 0), (0x4007FFE8, 0x400000), (0x4007FFF0, 0x400400)]
/-- **Memory when the first thread has waited for all.** -/
def W : Nat → UInt8 := wrs WL DemoSt.s1.mem

theorem wrs_out {l : List (Nat × Nat)} {M : Nat → UInt8} {y : Nat} (hl : ∀ p ∈ l, p.1 + 8 ≤ 2 ^ 64) (h : ¬ ∃ p ∈ l, p.1 ≤ y ∧ y < p.1 + 8) : wrs l M y = M y := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have o : (UInt64.ofNat p.1).toNat = p.1 := on (by have := hl p List.mem_cons_self; omega)
    show write64 (wrs l M) (UInt64.ofNat p.1) (UInt64.ofNat p.2) y = _
    rw [wr_out (by rw [o]; exact hl p List.mem_cons_self) fun b => h ⟨p, List.mem_cons_self, by unfold Bw at b; omega⟩]
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) fun ⟨q, hq, b⟩ => h ⟨q, List.mem_cons_of_mem _ hq, b⟩
theorem wlL : ∀ p ∈ WL, p.1 + 8 ≤ 2 ^ 64 := by decide
/-- What a step writes is in these. -/
def wok (x : Sx) : Bool :=
  match insAt code 0x400000 x.1.1 with
  | some i => !isSto i || (i.touch x.1.1).all fun p => WL.any fun a => Nat.ble a.1 p.1.toNat && Nat.ble (p.1.toNat + p.2) (a.1 + 8)
  | none => true
theorem wokC : ∀ t, t < 158 → wok (c t) = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- All that the kernel computes of the first one's steps, but for where they are (`aT`); at once, since it goes through them again each time. -/
theorem aAll : ((∀ t, t < 273 → wok (a t) = true) ∧ (WL.all fun p => read64 (a 273).1.1.mem (UInt64.ofNat p.1) == UInt64.ofNat p.2) = true) ∧
    (((a 273).1.1.sp = 0x4007FED0 ∧ (a 273).1.1.tp = 0) ∧ (a 273).1.1.reg 18 = 0x10000000 ∧ (a 273).1.1.reg 17 = 0x10000040) ∧
    mtouch code 0x400000 (a 274).1.1 = [(0x23013088, 8)] ∧ (a 273).1.1.reg 24 = 0x50000010 ∧ (a 273).1.1.reg 25 = 0x50000010 := by decide +kernel
theorem wokA : ∀ t, t < 273 → wok (a t) = true := aAll.1.1
theorem anB : (WL.all fun p => read64 (a 273).1.1.mem (UInt64.ofNat p.1) == UInt64.ofNat p.2) = true := aAll.1.2
theorem anW : (WL.all fun p => read64 W (UInt64.ofNat p.1) == UInt64.ofNat p.2) = true := by decide +kernel
theorem an0 : ∀ p ∈ w1L ++ w0L, ∃ q ∈ WL, q.1 = p.1 := by decide +kernel

/-- A step leaves a byte that it does not write. -/
theorem nxt_fr {x : Sx} {y : Nat} (h : ∀ i, insAt code 0x400000 x.1.1 = some i → isSto i = true → Off (· = y) (i.touch x.1.1)) : (nxt x).1.1.mem y = x.1.1.mem y := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have ex : ∀ i, insAt code 0x400000 m = some i → (exec i m).mem y = m.mem y := fun i hi => by
    by_cases c : isSto i = true
    · have e := exec_lay (g := m.mem) i m (h i hi c)
      rw [A.lay_self] at e
      exact (congrArg (fun m : A => m.mem y) e).trans (lay_in (D := (· = y)) rfl)
    · rw [exec_mem (Bool.eq_false_iff.mpr c)]
  unfold nxt; dsimp only
  cases hi : insAt code 0x400000 m with
  | none => rfl
  | some i => cases i <;> exact ex _ hi
theorem nxt_q (x : Sx) : (nxt x).1.1.q = x.1.1.q := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  unfold nxt; dsimp only
  cases insAt code 0x400000 m with
  | none => rfl
  | some i => cases i <;> exact exec_q _ _
theorem c_q (t : Nat) : (c t).1.1.q = DemoAm.mc.q := by
  induction t with
  | zero => rw [c_0]; rfl
  | succ t ih => rw [c_s, nxt_q]; exact ih
theorem a_q (t : Nat) : (a t).1.1.q = DemoAm.mc.q := by
  induction t with
  | zero => rw [a_0]; rfl
  | succ t ih => rw [a_s, nxt_q]; exact ih
/-- A step that writes in these only leaves the others. -/
theorem wok_fr {x : Sx} (w : wok x = true) {y : Nat} (n : ¬ ∃ p ∈ WL, p.1 ≤ y ∧ y < p.1 + 8) : (nxt x).1.1.mem y = x.1.1.mem y := by
  refine nxt_fr fun i hi hs p hp k hk e => n ?_
  unfold wok at w; rw [hi] at w; dsimp only at w
  rw [hs, Bool.not_true, Bool.false_or] at w
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp w p hp)
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := Nat.le_of_ble_eq_true h1; have h2 := Nat.le_of_ble_eq_true h2
  have l := wlL q hq
  have s := an (a := p.1.toNat) (i := k) (by omega)
  have e : (p.1 + k.toUInt64).toNat = y := e
  rw [UInt64.ofNat_toNat, e] at s
  exact ⟨q, hq, by omega⟩
/-- **Memory then.** -/
theorem mem_W : (a 273).1.1.mem = W := by
  funext y
  by_cases h : ∃ p ∈ WL, p.1 ≤ y ∧ y < p.1 + 8
  · obtain ⟨p, hp, q⟩ := h
    have l := wlL p hp
    have o : (UInt64.ofNat p.1).toNat = p.1 := on (by omega)
    exact word_eq (a := UInt64.ofNat p.1) (by omega) ((eq_of_beq (List.all_eq_true.mp anB p hp)).trans (eq_of_beq (List.all_eq_true.mp anW p hp)).symm) (by unfold Bw; omega)
  have m0 : M0 y = DemoSt.s1.mem y := wrs_out (by decide +kernel) fun ⟨p, hp, q⟩ => h (by obtain ⟨r, hr, e⟩ := an0 p hp; exact ⟨r, hr, by omega⟩)
  have sc : ∀ t, t ≤ 158 → (c t).1.1.mem y = DemoSt.s1.mem y := by
    intro t
    induction t with
    | zero => intro _; rw [c_0]; exact m0
    | succ t ih => intro q; rw [c_s, wok_fr (wokC t (by omega)) h]; exact ih (by omega)
  have sa : ∀ t, t ≤ 273 → (a t).1.1.mem y = DemoSt.s1.mem y := by
    intro t
    induction t with
    | zero => intro _; rw [a_0]; exact sc 158 (by omega)
    | succ t ih => intro q; rw [a_s, wok_fr (wokA t (by omega)) h]; exact ih (by omega)
  rw [sa 273 (by omega)]
  exact (wrs_out wlL h).symm
/-- Each step is one of the machine's. -/
theorem c_own {t : Nat} (h : t ≤ 158) : OwnX κ0 code 0x400000 (c t) (c (t + 1)) := by rw [c_s]; exact nxt_own (cT t h).2
theorem a_own {t : Nat} (h : t ≤ 274) : OwnX κ0 code 0x400000 (a t) (a (t + 1)) := by rw [a_s]; exact nxt_own (aT t h).2
end DemoWt
end A64proof
