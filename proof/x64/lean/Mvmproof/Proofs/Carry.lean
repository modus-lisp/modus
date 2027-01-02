import Mvmproof.Proofs.Join
import Mvmproof.Proofs.CoCg

/-!
# From one collection to the next

What the collector's proof asks of its own words and of the heap at a call (`Held`) is asked here at the start only: `Cwd.aft`, the words are after a collection as the next one needs them; `Aft.mks` says it of the heap.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Gcp

variable {ι : Type}

/-- The words say where objects are. -/
theorem Cwd.uniq {K : Cs0} {d d' : Dm} {M : Nat → UInt8} (h : Cwd K d M) (h' : Cwd K d' M) (n : K.a0 ≠ K.a1) (l : K.a0 < 2 ^ 64 ∧ K.a1 < 2 ^ 64 ∧ K.lb < 2 ^ 64) : d = d' := by
  have q : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → UInt64.ofNat x = UInt64.ofNat y → x = y := fun {x y} h1 h2 e => by
    have := congrArg UInt64.toNat e; rwa [on h1, on h2] at this
  have lo : d.lo = d'.lo := by
    rcases h.sp with ⟨e, a, -⟩ | ⟨e, a, -⟩ <;> rcases h'.sp with ⟨e', a', -⟩ | ⟨e', a', -⟩
    · rw [e, e']
    · exact absurd (q l.1 l.2.1 (a.symm.trans a')) n
    · exact absurd (q l.1 l.2.1 (a'.symm.trans a)) n
    · rw [e, e']
  have hi : d.hi = d'.hi := by rw [h.hi, h'.hi, lo]
  have la : d.la = d'.la := h.ar.1.trans h'.ar.1.symm
  have lb : d.lb = d'.lb := q (by have := h.ar.2.2.1; omega) (by have := h'.ar.2.2.1; omega) (h.en.symm.trans h'.en)
  cases d; cases d'; simp only [] at lo hi la lb; subst lo hi la lb; rfl

/-- `C` is the collector of `K`'s words, called when objects are where `d` says. -/
structure Fits (K : Cs0) (d : Dm) (C : Rcx) : Prop where
  lo : C.G.lo = d.lo
  hi : C.G.hi = d.hi
  ts : (d.lo = K.a0 ∧ C.G.ts = K.a1) ∨ (d.lo = K.a1 ∧ C.G.ts = K.a0)
  la : C.G.la = K.la
  cb : C.cb = K.cb
  /-- it counts itself -/
  cnt : C.r 0x10000EE0 = 1
  /-- the word that is 0 is a root, and none of the frame's -/
  d88 : C.D 0x10000D88 ∧ C.r 0x10000D88 = 0 ∧ (0x10000D88 + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ 0x10000D88)

/-- **The collector's words are after a collection as they were before it**, the spaces changed over and the arena empty. -/
theorem Cwd.aft {K : Cs0} {d : Dm} {C : Rcx} {Y : Lay ι} {H Ch : UInt64 → Prop} {mk : (Nat → UInt8) → Obj} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Cwd K d M) (f : Fits K d C) (m : Moved Y H mk Ch r M a h1) (A : Aft C Y.O M a)
    (hs : ∀ y, K.St y → Y.O y ∧ (∀ k, ¬ CcW (Y.fs k) y) ∧ ¬ H y ∧ ¬ Ch y) (hw : ∀ a ∈ K.wds, ∀ i : Nat, i < 8 → Y.O (a + i.toUInt64)) : Cwd K C.dm (a.oput M) := by
  have w : ∀ i, i < nW → C.wd i ∈ K.wds → readZ (a.oput M) (C.wd i) 8 = Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) i := fun i hi q => A.wd i hi (hw _ q)
  have w0 := w 0 (nW_i Hosted.no (by decide)) (show (0x10000040 : UInt64) ∈ _ by simp [Cs0.wds])
  have w1 := w 1 (nW_i Hosted.no (by decide)) (show (0x10000048 : UInt64) ∈ _ by simp [Cs0.wds])
  have w6 := w 6 (nW_i Hosted.no (by decide)) (show (0x10000FC8 : UInt64) ∈ _ by simp [Cs0.wds])
  have w7 := w 7 (nW_i Hosted.no (by decide)) (show (0x10000EE0 : UInt64) ∈ _ by simp [Cs0.wds])
  have e11 : C.wd 11 = K.cb + 48136 := by show C.cb + 48136 = _; rw [f.cb]
  have w11 := w 11 (nW_i Hosted.no (by decide)) (by rw [e11]; simp [Cs0.wds])
  have v0 : Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) 0 = UInt64.ofNat C.G.ts := by rw [Vz_h Hosted.no]; rfl
  have v1 : Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) 1 = UInt64.ofNat C.G.lo := by rw [Vz_h Hosted.no]; rfl
  have v6 : Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) 6 = 0 := by rw [Vz_h Hosted.no]; rfl
  have v7 : Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) 7 = C.r 0x10000EE0 - 1 := by rw [Vz_h Hosted.no]; rfl
  have v11 : Vz C (a.reg 12).toNat (fun i => C.r (C.wd i)) 11 = UInt64.ofNat C.G.la := by rw [Vz_h Hosted.no]; rfl
  refine ⟨fun y q => ?_, ?_, ?_, ?_, ?_, fun _ i hi => ?_, w6.trans v6, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs y q
    exact (m.rest y h1 h2 h3 h4).trans (h.st y q)
  · have w0 := w0.trans v0; have w1 := w1.trans v1
    rw [f.lo] at w1
    rcases f.ts with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2] at w0; rw [e1] at w1; exact .inr ⟨e2, w0, w1⟩
    · rw [e2] at w0; rw [e1] at w1; exact .inl ⟨e2, w0, w1⟩
  · show C.G.ts + (C.G.hi - C.G.lo) = C.G.ts + K.n
    rw [f.hi, f.lo, h.hi, Nat.add_sub_cancel_left]
  · have := h.ar; exact ⟨f.la, Nat.le_of_eq f.la.symm, by show C.G.la ≤ _; rw [f.la]; omega, by show 128 ∣ C.G.la - _; rw [f.la, Nat.sub_self]; exact Nat.dvd_zero _⟩
  · rw [← e11]; exact w11.trans v11
  · have e : C.wd (i + 12) = K.sl i := by show C.cb + _ = _; rw [f.cb]; rfl
    rw [← e, w (i + 12) (nW_i Hosted.no (by omega)) (by rw [e]; exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi)))]
    have : i + 12 ≠ 0 ∧ i + 12 ≠ 1 ∧ i + 12 ≠ 2 ∧ i + 12 ≠ 3 ∧ i + 12 ≠ 4 ∧ i + 12 ≠ 5 ∧ i + 12 ≠ 6 ∧ i + 12 ≠ 7 ∧ i + 12 ≠ 8 ∧ i + 12 ≠ 9 ∧ i + 12 ≠ 10 := by omega
    rw [Vz_h Hosted.no]
    unfold Gcp.set Vf
    rw [ite_eq_right this.2.2.2.2.2.2.2.1, ite_eq_right this.2.2.2.2.2.2.2.2.2.1, ite_eq_right this.2.2.2.2.2.2.1, ite_eq_right this.2.2.2.2.2.2.2.2.1, ite_eq_right this.2.2.2.2.2.1, ite_eq_right this.2.2.2.2.1, ite_eq_right this.2.2.2.2.2.2.2.2.2.2,
      ite_eq_left ⟨by omega, by omega⟩]
  · exact (w7.trans v7).trans (by rw [f.cnt]; rfl)
  · exact A.rt 0x10000D88 f.d88.1 f.d88.2.2 (hw _ (by simp [Cs0.wds])) f.d88.2.1
end Mvmproof.Co
