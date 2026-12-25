import Mvmproof.Proofs.CollMoved
import Mvmproof.Proofs.CollAllRun

/-!
# What is asked of a collection, of one

`Ex3.moved`: the collection of `CollAllRun.lean` is one as the coroutine theorems count on.  The program knows R11, the first word of the waiting coroutine's stack and the fixed roots;
the other word of that stack only looks like a pointer, and the program does not count it as one.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex (sp)

/-- The thread that collects, and the coroutine that waits. -/
def Yy : _root_.Mvmproof.Lay Bool where
  lo j := if j then 0x7B4655E00000 else 0x7FFC736FB000
  hi j := if j then 0x7B4655E00010 else 0x7FFC736FD000
  fs j := if j then 0x7B4600000000 else 0
  tab x := B ≤ x.toNat ∧ x.toNat < B + code.length
def Hh (y : UInt64) : Prop := G.H y.toNat
/-- What the collector writes elsewhere: its words, the roots, the bitmaps. -/
def chw : List (Nat × Nat) := aw.map (·, 8) ++ dl.map (·, 8) ++ [(G.b, G.len), (G.c, G.len)]
def Chh (y : UInt64) : Prop := ∃ q ∈ chw, q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2
def rr : Roots := ⟨fun i => if i = 11 then some 0x2000001001 else none, fun w => w = 0x2000001019⟩

/-- All that can be reached. -/
def ll : List Nat := [0x2000001001, 0x2000001019, 0x2000001039, 0, 5]
theorem reg_ {i : Nat} {w : UInt64} (h : rr.reg i = some w) : w = 0x2000001001 := by
  have h : (if i = 11 then some 0x2000001001 else none) = some w := h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h nofun
theorem lc {w : UInt64} (h : w.toNat ∈ ll) (q : w &&& 15 = 1) : w = 0x2000001001 := by
  have q := congrArg UInt64.toNat q; rw [low4] at q
  exact UInt64.toNat_inj.mp ((by decide : ∀ n ∈ ll, n % 16 = 1 → n = 0x2000001001) _ h q)
theorem lo_ {w : UInt64} (h : w.toNat ∈ ll) (q : w &&& 15 = 9) : w = 0x2000001019 ∨ w = 0x2000001039 := by
  have q := congrArg UInt64.toNat q; rw [low4] at q
  exact ((by decide : ∀ n ∈ ll, n % 16 = 9 → n = 0x2000001019 ∨ n = 0x2000001039) _ h q).imp UInt64.toNat_inj.mp UInt64.toNat_inj.mp
theorem rt3 {b : UInt64} (h : b ∈ Rts) : b = 0x10000080 ∨ b = 0x10000FA0 ∨ b = 0x10000FB0 := by
  rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · cases h
theorem v1 : (readZ M 0x10000080 8).toNat = 0x2000001039 := by rw [readZ_8]; decide +kernel
theorem v2 : (readZ M 0x10000FA0 8).toNat = 0 := by rw [readZ_8]; decide +kernel
theorem v3 : (readZ M 0x10000FB0 8).toNat = 0 := by rw [readZ_8]; decide +kernel
theorem live {w : UInt64} (h : Live Hh rr M w) : w.toNat ∈ ll := by
  induction h with
  | reg h => rw [reg_ h]; exact .head _
  | stk h => have h : _ = (0x2000001019 : UInt64) := h; rw [h]; exact .tail _ (.head _)
  | root h =>
    rcases rt3 h with e | e | e <;> rw [e]
    · rw [v1]; decide
    · rw [v2]; decide
    · rw [v3]; decide
  | car _ q ih => rw [lc ih q.1]; decide +kernel
  | cdr _ q ih => rw [lc ih q.1]; decide +kernel
  | el _ q b hi ih =>
    rcases lo_ ih q.1 with e | e <;> rw [e] at b hi ⊢
    · rw [show (readZ M (0x2000001019 - 9) 8).toNat / 256 = 2 by decide +kernel] at hi
      exact (by decide +kernel : ∀ i, i < 2 → (readZ M (0x2000001019 + 7 + UInt64.ofNat (8 * i)) 8).toNat ∈ ll) _ hi
    · exact absurd b (by unfold boxed; decide +kernel)
theorem i1 : Isp C.G C.M0 0x2000001001 (0x2000001001 - 1 : UInt64).toNat true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem i2 : Isp C.G C.M0 0x2000001019 (0x2000001019 - 9 : UInt64).toNat false := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem i3 : Isp C.G C.M0 0x2000001039 (0x2000001039 - 9 : UInt64).toNat false := ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inl ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem rs_ {b : UInt64} (h : b ∈ Rts) : b.toNat + 8 ≤ 0x7FFC736FC040 ∧ ∃ q ∈ fixR, b.toNat = q.2 := by
  rcases rt3 h with e | e | e <;> rw [e]
  · exact ⟨by decide, (208, 0x10000080), by decide, rfl⟩
  · exact ⟨by decide, (163, 0x10000FA0), by decide, rfl⟩
  · exact ⟨by decide, (178, 0x10000FB0), by decide, rfl⟩

theorem bef : Bef C Yy Hh Chh rr M where
  h _ := Iff.rfl
  hm _ _ _ := rfl
  reg i w h := by
    rw [reg_ h]; exact ⟨0x7FFC736FC050, root _ (by decide), by decide +kernel⟩
  stk w h := by have h : w = 0x2000001019 := h; rw [h]; exact ⟨0x7B4655E00000, root _ (by decide), by decide +kernel⟩
  rts b hb := ⟨.inl (.inr (.inl (rs_ hb).2)), .inl (rs_ hb).1, (readZ_8 _ _).symm⟩
  ptr w h := by
    have h := live h
    refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [lc h q.1]; exact i1
    · rcases lo_ h q.1 with e | e <;> rw [e]
      · exact i2
      · exact i3
  rest y ho hw hh hc := by
    have no : ∀ q ∈ chw, ¬ (q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2) := fun q h h' => hc ⟨q, h, h'⟩
    have st : ¬ (0x7FFC736FB000 ≤ y.toNat ∧ y.toNat < 0x7FFC736FD000) := fun h => ho (.inr ⟨false, .inl h⟩)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · show Off sp 14 _; have := spn; unfold Off; omega
    · rintro (h | h)
      · exact no (G.b, G.len) (by unfold chw; simp) h
      · exact no (G.c, G.len) (by unfold chw; simp) h
    · intro h; have h : 0x7FFC736FC020 ≤ y.toNat ∧ y.toNat < 0x7FFC736FC028 := h; omega
    · intro c h; exact no (c, 8) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (dL h))))
    · intro i hi h
      unfold Bw at h; rw [wdE i hi] at h
      have : aw.getD i 0 ∈ aw := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact hi)]; exact List.getElem_mem _
      exact no (_, 8) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem this))) h
  big := by decide

theorem moved : Reaches C.code C.base (fun m' => ∃ L, Moved Yy Hh Chh rr M (ansC C L m') 0x206FFFFC00) m :=
  (coll_moved all fin_ cod codS cpx rfl rfl pt stk.heap bef).mono fun _ ⟨L, _, _, _, _, _, _, h⟩ => ⟨L, h⟩
end Mvmproof.Gcp.Ex3
