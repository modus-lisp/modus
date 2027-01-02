import Mvmproof.Proofs.CoProto

/-!
# The collector's own words

`Cwd`: what is in the words the collector goes by, between two collections, when objects are where `d` says: which of the two spaces is in use, up to where the lock arena goes, that nobody collects.  With it all that no collection writes is as at the
start.  It is `Sys.Cg` of the coroutines (`Cwd.keep`); `Join.lean` has from it what the collector's proof asks for at a call, and that it is so again after it.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- What does not change: the two spaces, each of `n` bytes; the lock arena, that goes up to `lb` at most; the threads' block with the slices; `M`, memory at the start, and which bytes of it stay. -/
structure Cs0 where
  (a0 a1 n la lb : Nat)
  cb : UInt64
  M : Nat → UInt8
  St : UInt64 → Prop

/-- The other threads' slices: two words of each of 16. -/
def Cs0.sl (K : Cs0) (i : Nat) : UInt64 := K.cb + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))
/-- The words that change: the start of the space in use, that of the other, the word that stops the threads, the count of collectors, a root that is 0, where the arena's objects end, the slices. -/
def Cs0.wds (K : Cs0) : List UInt64 := [0x10000040, 0x10000048, 0x10000FC8, 0x10000EE0, 0x10000D88, K.cb + 48136] ++ (List.range 32).map K.sl

/-- **The collector's words between two collections.** -/
structure Cwd (K : Cs0) (d : Gcp.Dm) (M : Nat → UInt8) : Prop where
  st : ∀ y, K.St y → M y.toNat = K.M y.toNat
  sp : (d.lo = K.a0 ∧ readZ M 0x10000040 8 = UInt64.ofNat K.a0 ∧ readZ M 0x10000048 8 = UInt64.ofNat K.a1) ∨ (d.lo = K.a1 ∧ readZ M 0x10000040 8 = UInt64.ofNat K.a1 ∧ readZ M 0x10000048 8 = UInt64.ofNat K.a0)
  hi : d.hi = d.lo + K.n
  ar : d.la = K.la ∧ K.la ≤ d.lb ∧ d.lb ≤ K.lb ∧ 128 ∣ d.lb - K.la
  en : readZ M (K.cb + 48136) 8 = UInt64.ofNat d.lb
  /-- nothing in the arena: no slice is in use -/
  sl : d.lb = K.la → ∀ i, i < 32 → readZ M (K.sl i) 8 = 0
  fl : readZ M 0x10000FC8 8 = 0
  cnt : readZ M 0x10000EE0 8 = 0
  d88 : readZ M 0x10000D88 8 = 0

/-- They stay so if none of these bytes is written. -/
theorem Cwd.keep {K : Cs0} {d : Gcp.Dm} {M M' : Nat → UInt8} (h : Cwd K d M) (h1 : ∀ y, K.St y → M' y.toNat = M y.toNat) (h2 : ∀ a ∈ K.wds, ∀ i : Nat, i < 8 → M' (a + i.toUInt64).toNat = M (a + i.toUInt64).toNat) : Cwd K d M' := by
  have r : ∀ a ∈ K.wds, readZ M' a 8 = readZ M a 8 := fun a ha => readZ_congr fun i hi => h2 a ha i hi
  have r0 := r 0x10000040 (by simp [Cs0.wds]); have r1 := r 0x10000048 (by simp [Cs0.wds])
  exact ⟨fun y q => (h1 y q).trans (h.st y q), by rw [r0, r1]; exact h.sp, h.hi, h.ar, (r _ (by simp [Cs0.wds])).trans h.en,
    fun e i hi => (r _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi)))).trans (h.sl e i hi), (r _ (by simp [Cs0.wds])).trans h.fl, (r _ (by simp [Cs0.wds])).trans h.cnt, (r _ (by simp [Cs0.wds])).trans h.d88⟩

/-- Objects are in one of the spaces, or in the arena. -/
theorem Cwd.in_ {K : Cs0} {d : Gcp.Dm} {M : Nat → UInt8} (h : Cwd K d M) {y : Nat} (q : d.In y) : (K.a0 ≤ y ∧ y < K.a0 + K.n) ∨ (K.a1 ≤ y ∧ y < K.a1 + K.n) ∨ (K.la ≤ y ∧ y < K.lb) := by
  have := h.hi; have := h.ar
  unfold Gcp.Dm.In at q
  rcases h.sp with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
end Mvmproof.Co
