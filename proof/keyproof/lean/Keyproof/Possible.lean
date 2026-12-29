import Keyproof.Statement
import Keyproof.Block

/-! # The claim is about something: there are such calls, and twins of them with other keys

Proved, without the claim: a CPU at either entry of the released block as `Entry` says, and a twin of it whose VMPCK0 is another. -/

namespace Keyproof

set_option autoImplicit false

/-- Memory with the block in its place, the byte `k` at the first byte of VMPCK0, and zeros elsewhere. -/
def memWith (k : UInt8) : UInt64 → UInt8 := fun a =>
  if blockLo ≤ a ∧ a < blockHi then Block.bytes.getD (a - blockLo).toNat 0 else if a.toNat = keysLo then k else 0

def cpuWith (rip : UInt64) (k : UInt8) : C :=
  ⟨rip, fun r => if r = 4 then 0x8000000 else 0, fun _ => 0, ⟨false, false, false, false, false, false⟩, memWith k, fun _ => true⟩

set_option maxRecDepth 20000 in
theorem block_length : Block.bytes.length = 0x5C0 := by rfl

theorem mem_far (k : UInt8) (a : UInt64) (h : 0x100000 ≤ a.toNat) : memWith k a = 0 := by
  unfold memWith
  have h1 : ¬ (blockLo ≤ a ∧ a < blockHi) := by
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, blockLo, blockHi]; simp; omega
  have h2 : a.toNat ≠ keysLo := by unfold keysLo; omega
  simp [h1, h2]

theorem entry_with (rip : UInt64) (k : UInt8) (h : rip = gcmAt ∨ rip = eraseAt) : Entry Block.bytes (cpuWith rip k) where
  code := by
    intro i hi
    rw [block_length] at hi
    have h1 : (blockLo + UInt64.ofNat i).toNat = 0x21000 + i := by
      simp [blockLo, UInt64.toNat_add]; omega
    have h2 : blockLo ≤ blockLo + UInt64.ofNat i ∧ blockLo + UInt64.ofNat i < blockHi := by
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, h1]; simp [blockLo, blockHi]; omega
    have h3 : (blockLo + UInt64.ofNat i - blockLo).toNat = i := by
      rw [UInt64.toNat_sub_of_le _ _ h2.1, h1]; simp [blockLo]
    show memWith k (blockLo + UInt64.ofNat i) = _
    unfold memWith
    rw [if_pos h2, h3]
  entry := h
  ram := fun _ _ => rfl
  stack := by
    have : ((cpuWith rip k).reg 4).toNat = 0x8000000 := rfl
    rw [this]
    refine ⟨by decide, fun j hj => ?_⟩
    simp only [InRam, secretsPage, codePage, msgPage]
    omega
  back := by
    have : retAddr (cpuWith rip k) = 0 := by
      have : ((cpuWith rip k).reg 4).toNat = 0x8000000 := rfl
      simp only [retAddr, this]
      show UInt64.ofNat (num (memWith k) 0x8000000 8) = 0
      have e : ∀ i < 8, memWith k (UInt64.ofNat (0x8000000 + i)) = 0 := fun i hi => mem_far _ _ (by simp; omega)
      simp only [num, List.range, List.range.loop, List.foldr]
      rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide),
        e 7 (by decide)]
      rfl
    rw [this]; decide

/-- A call of either entry exists, -/
theorem entry_possible : ∃ c, Entry Block.bytes c ∧ c.rip = gcmAt := ⟨_, entry_with gcmAt 0 (.inl rfl), rfl⟩

/-- and two that are twins but for VMPCK0: so claim 1 speaks of pairs that differ in a key. -/
theorem twins_possible : ∃ c1 c2, Entry Block.bytes c1 ∧ Twins c1 c2 ∧ keyOf c1.mem 0 ≠ keyOf c2.mem 0 := by
  refine ⟨cpuWith eraseAt 1, cpuWith eraseAt 2, entry_with _ _ (.inr rfl), ⟨rfl, rfl, rfl, rfl, fun a ha => ?_⟩, ?_⟩
  · simp only [cpuWith, memWith]
    split
    · rfl
    · have : a.toNat ≠ keysLo := fun e => ha (by unfold KeyByte; omega)
      simp [this]
  · intro e
    have := congrArg (fun p => (p.1.extractLsb' 0 8).toNat) e
    revert this
    decide

end Keyproof
