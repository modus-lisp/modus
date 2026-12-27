import Mvmproof.Guard
import Mvmproof.Proofs.Card
import Mvmproof.Proofs.Vec

/-!
# Templates with the collector on: the setting

With the collector on, allocations also set bitmap bits and stores of words also mark a card.
Those writes go to the collector's own tables, which the MVM program never sees.  `C` is the
set of the tables' bytes, any set that contains the bytes the marks touch.  `Far C m x`: `x` is
neither in the tables nor in the 40 bytes below RSP.  `Coll C m` says where the tables are not:
not below RSP, and clear of the spill slots and of the seven words the marks and the guard read.
`MemRepC` is `MemRep` outside the tables.
-/
namespace Mvmproof
variable [Gca]

def cfgWords : List UInt64 := [pageBaseA, bitmapA, kindDeltaA, cardsA, areaA, ncardsA, livesA]

def Far (C : UInt64 → Prop) (m : X) (x : UInt64) : Prop := 40 ≤ (x - (m.reg 4 - 40)).toNat ∧ ¬ C x

structure Coll (C : UInt64 → Prop) (m : X) : Prop where
  cfg : ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → Far C m (a + i.toUInt64)
  slot : ∀ v, spilled v = true → ∀ i : Nat, i < 8 → Far C m (vslot m v + i.toUInt64)
  cfgSlot : ∀ a ∈ cfgWords, ∀ v, spilled v = true → Dj (vslot m v) a
  deep : ∀ x, C x → 40 ≤ (x - (m.reg 4 - 40)).toNat

/-- A byte an op may write: not in the tables, the scratch, or the words describing the tables. -/
def Heapy (C : UInt64 → Prop) (m : X) (x : UInt64) : Prop :=
  Far C m x ∧ (∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) ∧ ∀ a ∈ cfgWords, 8 ≤ (x - a).toNat

def MemRepC (C : UInt64 → Prop) (s : S) (m : X) : Prop :=
  ∀ x, Far C m x → (∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) → m.mem x.toNat = s.mem x.toNat

theorem toU {i : Nat} (hi : i < 8) : i.toUInt64.toNat = i := by
  show (UInt64.ofNat i).toNat = i
  rw [UInt64.toNat_ofNat']; omega

/-- The words below RSP that the templates push to. -/
def Low (k : UInt64) : Prop := k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40

/-- A word whose bytes are clear of the 40 bytes below `r` is clear of each word there. -/
theorem dj_below {r b : UInt64} (h : ∀ i : Nat, i < 8 → 40 ≤ (b + i.toUInt64 - (r - 40)).toNat)
    {k : UInt64} (hk : Low k) : Dj (r - k) b := by
  have h0 := h 0 (by decide)
  have h7 := h 7 (by decide)
  have e0 : (0 : Nat).toUInt64 = 0 := rfl
  have e7 : (7 : Nat).toUInt64 = 7 := rfl
  rw [e0] at h0; rw [e7] at h7
  have := toNat_lt64 r; have := toNat_lt64 b
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at * <;> omega

/-- A byte within 8 of `b` is one of `b`'s bytes. -/
theorem byte_of {x b : UInt64} (h : (x - b).toNat < 8) : ∃ i : Nat, i < 8 ∧ x = b + i.toUInt64 := by
  refine ⟨(x - b).toNat, h, ?_⟩
  have : (x - b).toNat.toUInt64 = x - b := UInt64.toNat_inj.mp (toU h)
  rw [this, UInt64.add_comm, UInt64.sub_add_cancel]

section
variable {C : UInt64 → Prop} {m : X}

theorem Coll.stackOk (hc : Coll C m) : StackOk m := fun v hv =>
  ⟨dj_below (fun i hi => (hc.slot v hv i hi).1) (.inl rfl), dj_below (fun i hi => (hc.slot v hv i hi).1) (.inr (.inl rfl))⟩

theorem Coll.djCfg (hc : Coll C m) {a : UInt64} (ha : a ∈ cfgWords) {k : UInt64} (hk : Low k) : Dj (m.reg 4 - k) a :=
  dj_below (fun i hi => (hc.cfg a ha i hi).1) hk

/-- The words below RSP are not in the tables. -/
theorem Coll.lowNot (hc : Coll C m) {k : UInt64} (hk : Low k) {i : Nat} (hi : i < 8) :
    ¬ C (m.reg 4 - k + i.toUInt64) := fun h => by
  have h := hc.deep _ h
  have := toU hi; have := toNat_lt64 (m.reg 4)
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at * <;> omega

theorem Far.low {x : UInt64} (h : Far C m x) {k : UInt64} (hk : Low k) : 8 ≤ (x - (m.reg 4 - k)).toNat := by
  have := h.1
  have := toNat_lt64 x; have := toNat_lt64 (m.reg 4)
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at * <;> omega

theorem Far.two {x : UInt64} (h : Far C m x) : 16 ≤ (x - (m.reg 4 - 16)).toNat := by
  have := h.1
  have := toNat_lt64 x; have := toNat_lt64 (m.reg 4)
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at *; omega

theorem Heapy.readable {a : UInt64} {W : Nat} (h : ∀ i : Nat, i < W → Heapy C m (a + i.toUInt64)) : Readable m a W :=
  fun i hi => ⟨(h i hi).2.1, (h i hi).1.two⟩

theorem Heapy.clearCfg {a : UInt64} {W : Nat} (h : ∀ i : Nat, i < W → Heapy C m (a + i.toUInt64)) {b : UInt64}
    (hb : b ∈ cfgWords) : Clear a W b := fun i hi => (h i hi).2.2 b hb

/-- Registers 4 and 5 the same: the setting is the same. -/
theorem Far.regs {m' : X} (h4 : m'.reg 4 = m.reg 4) (x : UInt64) : Far C m' x = Far C m x := by unfold Far; rw [h4]

theorem vslot_regs {m' : X} (h5 : m'.reg 5 = m.reg 5) (v : Nat) : vslot m' v = vslot m v := by unfold vslot; rw [h5]

theorem Coll.of_regs {m' : X} (hc : Coll C m) (h4 : m'.reg 4 = m.reg 4) (h5 : m'.reg 5 = m.reg 5) : Coll C m' := by
  have e := Far.regs (C := C) h4
  have s := vslot_regs h5
  exact ⟨fun a ha i hi => by rw [e]; exact hc.cfg a ha i hi,
    fun v hv i hi => by rw [e, s]; exact hc.slot v hv i hi, fun a ha v hv => by rw [s]; exact hc.cfgSlot a ha v hv,
    fun x hx => by rw [h4]; exact hc.deep x hx⟩

/-- Memory that agrees at every `Far` byte agrees at the spill slots and the config words. -/
theorem Coll.slotEq (hc : Coll C m) {M : Nat → UInt8} (h : ∀ x, Far C m x → M x.toNat = m.mem x.toNat) {v : Nat}
    (hv : spilled v = true) : read64 M (vslot m v) = read64 m.mem (vslot m v) :=
  read64_agree fun i hi => h _ (hc.slot v hv i hi)

theorem Coll.cfgEq (hc : Coll C m) {M : Nat → UInt8} (h : ∀ x, Far C m x → M x.toNat = m.mem x.toNat) {a : UInt64}
    (ha : a ∈ cfgWords) : read64 M a = read64 m.mem a :=
  read64_agree fun i hi => h _ (hc.cfg a ha i hi)

theorem Coll.vgetEq (hc : Coll C m) {m1 : X} (hr : m1.reg = m.reg)
    (h : ∀ x, Far C m x → m1.mem x.toNat = m.mem x.toNat) {v : Nat} (hv : okReg v) : vget m1 v = vget m v := by
  cases hp : phys v with
  | some p => rw [vget_phys hp, vget_phys hp, hr]
  | none => rw [vget_spill hp, vget_spill hp, vslot_regs (m := m) (m' := m1) (by rw [hr]), hc.slotEq h (phys_none hv hp)]
end

/-! ## The marks, pointwise -/

/-- The eight bytes of the bitmap word of the object at `a` are in the tables. -/
def BitIn (C : UInt64 → Prop) (kind : Bool) (mem : Nat → UInt8) (a : UInt64) : Prop :=
  ∀ i : Nat, i < 8 → C (bitWord kind mem a + i.toUInt64)

/-- So is the card byte of `a`, if `a` has a card. -/
def CardIn (C : UInt64 → Prop) (mem : Nat → UInt8) (a : UInt64) : Prop :=
  cardIx mem a < read64 mem ncardsA → C (cardIx mem a + read64 mem cardsA)

theorem far8 {C : UInt64 → Prop} {x b : UInt64} (hb : ∀ i : Nat, i < 8 → C (b + i.toUInt64)) (hx : ¬ C x) :
    8 ≤ (x - b).toNat := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨i, hi, e⟩ := byte_of (x := x) (b := b) (by omega)
  exact hx (e ▸ hb i hi)

theorem BitIn.congr {C : UInt64 → Prop} {kind : Bool} {M M' : Nat → UInt8} {a : UInt64}
    (h : ∀ b ∈ cfgWords, read64 M' b = read64 M b) (hb : BitIn C kind M a) : BitIn C kind M' a := by
  unfold BitIn bitWord granule at *
  rw [h _ (by simp [cfgWords]), h _ (by simp [cfgWords]), h _ (by simp [cfgWords])]; exact hb

/-- Setting a bit depends on the words that say where the bitmaps are, and on the word it is in. -/
theorem setBit_congr {C : UInt64 → Prop} {kind : Bool} {M M' : Nat → UInt8} {a : UInt64} (h : ∀ b ∈ cfgWords, read64 M' b = read64 M b)
    (hb : BitIn C kind M a) (hC : ∀ x, C x → M' x.toNat = M x.toNat) {x : UInt64} (hx : M' x.toNat = M x.toNat) :
    setBit kind M' a x.toNat = setBit kind M a x.toNat := by
  have g : granule M' a = granule M a := by unfold granule; rw [h _ (by simp [cfgWords])]
  have w : bitWord kind M' a = bitWord kind M a := by unfold bitWord; rw [g, h _ (by simp [cfgWords]), h _ (by simp [cfgWords])]
  unfold setBit
  rw [w, g, read64_agree fun i hi => hC _ (hb i hi), write64_eq_writeN, write64_eq_writeN]
  exact writeN_congr _ _ _ _ hx

/-- It changes a byte of the tables only. -/
theorem setBit_out {C : UInt64 → Prop} {kind : Bool} {M : Nat → UInt8} {a : UInt64} (hb : BitIn C kind M a) {x : UInt64} (hx : ¬ C x) :
    setBit kind M a x.toNat = M x.toNat := write64_other _ _ _ _ (far8 hb hx)

/-- The inline start-bit code (`kind` false) or the cons-kind routine's, from a state whose RSP
is `d` below `m`'s: registers kept, memory kept outside the tables and the three words pushed; the tables have the bit. -/
theorem mark_far (kind : Bool) : Seg (markT kind 12) (fun mA mB => ∀ (C : UInt64 → Prop) (m : X) (d : UInt64),
    d = 0 ∨ d = 16 → Coll C m → mA.reg 4 = m.reg 4 - d → BitIn C kind mA.mem (mA.reg 12) →
    mB.reg = mA.reg ∧ (∀ x, ¬ C x → 8 ≤ (x - (mA.reg 4 - 8)).toNat → 8 ≤ (x - (mA.reg 4 - 16)).toNat →
      8 ≤ (x - (mA.reg 4 - 24)).toNat → mB.mem x.toNat = mA.mem x.toNat) ∧
    ∀ x, C x → mB.mem x.toNat = setBit kind mA.mem (mA.reg 12) x.toNat) := by
  refine (mark_seg kind (r := 12) (by decide) (by decide)).mono ?_
  intro mA mB H C m d hd hc h4 hb
  have lk : ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 → Low (d + k) := by
    intro k hk; unfold Low
    rcases hd with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> decide
  have cf : ∀ a ∈ cfgWords, ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 → Dj (mA.reg 4 - k) a := fun a ha k hk => by
    rw [h4, sub_sub']; exact hc.djCfg ha (lk k hk)
  obtain ⟨r, e⟩ := H fun k hk => ⟨cf _ (by simp [cfgWords]) k hk, cf _ (by simp [cfgWords]) k hk,
    cf _ (by simp [cfgWords]) k hk, by rw [h4, sub_sub']; exact dj_below (fun i hi => hc.deep _ (hb i hi)) (lk k hk)⟩
  have p3 : ∀ x, 8 ≤ (x - (mA.reg 4 - 8)).toNat → 8 ≤ (x - (mA.reg 4 - 16)).toNat → 8 ≤ (x - (mA.reg 4 - 24)).toNat →
      push3 mA x.toNat = mA.mem x.toNat := fun x h8 h16 h24 => by
    unfold push3
    rw [write64_other _ _ _ _ h24, write64_other _ _ _ _ h16, write64_other _ _ _ _ h8]
  refine ⟨r, fun x hx h8 h16 h24 => ?_, fun x hx => ?_⟩
  · rw [e, write64_other _ _ _ _ (far8 hb hx), p3 x h8 h16 h24]
  · have far : ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 → 8 ≤ (x - (mA.reg 4 - k)).toNat := fun k hk => by
      rw [h4, sub_sub']
      have h := hc.deep x hx
      have := toNat_lt64 x; have := toNat_lt64 (m.reg 4)
      rcases lk k hk with q | q | q | q | q <;> rw [q] <;>
        simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at * <;> omega
    rw [e]; unfold setBit
    rw [write64_eq_writeN, write64_eq_writeN]
    exact writeN_congr _ _ _ _ (p3 x (far 8 (by simp)) (far 16 (by simp)) (far 24 (by simp)))

/-- Push RAX, the slot's address to RAX, the card mark, pop RAX. -/
theorem seg_mark {cA : List UInt8} {f : X → UInt64}
    (hA : Seg cA (fun mA mB => mB.reg = upd mA.reg 0 (f mA) ∧ mB.mem = mA.mem)) :
    Seg (ePush 0 ++ (cA ++ cardMarkT) ++ ePop 0) (fun m1 m' => ∃ mA : X,
      mA.reg = upd m1.reg 4 (m1.reg 4 - 8) ∧ mA.mem = write64 m1.mem (m1.reg 4 - 8) (m1.reg 0) ∧
      ∀ (C : UInt64 → Prop) (m : X) (d : UInt64), d = 0 ∨ d = 8 → Coll C m → m1.reg 4 = m.reg 4 - d →
        CardIn C m1.mem (f mA) →
        m'.reg = m1.reg ∧ ∀ x, ¬ C x → 8 ≤ (x - (m1.reg 4 - 8)).toNat → m'.mem x.toNat = m1.mem x.toNat) := by
  refine (seg_wrap0 (by decide) (by decide) (hA.seq seg_cardMark)).mono ?_
  rintro m1 m' ⟨mA, mC, rA, eA, -, ⟨mB, ⟨rB, eB⟩, rC, eC⟩, r', e', -⟩
  refine ⟨mA, rA, eA, fun C m d hd hc h4 hcard => ?_⟩
  have low : Low (d + 8) := by unfold Low; rcases hd with rfl | rfl <;> decide
  have cf : ∀ a ∈ cfgWords, read64 mB.mem a = read64 m1.mem a := fun a ha => by
    rw [eB, eA, h4, sub_sub']; exact read64_write64_dj _ _ (hc.djCfg ha low)
  have ix : cardIx mB.mem (f mA) = cardIx m1.mem (f mA) := by unfold cardIx; rw [cf _ (by simp [cfgWords])]
  rw [rB, upd_eq] at eC
  have pt : ∀ x, ¬ C x → mC.mem x.toNat = mA.mem x.toNat := fun x hx => by
    rw [eC]; unfold markCard
    rw [ix, cf ncardsA (by simp [cfgWords]), cf cardsA (by simp [cfgWords])]
    split
    · rename_i hlt
      rw [writeN_other, eB]
      refine Nat.pos_of_ne_zero fun h0 => hx ?_
      have : x = cardIx m1.mem (f mA) + read64 m1.mem cardsA := by
        have z : x - (cardIx m1.mem (f mA) + read64 m1.mem cardsA) = 0 := UInt64.toNat_inj.mp h0
        rw [← UInt64.sub_add_cancel x (cardIx m1.mem (f mA) + read64 m1.mem cardsA), z, UInt64.zero_add]
      rw [this]; exact hcard hlt
    · rw [eB]
  have kC : ∀ q, q ≠ 0 → mC.reg q = mA.reg q := fun q h => by rw [rC q h, rB, upd_ne h]
  have c4 : mC.reg 4 = m1.reg 4 - 8 := by rw [kC 4 (by decide), rA, upd_eq]
  have back : read64 mC.mem (m1.reg 4 - 8) = m1.reg 0 := by
    rw [show m1.reg 0 = read64 mA.mem (m1.reg 4 - 8) by rw [eA, read64_write64]]
    refine read64_agree fun i hi => pt _ ?_
    rw [h4, sub_sub']; exact hc.lowNot low hi
  refine ⟨?_, fun x hx h8 => by rw [e', pt x hx, eA, write64_other _ _ _ _ h8]⟩
  rw [r', c4, back, UInt64.sub_add_cancel]
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [upd_eq]
  rw [upd_ne h0]
  by_cases h4' : q = 4
  · subst h4'; rw [upd_eq]
  rw [upd_ne h4', kC q h0, rA, upd_ne h4']

end Mvmproof
