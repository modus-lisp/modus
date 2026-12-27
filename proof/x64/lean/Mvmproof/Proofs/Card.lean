import Mvmproof.Proofs.Bitmap

/-!
# The card mark

In a build with the generational collector every store of a word into an object first marks
the card (512 bytes) that holds the slot: `emit-x64-card-mark-inline`, with RAX the slot's raw
address.  One unsigned compare skips addresses outside the area (and everything when the card
count is 0, which is how the barrier is switched off).
-/
namespace Mvmproof
variable [Gca]

/-- `+x64-gen-cards-addr+`: the card bytes -/
def cardsA : UInt64 := 0x10000CE0
/-- `+x64-gen-area-addr+`: the first address the cards cover -/
def areaA : UInt64 := 0x10000CE8
/-- `+x64-gen-ncards-addr+`: how many there are -/
def ncardsA : UInt64 := 0x10000CF0

/-- `emit-x64-card-mark-inline` -/
def cardMarkT : List UInt8 :=
  eAbs 0x2B 0 0x10000CE8 ++ (eShImm 5 0 9 ++ (eAbs 0x3B 0 0x10000CF0 ++
    ([0x73, 0x0B] ++ (eAbs 0x03 0 0x10000CE0 ++ [0xC6, 0x00, 0x00]))))

/-- The card of address `a`. -/
def cardIx (mem : Nat → UInt8) (a : UInt64) : UInt64 := (a - read64 mem areaA) >>> 9

/-- Memory with the card of `a` marked (a 0 byte), if it has one. -/
def markCard (mem : Nat → UInt8) (a : UInt64) : Nat → UInt8 :=
  if cardIx mem a < read64 mem ncardsA then writeN mem (cardIx mem a + read64 mem cardsA) 0 1 else mem

theorem seg_subArea : Seg (eAbs 0x2B 0 0x10000CE8) (fun m m' =>
    m'.reg = upd m.reg 0 (m.reg 0 - read64 m.mem areaA) ∧ m'.mem = m.mem) :=
  Seg.oneX (i := .aluAbs .sub 0 areaA) (fun _ _ => rfl) (fun _ => ⟨_, .aluAbs (by decide)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_cmpNcards : Seg (eAbs 0x3B 0 0x10000CF0) (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = m.mem ∧ m'.cf = decide (m.reg 0 < read64 m.mem ncardsA)) :=
  Seg.oneX (i := .aluAbs .cmp 0 ncardsA) (fun _ _ => rfl) (fun _ => ⟨_, .cmpAbs⟩)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction)
    (fun _ _ hx => by cases hx <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction)

theorem seg_addCards : Seg (eAbs 0x03 0 0x10000CE0) (fun m m' =>
    m'.reg = upd m.reg 0 (m.reg 0 + read64 m.mem cardsA) ∧ m'.mem = m.mem) :=
  Seg.oneX (i := .aluAbs .add 0 cardsA) (fun _ _ => rfl) (fun _ => ⟨_, .aluAbs (by decide)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_byte0 : Seg [0xC6, 0x00, 0x00] (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = writeN m.mem (m.reg 0) 0 1) :=
  Seg.oneX (i := .storeImm8 0 0 0) (fun _ _ => rfl) (fun _ => ⟨_, .storeImm8⟩)
    (fun _ _ hx => by cases hx; rfl)
    (fun _ _ hx => by cases hx; exact ⟨rfl, by simp⟩)

/-- `jae` over 11 bytes. -/
theorem seg_jae11 {c : List UInt8} {R : X → X → Prop} (hc : c.length = 11) (h : Seg c R) :
    Seg ([0x73, 0x0B] ++ c) (fun m m' =>
      (m.cf = true ∧ ∃ m1, m1.reg = m.reg ∧ m1.mem = m.mem ∧ R m1 m') ∨
      (m.cf = false ∧ m'.reg = m.reg ∧ m'.mem = m.mem)) := by
  intro code rest base a hb hd m hm
  have hd' : code.drop (a - base) = [0x73, 0x0B] ++ (c ++ rest) := by rw [hd, List.append_assoc]
  refine Reaches.at (i := .jcc .ae (a + 2 + 11)) (len := 2) hm hb (by rw [hd']; rfl) ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  cases hcf : m.cf with
  | false =>
    refine .done ⟨?_, .inr ⟨hcf, rfl, rfl⟩⟩
    show (if Cc.ae.holds m then ((a : Int) + 2 + 11).toNat else a + 2) = _
    rw [if_pos (by simp [Cc.holds, hcf]), List.length_append, hc]
    show _ = a + (2 + 11); omega
  | true =>
    have hr : (if Cc.ae.holds m then ((a : Int) + 2 + 11).toNat else a + 2) = a + 2 :=
      if_neg (by simp [Cc.holds, hcf])
    refine (h code rest base (a + 2) (by omega) (drop_at hb hd') _ hr).mono ?_
    rintro m' ⟨hr', hR⟩
    refine ⟨?_, .inl ⟨hcf, _, ?_, ?_, hR⟩⟩
    · rw [hr', List.length_append, hc]; rfl
    all_goals rfl

/-- The card mark: RAX is lost, every other register is kept, and memory changes only by the
card of the address RAX held. -/
theorem seg_cardMark : Seg cardMarkT (fun m m' =>
    (∀ q, q ≠ 0 → m'.reg q = m.reg q) ∧ m'.mem = markCard m.mem (m.reg 0)) := by
  refine (Seg.seq seg_subArea <| Seg.seq (seg_shImm .shr (d := 0) (by decide) (n := 9) (by decide)) <|
    Seg.seq seg_cmpNcards (seg_jae11 rfl (Seg.seq seg_addCards seg_byte0))).mono ?_
  rintro m m' ⟨m1, ⟨r1, e1⟩, m2, ⟨r2, e2⟩, m3, ⟨r3, e3, f3⟩, h⟩
  have ix : m2.reg 0 = cardIx m.mem (m.reg 0) := by
    rw [r2, upd_eq, r1, upd_eq]; simp [Sh.val, cardIx]
  have mm : m2.mem = m.mem := by rw [e2, e1]
  have k2 : ∀ q, q ≠ 0 → m2.reg q = m.reg q := fun q h => by rw [r2, upd_ne h, r1, upd_ne h]
  rw [ix, mm] at f3
  rcases h with ⟨hcf, m4, r4, e4, m5, ⟨r5, e5⟩, r6, e6⟩ | ⟨hcf, r4, e4⟩
  · rw [hcf] at f3
    refine ⟨fun q h => by rw [r6, r5, upd_ne h, r4, r3, k2 q h], ?_⟩
    rw [e6, r5, upd_eq, e5, r4, r3, ix, e4, e3, mm]
    unfold markCard; rw [if_pos (of_decide_eq_true f3.symm)]
  · rw [hcf] at f3
    refine ⟨fun q h => by rw [r4, r3, k2 q h], ?_⟩
    rw [e4, e3, mm]
    unfold markCard; rw [if_neg (of_decide_eq_false f3.symm)]

end Mvmproof
