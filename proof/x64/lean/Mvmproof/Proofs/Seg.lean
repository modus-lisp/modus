import Mvmproof.Proofs.EncDec
import Mvmproof.Proofs.Mem

/-!
# Straight-line code: segment triples

`Seg c R`: wherever the bytes `c` sit in the code, every run started at their first byte
reaches the byte after them with `R` between the start and end states.  (RIP is the
postcondition's job; `R` speaks of everything else.)  `Seg.seq` composes; `Seg.one` turns a
decoded instruction and its `Exec` rule into a triple; one lemma per instruction form follows.
-/

namespace Mvmproof
variable [Gca]

def Seg (c : List UInt8) (R : X → X → Prop) : Prop :=
  ∀ (code rest : List UInt8) (base a : Nat), base ≤ a → code.drop (a - base) = c ++ rest →
    ∀ m : X, m.rip = a → Reaches code base (fun m' => m'.rip = a + c.length ∧ R m m') m

theorem Seg.mono {c : List UInt8} {R R' : X → X → Prop} (h : Seg c R) (hr : ∀ m m', R m m' → R' m m') :
    Seg c R' := fun code rest base a hb hd m hm =>
  (h code rest base a hb hd m hm).mono fun _ ⟨h1, h2⟩ => ⟨h1, hr _ _ h2⟩

/-- Every segment keeps the FS base. -/
theorem Seg.keepFs {c : List UInt8} {R : X → X → Prop} (h : Seg c R) :
    Seg c (fun m m' => R m m' ∧ m'.fs = m.fs) := fun code rest base a hb hd m hm =>
  (h code rest base a hb hd m hm).keepFs.mono fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩

theorem Seg.keepGs {c : List UInt8} {R : X → X → Prop} (h : Seg c R) :
    Seg c (fun m m' => R m m' ∧ m'.gs = m.gs) := fun code rest base a hb hd m hm =>
  (h code rest base a hb hd m hm).keepX.mono fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3.2.2⟩

theorem Seg.nil : Seg [] (fun m m' => m' = m) := fun _ _ _ a _ _ m hm =>
  .done ⟨by simpa using hm, rfl⟩

theorem Seg.seq {c1 c2 : List UInt8} {R1 R2 : X → X → Prop} (h1 : Seg c1 R1) (h2 : Seg c2 R2) :
    Seg (c1 ++ c2) (fun m m'' => ∃ m', R1 m m' ∧ R2 m' m'') := by
  intro code rest base a hb hd m hm
  refine (h1 code (c2 ++ rest) base a hb (by rw [hd, List.append_assoc]) m hm).trans ?_
  rintro m' ⟨hr', hR1⟩
  have hd2 : code.drop (a + c1.length - base) = c2 ++ rest := by
    rw [show a + c1.length - base = (a - base) + c1.length by omega, ← List.drop_drop, hd,
      List.append_assoc, List.drop_left]
  refine (h2 code rest base (a + c1.length) (by omega) hd2 m' hr').mono ?_
  rintro m'' ⟨hr'', hR2⟩
  exact ⟨by rw [hr'', List.length_append, Nat.add_assoc], m', hR1, hR2⟩

/-- One instruction: it decodes to `i` with the segment's length wherever it is, `Exec` can
always step, every step goes to the next byte, and every step satisfies `R`. -/
theorem Seg.one {c : List UInt8} {i : Instr} {R : X → X → Prop}
    (hd : ∀ here rest, decode here (c ++ rest) = some (i, c.length))
    (hex : ∀ m : X, ∃ m', Exec (m.rip + c.length) i m m')
    (hrip : ∀ m m' : X, Exec (m.rip + c.length) i m m' → m'.rip = m.rip + c.length)
    (hR : ∀ m m' : X, Exec (m.rip + c.length) i m m' → R m m') : Seg c R := by
  intro code rest base a hb hdrop m hm
  refine Reaches.at hm hb (by rw [hdrop]; exact hd a rest) (hm ▸ hex m) fun m' hx => ?_
  subst hm
  exact .done ⟨hrip m m' hx, hR m m' hx⟩

theorem Seg.oneX {c : List UInt8} {i : Instr} {R : X → X → Prop}
    (hd : ∀ here rest, fetch here (c ++ rest) = some (i, c.length))
    (hex : ∀ m : X, ∃ m', Exec (m.rip + c.length) i m m')
    (hrip : ∀ m m' : X, Exec (m.rip + c.length) i m m' → m'.rip = m.rip + c.length)
    (hR : ∀ m m' : X, Exec (m.rip + c.length) i m m' → R m m') : Seg c R := by
  intro code rest base a hb hdrop m hm
  refine Reaches.atF hm hb (by rw [hdrop]; exact hd a rest) (hm ▸ hex m) fun m' hx => ?_
  subst hm
  exact .done ⟨hrip m m' hx, hR m m' hx⟩

/-! ## The instructions -/

/-- The x86 registers the templates name: below 16. -/
abbrev R16 (r : Nat) : Prop := r < 16

theorem seg_movRR {d s : Nat} (hd : R16 d) (hs : R16 s) :
    Seg (eMovRR d s) (fun m m' => m' = { m with rip := m'.rip, reg := upd m.reg d (m.reg s) }) :=
  Seg.one (fun h r => decode_movRR h r hd hs) (fun _ => ⟨_, .movRR⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem seg_load {d : Nat} (hd : R16 d) (disp : UInt8) :
    Seg (eLoad d disp) (fun m m' =>
      m' = { m with rip := m'.rip, reg := upd m.reg d (read64 m.mem (m.reg 5 + sx8 disp)) }) :=
  Seg.one (fun h r => decode_load h r hd disp) (fun _ => ⟨_, .load⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem seg_store {s : Nat} (hs : R16 s) (disp : UInt8) :
    Seg (eStore disp s) (fun m m' =>
      m' = { m with rip := m'.rip, mem := write64 m.mem (m.reg 5 + sx8 disp) (m.reg s) }) :=
  Seg.one (fun h r => decode_store h r hs disp) (fun _ => ⟨_, .store⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem seg_alu {op : Alu} (hop : op ≠ .cmp) {d s : Nat} (hd : R16 d) (hs : R16 s) :
    Seg (eAlu op.opc d s) (fun m m' =>
      m' = ({ m with rip := m'.rip, reg := upd m.reg d (op.val (m.reg d) (m.reg s)) }.setFlags
        (op.flags (m.reg d) (m.reg s)))) :=
  Seg.one (fun h r => decode_alu h r op hd hs) (fun _ => ⟨_, .alu hop⟩)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction)

theorem seg_cmp {d s : Nat} (hd : R16 d) (hs : R16 s) :
    Seg (eAlu Alu.cmp.opc d s) (fun m m' =>
      m' = ({ m with rip := m'.rip }.setFlags (Alu.flags .cmp (m.reg d) (m.reg s)))) :=
  Seg.one (fun h r => decode_alu h r .cmp hd hs) (fun _ => ⟨_, .cmp⟩)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction)

theorem seg_test {d s : Nat} (hd : R16 d) (hs : R16 s) :
    Seg (eAlu 0x85 d s) (fun m m' =>
      m' = ({ m with rip := m'.rip }.setFlags (Alu.flags .and (m.reg d) (m.reg s)))) :=
  Seg.one (fun h r => decode_test h r hd hs) (fun _ => ⟨_, .test⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem seg_push {r : Nat} (hr : R16 r) :
    Seg (ePush r) (fun m m' =>
      m' = { m with rip := m'.rip, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (m.reg r) }) := by
  have hl : (ePush r).length = if r < 8 then 1 else 2 := by unfold ePush; split <;> rfl
  exact Seg.one (fun h rest => by rw [hl]; exact decode_push h rest hr) (fun _ => ⟨_, .push⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem seg_pop {r : Nat} (hr : R16 r) (h4 : r ≠ 4) :
    Seg (ePop r) (fun m m' =>
      m' = { m with rip := m'.rip, reg := upd (upd m.reg 4 (m.reg 4 + 8)) r (read64 m.mem (m.reg 4)) }) := by
  have hl : (ePop r).length = if r < 8 then 1 else 2 := by unfold ePop; split <;> rfl
  exact Seg.one (fun h rest => by rw [hl]; exact decode_pop h rest hr) (fun _ => ⟨_, .pop h4⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem seg_movImm {r : Nat} (hr : R16 r) (imm : UInt64) :
    Seg (eMovImm r imm) (fun m m' => m' = { m with rip := m'.rip, reg := upd m.reg r imm }) :=
  Seg.one (fun h rest => decode_movImm h rest hr imm) (fun _ => ⟨_, .movImm⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

theorem fetch_movZ (here : Nat) (rest : List UInt8) {r : Nat} (hr : r < 16) (k : Int) :
    fetch here (((if r < 8 then [] else [0x41]) ++ [UInt8.ofNat (0xB8 + r % 8)] ++ le32 k) ++ rest) =
      some (.movImmZ r (UInt32.ofNat (k % 2 ^ 32).toNat), if r < 8 then 5 else 6) := by
  have key : decode here (((if r < 8 then [] else [0x41]) ++ [UInt8.ofNat (0xB8 + r % 8)] ++ le32 k) ++ rest) = none ∧
      decodeX here (((if r < 8 then [] else [0x41]) ++ [UInt8.ofNat (0xB8 + r % 8)] ++ le32 k) ++ rest) =
        (rd32 (le32 k ++ rest)).map fun v => (.movImmZ r v, if r < 8 then 5 else 6) := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨
        r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl⟩
  exact fetch_of_decodeX key.1 (by rw [key.2, rd32_le32, Option.map_some])

theorem fetch_movS (here : Nat) (rest : List UInt8) {r : Nat} (hr : r < 16) (k : Int) :
    fetch here (([rexW 0 r, 0xC7, modrm 3 0 r] ++ le32 k) ++ rest) =
      some (.movImm32 r (sx32 (UInt32.ofNat (k % 2 ^ 32).toNat)), 7) := by
  have key : decode here (([rexW 0 r, 0xC7, modrm 3 0 r] ++ le32 k) ++ rest) =
      ((rd32 (le32 k ++ rest)).map fun i => (Instr.movImm32 r (sx32 i), 6)).map fun (i, n) => (i, n + 1) := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨
        r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact fetch_of_decode (by rw [key, rd32_le32]; rfl)

theorem eLi_length_le (r : Nat) (imm : UInt64) : (eLi r imm).length ≤ 10 := by
  unfold eLi; split
  · split <;> simp [le32]
  · split
    · simp [le32]
    · simp [eMovImm, le64]

/-- The short `mov` does what the long one does. -/
theorem seg_li {r : Nat} (hr : R16 r) (imm : UInt64) :
    Seg (eLi r imm) (fun m m' => m' = { m with rip := m'.rip, reg := upd m.reg r imm }) := by
  have hlt := imm.toNat_lt
  unfold eLi
  split
  · rename_i h
    have e : (UInt32.ofNat ((imm.toNat : Int) % 2 ^ 32).toNat).toUInt64 = imm := by
      apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat']; omega
    refine Seg.oneX (fun h rest => by
        rw [fetch_movZ h rest hr]
        exact congrArg (fun n => some (_, n)) (by split <;> simp [le32])) (fun _ => ⟨_, .movImmZ⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rw [e])
  · split
    · rename_i h1 h
      have e : sx32 (UInt32.ofNat ((imm.toNat : Int) % 2 ^ 32).toNat) = imm := by
        have t : (UInt32.ofNat ((imm.toNat : Int) % 2 ^ 32).toNat).toNat = imm.toNat % 2 ^ 32 := by
          rw [UInt32.toNat_ofNat']; omega
        unfold sx32
        rw [if_neg (by rw [t]; omega)]
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, t, UInt64.reduceToNat]; omega
      exact Seg.oneX (fun h rest => fetch_movS h rest hr _) (fun _ => ⟨_, .movImm32⟩)
        (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rw [e])
    · exact seg_movImm hr imm

theorem seg_neg {d : Nat} (hd : R16 d) :
    Seg (eNeg d) (fun m m' => m' = ({ m with rip := m'.rip, reg := upd m.reg d (0 - m.reg d) }.setFlags
      (Alu.flags .sub 0 (m.reg d)))) :=
  Seg.one (fun h rest => decode_neg h rest hd) (fun _ => ⟨_, .neg⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

end Mvmproof
