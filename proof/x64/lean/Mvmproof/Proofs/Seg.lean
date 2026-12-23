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

theorem seg_neg {d : Nat} (hd : R16 d) :
    Seg (eNeg d) (fun m m' => m' = ({ m with rip := m'.rip, reg := upd m.reg d (0 - m.reg d) }.setFlags
      (Alu.flags .sub 0 (m.reg d)))) :=
  Seg.one (fun h rest => decode_neg h rest hd) (fun _ => ⟨_, .neg⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

end Mvmproof
