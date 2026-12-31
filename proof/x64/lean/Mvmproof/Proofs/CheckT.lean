import Mvmproof.Proofs.GcCheck
import Mvmproof.Proofs.CxTame

/-!
# A check's code among other threads

`SegT` is `Seg` (`Seg.lean`) by steps that make no difference to others and to which others make none (`Touch.lean`).  Of memory the question of a check reads only the count, if that is not in a register: `Nin Oth.D`, no other thread
writes it.  `reach_checkT`: the question, the comparison and the jump.
-/
namespace Mvmproof
variable [Gca] [Oth]

/-- `Seg`, from the states of `Q`, and tame. -/
def SegT (Q : X → Prop) (c : List UInt8) (R : X → X → Prop) : Prop :=
  ∀ (code rest : List UInt8) (base a : Nat), base ≤ a → code.drop (a - base) = c ++ rest → ∀ m : X, m.rip = a → Q m → Rch code base (fun m' => m'.rip = a + c.length ∧ R m m') m

section
variable {Q : X → Prop} {c c1 c2 : List UInt8} {R R' R1 R2 : X → X → Prop}

theorem SegT.mono (h : SegT Q c R) (hr : ∀ m m', R m m' → R' m m') : SegT Q c R' := fun code rest base a hb hd m hm q => (h code rest base a hb hd m hm q).mono fun _ ⟨h1, h2⟩ => ⟨h1, hr _ _ h2⟩
theorem SegT.cast (h : SegT Q c R) (e : c = c1) : SegT Q c1 R := e ▸ h

/-- One after the other; of the second nothing is asked. -/
theorem SegT.seq (h1 : SegT Q c1 R1) (h2 : SegT (fun _ => True) c2 R2) : SegT Q (c1 ++ c2) (fun m m'' => ∃ m', R1 m m' ∧ R2 m' m'') := by
  intro code rest base a hb hd m hm q
  refine (h1 code (c2 ++ rest) base a hb (by rw [hd, List.append_assoc]) m hm q).trans fun m' ⟨hr', hR1⟩ => ?_
  exact (h2 code rest base (a + c1.length) (by omega) (drop_at hb (by rw [hd, List.append_assoc])) m' hr' trivial).mono fun m'' ⟨hr'', hR2⟩ => ⟨by rw [hr'', List.length_append, Nat.add_assoc], m', hR1, hR2⟩

/-- One instruction. -/
theorem SegT.one {i : Instr} (hd : ∀ here rest, decode here (c ++ rest) = some (i, c.length)) (t : ∀ m, Q m → Tame i m) (hex : ∀ m : X, ∃ m', Exec (m.rip + c.length) i m m')
    (hrip : ∀ m m' : X, Exec (m.rip + c.length) i m m' → m'.rip = m.rip + c.length) (hR : ∀ m m' : X, Exec (m.rip + c.length) i m m' → R m m') : SegT Q c R := by
  intro code rest base a hb hdrop m hm q
  refine Rch.atF hm hb (fetch_of_decode (by rw [hdrop]; exact hd a rest)) (t m q) (hm ▸ hex m) fun m' hx => ?_
  subst hm
  exact .done ⟨hrip m m' hx, hR m m' hx⟩
end

/-! ## The instructions of a check -/
section
variable {Q : X → Prop}

theorem tame_lea {d b : Nat} {o : UInt64} {m : X} : Tame (.lea d b o) m := fun next m' x => by
  cases x
  exact ⟨fun g _ => .lea, fun g _ m1 x1 => by cases x1; exact ⟨_, .lea, rfl⟩, fun _ _ => rfl⟩
theorem segT_leaN {d base : Nat} (hd : d < 16) (hb : base < 16) {n : Nat} (h0 : 0 < n) (h2 : n < 2 ^ 31) :
    SegT Q (eLea d base n) (fun m m' => m'.reg = upd m.reg d (m.reg base + UInt64.ofNat n) ∧ m'.mem = m.mem) := by
  rw [← wOfInt_natCast]
  refine SegT.one (i := .lea d base (wOfInt n)) (fun h r => ?_) (fun m _ => ?_) (fun _ => ⟨_, .lea⟩) (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)
  · rw [show (eLea d base n).length = 2 + (memEnc d base n).length by simp only [eLea, List.length_append, List.length_cons, List.length_nil, Nat.add_comm]]
    by_cases h8 : n ≤ 127
    · exact decode_lea h r hd hb (by omega) (by omega) (by omega)
    · exact decode_lea32 h r hd hb (by omega) (by omega) (by omega) (by omega)
  · exact tame_lea

theorem segT_shImm (k : Sh) {n : Nat} (hn : n < 256) : SegT Q (eShImm k.ext 0 n) (fun m m' => m'.reg = upd m.reg 0 (k.val (m.reg 0) (UInt8.ofNat n).toUInt64) ∧ m'.mem = m.mem) := by
  have hl : (eShImm k.ext 0 n).length = if n = 1 then 3 else 4 := by unfold eShImm; split <;> rfl
  exact SegT.one (fun h rest => by rw [hl]; exact decode_shImm h rest k (by decide) hn) (fun _ _ => tame0 rfl) (fun m => ⟨_, .shImm (zf := m.zf) (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem segT_add32 : SegT Q (eAluImm 0 0x05 0 32) (fun m m' => m'.reg = upd m.reg 0 (m.reg 0 + 32) ∧ m'.mem = m.mem) :=
  SegT.one (fun h rest => decode_aluImm h rest .add (r := 0) (by decide) (imm := 32) (by decide) (by decide)) (fun _ _ => tame0 rfl) (fun _ => ⟨_, .aluImm (by decide)⟩)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction) (fun _ _ hx => by cases hx <;> first | exact ⟨rfl, rfl⟩ | contradiction)

theorem segT_add12 : SegT Q (eAlu 0x01 0 12) (fun m m' => m'.reg = upd m.reg 0 (m.reg 0 + m.reg 12) ∧ m'.mem = m.mem) :=
  SegT.one (fun h r => decode_alu h r .add (d := 0) (s := 12) (by decide) (by decide)) (fun _ _ => tame0 rfl) (fun _ => ⟨_, .alu (by decide)⟩)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction) (fun _ _ hx => by cases hx <;> first | exact ⟨rfl, rfl⟩ | contradiction)

theorem segT_cmp {d s : Nat} (hd : R16 d) (hs : R16 s) : SegT Q (eAlu Alu.cmp.opc d s) (fun m m' => m' = ({ m with rip := m'.rip }.setFlags (Alu.flags .cmp (m.reg d) (m.reg s)))) :=
  SegT.one (fun h r => decode_alu h r .cmp hd hs) (fun _ _ => tame0 rfl) (fun _ => ⟨_, .cmp⟩)
    (fun _ _ hx => by cases hx <;> first | rfl | contradiction) (fun _ _ hx => by cases hx <;> first | rfl | contradiction)

/-- A vreg that is not VR, to RAX.  If it is in the frame nobody else writes it. -/
theorem segT_movRax {v : Nat} : SegT (fun m => phys v = none → Nin Oth.D (vslot m v, 8)) (movRax v) (fun m m' => m'.reg = upd m.reg 0 (vget m v) ∧ m'.mem = m.mem) := by
  unfold movRax
  split
  · rename_i q hq
    exact SegT.one (fun h r => decode_movRR h r (by decide) (phys_lt hq)) (fun _ _ => tame0 rfl) (fun _ => ⟨_, .movRR⟩) (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rw [vget_phys hq]; exact ⟨rfl, rfl⟩)
  · rename_i hq
    exact SegT.one (fun h r => decode_load h r (by decide) _) (fun _ t => tameR rfl (t hq)) (fun _ => ⟨_, .load⟩) (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rw [vget_spill hq]; exact ⟨rfl, rfl⟩)
/-- The word at RSP, to RAX. -/
theorem segT_top : SegT (fun m => Nin Oth.D (m.reg 4, 8)) (eLoadM 0 4 0) (fun m m' => m'.reg = upd m.reg 0 (read64 m.mem (m.reg 4)) ∧ m'.mem = m.mem) := by
  have z : ∀ a : UInt64, a + wOfInt 0 = a := fun a => by rw [show wOfInt 0 = 0 from by decide, UInt64.add_zero]
  exact SegT.one (fun h r => by rw [eLoadM_length]; exact decode_loadM h r (d := 0) (base := 4) (by decide) (by decide) (by decide) (by decide)) (fun m t => tameR rfl (by rw [z]; exact t)) (fun _ => ⟨_, .load⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rw [z]; exact ⟨rfl, rfl⟩)
/-- That word is popped. -/
theorem segT_pop : SegT (fun m => Nin Oth.D (m.reg 4, 8)) (ePop 0) (fun m m' => m'.reg = upd (upd m.reg 4 (m.reg 4 + 8)) 0 (read64 m.mem (m.reg 4)) ∧ m'.mem = m.mem) :=
  SegT.one (fun h rest => decode_pop h rest (r := 0) (by decide)) (fun _ t => tameR rfl t) (fun _ => ⟨_, .pop (by decide)⟩) (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

/-! ## What is asked for -/

/-- `seg_checkEnd` -/
theorem segT_checkEnd (kind : Nat) : SegT Q ((if kind = 0 then eShImm 4 0 3 else eShImm 7 0 1) ++ eAluImm 0 0x05 0 32 ++ eAlu 0x01 0 12) (fun m m1 => m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (m.reg 0) kind) ∧ m1.mem = m.mem) := by
  have s1 : SegT Q (if kind = 0 then eShImm 4 0 3 else eShImm 7 0 1) (fun m m' => m'.reg = upd m.reg 0 (if kind = 0 then m.reg 0 <<< 3 else sarW (m.reg 0) 1) ∧ m'.mem = m.mem) := by
    split
    · refine (segT_shImm .shl (n := 3) (by decide)).mono fun m m' ⟨r, e⟩ => ⟨?_, e⟩
      rw [r]; show upd _ _ (_ <<< ((UInt8.ofNat 3).toUInt64 &&& 63)) = _
      rw [show (UInt8.ofNat 3).toUInt64 &&& 63 = 3 from by decide]
    · exact (segT_shImm .sar (n := 1) (by decide)).mono fun m m' ⟨r, e⟩ => ⟨by rw [r, sar1], e⟩
  refine ((s1.seq segT_add32).seq segT_add12).mono fun m m3 ⟨m2, ⟨m1, ⟨r1, e1⟩, r2, e2⟩, r3, e3⟩ => ⟨?_, e3.trans (e2.trans e1)⟩
  rw [r3, r2, r1, upd_eq, upd_upd, upd_eq, upd_ne (by decide), upd_upd]; rfl
theorem segT_checkEndT {r kind : Nat} (hr0 : phys r ≠ some 0) : SegT (fun m => phys r = none → Nin Oth.D (vslot m r, 8)) (checkEndT r kind) (fun m m1 => m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (vget m r) kind) ∧ m1.mem = m.mem) := by
  unfold checkEndT
  rw [ite_eq_right hr0, List.append_assoc, List.append_assoc]
  refine (segT_movRax.seq ((segT_checkEnd kind).cast (List.append_assoc ..))).mono fun m m2 ⟨m1, ⟨r1, e1⟩, r2, e2⟩ => ⟨by rw [r2, r1, upd_upd, upd_eq, upd_ne (by decide)], e2.trans e1⟩
theorem segT_checkEndT0 {r kind : Nat} (hr0 : phys r = some 0) : SegT (fun m => Nin Oth.D (m.reg 4, 8)) (checkEndT r kind) (fun m m1 => m1.reg = upd m.reg 0 (checkEnd (m.reg 12) (read64 m.mem (m.reg 4)) kind) ∧ m1.mem = m.mem) := by
  unfold checkEndT
  rw [ite_eq_left hr0, List.append_assoc, List.append_assoc]
  refine (segT_top.seq ((segT_checkEnd kind).cast (List.append_assoc ..))).mono fun m m2 ⟨m1, ⟨r1, e1⟩, r2, e2⟩ => ⟨by rw [r2, r1, upd_upd, upd_eq, upd_ne (by decide)], e2.trans e1⟩

/-- `reach_check` -/
theorem reach_checkT {pre g : List UInt8} {r skip : Nat} (hr : r < 16) (hskip : skip < 2 ^ 31) {R : X → X → Prop} (hp : SegT Q pre R) {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = checkT pre r skip g ++ rest) {m : X} (hm : m.rip = a) (q : Q m) :
    Rch code base (fun m' => ∃ m1, R m m1 ∧ m'.reg = m1.reg ∧ m'.mem = m1.mem ∧ m'.rip = if slt (m1.reg r) (m1.reg 14) then a + (pre.length + 9) + skip else a + (pre.length + 9)) m := by
  simp only [checkT, List.append_assoc] at hd
  have d2 := drop_at hb hd
  have d3 := drop_at (by omega) d2
  rw [eAlu_length] at d3
  refine (hp code _ base a hb hd m hm q).trans fun m1 ⟨r1, h1⟩ => ?_
  refine (segT_cmp (Q := fun _ => True) (d := r) (s := 14) hr (by decide) code _ base _ (by omega) d2 m1 r1 trivial).trans fun m2 ⟨r2, h2⟩ => ?_
  rw [show (eAlu Alu.cmp.opc r 14).length = 3 from rfl] at r2
  refine Rch.atF r2 (by omega) (fetch_of_decode (by rw [d3]; exact decode_jcc _ _ .l (off := skip) (by omega) (by omega))) (tame0 rfl) ⟨_, .jcc⟩ fun m3 hx => ?_
  cases hx
  refine .done ⟨m1, h1, by rw [h2]; rfl, by rw [h2]; rfl, ?_⟩
  have hl : Cc.l.holds m2 = slt (m1.reg r) (m1.reg 14) := by rw [h2]; exact (cmp_flags (m1.reg r) (m1.reg 14)).2
  show jccTo _ _ _ _ = _
  unfold jccTo; rw [hl]
  split <;> omega
end
end Mvmproof
