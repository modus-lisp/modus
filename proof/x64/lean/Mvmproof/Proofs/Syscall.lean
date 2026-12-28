import Mvmproof.Program
import Mvmproof.Proofs.Yield

/-!
# The system-call traps

Their code is a straight line of pushes, moves and pops around one `syscall`.  `SL` is what such
a line works on: the registers but RSP, and the words it has pushed; `slStep` is one
instruction's effect on it, a function, so a whole line's effect is a computation (`sl_run`).
-/
namespace Mvmproof
variable [Gca]

/-! ## Straight lines -/

/-- The word `c` with its low byte `b`'s. -/
def lowb (c b : UInt64) : UInt64 := UInt64.ofNat (c.toNat / 256 * 256 + b.toNat % 256)

/-- The registers (RSP's entry means nothing) and the words pushed, the top first. -/
abbrev SL := (Nat → UInt64) × List UInt64

/-- One instruction, at most `cap` words pushed; `sp` is RSP with none. -/
def slStep (sp : UInt64) (cap : Nat) : Instr → SL → Option SL
  | .push r, (R, st) => if r ≠ 4 ∧ st.length < cap then some (R, R r :: st) else none
  | .pop r, (R, w :: st) => if r ≠ 4 then some (upd R r w, st) else none
  | .movRR d s, (R, st) => if d ≠ 4 ∧ s ≠ 4 then some (upd R d (R s), st) else
      if d ≠ 4 then some (upd R d (sp - UInt64.ofNat (8 * st.length)), st) else none
  | .shImm k d n, (R, st) => if d ≠ 4 then some (upd R d (k.val (R d) n.toUInt64), st) else none
  | .movImm32 d i, (R, st) => if d ≠ 4 then some (upd R d i, st) else none
  | .movImmZ d i, (R, st) => if d ≠ 4 then some (upd R d i.toUInt64, st) else none
  | .xor32 d s, (R, st) => if d ≠ 4 ∧ s ≠ 4 then some (upd R d ((R d ^^^ R s) &&& 0xFFFFFFFF), st) else none
  | .alu op d s, (R, st) => if op ≠ .cmp ∧ d ≠ 4 ∧ s ≠ 4 then some (upd R d (op.val (R d) (R s)), st) else none
  | .xchg d s, (R, st) => if d ≠ 4 ∧ s ≠ 4 then some (upd (upd R d (R s)) s (R d), st) else none
  | .leaX d b i s x, (R, st) => if d ≠ 4 ∧ b ≠ 4 ∧ i ≠ 4 then some (upd R d (R b + (R i <<< UInt64.ofNat s) + x), st) else none
  | .leaI d i s x, (R, st) => if d ≠ 4 ∧ i ≠ 4 then some (upd R d ((R i <<< UInt64.ofNat s) + x), st) else none
  | .and32 d i, (R, st) => if d ≠ 4 then some (upd R d ((R d).toUInt32 &&& i).toUInt64, st) else none
  | .movImm d i, (R, st) => if d ≠ 4 then some (upd R d i, st) else none
  | .aluImm op d i, (R, st) => if op ≠ .cmp ∧ d ≠ 4 then some (upd R d (op.val (R d) i), st) else
      if op = .add ∧ d = 4 ∧ i = 8 ∧ st ≠ [] then some (R, st.tail) else
      if op = .add ∧ d = 4 ∧ i = 32 ∧ 4 ≤ st.length then some (R, st.drop 4) else
      if op = .add ∧ d = 4 ∧ i = 16 ∧ 2 ≤ st.length then some (R, st.drop 2) else none
  | .mov32 d s, (R, st) => if d ≠ 4 ∧ s ≠ 4 then some (upd R d (R s &&& 0xFFFFFFFF), st) else none
  -- a word of those pushed
  | .load d b i, (R, st) => if d ≠ 4 ∧ b = 4 ∧ i.toNat % 8 = 0 then st[i.toNat / 8]?.map fun w => (upd R d w, st) else none
  | .store b i s, (R, st) => if b = 4 ∧ s ≠ 4 ∧ i.toNat % 8 = 0 ∧ i.toNat / 8 < st.length then
      some (R, st.set (i.toNat / 8) (R s)) else none
  | .storeI b i v, (R, st) => if b = 4 ∧ i.toNat % 8 = 0 ∧ i.toNat / 8 < st.length then
      some (R, st.set (i.toNat / 8) v) else none
  -- the third word down
  | .lea d b i, (R, x :: y :: w :: st) => if d ≠ 4 ∧ b = 4 ∧ i = 16 then
      some (upd R d (sp - UInt64.ofNat (8 * (st.length + 1))), x :: y :: w :: st) else none
  | .storeN n b i s, (R, x :: y :: w :: st) => if n = 1 ∧ b = 4 ∧ i = 16 ∧ s ≠ 4 then
      some (R, x :: y :: lowb w (R s) :: st) else none
  | _, _ => none

def slRun (sp : UInt64) (cap : Nat) : List Instr → SL → Option SL
  | [], s => some s
  | i :: is, s => (slStep sp cap i s).bind (slRun sp cap is)

/-- `l` decodes to `is`, whatever follows it. -/
inductive Dec : List UInt8 → List Instr → Prop
  | nil : Dec [] []
  | cons {l : List UInt8} {i is} (n : Nat) : n ≤ l.length →
      (∀ here rest, fetch here (l.take n ++ rest) = some (i, n)) → Dec (l.drop n) is → Dec l (i :: is)

/-- The words `st` are in memory, below `sp`. -/
def Words (M : Nat → UInt8) (sp : UInt64) : List UInt64 → Prop
  | [] => True
  | w :: st => read64 M (sp - UInt64.ofNat (8 * (st.length + 1))) = w ∧ Words M sp st

/-- The machine is at the line's state `x`, memory `M0` but for the `8 * cap` bytes below `sp`. -/
structure SAt (sp : UInt64) (M0 : Nat → UInt8) (cap : Nat) (x : SL) (m : X) : Prop where
  regs : ∀ p, p ≠ 4 → m.reg p = x.1 p
  rsp : m.reg 4 = sp - UInt64.ofNat (8 * x.2.length)
  words : Words m.mem sp x.2
  len : x.2.length ≤ cap
  oth : ∀ a : Nat, a + 8 * cap < sp.toNat ∨ sp.toNat ≤ a → m.mem a = M0 a

theorem SAt.reg {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} {m m' : X} (h : SAt sp M0 cap (R, st) m)
    {d : Nat} {v : UInt64} (hd : d ≠ 4) (hr : m'.reg = upd m.reg d v) (hm : m'.mem = m.mem) : SAt sp M0 cap (upd R d v, st) m' :=
  ⟨fun p hp => by rw [hr]; simp only [upd]; split <;> first | rfl | exact h.regs p hp,
    by rw [hr, upd_ne (Ne.symm hd)]; exact h.rsp, by rw [hm]; exact h.words, h.len, by rw [hm]; exact h.oth⟩

theorem SAt.same {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} {x : SL} {m m' : X} (h : SAt sp M0 cap x m)
    (hr : m'.reg = m.reg) (hm : m'.mem = m.mem) : SAt sp M0 cap x m' :=
  ⟨by rw [hr]; exact h.regs, by rw [hr]; exact h.rsp, by rw [hm]; exact h.words, h.len, by rw [hm]; exact h.oth⟩

theorem down_toNat {sp : UInt64} {n : Nat} (h : n ≤ sp.toNat) : (sp - UInt64.ofNat n).toNat = sp.toNat - n := by
  have := toNat_lt64 sp
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow]; omega

theorem Words.congr {M M' : Nat → UInt8} {sp : UInt64} : ∀ {st : List UInt64}, 8 * st.length ≤ sp.toNat →
    (∀ a : Nat, sp.toNat - 8 * st.length ≤ a → a < sp.toNat → M' a = M a) → Words M sp st → Words M' sp st
  | [], _, _, _ => trivial
  | w :: st, hs, h, hw => by
    have := toNat_lt64 sp
    simp only [List.length_cons] at hs h
    refine ⟨?_, Words.congr (by omega) (fun a h1 h2 => h a (by omega) h2) hw.2⟩
    rw [rd_congr (M' := M) (by rw [down_toNat (by omega)]; omega) fun x h1 h2 => h x
      (by rw [down_toNat (by omega)] at h1; omega) (by rw [down_toNat (by omega)] at h2; omega)]
    exact hw.1

theorem byte0 (M : Nat → UInt8) (a : UInt64) : (read64 M a).toUInt8 = M a.toNat := by
  apply UInt8.toNat_inj.mp
  have := (M a.toNat).toNat_lt
  simp only [read64, UInt64.add_zero, UInt64.toNat_toUInt8, UInt64.toNat_ofNat', Nat.reducePow]
  omega

/-- A byte written over a word's low one. -/
theorem read64_low (M : Nat → UInt8) (a v : UInt64) :
    read64 (writeN M a v 1) a = lowb (read64 M a) v := by
  have e : ∀ i : UInt64, i.toNat < 8 → i ≠ 0 → writeN M a v 1 (a + i).toNat = M (a + i).toNat := fun i hi h0 => by
    unfold writeN
    rw [ite_eq_right]
    rintro ⟨h1, _⟩
    rw [UInt64.ofNat_toNat, add_sub_left'] at h1
    exact h0 (UInt64.toNat_inj.mp (by simp only [UInt64.toNat_zero]; omega))
  have e0 : writeN M a v 1 (a + 0).toNat = v.toUInt8 := by
    unfold writeN
    rw [ite_eq_left ⟨by rw [UInt64.ofNat_toNat, add_sub_left']; decide, toNat_lt64 _⟩, UInt64.ofNat_toNat, add_sub_left']
    simp
  apply UInt64.toNat_inj.mp
  have := fun i => (M (a + i).toNat).toNat_lt
  have b0 := this 0; have b1 := this 1; have b2 := this 2; have b3 := this 3
  have b4 := this 4; have b5 := this 5; have b6 := this 6; have b7 := this 7
  have hv := toNat_lt64 v
  unfold lowb read64
  simp only [e0, e 1 (by decide) (by decide), e 2 (by decide) (by decide), e 3 (by decide) (by decide),
    e 4 (by decide) (by decide), e 5 (by decide) (by decide), e 6 (by decide) (by decide), e 7 (by decide) (by decide),
    UInt64.toNat_ofNat', UInt64.toNat_toUInt8, Nat.reducePow]
  omega

theorem writeN1_other (M : Nat → UInt8) (a v : UInt64) {x : Nat} (h : x ≠ a.toNat) : writeN M a v 1 x = M x := by
  unfold writeN
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  have := toNat_lt64 a
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow] at h1 h2
  omega

/-- The word at depth `xs.length` written over. -/
theorem Words.setAt {M : Nat → UInt8} {sp y w : UInt64} : ∀ {xs ys : List UInt64}, 8 * (xs.length + ys.length + 1) ≤ sp.toNat →
    Words M sp (xs ++ y :: ys) → Words (write64 M (sp - UInt64.ofNat (8 * (ys.length + 1))) w) sp (xs ++ w :: ys)
  | [], ys, hl, h => by
    have := toNat_lt64 sp
    have e := down_toNat (sp := sp) (n := 8 * (ys.length + 1)) (by simp only [List.length_nil] at hl; omega)
    simp only [List.length_nil] at hl
    refine ⟨read64_write64 _ _ _, Words.congr (by omega) (fun a h1 h2 => ?_) h.2⟩
    exact wr_byte _ _ (by omega) (by omega)
  | x :: xs, ys, hl, h => by
    have := toNat_lt64 sp
    simp only [List.length_cons] at hl
    have e := down_toNat (sp := sp) (n := 8 * (ys.length + 1)) (by omega)
    have e2 := down_toNat (sp := sp) (n := 8 * ((xs ++ y :: ys).length + 1)) (by simp only [List.length_append, List.length_cons]; omega)
    have e4 : (xs ++ y :: ys).length = xs.length + (ys.length + 1) := by simp only [List.length_append, List.length_cons]
    refine ⟨?_, Words.setAt (by omega) h.2⟩
    have e3 : (xs ++ w :: ys).length = (xs ++ y :: ys).length := by simp only [List.length_append, List.length_cons]
    show read64 _ (sp - UInt64.ofNat (8 * ((xs ++ w :: ys).length + 1))) = x
    rw [e3, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.1

theorem SAt.setAt {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {m m' : X} {R : Nat → UInt64} {xs ys : List UInt64} {y w : UInt64} (hc : 8 * cap ≤ sp.toNat) (h : SAt sp M cap (R, xs ++ y :: ys) m)
    (hr : m'.reg = m.reg) (hm : m'.mem = write64 m.mem (m.reg 4 + UInt64.ofNat (8 * xs.length)) w) :
    SAt sp M cap (R, xs ++ w :: ys) m' := by
  have hl := h.len
  have hsp := h.rsp
  have := toNat_lt64 sp
  simp only [List.length_append, List.length_cons] at hl hsp
  have ea : m.reg 4 + UInt64.ofNat (8 * xs.length) = sp - UInt64.ofNat (8 * (ys.length + 1)) := by
    rw [hsp]; apply u64_eq
    rw [UInt64.toNat_add, down_toNat (by omega), down_toNat (by omega), UInt64.toNat_ofNat']
    omega
  rw [ea] at hm
  have e := down_toNat (sp := sp) (n := 8 * (ys.length + 1)) (by omega)
  refine ⟨fun p hp => by rw [hr]; exact h.regs p hp, by simp only [List.length_append, List.length_cons]; rw [hr]; exact hsp,
    by rw [hm]; exact Words.setAt (by omega) h.words, by simp only [List.length_append, List.length_cons]; exact hl, fun a ha => ?_⟩
  rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.oth a ha

theorem list_split {α : Type} : ∀ {st : List α} {k : Nat}, (h : k < st.length) → st = st.take k ++ st[k] :: st.drop (k + 1)
  | _ :: _, 0, _ => rfl
  | x :: st, k + 1, h => congrArg (x :: ·) (list_split (st := st) (k := k) (by simpa using h))
theorem list_set {α : Type} {w : α} : ∀ {st : List α} {k : Nat}, k < st.length → st.set k w = st.take k ++ w :: st.drop (k + 1)
  | _ :: _, 0, _ => rfl
  | x :: st, k + 1, h => congrArg (x :: ·) (list_set (st := st) (k := k) (by simpa using h))

/-- The `k`-th word from the top. -/
theorem Words.get {M : Nat → UInt8} {sp w : UInt64} : ∀ {st : List UInt64} {k : Nat}, 8 * st.length ≤ sp.toNat → Words M sp st →
    st[k]? = some w → read64 M (sp - UInt64.ofNat (8 * st.length) + UInt64.ofNat (8 * k)) = w
  | x :: st, 0, _, h, e => by
    cases e; rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero]; exact h.1
  | x :: st, k + 1, hl, h, e => by
    simp only [List.length_cons] at hl ⊢
    have := toNat_lt64 sp
    rw [show sp - UInt64.ofNat (8 * (st.length + 1)) + UInt64.ofNat (8 * (k + 1)) = sp - UInt64.ofNat (8 * st.length) + UInt64.ofNat (8 * k) by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, down_toNat (by omega), down_toNat (by omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      omega]
    exact Words.get (by omega) h.2 (by simpa using e)

/-- `sub rsp, 32`: four words, whatever they are. -/
theorem SAt.sub32 {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} {m m' : X} (hc : 8 * cap ≤ sp.toNat)
    (h : SAt sp M0 cap (R, st) m) (hl : st.length + 4 ≤ cap) (hr : m'.reg = upd m.reg 4 (m.reg 4 - 32)) (hm : m'.mem = m.mem) :
    ∃ w0 w1 w2 w3, SAt sp M0 cap (R, w0 :: w1 :: w2 :: w3 :: st) m' := by
  refine ⟨read64 m'.mem (sp - UInt64.ofNat (8 * (st.length + 4))), read64 m'.mem (sp - UInt64.ofNat (8 * (st.length + 3))), read64 m'.mem (sp - UInt64.ofNat (8 * (st.length + 2))), read64 m'.mem (sp - UInt64.ofNat (8 * (st.length + 1))),
    fun p hp => by rw [hr, upd_ne hp]; exact h.regs p hp, ?_, ?_, by simp only [List.length_cons]; omega, fun a ha => by rw [hm]; exact h.oth a ha⟩
  · rw [hr, upd_eq, h.rsp, sub_sub']
    simp only [List.length_cons]
    rw [show 8 * (st.length + 1 + 1 + 1 + 1) = 8 * st.length + 32 by omega, UInt64.ofNat_add]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, hm ▸ h.words⟩

/-- One instruction of a line. -/
theorem sl_step {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} (hc : 8 * cap ≤ sp.toNat) {i : Instr} {x x' : SL} {m : X}
    (hx : slStep sp cap i x = some x') (h : SAt sp M0 cap x m) (next : Nat) :
    (∃ m', Exec next i m m') ∧ ∀ m', Exec next i m m' → m'.rip = next ∧ SAt sp M0 cap x' m' := by
  obtain ⟨R, st⟩ := x
  obtain ⟨regs, rsp, words, len, oth⟩ := h
  have hlt := toNat_lt64 sp
  dsimp only at regs rsp words len
  -- a register written
  have reg1 : ∀ {d : Nat} {v w : UInt64} {m' : X}, d ≠ 4 → v = w → m'.reg = upd m.reg d v → m'.mem = m.mem →
      SAt sp M0 cap (upd R d w, st) m' := fun hd e hr hm =>
    ⟨fun p hp => by rw [hr, e]; simp only [upd]; split <;> first | rfl | exact regs p hp,
      by rw [hr, upd_ne (Ne.symm hd)]; exact rsp, by rw [hm]; exact words, len, by rw [hm]; exact oth⟩
  have e16 : ∀ {x y w : UInt64} (st : List UInt64), m.reg 4 = sp - UInt64.ofNat (8 * (x :: y :: w :: st).length) →
      m.reg 4 + 16 = sp - UInt64.ofNat (8 * (st.length + 1)) := fun st rsp => by
    rw [rsp]; simp only [List.length_cons]
    rw [show 8 * (st.length + 1 + 1 + 1) = 8 * (st.length + 1) + 16 by omega, UInt64.ofNat_add, ← sub_sub']
    exact UInt64.sub_add_cancel _ _
  cases i <;> simp only [slStep] at hx <;> first | (cases hx; done) | skip
  case push r =>
    split at hx <;> cases hx
    rename_i h
    refine ⟨⟨_, .push⟩, fun m' h' => ?_⟩
    cases h'
    have e : m.reg 4 - 8 = sp - UInt64.ofNat (8 * (st.length + 1)) := by
      rw [rsp, sub_sub', show 8 * (st.length + 1) = 8 * st.length + 8 by omega, UInt64.ofNat_add]; rfl
    have ea := down_toNat (sp := sp) (n := 8 * (st.length + 1)) (by omega)
    refine ⟨rfl, fun p hp => by show upd _ _ _ p = _; rw [upd_ne hp]; exact regs p hp, e, ⟨?_, ?_⟩, h.2, fun a ha => ?_⟩
    · show read64 (write64 _ _ _) _ = _
      rw [e, read64_write64]; exact regs r h.1
    · refine words.congr (by omega) fun a h1 h2 => ?_
      show write64 _ _ _ a = _
      rw [e, wr_byte _ _ (by omega) (by omega)]
    · show write64 _ _ _ a = _
      rw [e, wr_byte _ _ (by omega) (by omega)]; exact oth a ha
  case pop r =>
    cases st with
    | nil => cases hx
    | cons w st =>
      simp only at hx
      split at hx <;> cases hx
      rename_i h
      refine ⟨⟨_, .pop h⟩, fun m' h' => ?_⟩
      cases h'
      simp only [List.length_cons] at rsp len
      refine ⟨rfl, fun p hp => ?_, ?_, words.2, by dsimp only; omega, oth⟩
      · simp only [upd, hp, ↓reduceIte]
        split
        · rw [rsp]; exact words.1
        · exact regs p hp
      · show upd (upd _ _ _) _ _ 4 = _
        rw [upd_ne (Ne.symm h), upd_eq, rsp, show 8 * (st.length + 1) = 8 * st.length + 8 by omega, UInt64.ofNat_add,
          ← sub_sub']
        exact UInt64.sub_add_cancel _ _
  case movRR d s =>
    split at hx
    · rename_i h
      cases hx
      exact ⟨⟨_, .movRR⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h.1 (regs s h.2) rfl rfl⟩⟩
    · rename_i h
      split at hx <;> cases hx
      rename_i h1
      have : s = 4 := Classical.byContradiction fun h2 => h ⟨h1, h2⟩
      subst this
      exact ⟨⟨_, .movRR⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h1 rsp rfl rfl⟩⟩
  case mov32 d s =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .mov32⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h.1 (by rw [regs s h.2]) rfl rfl⟩⟩
  case store b i s =>
    split at hx <;> cases hx
    rename_i h
    obtain ⟨rfl, h4, h8, hk⟩ := h
    refine ⟨⟨_, .store⟩, fun m' h' => ?_⟩
    cases h'
    refine ⟨rfl, ?_⟩
    have hS : SAt sp M0 cap (R, st) m := ⟨regs, rsp, words, len, oth⟩
    rw [list_split hk] at hS
    have := hS.setAt (m' := { m with rip := next, mem := write64 m.mem (m.reg 4 + i) (m.reg s) }) (w := m.reg s) hc rfl (by
      show write64 _ _ _ = _
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), show 8 * (i.toNat / 8) = i.toNat by omega, UInt64.ofNat_toNat])
    rw [list_set hk, ← regs s h4]; exact this
  case storeI b i v =>
    split at hx <;> cases hx
    rename_i h
    obtain ⟨rfl, h8, hk⟩ := h
    refine ⟨⟨_, .storeI⟩, fun m' h' => ?_⟩
    cases h'
    refine ⟨rfl, ?_⟩
    have hS : SAt sp M0 cap (R, st) m := ⟨regs, rsp, words, len, oth⟩
    rw [list_split hk] at hS
    have := hS.setAt (m' := { m with rip := next, mem := write64 m.mem (m.reg 4 + i) v }) (w := v) hc rfl (by
      show write64 _ _ _ = _
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), show 8 * (i.toNat / 8) = i.toNat by omega, UInt64.ofNat_toNat])
    rw [list_set hk]; exact this
  case shImm k d n =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .shImm (zf := false) (sf := false) (cf := false) (of := false)⟩,
      fun m' h' => by cases h'; exact ⟨rfl, reg1 h (by rw [regs d h]) rfl rfl⟩⟩
  case movImm32 d i =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .movImm32⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h rfl rfl rfl⟩⟩
  case movImmZ d i =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .movImmZ⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h rfl rfl rfl⟩⟩
  case xor32 d s =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .xor32⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h.1 (by rw [regs d h.1, regs s h.2]) rfl rfl⟩⟩
  case alu op d s =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .alu h.1⟩, fun m' h' => by
      cases h' with
      | alu => exact ⟨rfl, reg1 h.2.1 (by rw [regs d h.2.1, regs s h.2.2]) rfl rfl⟩
      | cmp => exact absurd rfl h.1⟩
  case leaX d b i s y =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .leaX⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h.1 (by rw [regs b h.2.1, regs i h.2.2]) rfl rfl⟩⟩
  case leaI d i s y =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .leaI⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h.1 (by rw [regs i h.2]) rfl rfl⟩⟩
  case and32 d i =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .and32⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h (by rw [regs d h]) rfl rfl⟩⟩
  case xchg d s =>
    split at hx <;> cases hx
    rename_i h
    refine ⟨⟨_, .xchg⟩, fun m' h' => ?_⟩
    cases h'
    refine ⟨rfl, fun p hp => ?_, ?_, words, len, oth⟩
    · simp only [upd]; split
      · exact regs d h.1
      · split
        · exact regs s h.2
        · exact regs p hp
    · show upd (upd _ _ _) _ _ 4 = _; rw [upd_ne (Ne.symm h.2), upd_ne (Ne.symm h.1)]; exact rsp
  case movImm d i =>
    split at hx <;> cases hx
    rename_i h
    exact ⟨⟨_, .movImm⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h rfl rfl rfl⟩⟩
  case aluImm op d i =>
    split at hx
    · rename_i h
      cases hx
      exact ⟨⟨_, .aluImm h.1⟩, fun m' h' => by
        cases h' with
        | aluImm => exact ⟨rfl, reg1 h.2 (by rw [regs d h.2]) rfl rfl⟩
        | cmpImm => exact absurd rfl h.1⟩
    split at hx
    rotate_left
    · split at hx
      rotate_left
      · split at hx <;> cases hx
        rename_i h
        obtain ⟨rfl, rfl, rfl, hl⟩ := h
        refine ⟨⟨_, .aluImm (by decide)⟩, fun m' h' => ?_⟩
        cases h'
        match st, hl with
        | _ :: _ :: st, _ =>
          simp only [List.length_cons] at rsp len
          refine ⟨rfl, fun p hp => ?_, ?_, words.2.2, by simp only [List.drop_succ_cons, List.drop_zero]; omega, oth⟩
          · show upd m.reg 4 (m.reg 4 + 16) p = _; rw [upd_ne hp]; exact regs p hp
          · show upd m.reg 4 (m.reg 4 + 16) 4 = _
            rw [upd_eq, rsp, show 8 * (st.length + 1 + 1) = 8 * st.length + 16 by omega, UInt64.ofNat_add, ← sub_sub']
            exact UInt64.sub_add_cancel _ _
      cases hx
      rename_i h
      obtain ⟨rfl, rfl, rfl, hl⟩ := h
      refine ⟨⟨_, .aluImm (by decide)⟩, fun m' h' => ?_⟩
      cases h'
      match st, hl with
      | _ :: _ :: _ :: _ :: st, _ =>
        simp only [List.length_cons] at rsp len
        refine ⟨rfl, fun p hp => ?_, ?_, words.2.2.2.2, by simp only [List.drop_succ_cons, List.drop_zero]; omega, oth⟩
        · show upd m.reg 4 (m.reg 4 + 32) p = _; rw [upd_ne hp]; exact regs p hp
        · show upd m.reg 4 (m.reg 4 + 32) 4 = _
          rw [upd_eq, rsp, show 8 * (st.length + 1 + 1 + 1 + 1) = 8 * st.length + 32 by omega, UInt64.ofNat_add, ← sub_sub']
          exact UInt64.sub_add_cancel _ _
    cases hx
    rename_i h
    cases st with
    | nil => exact absurd rfl h.2.2.2
    | cons w st =>
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      dsimp only [List.tail_cons] at *
      refine ⟨⟨_, .aluImm (by decide)⟩, fun m' h' => ?_⟩
      cases h'
      simp only [List.length_cons] at rsp len
      refine ⟨rfl, fun p hp => ?_, ?_, words.2, by dsimp only; omega, oth⟩
      · show upd m.reg 4 (m.reg 4 + 8) p = _; rw [upd_ne hp]; exact regs p hp
      · show upd m.reg 4 (m.reg 4 + 8) 4 = _
        rw [upd_eq, rsp, show 8 * (st.length + 1) = 8 * st.length + 8 by omega, UInt64.ofNat_add, ← sub_sub']
        exact UInt64.sub_add_cancel _ _
  case load d base i =>
    split at hx
    · rename_i h
      obtain ⟨h, rfl, h8⟩ := h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
      have := words.get (by omega) hw
      rw [← rsp, show 8 * (i.toNat / 8) = i.toNat by omega, UInt64.ofNat_toNat] at this
      exact ⟨⟨_, .load⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h this rfl rfl⟩⟩
    · cases hx
  case lea d base i =>
    rcases st with _ | ⟨x, _ | ⟨y, _ | ⟨w, st⟩⟩⟩ <;> first | (cases hx; done) | skip
    simp only at hx
    split at hx <;> cases hx
    rename_i h
    have e16 := e16 st rsp
    obtain ⟨h, rfl, rfl⟩ := h
    exact ⟨⟨_, .lea⟩, fun m' h' => by cases h'; exact ⟨rfl, reg1 h e16 rfl rfl⟩⟩
  case storeN n base i s =>
    rcases st with _ | ⟨x, _ | ⟨y, _ | ⟨w, st⟩⟩⟩ <;> first | (cases hx; done) | skip
    simp only at hx
    split at hx <;> cases hx
    rename_i h
    have e16 := e16 st rsp
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    refine ⟨⟨_, .storeN⟩, fun m' h' => ?_⟩
    cases h'
    simp only [List.length_cons] at rsp len
    have ea := down_toNat (sp := sp) (n := 8 * (st.length + 1)) (by omega)
    have ea1 := down_toNat (sp := sp) (n := 8 * (st.length + 1 + 1)) (by omega)
    have ea2 := down_toNat (sp := sp) (n := 8 * (st.length + 1 + 1 + 1)) (by omega)
    have q : ∀ {x : Nat}, x ≠ sp.toNat - 8 * (st.length + 1) →
        writeN m.mem (m.reg 4 + 16) (m.reg s) 1 x = m.mem x := fun h => by
      rw [e16]; exact writeN1_other _ _ _ (by rw [ea]; exact h)
    refine ⟨rfl, regs, rsp, ⟨?_, ?_, ?_, ?_⟩, len, fun a ha => ?_⟩
    · exact (rd_congr (by simp only [List.length_cons]; omega) fun x h1 h2 => q (by simp only [List.length_cons] at h1 h2; omega)).trans words.1
    · exact (rd_congr (by simp only [List.length_cons]; omega) fun x h1 h2 => q (by simp only [List.length_cons] at h1 h2; omega)).trans words.2.1
    · show read64 (writeN _ _ _ _) _ = _
      rw [e16, read64_low, words.2.2.1, regs s h]
    · exact words.2.2.2.congr (by omega) fun x h1 h2 => q (by omega)
    · exact (q (by omega)).trans (oth a ha)

/-- A line, run. -/
theorem sl_run {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} (hc : 8 * cap ≤ sp.toNat) {code : List UInt8} {base : Nat} :
    ∀ {is : List Instr} {l : List UInt8} {x x' : SL} {m : X} {a : Nat} {rest : List UInt8}, Dec l is →
      slRun sp cap is x = some x' → base ≤ a → code.drop (a - base) = l ++ rest → m.rip = a → SAt sp M0 cap x m →
      Reaches code base (fun m' => m'.rip = a + l.length ∧ SAt sp M0 cap x' m') m
  | [], _, _, _, _, _, _, .nil, hx, _, _, hm, h => by cases hx; exact .done ⟨hm, h⟩
  | i :: is, l, x, x', m, a, rest, .cons n hn hf hd, hx, hb, hc', hm, h => by
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨ex, all⟩ := sl_step hc hy h (a + n)
    have e : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
    have ln : (l.take n).length = n := by rw [List.length_take]; omega
    have hc2 : code.drop (a - base) = l.take n ++ (l.drop n ++ rest) := by
      rw [← List.append_assoc, List.take_append_drop]; exact hc'
    refine Reaches.atF hm hb (by rw [hc2]; exact hf _ _) ex fun m1 h1 => ?_
    obtain ⟨r1, s1⟩ := all m1 h1
    have := drop_at hb hc2
    rw [ln] at this
    refine (sl_run hc hd hx (by omega) this r1 s1).mono fun m' ⟨r', s'⟩ => ⟨?_, s'⟩
    rw [r', List.length_drop]; omega

/-! ## The templates' lines -/

/-- Decodes a line, one instruction after another. -/
macro "dec" : tactic => `(tactic| repeat first
  | exact .nil
  | refine .cons 1 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 2 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 3 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 4 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 5 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 6 (by decide) (fun _ _ => rfl) ?_
  | refine .cons 7 (by decide) (fun _ _ => rfl) ?_)

def SysK.preI : SysK → List Instr
  | .three => [.push 6, .push 7, .push 2, .push 8, .push 9, .movRR 0 6, .shImm .sar 0 1, .shImm .sar 7 1,
      .movRR 6 8, .shImm .sar 6 1, .movRR 2 9, .shImm .sar 2 1, .push 10, .xor32 10 10, .xor32 8 8, .xor32 9 9,
      .push 1, .push 11]
  | .six => [.push 6, .push 7, .push 8, .push 9, .push 2, .push 10, .movRR 0 6, .movRR 6 8, .movRR 10 3, .movRR 8 1,
      .xchg 2 9, .shImm .sar 0 1, .shImm .sar 7 1, .shImm .sar 6 1, .shImm .sar 2 1, .shImm .sar 10 1,
      .shImm .sar 8 1, .shImm .sar 9 1, .push 1, .push 11]
  | .mapS => [.push 7, .push 2, .push 8, .push 9, .push 10, .push 11, .movImmZ 0 9, .alu .xor 7 7, .shImm .sar 6 1,
      .movImmZ 2 3, .movImmZ 10 33, .movImm32 8 0xFFFFFFFFFFFFFFFF, .alu .xor 9 9, .push 1, .push 11]
  | .raw => [.push 7, .push 2, .push 8, .push 9, .movRR 0 6, .shImm .sar 0 1, .movRR 6 8, .movRR 2 9, .push 10,
      .xor32 10 10, .xor32 8 8, .xor32 9 9, .push 1, .push 11]
def SysK.postI : SysK → List Instr
  | .three => [.pop 11, .pop 1, .pop 10, .alu .add 0 0, .movRR 6 0, .pop 9, .pop 8, .pop 2, .pop 7, .aluImm .add 4 8]
  | .six => [.pop 11, .pop 1, .alu .add 0 0, .movRR 6 0, .pop 10, .pop 2, .pop 9, .pop 8, .pop 7, .aluImm .add 4 8]
  | .mapS => [.pop 11, .pop 1, .alu .add 0 0, .movRR 6 0, .pop 11, .pop 10, .pop 9, .pop 8, .pop 2, .pop 7]
  | .raw => [.pop 11, .pop 1, .pop 10, .movRR 6 0, .pop 9, .pop 8, .pop 2, .pop 7]

theorem pre_dec (k : SysK) : Dec k.pre k.preI := by cases k <;> dec
theorem post_dec (k : SysK) : Dec k.post k.postI := by cases k <;> dec

def serialPreI : List Instr := [.push 6, .push 7, .push 2, .load 0 4 16, .shImm .sar 0 1, .storeN 1 4 16 0, .movImm32 7 1,
  .lea 6 4 16, .movImm32 2 1, .movImm32 0 1, .push 1, .push 11]
def serialPostI : List Instr := [.pop 11, .pop 1, .pop 2, .pop 7, .pop 6]
theorem serialPre_dec : Dec serialPre serialPreI := by dec
theorem serialPost_dec : Dec serialPost serialPostI := by dec
def exitPreI : List Instr := [.movRR 7 6, .shImm .sar 7 1, .movImm32 0 231]
theorem exitPre_dec : Dec exitPre exitPreI := by dec

/-- The registers of a call. -/
def kcallR (R : Nat → UInt64) : KCall := ⟨R 0, R 7, R 6, R 2, R 10, R 8, R 9⟩

theorem xor0 (a : UInt64) : (a ^^^ a) &&& 0xFFFFFFFF = 0 := by rw [UInt64.xor_self]; rfl

/-- Register `p` (not RAX, not RSI) has its first value again. -/
macro "regs_back " p:ident h0:ident h6:ident : tactic => `(tactic| (
  by_cases h1 : $p = 1
  · subst h1; rfl
  by_cases h2 : $p = 2
  · subst h2; rfl
  by_cases h7 : $p = 7
  · subst h7; rfl
  by_cases h8 : $p = 8
  · subst h8; rfl
  by_cases h9 : $p = 9
  · subst h9; rfl
  by_cases h10 : $p = 10
  · subst h10; rfl
  by_cases h11 : $p = 11
  · subst h11; rfl
  simp only [upd, $h0:ident, $h6:ident, h1, h2, h7, h8, h9, h10, h11, ↓reduceIte]))

/-- Up to the call, and from it: what `k` asks, and then every register back but V0 and VR. -/
theorem sysk_eval (k : SysK) (sp : UInt64) (R : Nat → UInt64) : ∃ R1 st, slRun sp 8 k.preI (R, []) = some (R1, st) ∧
    kcallR R1 = k.call (fun v => R ((phys v).getD 0)) ∧
    ∀ c r11 w, ∃ R2, slRun sp 8 k.postI (upd (upd (upd R1 1 c) 11 r11) 0 w, st) = some (R2, []) ∧
      R2 0 = k.res w ∧ R2 6 = k.res w ∧ ∀ p, p ≠ 0 → p ≠ 6 → R2 p = R p := by
  cases k <;> refine ⟨_, _, rfl, ?_, fun c r11 w => ⟨_, rfl, rfl, rfl, fun p h0 h6 => ?_⟩⟩
  all_goals first
    | (refine KCall.mk.injEq .. ▸ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | exact xor0 _ | exact UInt64.xor_self)
    | regs_back p h0 h6

theorem fetch_syscall (here : Nat) (rest : List UInt8) : fetch here (syscallT ++ rest) = some (.syscall, 2) := by
  cases rest <;> rfl

variable {κ : Nat → Ans} {code : List UInt8} {base a b : Nat} {m : X} {l : List KEv}

/-- The bytes outside `n` below RSP. -/
def Below (m : X) (n : Nat) (x : Nat) : Prop := x + n < (m.reg 4).toNat ∨ (m.reg 4).toNat ≤ x

/-- The state with nothing pushed. -/
theorem SAt.start (m : X) (cap : Nat) : SAt (m.reg 4) m.mem cap (m.reg, []) m :=
  ⟨fun _ _ => rfl, (UInt64.sub_zero _).symm, trivial, Nat.zero_le _, fun _ _ => rfl⟩

/-- The kernel's answer at a call. -/
theorem SAt.call {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} {m : X} (h : SAt sp M0 cap (R, st) m)
    (hc : 8 * cap ≤ sp.toNat) {A : Ans} (hw : ∀ x, x < sp.toNat → sp.toNat ≤ x + 8 * cap → A.wr x = none)
    {m' : X} {c r11 : UInt64} (hr : m'.reg = upd (upd (upd m.reg 1 c) 11 r11) 0 A.ret) (hm : m'.mem = A.put m.mem) :
    SAt sp (A.put M0) cap (upd (upd (upd R 1 c) 11 r11) 0 A.ret, st) m' := by
  have hl := h.len
  dsimp only at hl
  refine ⟨fun p hp => ?_, ?_, ?_, hl, fun x hx => ?_⟩
  · rw [hr]; simp only [upd, h.regs p hp]
  · rw [hr, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide)]; exact h.rsp
  · refine h.words.congr (by dsimp only; omega) fun x h1 h2 => ?_
    dsimp only at h1
    rw [hm]; unfold Ans.put; rw [hw x h2 (by omega)]; rfl
  · rw [hm]; unfold Ans.put; rw [h.oth x hx]

theorem Ans.on_ret {a : Ans} {c : KCall} : (a.on c).ret = a.ret := by unfold Ans.on; split <;> rfl

/-- The four system-call traps: the call `k` makes, with the memory as it was but for the 64 bytes
below RSP; then the kernel's bytes, V0 and VR the result, the other registers back. -/
theorem sys_run {k : SysK} (hh : HasAt code base a (sysT k) b) (hm : m.rip = a) (hsp : 64 ≤ (m.reg 4).toNat)
    (hn : (k.call (fun v => m.reg ((phys v).getD 0))).ok = true)
    (hw : ∀ x, x < (m.reg 4).toNat → (m.reg 4).toNat ≤ x + 64 → (κ l.length).wr x = none) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧
      m'.sb = m.sb.after (k.call (fun v => m.reg ((phys v).getD 0))) (κ l.length).ret ∧
      (∃ M, (∀ x, Below m 64 x → M x = m.mem x) ∧ l' = .sys (k.call (fun v => m.reg ((phys v).getD 0))) M :: l) ∧
      m'.reg 0 = k.res (κ l.length).ret ∧ m'.reg 6 = k.res (κ l.length).ret ∧
      (∀ p, p ≠ 0 → p ≠ 6 → m'.reg p = m.reg p) ∧ ∀ x, Below m 64 x →
        m'.mem x = ((κ l.length).on (k.call (fun v => m.reg ((phys v).getD 0)))).put m.mem x) m l := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold sysT at he hd
  rw [List.append_assoc] at hd
  obtain ⟨R1, st, e1, ec, e2⟩ := sysk_eval k (m.reg 4) m.reg
  refine (sl_run (cap := 8) hsp (pre_dec k) e1 hb hd hm (.start m 8)).keepX.transK fun m1 ⟨⟨r1, s1⟩, f1⟩ => ?_
  have hd1 := drop_at hb hd
  have kc : m1.kcall = kcallR R1 := by
    simp only [X.kcall, kcallR, KCall.mk.injEq]
    exact ⟨s1.regs 0 (by decide), s1.regs 7 (by decide), s1.regs 6 (by decide), s1.regs 2 (by decide),
      s1.regs 10 (by decide), s1.regs 8 (by decide), s1.regs 9 (by decide)⟩
  have hs : SysAt code base m1 2 := ⟨by omega, by rw [r1, hd1]; exact fetch_syscall _ _⟩
  refine ReachesK.sys hs (by rw [kc, ec]; exact KCall.ok.comes hn) fun r11 zf sf cf of => ?_
  obtain ⟨R2, e3, q0, q6, qp⟩ := e2 (UInt64.ofNat (m1.rip + 2)) r11 (κ l.length).ret
  have s2 := s1.call hsp (fun x h1 h2 => Ans.on_wr (c := m1.kcall) (hw x h1 h2)) (c := UInt64.ofNat (m1.rip + 2)) (r11 := r11)
    (m' := m1.back 2 (κ l.length) r11 zf sf cf of) (by rw [Ans.on_ret]; rfl) rfl
  rw [kc, ec, Ans.on_ret] at s2
  have hd2 : code.drop (a + k.pre.length + 2 - base) = k.post ++ rest := by
    have h2 : code.drop (a + k.pre.length - base) = syscallT ++ (k.post ++ rest) := hd1
    exact drop_at (by omega) h2
  refine (sl_run (cap := 8) hsp (post_dec k) e3 (by omega) hd2 (by show m1.rip + 2 = _; rw [r1]) s2).keepX.monoK
    fun m' ⟨⟨r', s'⟩, f'⟩ => ⟨?_, ?_, ⟨m1.mem, fun x hx => s1.oth x hx, by rw [kc, ec]⟩, ?_, ?_, fun p h0 h6 => ?_, fun x hx => s'.oth x hx⟩
  · rw [r', he, List.length_append, List.length_append]; simp only [syscallT, List.length_cons, List.length_nil]; omega
  · rw [f'.sb]; show m1.sb.after m1.kcall _ = _; rw [kc, ec, f1.sb]
  · rw [s'.regs 0 (by decide)]; exact q0
  · rw [s'.regs 6 (by decide)]; exact q6
  · by_cases h4 : p = 4
    · subst h4; rw [s'.rsp]; exact UInt64.sub_zero _
    · rw [s'.regs p h4]; exact qp p h0 h6

/-- As far as the `syscall`, for a call that does not return. -/
theorem sysX_run {k : SysK} (hh : HasAt code base a (sysT k) b) (hm : m.rip = a) (hsp : 64 ≤ (m.reg 4).toNat) :
    Reaches code base (fun m' => SysAt code base m' 2 ∧ m'.kcall = k.call (fun v => m.reg ((phys v).getD 0)) ∧
      ∀ x, Below m 64 x → m'.mem x = m.mem x) m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold sysT at he hd
  rw [List.append_assoc] at hd
  obtain ⟨R1, st, e1, ec, _⟩ := sysk_eval k (m.reg 4) m.reg
  refine (sl_run (cap := 8) hsp (pre_dec k) e1 hb hd hm (.start m 8)).mono fun m1 ⟨r1, s1⟩ => ?_
  have hd1 := drop_at hb hd
  refine ⟨⟨by omega, by rw [r1, hd1]; exact fetch_syscall _ _⟩, ?_, fun x hx => s1.oth x hx⟩
  rw [← ec]
  simp only [X.kcall, kcallR, KCall.mk.injEq]
  exact ⟨s1.regs 0 (by decide), s1.regs 7 (by decide), s1.regs 6 (by decide), s1.regs 2 (by decide),
    s1.regs 10 (by decide), s1.regs 8 (by decide), s1.regs 9 (by decide)⟩

theorem lowb_low (c b : UInt64) : (lowb c b).toUInt8 = b.toUInt8 := by
  apply UInt8.toNat_inj.mp
  have := toNat_lt64 c
  simp only [lowb, UInt64.toNat_toUInt8, UInt64.toNat_ofNat', Nat.reducePow]; omega

theorem serial_eval (sp : UInt64) (R : Nat → UInt64) : ∃ R1 st, slRun sp 5 serialPreI (R, []) = some (R1, st ++ [lowb (R 6) (sarW (R 6) 1)]) ∧
    st.length = 4 ∧ R1 0 = 1 ∧ R1 7 = 1 ∧ R1 2 = 1 ∧ R1 6 = sp - 8 ∧
    ∀ c r11 w, ∃ R2, slRun sp 5 serialPostI (upd (upd (upd R1 1 c) 11 r11) 0 w, st ++ [lowb (R 6) (sarW (R 6) 1)]) = some (R2, []) ∧
      ∀ p, p ≠ 0 → p ≠ 6 → R2 p = R p := by
  refine ⟨_, [_, _, _, _], rfl, rfl, rfl, rfl, rfl, rfl, fun c r11 w => ⟨_, rfl, fun p h0 h6 => ?_⟩⟩
  regs_back p h0 h6

/-- The word pushed first. -/
theorem Words.last {M : Nat → UInt8} {sp w : UInt64} : ∀ {st : List UInt64}, Words M sp (st ++ [w]) → read64 M (sp - 8) = w
  | [], h => h.1
  | _ :: _, h => Words.last h.2

/-- `trap #x0300`: a `write` of one byte, V0's character, to descriptor 1. -/
theorem serial_run (hh : HasAt code base a serialT b) (hm : m.rip = a) (hsp : 40 ≤ (m.reg 4).toNat) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ m'.sb = m.sb ∧
      (∃ e, EvOk (fun _ => True) (fun _ => True) 0 (fun _ => True) (.out (sarW (m.reg 6) 1).toUInt8) e ∧ l' = e :: l) ∧
      (∀ p, p ≠ 0 → p ≠ 6 → m'.reg p = m.reg p) ∧ ∀ x, Below m 40 x → m'.mem x = m.mem x) m l := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold serialT at he hd
  rw [List.append_assoc] at hd
  obtain ⟨R1, st, e1, hst, q0, q7, q2, q6, e2⟩ := serial_eval (m.reg 4) m.reg
  refine (sl_run (cap := 5) hsp serialPre_dec e1 hb hd hm (.start m 5)).keepX.transK fun m1 ⟨⟨r1, s1⟩, f1⟩ => ?_
  have hd1 := drop_at hb hd
  have hs : SysAt code base m1 2 := ⟨by omega, by rw [r1, hd1]; exact fetch_syscall _ _⟩
  have x0 : m1.reg 0 = 1 := (s1.regs 0 (by decide)).trans q0
  have pw : ∀ x, ((κ l.length).on m1.kcall).wr x = none := fun x => by
    unfold Ans.on; rw [if_pos (show m1.kcall.nr = 1 from x0)]
  have pe : ∀ M, ((κ l.length).on m1.kcall).put M = M := fun M => by funext x; unfold Ans.put; rw [pw x]; rfl
  refine ReachesK.sys hs (KCall.ok.comes (by rw [KCall.ok, show m1.kcall.nr = 1 from x0]; rfl)) fun r11 zf sf cf of => ?_
  obtain ⟨R2, e3, qp⟩ := e2 (UInt64.ofNat (m1.rip + 2)) r11 (κ l.length).ret
  have s2 := s1.call hsp (fun x _ _ => pw x) (c := UInt64.ofNat (m1.rip + 2)) (r11 := r11)
    (m' := m1.back 2 (κ l.length) r11 zf sf cf of) (by rw [Ans.on_ret]; rfl) rfl
  rw [pe, Ans.on_ret] at s2
  have hd2 : code.drop (a + serialPre.length + 2 - base) = serialPost ++ rest := by
    have h2 : code.drop (a + serialPre.length - base) = syscallT ++ (serialPost ++ rest) := hd1
    exact drop_at (by omega) h2
  refine (sl_run (cap := 5) hsp serialPost_dec e3 (by omega) hd2 (by show m1.rip + 2 = _; rw [r1]) s2).keepX.monoK
    fun m' ⟨⟨r', s'⟩, f'⟩ => ⟨?_, ?_, ⟨.sys _ _, ⟨x0, (s1.regs 7 (by decide)).trans q7, (s1.regs 2 (by decide)).trans q2, ?_⟩, rfl⟩,
      fun p h0 h6 => ?_, fun x hx => s'.oth x hx⟩
  · rw [r', he]; rfl
  · rw [f'.sb]; show m1.sb.after m1.kcall _ = _
    rw [Bases.after, if_neg (by rw [show m1.kcall.nr = 1 from x0]; rintro ⟨h, -⟩; cases h), f1.sb]
  · show m1.mem (m1.reg 6).toNat = _
    rw [show m1.reg 6 = m.reg 4 - 8 from (s1.regs 6 (by decide)).trans q6]
    exact (byte0 _ _).symm.trans (by rw [s1.words.last, lowb_low])
  · by_cases h4 : p = 4
    · subst h4; rw [s'.rsp]; exact UInt64.sub_zero _
    · rw [s'.regs p h4]; exact qp p h0 h6

/-- `trap #x0500`, to its `syscall`. -/
theorem exit_run (hh : HasAt code base a exitT b) (hm : m.rip = a) :
    Reaches code base (fun m' => SysAt code base m' 2 ∧ m'.reg 0 = 231 ∧ m'.reg 7 = sarW (m.reg 6) 1 ∧ m'.mem = m.mem) m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold exitT at he hd
  rw [List.append_assoc] at hd
  refine (sl_run (cap := 0) (Nat.zero_le _) exitPre_dec (x := (m.reg, [])) rfl hb hd hm (.start m 0)).mono fun m1 ⟨r1, s1⟩ => ?_
  have hd1 := drop_at hb hd
  refine ⟨⟨by omega, by rw [r1, hd1]; exact fetch_syscall _ _⟩, s1.regs 0 (by decide), s1.regs 7 (by decide), ?_⟩
  funext x
  exact s1.oth x (by omega)

/-! ## The activation -/

section
variable {c : Ctx} {K : Nat → Bool} {A : Act}

/-- The call's vregs are the machine's registers. -/
theorem ARep.kcall (h : ARep c K A m) {k : SysK} (hu : ∀ v, v < k.nargs → K v = false) :
    k.call (fun v => m.reg ((phys v).getD 0)) = k.call A.s.reg := by
  have q : ∀ v p, phys v = some p → v < k.nargs → m.reg ((phys v).getD 0) = A.s.reg v := fun v p hp hv => by
    have hv' : okReg v := by unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp
    rw [hp, ← h.regs v hv' (hu v hv), vget_phys hp]; rfl
  cases k <;> simp only [SysK.call, SysK.nargs] at q ⊢
  · rw [q 0 _ rfl (by decide), q 1 _ rfl (by decide), q 2 _ rfl (by decide), q 3 _ rfl (by decide)]
  · rw [q 0 _ rfl (by decide), q 1 _ rfl (by decide), q 2 _ rfl (by decide), q 3 _ rfl (by decide),
      q 4 _ rfl (by decide), q 5 _ rfl (by decide), q 6 _ rfl (by decide)]
  · rw [q 0 _ rfl (by decide)]
  · rw [q 0 _ rfl (by decide), q 1 _ rfl (by decide), q 2 _ rfl (by decide), q 3 _ rfl (by decide)]

theorem ARep.sp64 (_ : ARep c K A m) (hz : c.room m 64) : 64 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
theorem ARep.sp40 (_ : ARep c K A m) (hz : c.room m 40) : 40 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega

/-- The kernel writes nothing of the stack. -/
theorem wr_stack {an : Ans} (hO : ∀ x, an.wr x ≠ none → ∃ a, c.O a ∧ a.toNat = x) {x : Nat} (h1 : c.lo ≤ x) (h2 : x < c.hi) :
    an.wr x = none := Classical.byContradiction fun h => by
  obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hO x h; omega

theorem ARep.wrOut (h : ARep c K A m) (hz : c.room m 64) {an : Ans} (hO : ∀ x, an.wr x ≠ none → ∃ a, c.O a ∧ a.toNat = x) :
    ∀ x, x < (m.reg 4).toNat → (m.reg 4).toNat ≤ x + 64 → an.wr x = none := fun x h1 h2 => by
  have := h.geo; have := h.top; unfold Env.room at hz
  exact wr_stack hO (by omega) (by omega)

/-- A byte outside the stack is not one of the trap's. -/
theorem ARep.sOut (h : ARep c K A m) {n : Nat} (hz : c.room m n) {x : UInt64} (hx : x.toNat < c.lo ∨ c.hi ≤ x.toNat) :
    Below m n x.toNat := by
  have := h.geo; have := h.top; unfold Env.room at hz; unfold Below; omega

/-- An activation after a trap that has pushed at most `n` bytes, the kernel's bytes `an` written, V0 and VR changed. -/
theorem ARep.io (h : ARep c K A m) {n : Nat} (hz : c.room m n) {an : Ans} (hO : ∀ x, an.wr x ≠ none → ∃ a, c.O a ∧ a.toNat = x)
    {m' : X} (hr : ∀ p, p ≠ 0 → p ≠ 6 → m'.reg p = m.reg p) (hm : ∀ x, Below m n x → m'.mem x = an.put m.mem x)
    {K' : Nat → Bool} {r' : Nat → UInt64} {w : List Ev} {fp : Nat → Option FV} {sb : Bases} (h0 : K' 0 = false → m'.reg 6 = r' 0) (h16 : K' 16 = false → m'.reg 0 = r' 16)
    (hk : ∀ v, v ≠ 0 → v ≠ 16 → K' v = false → K v = false ∧ r' v = A.s.reg v) :
    ARep c K' { A with s := ⟨r', none, none, an.put A.s.mem⟩, w := w, fp := fp, sb := sb } m' := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi; have hl := h.low
  unfold Env.room at hz
  unfold frameBytes at hg hb
  have r4 := hr 4 (by decide) (by decide)
  have r5 := hr 5 (by decide) (by decide)
  have st : ∀ x : Nat, (m.reg 4).toNat ≤ x → x < c.hi → m'.mem x = m.mem x := fun x h1 h2 => by
    rw [hm x (.inr h1)]; unfold Ans.put; rw [wr_stack hO (by omega) h2]; rfl
  have rd : ∀ a : UInt64, (m.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m'.mem a = read64 m.mem a :=
    fun a h1 h2 => rd_congr (by omega) fun x hx1 hx2 => st x (by omega) (by omega)
  refine ⟨fun v hv hk' => ?_, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, r5.trans h.bp, by rw [r4]; exact h.geo,
    by rw [r4]; exact hl, ht, hh, fun x hx hT => ?_, fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun a e => ?_,
    fun x h1 h2 => ?_, h.args, fun w hw => by rw [hr 13 (by decide) (by decide)]; exact h.cenv w hw, fun x hx => ?_⟩
  · show vget m' v = r' v
    by_cases v0 : v = 0
    · subst v0; exact h0 hk'
    by_cases v16 : v = 16
    · subst v16; exact h16 hk'
    obtain ⟨k1, e1⟩ := hk v v0 v16 hk'
    rw [e1, ← h.regs v hv k1]
    cases hp : phys v with
    | some p =>
      rw [vget_phys hp, vget_phys hp]
      exact hr p (fun e => v16 (phys_inj (e ▸ hp) (show phys 16 = some 0 from rfl)))
        (fun e => v0 (phys_inj (e ▸ hp) (show phys 0 = some 6 from rfl)))
    | none =>
      have hs := phys_none hv hp
      have ⟨l, u⟩ := h.slotIn hs (i := 0) (by decide)
      have sl := slot_toNat (m := m) hs (by rw [h.bp]; omega)
      have := spilled_range hs
      rw [h.bp] at sl
      rw [show vslot m v + (0 : Nat).toUInt64 = vslot m v from UInt64.add_zero _] at l
      rw [vget_spill hp, vget_spill hp, vslot_regs r5, rd _ l (by omega)]
  · have hb := h.sOut (n := n) hz hx
    show m'.mem _ = an.put A.s.mem _
    rw [hm _ hb]; unfold Ans.put; rw [h.heap x hx hT]
  · have hj' : j < A.stack.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [r4] at e
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a e
  · rw [rd a (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [rd a (by omega) (by omega)]; exact h.rbx a e
  · rw [st x (by omega) h2]; exact h.up x h1 h2
  · rw [hm _ (h.sOut (n := n) hz hx.2.2)]
    unfold Ans.put
    rw [show an.wr x.toNat = none from Classical.byContradiction fun hn => by
      obtain ⟨a, ⟨_, ha⟩, e⟩ := hO _ hn
      exact ha (UInt64.toNat_inj.mp e ▸ hx.1)]
    exact h.hw x hx

theorem ARep.sysd (h : ARep c K A m) (hz : c.room m 64) {k : SysK} {an : Ans} (hO : ∀ x, an.wr x ≠ none → ∃ a, c.O a ∧ a.toNat = x)
    {m' : X} (H : m'.reg 0 = k.res an.ret ∧ m'.reg 6 = k.res an.ret ∧ (∀ p, p ≠ 0 → p ≠ 6 → m'.reg p = m.reg p) ∧
      ∀ x, Below m 64 x → m'.mem x = (an.on (k.call A.s.reg)).put m.mem x) :
    ARep c (fun v => K v && v != 0 && v != 16) (A.sysd k an) m' := by
  obtain ⟨r0, r6, rr, hm⟩ := H
  refine h.io hz (an := an.on (k.call A.s.reg)) (fun x hx => hO x fun e => hx (Ans.on_wr e)) rr hm (fun _ => r6) (fun _ => r0) fun v h0 h16 hk => ⟨?_, by simp [h0, h16]⟩
  simpa [h0, h16] using hk

theorem ARep.serial (h : ARep c K A m) (hz : c.room m 40) {m' : X} {w : List Ev} {fp : Nat → Option FV}
    (H : (∀ p, p ≠ 0 → p ≠ 6 → m'.reg p = m.reg p) ∧ ∀ x, Below m 40 x → m'.mem x = m.mem x) :
    ARep c (fun v => K v || v == 0 || v == 16) { A with s := A.s.clobber, w := w, fp := fp } m' :=
  h.io hz (an := { ret := 0 }) (fun _ h => absurd rfl h) H.1 H.2 (fun h => by simp at h) (fun h => by simp at h)
    fun v h0 h16 hk => ⟨by simpa [h0, h16] using hk, rfl⟩

end

end Mvmproof
