import Mvmproof.Proofs.Cx
import Mvmproof.Proofs.Guard
import Mvmproof.Proofs.SymNat
import Mvmproof.Proofs.Lane

/-! # Each instruction of a computed run -/
namespace Mvmproof
variable [Gca] [Oth]
section
variable {ρ : Vl} {sp : UInt64} {cap : Nat} {s s' : Cs} {m : X} {next : Nat} {cs : List Cn}

/-- What is shown of an instruction: it has a step, and every step it has goes on, to a machine as the symbols say. -/
def Does (ρ : Vl) (sp : UInt64) (cap : Nat) (next : Nat) (i : Instr) (m : X) (s' : Cs) : Prop :=
  (∃ m', Exec next i m m') ∧ ∀ m', Exec next i m m' → m'.rip = next ∧ CxAt ρ sp cap s' m'

theorem guard_some {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α} (h : (if ¬ p then none else x) = some y) : p ∧ x = some y := by
  by_cases hp : p
  · rw [ite_eq_right (Classical.not_not.mpr hp)] at h; exact ⟨hp, h⟩
  · rw [ite_eq_left hp] at h; cases h

theorem else_some {α : Type} {p : Prop} [Decidable p] {x y : Option α} {r : α} (e : ¬ p) (h : (if p then x else y) = some r) : y = some r := by
  rwa [ite_eq_right e] at h

theorem all_cons {p : Cn → Prop} {a : Cn} {l : List Cn} (h : ∀ c ∈ a :: l, p c) : p a ∧ ∀ c ∈ l, p c :=
  ⟨h a List.mem_cons_self, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

theorem low32x (M : Nat → UInt8) (a : UInt64) : ((read64 M a).toUInt32 == (sx8 0).toUInt32) = (readZ M a 4 == 0) := by
  have e : (read64 M a).toUInt32.toNat = (readZ M a 4).toNat := by
    have h := readZ_44 M a
    have k : (readZ M a 4).toNat < 2 ^ 32 := by rw [← readZ_u32, UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
    rw [UInt64.toNat_toUInt32, ← readZ_8, h]; omega
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj, ← UInt64.toNat_inj, e]; rfl

theorem and32_z (x : UInt64) (i : UInt32) : (x.toUInt32 &&& i == 0) = (x &&& i.toUInt64 == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj, ← UInt64.toNat_inj, UInt32.toNat_and, UInt64.toNat_and, UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  have hi := i.toNat_lt
  have : x.toNat % 2 ^ 32 &&& i.toNat = x.toNat &&& i.toNat := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hj : j < 32
    · simp [hj]
    · rw [Nat.testBit_lt_two_pow (x := i.toNat) (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  rw [this]; rfl

theorem mul8 (x : UInt64) : x <<< (UInt64.ofNat 3 &&& 63) = 8 * x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul]
  show x.toNat <<< 3 % 2 ^ 64 = 8 * x.toNat % 2 ^ 64
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

variable (hc : 8 * cap ≤ sp.toNat) (h4 : ρ.x 4 = sp) (H : CxAt ρ sp cap s m)
include H

theorem dMov {d b : Nat} (hd : Rg d) (hb : b < 16 ∧ b ≠ 4) : Does ρ sp cap next (.movRR d b) m (s.set d (s.g b)) :=
  ⟨⟨_, .movRR⟩, fun _ hx => by cases hx; exact ⟨rfl, H.set hd (by rw [← H.reg b hb.1 hb.2]) rfl rfl rfl⟩⟩

theorem dAlu {op : Alu} {d b : Nat} (hd : Rg d) (hb : Rg b) {r : Cs × List Cn}
    (h : (let x := s.g d; let y := s.g b
      match op with
      | .add => some ({ s.set d (x.add' y) with fl := none }, [])
      | .sub => some ({ s.set d (x.sub' y) with fl := some (.cmp x y) }, [])
      | .cmp => some ({ s with fl := some (.cmp x y) }, [])
      | .and => some ({ s.set d (x.and' y) with fl := some (.res (x.and' y)) }, [])
      | .or => some ({ s.set d (x.or' y) with fl := none }, [])
      | .xor => some ({ s.set d (x.xor' y) with fl := none }, [])) = some r) : Does ρ sp cap next (.alu op d b) m r.1 := by
  have rd := H.rg hd; have rb := H.rg hb
  cases op <;> cases h
  case cmp => exact ⟨⟨_, .cmp⟩, fun _ hx => by cases hx <;> first | (rename_i q; exact absurd rfl q) | exact ⟨rfl, H.flags rfl rfl rfl (fg_cmp (by rw [← rd, ← rb]; rfl))⟩⟩
  all_goals
    refine ⟨⟨_, .alu (by decide)⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.setF hd ?_ rfl rfl ?_⟩
    · simp [X.setFlags, Alu.val, rd, rb]
  · exact .none
  · exact .none
  · exact fg_res (by simp [X.setFlags, Alu.flags, Alu.val, rd, rb])
  · exact fg_cmp (by rw [← rd, ← rb]; rfl)
  · exact .none

theorem dAluI {op : Alu} {d : Nat} {w : UInt64} (hd : Rg d) {r : Cs × List Cn}
    (h : (let x := s.g d; let y := Ex.k w
      match op with
      | .add => some ({ s.set d (x.add' y) with fl := none }, [])
      | .sub => some ({ s.set d (x.sub' y) with fl := some (.cmp x y) }, [])
      | .cmp => some ({ s with fl := some (.cmp x y) }, [])
      | .and => some ({ s.set d (x.and' y) with fl := some (.res (x.and' y)) }, [])
      | .or => some ({ s.set d (x.or' y) with fl := none }, [])
      | .xor => some ({ s.set d (x.xor' y) with fl := none }, [])) = some r) : Does ρ sp cap next (.aluImm op d w) m r.1 := by
  have rd := H.rg hd
  cases op <;> cases h
  case cmp => exact ⟨⟨_, .cmpImm⟩, fun _ hx => by cases hx <;> first | (rename_i q; exact absurd rfl q) | exact ⟨rfl, H.flags rfl rfl rfl (fg_cmp (by rw [← rd]; rfl))⟩⟩
  all_goals
    refine ⟨⟨_, .aluImm (by decide)⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.setF hd ?_ rfl rfl ?_⟩
    · simp [X.setFlags, Alu.val, rd]
  · exact .none
  · exact .none
  · exact fg_res (by simp [X.setFlags, Alu.flags, Alu.val, rd])
  · exact fg_cmp (by rw [← rd]; rfl)
  · exact .none

theorem dAluA {op : Alu} {d : Nat} {a : UInt64} (hd : Rg d) {y : Ex} (hy : read64 m.mem a = y.w ρ) {cs' : List Cn} {r : Cs × List Cn}
    (h : (let x := s.g d
      match op with
      | .add => some ({ s.set d (x.add' y) with fl := none }, cs')
      | .sub => some ({ s.set d (x.sub' y) with fl := some (.cmp x y) }, cs')
      | .cmp => some ({ s with fl := some (.cmp x y) }, cs')
      | _ => none) = some r) : Does ρ sp cap next (.aluAbs op d a) m r.1 ∧ r.2 = cs' := by
  have rd := H.rg hd
  cases op <;> cases h
  case cmp => exact ⟨⟨⟨_, .cmpAbs⟩, fun _ hx => by cases hx <;> first | (rename_i q; exact absurd rfl q) | exact ⟨rfl, H.flags rfl rfl rfl (fg_cmp (by rw [← rd, ← hy]; rfl))⟩⟩, rfl⟩
  all_goals
    refine ⟨⟨⟨_, .aluAbs (by decide)⟩, fun _ hx => ?_⟩, rfl⟩
    cases hx
    refine ⟨rfl, H.setF hd ?_ rfl rfl ?_⟩
    · simp [X.setFlags, Alu.val, rd, hy]
  · exact .none
  · exact fg_cmp (by rw [← rd, ← hy]; rfl)

theorem dPush {r : Nat} (hc : 8 * cap ≤ sp.toNat) (hr : Rg r) (hl : s.st.length < cap) : Does ρ sp cap next (.push r) m { s with st := s.g r :: s.st } :=
  ⟨⟨_, .push⟩, fun _ hx => by
    cases hx
    have q := SAt.pushW (m' := { m with rip := next, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (m.reg r) }) hc H.stk (by rw [List.length_map]; exact hl) rfl rfl
    refine ⟨rfl, ⟨?_, fun p h1 h2 => ?_, H.len, H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
    · show SAt sp _ cap (upd m.reg 4 (m.reg 4 - 8), (s.g r).w ρ :: _) _
      rw [← H.rg hr]
      exact q.regEq fun p hp => upd_ne hp _
    · show upd _ _ _ _ = _
      rw [upd_ne h2]; exact H.reg p h1 h2⟩

theorem dPop {r : Nat} (hr : Rg r) {e : Ex} {st : List Ex} (hs : s.st = e :: st) : Does ρ sp cap next (.pop r) m { s.set r e with st := st } :=
  ⟨⟨_, .pop hr.2⟩, fun _ hx => by
    cases hx
    have K := H.stk
    rw [hs, List.map_cons] at K
    have rsp := K.rsp
    have w1 : read64 m.mem (m.reg 4) = e.w ρ := by rw [rsp]; exact K.words.1
    refine ⟨rfl, ⟨⟨fun _ _ => rfl, ?_, K.words.2, Nat.le_of_succ_le K.len, K.oth⟩, fun p h1 h2 => ?_, by show (s.r.set r e).length = 16; rw [List.length_set]; exact H.len, H.fl.same rfl, ?_⟩⟩
    · show upd (upd _ _ _) _ _ 4 = _
      rw [upd_ne (Ne.symm hr.2), upd_eq, rsp]
      show _ - UInt64.ofNat (8 * ((st.map (·.w ρ)).length + 1)) + 8 = _
      rw [Nat.mul_succ, UInt64.ofNat_add, ← sub_sub']
      exact UInt64.sub_add_cancel _ _
    · show upd (upd _ _ _) _ _ p = ((s.set r e).g p).w ρ
      rw [g_set H.len (Nat.lt_succ_of_lt hr.1), w1]; simp only [upd]
      split
      · rfl
      · exact H.reg p h1 h2
    · refine Eq.trans (Sgs.upd (m := m) rfl fun p hp => ?_) H.fs
      have := hr.1
      show upd (upd _ _ _) _ _ p = _
      rw [upd_ne (by omega), upd_ne (by omega)]⟩

/-- The word on top is written. -/
theorem dTop {v : Nat} (hc : 8 * cap ≤ sp.toNat) (hv : Rg v) {x : Ex} {st : List Ex} (hs : s.st = x :: st) : Does ρ sp cap next (.store 4 0 v) m { s with st := s.g v :: st } :=
  ⟨⟨_, .store⟩, fun _ hx => by
    cases hx
    have K := H.stk
    rw [hs, List.map_cons] at K
    refine ⟨rfl, ⟨?_, H.reg, H.len, H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
    have q := SAt.setAt (xs := []) (w := (s.g v).w ρ) (m' := { m with rip := next, mem := write64 m.mem (m.reg 4 + 0) (m.reg v) }) hc K rfl (by
      show write64 m.mem (m.reg 4 + 0) (m.reg v) = write64 m.mem (m.reg 4 + 0) ((s.g v).w ρ)
      rw [H.rg hv])
    exact q⟩

/-- A word is dropped. -/
theorem dDrop1 {x : Ex} {st : List Ex} (hs : s.st = x :: st) : Does ρ sp cap next (.aluImm .add 4 8) m { s with st := st, fl := none } :=
  ⟨⟨_, .aluImm (by decide)⟩, fun _ hx => by
    cases hx
    have K := H.stk
    rw [hs, List.map_cons] at K
    have rsp := K.rsp
    refine ⟨rfl, ⟨⟨fun _ _ => rfl, ?_, K.words.2, Nat.le_of_succ_le K.len, K.oth⟩, fun p h1 h2 => ?_, H.len, .none, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
    · show upd m.reg 4 (m.reg 4 + 8) 4 = sp - UInt64.ofNat (8 * (st.map (·.w ρ)).length)
      rw [upd_eq, rsp]
      show _ - UInt64.ofNat (8 * ((st.map (·.w ρ)).length + 1)) + 8 = _
      rw [show 8 * ((st.map (·.w ρ)).length + 1) = 8 * (st.map (·.w ρ)).length + 8 by omega, UInt64.ofNat_add, ← sub_sub']
      exact UInt64.sub_add_cancel _ _
    · show upd _ _ _ _ = _
      rw [upd_ne h2]; exact H.reg p h1 h2⟩

/-- Two words are dropped. -/
theorem dDrop {x y : Ex} {st : List Ex} (hs : s.st = x :: y :: st) : Does ρ sp cap next (.aluImm .add 4 16) m { s with st := st, fl := none } :=
  ⟨⟨_, .aluImm (by decide)⟩, fun _ hx => by
    cases hx
    have K := H.stk
    rw [hs, List.map_cons, List.map_cons] at K
    have rsp := K.rsp
    refine ⟨rfl, ⟨⟨fun _ _ => rfl, ?_, K.words.2.2, Nat.le_of_succ_le (Nat.le_of_succ_le K.len), K.oth⟩, fun p h1 h2 => ?_, H.len, .none, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
    · show upd m.reg 4 (m.reg 4 + 16) 4 = sp - UInt64.ofNat (8 * (st.map (·.w ρ)).length)
      rw [upd_eq, rsp]
      show _ - UInt64.ofNat (8 * ((st.map (·.w ρ)).length + 1 + 1)) + 16 = _
      rw [show 8 * ((st.map (·.w ρ)).length + 1 + 1) = 8 * (st.map (·.w ρ)).length + 16 by omega, UInt64.ofNat_add, ← sub_sub']
      exact UInt64.sub_add_cancel _ _
    · show upd _ _ _ _ = _
      rw [upd_ne h2]; exact H.reg p h1 h2⟩

theorem dMovsq (hc : 8 * cap ≤ sp.toNat) (hd : (Cn.offs (s.g 7) (s.g 1)).holds ρ sp cap) (hs : (Cn.offs (s.g 6) (s.g 1)).holds ρ sp cap) :
    Does ρ sp cap next (.gc .movsq) m
      { ((s.set 6 ((s.g 6).add' (.shl (s.g 1) 3))).set 7 ((s.g 7).add' (.shl (s.g 1) 3))).set 1 (.k 0) with m := .cp s.m (s.g 7) (s.g 6) (s.g 1) } := by
  have r1 := H.reg 1 (by decide) (by decide); have r6 := H.reg 6 (by decide) (by decide); have r7 := H.reg 7 (by decide) (by decide)
  refine ⟨⟨_, .gc (z := false) (s := false) (o := false)⟩, fun _ hx => ?_⟩
  cases hx
  obtain ⟨i1, i2⟩ := movsqUp_two (sp := sp) (cap := cap) (m.reg 1).toNat (d := m.reg 7) (s := m.reg 6) H.stk.oth (by rw [r1, r6]; exact fun i hi => (hs i hi).1) (by rw [r1, r7]; exact fun i hi => (hd i hi).1)
  refine ⟨rfl, ⟨H.stk.mem hc rfl i2 (fun x hx => (i1 x hx).trans (by rw [r1, r6, r7]; rfl)), fun p h1 h2 => ?_, by simp [Cs.set, H.len], H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
  show upd (upd (upd m.reg 6 _) 7 _) 1 _ p = ((((s.set 6 _).set 7 _).set 1 _).g p).w ρ
  have l1 : (s.set 6 ((s.g 6).add' (.shl (s.g 1) 3))).r.length = 16 := by simp [Cs.set, H.len]
  have l2 : ((s.set 6 ((s.g 6).add' (.shl (s.g 1) 3))).set 7 ((s.g 7).add' (.shl (s.g 1) 3))).r.length = 16 := by simp [Cs.set, H.len]
  rw [g_set l2 (by decide), g_set l1 (by decide), g_set H.len (by decide)]
  simp only [upd]
  split
  · rfl
  split
  · rw [Ex.w_add', Ex.w_shl, mul8, r1, r7]
  split
  · rw [Ex.w_add', Ex.w_shl, mul8, r1, r6]
  exact H.reg p h1 h2

theorem dStos (hc : 8 * cap ≤ sp.toNat) (hd : (Cn.offs (s.g 7) (s.g 1)).holds ρ sp cap) :
    Does ρ sp cap next (.repStos 8) m
      { (s.set 7 ((s.g 7).add' (.shl (s.g 1) 3))).set 1 (.k 0) with m := .fl s.m (s.g 7) (s.g 0) (s.g 1) } := by
  have r1 := H.reg 1 (by decide) (by decide); have r0 := H.reg 0 (by decide) (by decide); have r7 := H.reg 7 (by decide) (by decide)
  refine ⟨⟨_, .repStos⟩, fun _ hx => ?_⟩
  cases hx
  obtain ⟨i1, i2⟩ := stosUp_two (sp := sp) (cap := cap) (n := (m.reg 1).toNat) (a := m.reg 7) (v := m.reg 0) (w := 8) H.stk.oth (by rw [r1, r7]; exact fun i hi => (hd i hi).1)
  refine ⟨rfl, ⟨H.stk.mem hc rfl i2 (fun x hx => (i1 x hx).trans (by rw [r1, r0, r7]; rfl)), fun p h1 h2 => ?_, by simp [Cs.set, H.len], H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
  show upd (upd m.reg 7 _) 1 _ p = (((s.set 7 _).set 1 _).g p).w ρ
  have l1 : (s.set 7 ((s.g 7).add' (.shl (s.g 1) 3))).r.length = 16 := by simp [Cs.set, H.len]
  rw [g_set l1 (by decide), g_set H.len (by decide)]
  simp only [upd]
  split
  · rfl
  split
  · rw [Ex.w_add', Ex.w_shl, mul8, r1, r7]; rfl
  exact H.reg p h1 h2

theorem dStosb (hc : 8 * cap ≤ sp.toNat) (hd : (Cn.offb (s.g 7) (s.g 1)).holds ρ sp cap) :
    Does ρ sp cap next (.repStos 1) m
      { (s.set 7 ((s.g 7).add' (s.g 1))).set 1 (.k 0) with m := .fb s.m (s.g 7) (s.g 0) (s.g 1) } := by
  have r1 := H.reg 1 (by decide) (by decide); have r0 := H.reg 0 (by decide) (by decide); have r7 := H.reg 7 (by decide) (by decide)
  refine ⟨⟨_, .repStos⟩, fun _ hx => ?_⟩
  cases hx
  obtain ⟨i1, i2⟩ := stosUp_two (sp := sp) (cap := cap) (n := (m.reg 1).toNat) (a := m.reg 7) (v := m.reg 0) (w := 1) H.stk.oth (by rw [r1, r7, Nat.one_mul]; exact fun i hi => (hd i hi).1)
  refine ⟨rfl, ⟨H.stk.mem hc rfl i2 (fun x hx => (i1 x hx).trans (by rw [r1, r0, r7]; rfl)), fun p h1 h2 => ?_, by simp [Cs.set, H.len], H.fl.same rfl, (Sgs.upd (m := m) rfl (by up15)).trans H.fs⟩⟩
  show upd (upd m.reg 7 _) 1 _ p = (((s.set 7 _).set 1 _).g p).w ρ
  have l1 : (s.set 7 ((s.g 7).add' (s.g 1))).r.length = 16 := by simp [Cs.set, H.len]
  rw [g_set l1 (by decide), g_set H.len (by decide)]
  simp only [upd]
  split
  · rfl
  split
  · rw [Ex.w_add', r1, r7]; show _ + 1 * _ = _; rw [UInt64.one_mul]
  exact H.reg p h1 h2

/-- **One of the collector's forms.** -/
theorem gi_ok (hc : 8 * cap ≤ sp.toNat) {i : GI} (h : s.gi i = some (s', cs)) (hcs : ∀ c ∈ cs, c.holds ρ sp cap) (next : Nat) :
    Does ρ sp cap next (.gc i) m s' := by
  have R := H.reg
  have ex1 : ∃ m', Exec next (.gc i) m m' := ⟨_, .gc (z := false) (s := false) (o := false)⟩
  cases i <;> try (cases h; done)
  case cld =>
    cases h
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    exact ⟨rfl, H.flags rfl rfl rfl (H.fl.same rfl)⟩
  case testI32 d i =>
    obtain ⟨hd, h⟩ := guard_some h
    cases h
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.flags rfl rfl rfl (fg_res ?_)⟩
    show ((m.reg d).toUInt32 &&& i == 0) = _
    rw [Ex.w_and', Ex.w_k, ← H.rg hd]
    exact and32_z _ _
  case load n d a =>
    obtain ⟨⟨hd, hn⟩, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
    show upd _ _ (readZ m.mem (a.ea m) n) = _
    rw [H.ea he, H.rd (by omega) ho hl]
  case store w a b =>
    obtain ⟨⟨hb, hw⟩, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; subst hw
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.wr hc (fun i hi => ((all_cons hcs).1 i hi).1) rfl ?_ rfl (H.fl.same rfl)⟩
    show writeN m.mem (a.ea m) (m.reg b) 8 = _
    rw [H.ea he, H.rg hb]; rfl
  case aluR op d a =>
    cases op <;> try (cases h; done)
    obtain ⟨hd, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.flags rfl rfl rfl (fg_cmp ?_)⟩
    show Alu.flags .cmp (m.reg d) (read64 m.mem (a.ea m)) = _
    rw [H.ea he, H.rd8 ho hl, H.rg hd]
  case cmpI a i =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.flags rfl rfl rfl (fg_cmp ?_)⟩
    show Alu.flags .cmp (read64 m.mem (a.ea m)) i = _
    rw [H.ea he, H.rd8 ho hl]; rfl
  case bt a b =>
    obtain ⟨hb, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.flags rfl rfl rfl (fg_bit ?_)⟩
    have := H.rd8 ho hl
    rw [Ex.w_add', Ex.w_shl, Ex.w_sar, ← H.ea he, ← H.rg hb] at this
    rw [← this, ← H.rg hb]; rfl
  case incM a =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.wr hc ho rfl ?_ rfl .none⟩
    show write64 m.mem (a.ea m) (read64 m.mem (a.ea m) + 1) = _
    rw [H.ea he, H.rd8 ho hl, Ex.w_add']; rfl
  case decM a =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.wr hc ho rfl ?_ rfl .none⟩
    show write64 m.mem (a.ea m) (read64 m.mem (a.ea m) - 1) = _
    rw [H.ea he, H.rd8 ho hl, Ex.w_sub']; rfl
  case rmw op a b =>
    cases op <;> try (cases h; done)
    case add =>
      obtain ⟨hb, h⟩ := guard_some h
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨ho, hl⟩ := all_cons hcs
      replace ho := fun i hi => (ho i hi).1
      refine ⟨ex1, fun _ hx => ?_⟩
      cases hx
      refine ⟨rfl, H.wr hc ho rfl ?_ rfl .none⟩
      show write64 m.mem (a.ea m) (read64 m.mem (a.ea m) + m.reg b) = _
      rw [H.ea he, H.rd8 ho hl, H.rg hb, Ex.w_add']
    case sub =>
      obtain ⟨hb, h⟩ := guard_some h
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨ho, hl⟩ := all_cons hcs
      replace ho := fun i hi => (ho i hi).1
      refine ⟨ex1, fun _ hx => ?_⟩
      cases hx
      refine ⟨rfl, H.wr hc ho rfl ?_ rfl .none⟩
      show write64 m.mem (a.ea m) (read64 m.mem (a.ea m) - m.reg b) = _
      rw [H.ea he, H.rd8 ho hl, H.rg hb, Ex.w_sub']
  case cmpxchg a b =>
    obtain ⟨hb, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    obtain ⟨hq, hl⟩ := all_cons hl
    refine ⟨ex1, fun _ hx => ?_⟩
    cases hx
    have r := H.rd8 ho hl
    have eq : m.reg 0 = read64 m.mem (e.w ρ) := by rw [r, H.reg 0 (by decide) (by decide)]; exact eq_of_beq hq
    refine ⟨rfl, H.wr hc ho ?_ ?_ rfl (fg_cmp ?_)⟩
    · show (if m.reg 0 == read64 m.mem (a.ea m) then m.reg else _) = _
      rw [H.ea he, eq]; simp
    · show (if m.reg 0 == read64 m.mem (a.ea m) then write64 m.mem (a.ea m) (m.reg b) else _) = _
      rw [H.ea he, eq, H.rg hb]; simp
    · show Alu.flags .cmp (m.reg 0) (read64 m.mem (a.ea m)) = _
      rw [H.ea he, r, H.reg 0 (by decide) (by decide)]
  case movsq =>
    cases h
    obtain ⟨h1, h2⟩ := all_cons hcs
    exact dMovsq H hc h1 (h2 _ List.mem_cons_self)

set_option maxRecDepth 8000 in
/-- **One instruction.** -/
theorem ins_ok (hc : 8 * cap ≤ sp.toNat) (h4 : ρ.x 4 = sp) {i : Instr} (h : s.ins cap i = some (s', cs)) (hcs : ∀ c ∈ cs, c.holds ρ sp cap) (next : Nat) :
    Does ρ sp cap next i m s' := by
  have look2 : ∀ {a : Ex} {n : Nat} {e : Ex} {l : List Cn}, a.look s.m n = (e, l) → (a.look s.m n).1 = e ∧ (a.look s.m n).2 = l := fun h => by rw [h]; exact ⟨rfl, rfl⟩
  have R := H.reg
  cases i <;> try (cases h; done)
  case movRR d b =>
    obtain ⟨⟨hd, hb⟩, h⟩ := guard_some h
    cases h
    by_cases e : b = 4
    · subst e
      refine ⟨⟨_, .movRR⟩, fun _ hx => ?_⟩
      cases hx
      refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
      show upd _ _ _ = _
      rw [ite_eq_left rfl, Ex.w_add', H.stk.rsp, Ex.w_x, Ex.w_k, h4, List.length_map, UInt64.zero_sub, UInt64.sub_eq_add_neg]
    · rw [ite_eq_right e]; exact dMov H hd ⟨hb, e⟩
  case movImm d w =>
    obtain ⟨hd, h⟩ := guard_some h; cases h
    exact ⟨⟨_, .movImm⟩, fun _ hx => by cases hx; exact ⟨rfl, H.set hd rfl rfl rfl rfl⟩⟩
  case movImm32 d w =>
    obtain ⟨hd, h⟩ := guard_some h; cases h
    exact ⟨⟨_, .movImm32⟩, fun _ hx => by cases hx; exact ⟨rfl, H.set hd rfl rfl rfl rfl⟩⟩
  case movImmZ d w =>
    obtain ⟨hd, h⟩ := guard_some h; cases h
    exact ⟨⟨_, .movImmZ⟩, fun _ hx => by cases hx; exact ⟨rfl, H.set hd rfl rfl rfl rfl⟩⟩
  case load d b o =>
    obtain ⟨⟨hd, hb⟩, h⟩ := guard_some h
    refine ⟨⟨_, .load⟩, fun _ hx => ?_⟩
    cases hx
    by_cases e : b = 4
    · subst e
      have h := ((ite_eq_left rfl).symm.trans h : (if o.toNat % 8 = 0 then (s.st[o.toNat / 8]?).map fun e => (s.set d e, []) else none) = some (s', cs))
      split at h
      · rename_i h8
        cases hg : s.st[o.toNat / 8]? with
        | none => rw [hg] at h; cases h
        | some e =>
          rw [hg] at h; cases h
          refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
          show upd _ _ _ = _
          have w := H.stk.words.get (k := o.toNat / 8) (w := e.w ρ) (by have := H.stk.len; dsimp only at *; omega) (by rw [List.getElem?_map, hg]; rfl)
          have rsp := H.stk.rsp
          dsimp only at rsp w
          rw [← rsp, show 8 * (o.toNat / 8) = o.toNat by omega, UInt64.ofNat_toNat] at w
          rw [w]
      · cases h
    · rw [ite_eq_right e] at h
      cases h
      obtain ⟨ho, hl⟩ := all_cons hcs
      replace ho := fun i hi => (ho i hi).1
      refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
      show upd _ _ _ = _
      rw [← H.rd8 ho hl, Ex.w_add', Ex.w_k, R b hb e]
  case loadAbs d a =>
    obtain ⟨hd, h⟩ := guard_some h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .loadAbs⟩, fun _ hx => ?_⟩
    cases hx
    exact ⟨rfl, H.set hd (by rw [← H.rd8 ho hl]; rfl) rfl rfl rfl⟩
  case loadFsAbs d a =>
    obtain ⟨hd, h⟩ := guard_some h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .loadFsAbs⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
    show upd _ _ _ = _
    rw [← H.rd8 ho hl, Ex.w_add', Ex.w_k, Ex.w_x, show m.fs = ρ.x 41 from congrArg Prod.fst H.fs]
  case loadGsAbs d a =>
    obtain ⟨hd, h⟩ := guard_some h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .loadGsAbs⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
    show upd _ _ _ = _
    rw [← H.rd8 ho hl, Ex.w_add', Ex.w_k, Ex.w_gs, show m.gs = ρ.z.1 from congrArg (·.2.1) H.fs]
  case store b o v =>
    by_cases e : b = 4
    · subst e
      replace h := ((ite_eq_left rfl).symm.trans h : (if ¬ (o = 0 ∧ Rg v) then none else match s.st with | _ :: st => some ({ s with st := s.g v :: st }, []) | [] => none) = some (s', cs))
      replace h := guard_some h
      obtain ⟨⟨h0, hv⟩, h⟩ := h
      subst h0
      cases hs : s.st with
      | nil => rw [hs] at h; cases h
      | cons x st => rw [hs] at h; cases h; exact dTop H hc hv hs
    replace h := else_some e h
    obtain ⟨⟨hb, hv⟩, h⟩ := guard_some h
    cases h
    have ho := hcs _ List.mem_cons_self
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .store⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.wr hc ho rfl ?_ rfl (H.fl.same rfl)⟩
    show write64 _ _ _ = _
    rw [Ex.w_add', Ex.w_k, H.rg hb, H.rg hv]
  case storeI b o v =>
    obtain ⟨hb, h⟩ := guard_some h
    cases h
    have ho := hcs _ List.mem_cons_self
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .storeI⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.wr hc ho rfl ?_ rfl (H.fl.same rfl)⟩
    show write64 _ _ _ = _
    rw [Ex.w_add', Ex.w_k, H.rg hb]; rfl
  case storeAbsI a v =>
    cases h
    have ho := hcs _ List.mem_cons_self
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .storeAbsI⟩, fun _ hx => ?_⟩
    cases hx
    exact ⟨rfl, H.wr hc ho rfl rfl rfl (H.fl.same rfl)⟩
  case alu op d b =>
    obtain ⟨⟨hd, hb⟩, h⟩ := guard_some h
    exact dAlu H hd hb h
  case aluImm op d w =>
    by_cases e : d = 4
    · subst e
      replace h := ((ite_eq_left rfl).symm.trans h : (if ¬ (op = .add ∧ (w = 16 ∨ w = 8)) then none else match s.st with
        | _ :: st => if w = 8 then some ({ s with st := st, fl := none }, []) else match st with
          | _ :: st => some ({ s with st := st, fl := none }, [])
          | [] => none
        | [] => none) = some (s', cs))
      replace h := guard_some h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      subst h1
      rcases h2 with rfl | rfl
      · match hs : s.st with
        | [] => rw [hs] at h; cases h
        | [_] => rw [hs] at h; cases h
        | x :: y :: st => rw [hs] at h; cases h; exact dDrop H hs
      · match hs : s.st with
        | [] => rw [hs] at h; cases h
        | x :: st => rw [hs] at h; cases h; exact dDrop1 H hs
    replace h := else_some e h
    obtain ⟨hd, h⟩ := guard_some h
    exact dAluI H hd h
  case aluAbs op d a =>
    obtain ⟨hd, h⟩ := guard_some h
    have : cs = .off (.k a) 8 :: ((Ex.k a).look s.m).2 := by cases op <;> cases h <;> rfl
    subst this
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    exact (dAluA H hd (H.rd8 ho hl) h).1
  case test d b =>
    obtain ⟨⟨hd, hb⟩, h⟩ := guard_some h
    cases h
    refine ⟨⟨_, .test⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.flags rfl rfl rfl (fg_res ?_)⟩
    show (m.reg d &&& m.reg b == 0) = _
    rw [H.rg hd, H.rg hb]
    split
    · rename_i e; subst e; rw [UInt64.and_self]
    · rw [Ex.w_and']
  case shImm k d n =>
    obtain ⟨hd, h⟩ := guard_some h
    cases h
    refine ⟨⟨_, .shImm (zf := false) (sf := false) (cf := false) (of := false)⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.setF hd ?_ rfl rfl .none⟩
    show upd _ _ _ = _
    have e : n.toUInt64 = UInt64.ofNat n.toNat := by apply UInt64.toNat_inj.mp; rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat']; have := n.toNat_lt; omega
    rw [H.rg hd, e]; cases k <;> rfl
  case push r =>
    obtain ⟨⟨hr, hl⟩, h⟩ := guard_some h
    cases h
    exact dPush H hc hr hl
  case pop r =>
    obtain ⟨hr, h⟩ := guard_some h
    cases hs : s.st with
    | nil => rw [hs] at h; cases h
    | cons e st => rw [hs] at h; cases h; exact dPop H hr hs
  case leaX d b i n o =>
    obtain ⟨⟨hd, hb, hi, hn⟩, h⟩ := guard_some h
    cases h
    refine ⟨⟨_, .leaX⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.set hd ?_ rfl rfl rfl⟩
    show upd _ _ _ = _
    have k6 : ∀ n, n < 64 → UInt64.ofNat n = UInt64.ofNat n &&& 63 := by decide
    rw [Ex.w_add', Ex.w_add', Ex.w_shl, Ex.w_k, H.rg hb, H.rg hi, ← k6 n hn]
  case bts d b =>
    obtain ⟨⟨hd, hb⟩, h⟩ := guard_some h
    cases h
    refine ⟨⟨_, .bts (zf := false) (sf := false) (cf := false) (of := false)⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.setF hd ?_ rfl rfl .none⟩
    show upd _ _ _ = _
    rw [Ex.w_bts, H.rg hb, H.rg hd]
  case cmpAbs64 a i =>
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .cmpAbs64⟩, fun _ hx => ?_⟩
    cases hx
    exact ⟨rfl, H.flags rfl rfl rfl (fg_cmp (by rw [← H.rd8 ho hl]; rfl))⟩
  case cmpMI b o i =>
    obtain ⟨hb, h⟩ := guard_some h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    have ho : ∀ i : Nat, i < 8 → Off sp cap ((Ex.add' (s.g b) (.k o)).w ρ + i.toUInt64).toNat := by
      split at ho
      · exact ho.1
      · exact fun i hi => (ho i hi).1
    refine ⟨⟨_, .cmpMI⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.flags rfl rfl rfl (fg_cmp ?_)⟩
    have := H.rd8 ho hl
    rw [Ex.w_add', Ex.w_k, ← H.rg hb] at this
    rw [← this]; rfl
  case cmpAbs32 a i =>
    by_cases e : i = 0
    · have h := ((ite_eq_right (Classical.not_not.mpr e)).symm.trans h : some ({ s with fl := some (Fg.res ((Ex.k a).look s.m 4).1) }, Cn.off (.k a) 4 :: ((Ex.k a).look s.m 4).2) = some (s', cs))
      cases h
      obtain ⟨ho, hl⟩ := all_cons hcs
      replace ho := fun i hi => (ho i hi).1
      refine ⟨⟨_, .cmpAbs32 (sf := false) (cf := false) (of := false)⟩, fun _ hx => ?_⟩
      cases hx
      refine ⟨rfl, H.flags rfl rfl rfl (fg_res ?_)⟩
      rw [← H.rd (by decide) ho hl, e]
      exact low32x _ _
    · have h := ((ite_eq_left e).symm.trans h : none = some (s', cs)); cases h
  case storeFs w a v =>
    by_cases e : w = 8
    · have h := ((ite_eq_right (Classical.not_not.mpr e)).symm.trans h : some ({ s with m := .wr s.m (Ex.add' (.x 41) (.k a)) (.k v) 8 }, [Cn.offw (Ex.add' (.x 41) (.k a)) 8]) = some (s', cs))
      cases h; subst e
      have ho := hcs _ List.mem_cons_self
      replace ho := fun i hi => (ho i hi).1
      refine ⟨⟨_, .storeFs⟩, fun _ hx => ?_⟩
      cases hx
      refine ⟨rfl, H.wr hc ho rfl ?_ rfl (H.fl.same rfl)⟩
      rw [Ex.w_add', Ex.w_x, Ex.w_k, ← show m.fs = ρ.x 41 from congrArg Prod.fst H.fs]; rfl
    · have h := ((ite_eq_left e).symm.trans h : none = some (s', cs)); cases h
  case storeFsAbs a b =>
    obtain ⟨hb, h⟩ := guard_some h
    cases h
    have ho := hcs _ List.mem_cons_self
    replace ho := fun i hi => (ho i hi).1
    refine ⟨⟨_, .storeFsAbs⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.wr hc ho rfl ?_ rfl (H.fl.same rfl)⟩
    rw [Ex.w_add', Ex.w_x, Ex.w_k, ← show m.fs = ρ.x 41 from congrArg Prod.fst H.fs, ← H.rg hb]
  case mfence =>
    cases h
    exact ⟨⟨_, .mfence⟩, fun _ hx => by cases hx; exact ⟨rfl, H.flags rfl rfl rfl (H.fl.same rfl)⟩⟩
  case xor32 d b =>
    obtain ⟨⟨hd, e⟩, h⟩ := guard_some h
    cases h; subst e
    refine ⟨⟨_, .xor32⟩, fun _ hx => ?_⟩
    cases hx
    refine ⟨rfl, H.setF hd ?_ rfl rfl .none⟩
    show upd _ _ _ = _
    rw [UInt64.xor_self]; rfl
  case repStos w =>
    by_cases e1 : w = 1
    · subst e1
      have h := ((ite_eq_left rfl).symm.trans h : some ({ (s.set 7 ((s.g 7).add' (s.g 1))).set 1 (.k 0) with m := .fb s.m (s.g 7) (s.g 0) (s.g 1) }, [Cn.offb (s.g 7) (s.g 1)]) = some (s', cs))
      cases h
      exact dStosb H hc (hcs _ List.mem_cons_self)
    replace h := else_some e1 h
    by_cases e : w = 8
    · have h := ((ite_eq_right (Classical.not_not.mpr e)).symm.trans h : some ({ (s.set 7 ((s.g 7).add' (.shl (s.g 1) 3))).set 1 (.k 0) with m := .fl s.m (s.g 7) (s.g 0) (s.g 1) }, [Cn.offs (s.g 7) (s.g 1)]) = some (s', cs))
      cases h; subst e
      exact dStos H hc (hcs _ List.mem_cons_self)
    · have h := ((ite_eq_left e).symm.trans h : none = some (s', cs)); cases h
  case gc i => exact gi_ok H hc h hcs next
end
end Mvmproof
