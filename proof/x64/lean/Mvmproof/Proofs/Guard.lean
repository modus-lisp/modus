import Mvmproof.Guard
import Mvmproof.Proofs.BlkCard

/-!
# The shared-store guard's routine

A call of it with a store it lets through (`guardLets`) comes back with every register and all of
memory as they were, but for five words under the two pushed.
-/
namespace Mvmproof
variable [Gca]

/-- The main thread's stores all pass. -/
theorem guardLets_main {M : Nat → UInt8} {fs t v : UInt64} (h : read64 M (fs + selfA) = 0) : guardLets M fs t v = true := by
  simp [guardLets, h]

/-- So do those of a window with no semispaces of its own: a coroutine's. -/
theorem guardLets_free {M : Nat → UInt8} {fs t v : UInt64} (h : read64 M (fs + ssSize) = 0) : guardLets M fs t v = true := by
  simp [guardLets, inOwn, h]

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

theorem SAt.rip {x : SL} (h : SAt sp M cap x m) (r : Nat) : SAt sp M cap x { m with rip := r } := ⟨h.regs, h.rsp, h.words, h.len, h.oth⟩

theorem SAt.pushW {R : Nat → UInt64} (hc : 8 * cap ≤ sp.toNat) (h : SAt sp M cap (R, st) m) {w : UInt64} (hl : st.length < cap)
    (h4 : m'.reg = upd m.reg 4 (m.reg 4 - 8)) (hm : m'.mem = write64 m.mem (m.reg 4 - 8) w) : SAt sp M cap (R, w :: st) m' := by
  have hlt := toNat_lt64 sp
  have rsp := h.rsp
  dsimp only at rsp
  have e : m.reg 4 - 8 = sp - UInt64.ofNat (8 * (st.length + 1)) := by
    rw [rsp, sub_sub', show 8 * (st.length + 1) = 8 * st.length + 8 by omega, UInt64.ofNat_add]; rfl
  have ea := down_toNat (sp := sp) (n := 8 * (st.length + 1)) (by omega)
  refine ⟨fun p hp => by rw [h4, upd_ne hp]; exact h.regs p hp, by rw [h4, upd_eq]; exact e, ⟨?_, ?_⟩, hl, fun a ha => ?_⟩
  · show read64 m'.mem _ = _
    rw [hm, e, read64_write64]
  · refine Words.congr (by omega) (fun a h1 h2 => ?_) h.words
    rw [hm, e, wr_byte _ _ (by omega) (by omega)]
  · rw [hm, e, wr_byte _ _ (by omega) (by omega)]; exact h.oth a ha

/-- `ownT`: on at its end, or at the branch's target. -/
theorem own_run {T code rest : List UInt8} {base a o : Nat} (hd : code.drop (a - base) = T ++ rest) (hb : base ≤ a) {lo : UInt64} {t : Nat}
    (ho : o + 27 ≤ T.length)
    (f0 : fetch (a + o) (T.drop o ++ rest) = some (.movRR 1 0, 3))
    (f3 : fetch (a + (o + 3)) (T.drop (o + 3) ++ rest) = some (.subFsAbs 1 lo, 9))
    (f12 : fetch (a + (o + 12)) (T.drop (o + 12) ++ rest) = some (.cmpFsAbs 1 ssSize, 9))
    (f21 : fetch (a + (o + 21)) (T.drop (o + 21) ++ rest) = some (.jcc .b ((a + t : Nat) : Int), 6))
    {R : Nat → UInt64} (hS : SAt sp M cap (R, st) m) (hm : m.rip = a + o)
    (h1 : ∀ i : Nat, i < 8 → Off sp cap (m.fs + lo + i.toUInt64).toNat) (h2 : ∀ i : Nat, i < 8 → Off sp cap (m.fs + ssSize + i.toUInt64).toNat)
    {P : X → Prop} (hP : ∀ m' c, m'.rip = (if R 0 - read64 M (m.fs + lo) < read64 M (m.fs + ssSize) then a + t else a + (o + 27)) → m'.fs = m.fs →
      SAt sp M cap (upd R 1 c, st) m' → Reaches code base P m') : Reaches code base P m := by
  refine stepAt hd hb (by omega) f0 hm ⟨_, .movRR⟩ fun m1 hx => ?_
  cases hx
  refine stepAt hd hb (o := o + 3) (by omega) f3 (by show a + o + 3 = _; omega) ⟨_, .subFsAbs⟩ fun m2 hx => ?_
  cases hx
  have e1 : read64 m.mem (m.fs + lo) = read64 M (m.fs + lo) := Stk.abs hS h1
  have e2 : read64 m.mem (m.fs + ssSize) = read64 M (m.fs + ssSize) := Stk.abs hS h2
  have e0 : m.reg 0 = R 0 := hS.regs 0 (by decide)
  refine stepAt hd hb (o := o + 12) (by omega) f12 (by show a + (o + 3) + 9 = _; omega) ⟨_, .cmpFsAbs⟩ fun m3 hx => ?_
  cases hx
  have key : ∀ m' : X, m'.reg = upd (upd m.reg 1 (m.reg 0)) 1 (upd m.reg 1 (m.reg 0) 1 - read64 m.mem (m.fs + lo)) → m'.mem = m.mem →
      SAt sp M cap (upd R 1 (m.reg 0 - read64 m.mem (m.fs + lo)), st) m' := fun m' hr hm =>
    hS.reg (by decide) (by rw [hr, upd_upd, upd_eq]) hm
  refine jccAt hd hb (o := o + 21) (by omega) f21 (by show a + (o + 12) + 9 = _; omega) (fun h => ?_) (fun h => ?_)
  · refine hP _ (m.reg 0 - read64 m.mem (m.fs + lo)) ?_ rfl ?_
    · have h' : decide (upd (upd m.reg 1 (m.reg 0)) 1 (upd m.reg 1 (m.reg 0) 1 - read64 m.mem (m.fs + lo)) 1 < read64 m.mem (m.fs + ssSize)) = true := h
      simp only [upd_eq, e0, e1, e2, decide_eq_true_eq] at h'
      rw [ite_eq_left h']; rfl
    · exact key _ rfl rfl
  · refine hP _ (m.reg 0 - read64 m.mem (m.fs + lo)) ?_ rfl ?_
    · have h' : decide (upd (upd m.reg 1 (m.reg 0)) 1 (upd m.reg 1 (m.reg 0) 1 - read64 m.mem (m.fs + lo)) 1 < read64 m.mem (m.fs + ssSize)) = false := h
      simp only [upd_eq, e0, e1, e2, decide_eq_false_iff_not] at h'
      rw [ite_eq_right h']; show a + (o + 21) + 6 = _; omega
    · exact key _ rfl rfl

theorem fMov32 (h : Nat) (r : List UInt8) : fetch h ([0x89, 0xC1] ++ r) = some (.mov32 1 0, 2) := by
  rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- A call of the routine. -/
theorem callGuard {code rest : List UInt8} {base a T : Nat} {off : Int} {t v : UInt64} (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) (hb : base ≤ a)
    (hd : code.drop (a - base) = eCallTo off ++ rest) (hT : ((a + 5 : Nat) : Int) + off = T) (hR : GuardAt code base T) (ha : a + 5 < 2 ^ 64)
    (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 5 ≤ cap) {R : Nat → UInt64}
    (hw : ∀ A ∈ guardWords, ∀ i : Nat, i < 8 → Off sp cap (m.fs + A + i.toUInt64).toNat) (hg : guardLets M m.fs t v = true)
    (hm : m.rip = a) (hS : SAt sp M cap (R, v :: t :: st) m) :
    Reaches code base (fun m' => m'.rip = a + 5 ∧ SAt sp M cap (R, v :: t :: st) m') m := by
  obtain ⟨hnT, hbT, rest', hdT⟩ := hR
  have lT : guardRtT.length = 197 := by decide
  refine Reaches.atF hm hb (by rw [hd]; exact fetch_call a rest h1 h2) ⟨_, .call (by rw [hT]; exact hnT)⟩ fun m1 hx => ?_
  cases hx
  have hS1 := hS.pushW hc (w := UInt64.ofNat (a + 5)) (m' := { m with rip := T, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat (a + 5)) }) (by simp only [List.length_cons]; omega) rfl rfl
  rw [show (((a + 5 : Nat) : Int) + off).toNat = T by rw [hT]; rfl]
  -- the pops and the return
  have out : ∀ (m2 : X) (R2 : Nat → UInt64), m2.rip = T + 194 → (∀ p, p ≠ 0 → p ≠ 1 → R2 p = R p) →
      SAt sp M cap (R2, R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) m2 →
      Reaches code base (fun m' => m'.rip = a + 5 ∧ SAt sp M cap (R, v :: t :: st) m') m2 := fun m2 R2 r2 k2 s2 => by
    have hd2 : code.drop (T + 194 - base) = [0x59, 0x58] ++ ([0xC3] ++ rest') := drop_at (pre := guardRtT.take 194) hbT hdT
    refine (sl_hoare (is := [.pop 1, .pop 0]) (show Dec [0x59, 0x58] _ by dec) hc
      (show slRun sp cap _ (R2, R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) = some (upd (upd R2 1 (R 1)) 0 (R 0), UInt64.ofNat (a + 5) :: v :: t :: st) by simp [slRun, slStep])
      code _ base (T + 194) (by omega) hd2 m2 r2 s2).trans fun m3 ⟨r3, s3⟩ => ?_
    refine Reaches.atF r3 (by omega) (by rw [drop_at (by omega) hd2]; exact fetch_ret _ rest') ⟨_, .ret⟩ fun m4 hx => ?_
    cases hx
    have rsp := s3.rsp
    have hwd : read64 m3.mem (m3.reg 4) = UInt64.ofNat (a + 5) := by rw [rsp]; exact s3.words.1
    refine .done ⟨by show (read64 _ _).toNat = _; rw [hwd, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt ha, ?_⟩
    refine ⟨fun p hp => ?_, ?_, s3.words.2, Nat.le_of_succ_le s3.len, s3.oth⟩
    · show upd _ _ _ p = _
      rw [upd_ne hp, s3.regs p hp]; simp only [upd]
      split
      · rename_i h; rw [h]
      · split
        · rename_i h; rw [h]
        · exact k2 p ‹_› ‹_›
    · show upd m3.reg 4 (m3.reg 4 + 8) 4 = _
      rw [upd_eq, rsp]; simp only [List.length_cons]
      rw [show 8 * (st.length + 1 + 1 + 1) = 8 * (st.length + 1 + 1) + 8 by omega, UInt64.ofNat_add, ← sub_sub']
      exact UInt64.sub_add_cancel _ _
  -- to the first branch
  have hd1 : code.drop (T - base) = guardRtT.take 9 ++ (guardRtT.drop 9 ++ rest') := by rw [hdT, ← List.append_assoc, List.take_append_drop]
  refine (sl_hoare (is := [.push 0, .push 1, .load 0 4 24, .mov32 1 0]) (show Dec (guardRtT.take 9) _ by dec; exact .cons 2 (by decide) (fun h r => fMov32 h r) .nil) hc
    (show slRun sp cap _ (R, UInt64.ofNat (a + 5) :: v :: t :: st) = some (upd (upd R 0 v) 1 (v &&& 0xFFFFFFFF), R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) by
      have l1 : st.length + 1 + 1 + 1 < cap := by omega
      have l2 : st.length + 1 + 1 + 1 + 1 < cap := by omega
      simp [slRun, slStep, l1, l2, upd]) code _ base T hbT hd1 _ rfl hS1).keepFs.trans fun m2 ⟨⟨r2, s2⟩, f2⟩ => ?_
  have r2 : m2.rip = T + 9 := r2
  have f2 : m2.fs = m.fs := f2
  have v1 : m2.reg 1 = v &&& 0xFFFFFFFF := (s2.regs 1 (by decide)).trans (by simp [upd])
  refine stepAt hdT hbT (o := 9) (by omega) (i := .alu32Imm .and 1 5) (len := 3) rfl r2 ⟨_, .alu32Imm (by decide)⟩ fun m3 hx => ?_
  cases hx
  refine stepAt hdT hbT (o := 12) (by omega) (i := .alu32Imm .cmp 1 1) (len := 3) rfl rfl ⟨_, .cmp32Imm⟩ fun m4 hx => ?_
  cases hx
  case alu32Imm h => exact absurd rfl h
  have lo32 : (v &&& 0xFFFFFFFF).toUInt32 = v.toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.reduceToNat]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  -- after the two, RCX is lost
  have lost : ∀ {R' : Nat → UInt64} {S : List UInt64} {mm : X} (r : Nat) (c : UInt64) (z s c' o : Bool), SAt sp M cap (R', S) mm →
      SAt sp M cap (upd R' 1 c, S) { mm with rip := r, reg := upd mm.reg 1 c, zf := z, sf := s, cf := c', of := o } := fun r c z s c' o h =>
    h.reg (by decide) rfl rfl
  have w32 : (upd m2.reg 1 ((m2.reg 1).toUInt32 &&& 5).toUInt64 1).toUInt32 = v.toUInt32 &&& 5 := by
    rw [upd_eq, v1, lo32]; exact UInt32.toUInt32_toUInt64 _
  refine jccAt hdT hbT (o := 15) (cc := .ne) (t := ((T + 194 : Nat) : Int)) (n := 6) (by omega) (by
    show some (Instr.jcc .ne (((T + 15 : Nat) : Int) + 6 + 173), 6) = _; congr 3) rfl (fun _ => ?_) (fun h => ?_)
  · exact out _ _ rfl (fun p p0 p1 => (upd_ne p1 _).trans ((upd_ne p1 _).trans (upd_ne p0 _))) (lost _ _ _ _ _ _ s2)
  have hz : (v.toUInt32 &&& 5 == 1) = true := by
    have h' : (!((Alu.flags32 .cmp (upd m2.reg 1 ((m2.reg 1).toUInt32 &&& 5).toUInt64 1).toUInt32 (sx8 1).toUInt32).1)) = false := h
    rw [w32] at h'
    have h2 : ((v.toUInt32 &&& 5) - 1 == 0) = true := by
      have := Bool.not_eq_false' _ |>.mp h'; exact this
    rw [beq_iff_eq] at h2 ⊢
    have := congrArg (· + 1) h2
    simpa using this
  -- a thread's own record?
  refine stepAt hdT hbT (o := 21) (by omega) (i := .loadFsAbs 1 selfA) (len := 9) rfl rfl ⟨_, .loadFsAbs⟩ fun m5 hx => ?_
  cases hx
  have rself : read64 m2.mem (m2.fs + selfA) = read64 M (m.fs + selfA) := by rw [f2]; exact Stk.abs s2 (hw selfA (by simp [guardWords]))
  refine stepAt hdT hbT (o := 30) (by omega) (i := .test 1 1) (len := 3) rfl rfl ⟨_, .test⟩ fun m6 hx => ?_
  cases hx
  refine jccAt hdT hbT (o := 33) (cc := .e) (t := ((T + 194 : Nat) : Int)) (n := 6) (by omega) (by
    show some (Instr.jcc .e (((T + 33 : Nat) : Int) + 6 + 155), 6) = _; congr 3) rfl (fun _ => ?_) (fun h => ?_)
  · exact out _ _ rfl (fun p p0 p1 => (upd_ne p1 _).trans ((upd_ne p1 _).trans ((upd_ne p1 _).trans (upd_ne p0 _)))) (lost _ _ _ _ _ _ (lost _ _ _ _ _ _ s2))
  have hs0 : (read64 M (m.fs + selfA) == 0) = false := by
    have h' : (Alu.flags .and (upd (upd m2.reg 1 ((m2.reg 1).toUInt32 &&& 5).toUInt64) 1 (read64 m2.mem (m2.fs + selfA)) 1)
      (upd (upd m2.reg 1 ((m2.reg 1).toUInt32 &&& 5).toUInt64) 1 (read64 m2.mem (m2.fs + selfA)) 1)).1 = false := h
    rw [upd_eq, test_z, rself] at h'
    simpa [← UInt64.toNat_inj] using h'
  -- the address
  have sA : ∀ {R' : Nat → UInt64} {S : List UInt64} {mm : X} (r : Nat) (x : UInt64) (z s c' o : Bool), SAt sp M cap (R', S) mm →
      SAt sp M cap (upd R' 0 x, S) { mm with rip := r, reg := upd mm.reg 0 x, zf := z, sf := s, cf := c', of := o } := fun r c z s c' o h =>
    h.reg (by decide) rfl rfl
  refine stepAt hdT hbT (o := 39) (by omega) (i := .aluImm .and 0 0xFFFFFFFFFFFFFFF0) (len := 4) rfl rfl ⟨_, .aluImm (by decide)⟩ fun m7 hx => ?_
  cases hx
  have v0 : m2.reg 0 = v := (s2.regs 0 (by decide)).trans (by simp [upd])
  have wA : ∀ i : Nat, i < 8 → Off sp cap (m2.fs + ssA + i.toUInt64).toNat := by rw [f2]; exact hw ssA (by simp [guardWords])
  have wB : ∀ i : Nat, i < 8 → Off sp cap (m2.fs + ssB + i.toUInt64).toNat := by rw [f2]; exact hw ssB (by simp [guardWords])
  have wS : ∀ i : Nat, i < 8 → Off sp cap (m2.fs + ssSize + i.toUInt64).toNat := by rw [f2]; exact hw ssSize (by simp [guardWords])
  have own : inOwn M m.fs (v &&& 0xFFFFFFFFFFFFFFF0) = false ∨ inOwn M m.fs (t &&& 0xFFFFFFFFFFFFFFF0) = true := by
    unfold guardLets at hg
    rw [hs0, show (v.toUInt32 &&& 5 != 1) = false by simp only [bne, hz, Bool.not_true]] at hg
    simpa using hg
  -- the value is this thread's own
  have mine : ∀ (m8 : X) (R8 : Nat → UInt64), m8.rip = T + 102 → m8.fs = m2.fs → inOwn M m.fs (v &&& 0xFFFFFFFFFFFFFFF0) = true → (∀ p, p ≠ 0 → p ≠ 1 → R8 p = R p) →
      SAt sp M cap (R8, R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) m8 →
      Reaches code base (fun m' => m'.rip = a + 5 ∧ SAt sp M cap (R, v :: t :: st) m') m8 := fun m8 R8 r8 f8 hv k8 s8 => by
    have ht : inOwn M m.fs (t &&& 0xFFFFFFFFFFFFFFF0) = true := own.resolve_left (by rw [hv]; simp)
    have hd8 := drop_at (pre := guardRtT.take 102) (tl := (guardRtT.drop 102).take 9 ++ (guardRtT.drop 111 ++ rest')) hbT hdT
    refine (sl_hoare (is := [.load 0 4 32, .aluImm .and 0 0xFFFFFFFFFFFFFFF0]) (show Dec ((guardRtT.drop 102).take 9) _ by dec) hc
      (show slRun sp cap _ (R8, R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) = some (upd (upd R8 0 t) 0 (t &&& 0xFFFFFFFFFFFFFFF0), R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) by
        simp [slRun, slStep, upd, Alu.val]) code _ base (T + 102) (by omega) hd8 m8 r8 s8).keepFs.trans fun m9 ⟨⟨r9, s9⟩, f9⟩ => ?_
    have r9 : m9.rip = T + 111 := r9
    have f9' : m9.fs = m.fs := f9.trans (f8.trans f2)
    have k9 : ∀ p, p ≠ 0 → p ≠ 1 → upd (upd R8 0 t) 0 (t &&& 0xFFFFFFFFFFFFFFF0) p = R p := fun p p0 p1 => by rw [upd_ne p0, upd_ne p0]; exact k8 p p0 p1
    refine own_run (o := 111) (t := 194) (lo := ssA) hdT hbT (by omega) rfl rfl rfl (by
      show some (Instr.jcc .b (((T + 132 : Nat) : Int) + 6 + 56), 6) = _; congr 3) s9 r9 (by rw [f9', ← f2]; exact wA) (by rw [f9', ← f2]; exact wS) fun m10 c r10 f10 s10 => ?_
    rw [upd_eq, f9'] at r10
    split at r10
    · exact out m10 _ r10 (fun p p0 p1 => by rw [upd_ne p1]; exact k9 p p0 p1) s10
    · rename_i hA
      refine own_run (o := 138) (t := 194) (lo := ssB) hdT hbT (by omega) rfl rfl rfl (by
        show some (Instr.jcc .b (((T + 159 : Nat) : Int) + 6 + 29), 6) = _; congr 3) s10 r10 (by rw [f10, f9', ← f2]; exact wB) (by rw [f10, f9', ← f2]; exact wS) fun m11 c' r11 f11 s11 => ?_
      rw [upd_ne (by decide), upd_eq, f10, f9'] at r11
      split at r11
      · exact out m11 _ r11 (fun p p0 p1 => by rw [upd_ne p1, upd_ne p1]; exact k9 p p0 p1) s11
      · rename_i hB
        unfold inOwn at ht; simp [hA, hB] at ht
  refine own_run (o := 43) (t := 102) (lo := ssA) hdT hbT (by omega) rfl rfl rfl (by
    show some (Instr.jcc .b (((T + 64 : Nat) : Int) + 6 + 32), 6) = _; congr 3)
    (sA _ _ _ _ _ _ (lost _ _ _ _ _ _ (lost _ _ _ _ _ _ s2))) rfl wA wS fun m8 c r8 f8 s8 => ?_
  have k : ∀ (x c1 c2 : UInt64) (p : Nat), p ≠ 0 → p ≠ 1 → upd (upd (upd (upd (upd R 0 v) 1 (v &&& 0xFFFFFFFF)) 1 c1) 1 c2) 0 x p = R p := fun x c1 c2 p p0 p1 => by
    rw [upd_ne p0, upd_ne p1, upd_ne p1, upd_ne p1, upd_ne p0]
  have ev : Alu.and.val (upd (upd m2.reg 1 ((m2.reg 1).toUInt32 &&& 5).toUInt64) 1 (read64 m2.mem (m2.fs + selfA)) 0) 0xFFFFFFFFFFFFFFF0 = v &&& 0xFFFFFFFFFFFFFFF0 := by
    rw [upd_ne (by decide), upd_ne (by decide), v0]; rfl
  have r8 : m8.rip = (if (v &&& 0xFFFFFFFFFFFFFFF0) - read64 M (m2.fs + ssA) < read64 M (m2.fs + ssSize) then T + 102 else T + (43 + 27)) := by
    rw [← ev]; exact r8
  have s8 : SAt sp M cap (upd (upd (upd (upd (upd (upd R 0 v) 1 (v &&& 0xFFFFFFFF)) 1 ((m2.reg 1).toUInt32 &&& 5).toUInt64) 1 (read64 m2.mem (m2.fs + selfA))) 0
      (v &&& 0xFFFFFFFFFFFFFFF0)) 1 c, R 1 :: R 0 :: UInt64.ofNat (a + 5) :: v :: t :: st) m8 := by
    rw [← ev]; exact s8
  have f8 : m8.fs = m2.fs := f8
  split at r8
  · rename_i hA
    exact mine m8 _ r8 f8 ((Bool.or_eq_true _ _).mpr (.inl (decide_eq_true (by rw [← f2]; exact hA)))) (fun p p0 p1 => by rw [upd_ne p1]; exact k _ _ _ p p0 p1) s8
  · rename_i hA
    refine own_run (o := 70) (t := 102) (lo := ssB) hdT hbT (by omega) rfl rfl rfl (by
      show some (Instr.jcc .b (((T + 91 : Nat) : Int) + 6 + 5), 6) = _; congr 3) s8 r8 (by rw [f8]; exact wB) (by rw [f8]; exact wS) fun m9 c' r9 f9 s9 => ?_
    rw [upd_ne (by decide), upd_eq, f8] at r9
    split at r9
    · rename_i hB
      exact mine m9 _ r9 (f9.trans f8) ((Bool.or_eq_true _ _).mpr (.inr (decide_eq_true (by rw [← f2]; exact hB)))) (fun p p0 p1 => by rw [upd_ne p1, upd_ne p1]; exact k _ _ _ p p0 p1) s9
    · refine stepAt hdT hbT (o := 97) (by omega) (i := .jmp ((T + 194 : Nat) : Int)) (len := 5) (by
        show some (Instr.jmp (((T + 97 : Nat) : Int) + 5 + 92), 5) = _; congr 3) r9 ⟨_, .jmp⟩ fun m10 hx => ?_
      cases hx
      exact out _ _ rfl (fun p p0 p1 => by rw [upd_ne p1, upd_ne p1]; exact k _ _ _ p p0 p1) (s9.rip _)

/-! ## The code at a store -/

theorem loadV_length (v p : Nat) : (loadV v p).length ≤ 4 := by
  unfold loadV; split
  · split <;> simp [eMovRR]
  · simp [eLoad]

theorem guardCallT_length (t v : Nat) (off : Int) : (guardCallT t v off).length ≤ 40 := by
  have h : ∀ v d, (ssgLoad v d).length ≤ 5 := fun v d => by
    unfold ssgLoad; split
    · simp
    · have := loadV_length v 0; omega
  have a := h t 0; have b := h v 8
  simp only [guardCallT, guardPreT, List.length_append, ePush, ePop, eCallTo, le32_length, List.length_cons, List.length_nil]
  simp only [show (0 : Nat) < 8 by decide, ↓reduceIte, List.length_cons, List.length_nil]
  omega

theorem seg_lives : Seg livesT (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = m.mem ∧ m'.zf = ((read64 m.mem livesA).toUInt32 == 0)) :=
  Seg.oneX (i := .cmpAbs32 livesA 0) (fun _ _ => rfl)
    (fun m => ⟨_, .cmpAbs32 (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)

theorem ssg_h {m0 : X} (hc : 8 * cap ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {v k : Nat} (hv : okReg v) {d : UInt8} {a : UInt64} (hd : d = 0 ∧ k = 0 ∨ d = 8 ∧ k = 1)
    (hk : st[k]? = some (m0.reg 0)) :
    Hoare (ssgLoad v d) (SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 a, st)) (SAt (m0.reg 4) m0.mem cap (upd m0.reg 0 (vget m0 v), st)) := by
  unfold ssgLoad
  split
  · rename_i hp
    rw [vget_phys hp]
    have e : upd m0.reg 0 (m0.reg 0) = upd (upd m0.reg 0 a) 0 (m0.reg 0) := by rw [upd_upd]
    rw [e]
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sl_hoare (is := [.load 0 4 0]) (by dec) hc (by simp [slRun, slStep, hk])
    · exact sl_hoare (is := [.load 0 4 8]) (by dec) hc (by simp [slRun, slStep, hk])
  · rename_i hp
    exact load0_h hs hv (.inr fun e => hp (by rw [e]; rfl))

/-- The guard at a store of `v` into `t`: on past it, every register as it was, and memory but for the six words
under RSP (none, with no second thread). -/
theorem guard_run {t v : Nat} {g : Int} {code rest : List UInt8} {base a T lo : Nat} (hs : SlotsUp m) (ht : okReg t) (hv : okReg v)
    (r1 : -2 ^ 31 ≤ g) (r2 : g < 2 ^ 31) (hb : base ≤ a) (hd : code.drop (a - base) = guardT t v g ++ rest)
    (hT : ((a + guardEnd t v : Nat) : Int) + g = T) (hR : GuardAt code base T) (ha : a + guardEnd t v < 2 ^ 64) (hm : m.rip = a)
    (h : (read64 m.mem livesA).toUInt32 = 0 ∨ lo + 48 ≤ (m.reg 4).toNat ∧
      (∀ A ∈ guardWords, ∀ i : Nat, i < 8 → (m.fs + A + i.toUInt64).toNat < lo ∨ (m.reg 4).toNat ≤ (m.fs + A + i.toUInt64).toNat) ∧
      guardLets m.mem m.fs (vget m t) (vget m v) = true) :
    Reaches code base (fun m' => m'.rip = a + (guardT t v g).length ∧ m'.reg = m.reg ∧
      ∀ x, x < lo ∨ (m.reg 4).toNat ≤ x → m'.mem x = m.mem x) m := by
  have hl := guardCallT_length t v g
  have lE : (guardT t v g).length = 14 + (guardCallT t v g).length := by
    simp only [guardT, List.length_append, show ∀ o, (eJccTo 4 o).length = 6 from fun _ => rfl, show livesT.length = 8 from rfl]; omega
  have lC : (guardCallT t v g).length = (guardPreT t v).length + 10 := by
    simp only [guardCallT, List.length_append, show ∀ o, (eCallTo o).length = 5 from fun _ => rfl]; rfl
  have hd0 := hd
  unfold guardT at hd
  rw [List.append_assoc] at hd
  refine (seg_lives code _ base a hb hd m hm).keepFs.trans fun m1 ⟨⟨p1, g1, e1, z1⟩, f1⟩ => ?_
  have d2 := drop_at hb hd
  rw [List.append_assoc] at d2
  rw [show livesT.length = 8 from rfl] at p1 d2
  refine (reach_jcc .e (off := (guardCallT t v g).length) (by omega) (by omega) (by omega) d2 p1).trans fun m2 e2 => ?_
  subst e2
  by_cases h0 : (read64 m.mem livesA).toUInt32 = 0
  · refine .done ⟨?_, g1, fun x _ => by show m1.mem x = _; rw [e1]⟩
    show jccTo _ _ _ _ = _
    unfold jccTo
    rw [ite_eq_left (show Cc.e.holds m1 = true by show m1.zf = true; rw [z1, h0]; rfl), lE]; omega
  obtain ⟨hlo, hw, hg⟩ := h.resolve_left h0
  have rip2 : jccTo .e m1 (a + 8) (guardCallT t v g).length = a + 14 := by
    unfold jccTo
    rw [ite_eq_right (show ¬ Cc.e.holds m1 = true by show ¬ m1.zf = true; rw [z1]; simpa using h0)]
  rw [rip2]
  have hc : 8 * 6 ≤ (m.reg 4).toNat := by omega
  have e0 : upd m.reg 0 (m.reg 0) = m.reg := by funext p; simp only [upd]; split <;> first | rfl | (rename_i h; rw [h])
  have S0 : SAt (m.reg 4) m.mem 6 (upd m.reg 0 (m.reg 0), []) { m1 with rip := a + 14 } := by
    rw [e0]; exact ⟨fun p _ => by show m1.reg p = _; rw [g1], by show m1.reg 4 = _; rw [g1]; simp, trivial, by simp, fun x _ => by show m1.mem x = _; rw [e1]⟩
  have d3 := drop_at (by omega) d2
  rw [show (eJccTo 4 (guardCallT t v g).length).length = 6 from rfl, show a + 8 + 6 = a + 14 from rfl] at d3
  unfold guardCallT at d3
  rw [List.append_assoc] at d3
  have pre : Hoare (guardPreT t v) (SAt (m.reg 4) m.mem 6 (upd m.reg 0 (m.reg 0), []))
      (SAt (m.reg 4) m.mem 6 (upd m.reg 0 (vget m v), [vget m v, vget m t, m.reg 0])) := by
    refine (((((push0_h (st := []) hc (by simp)).conseq (fun _ h => h) (Q' := SAt (m.reg 4) m.mem 6 (upd m.reg 0 (m.reg 0), [m.reg 0])) (fun _ h => by rwa [upd_eq] at h)).seq
      (ssg_h hc hs ht (.inl ⟨rfl, rfl⟩) rfl)).seq ((push0_h hc (by simp)).conseq (fun _ h => h) (Q' := SAt (m.reg 4) m.mem 6 (upd m.reg 0 (vget m t), [vget m t, m.reg 0])) (fun _ h => by rwa [upd_eq] at h))).seq
      (ssg_h hc hs hv (.inr ⟨rfl, rfl⟩) rfl)).seq ((push0_h hc (by simp)).conseq (fun _ h => h) (fun _ h => by rwa [upd_eq] at h))
  refine (pre code _ base (a + 14) (by omega) d3 _ rfl S0).keepFs.trans fun m3 ⟨⟨p3, s3⟩, f3⟩ => ?_
  have f3 : m3.fs = m.fs := f3.trans f1
  have d4 := drop_at (by omega) d3
  rw [List.append_assoc] at d4
  refine (callGuard r1 r2 (by omega) d4 (by rw [← hT]; unfold guardEnd; omega) hR (by unfold guardEnd at ha; omega) hc (by simp)
    (fun A hA i hi => by rw [f3]; have := hw A hA i hi; unfold Off; omega) (by rw [f3]; exact hg) p3 s3).trans fun m4 ⟨p4, s4⟩ => ?_
  have d5 := drop_at (by omega) d4
  rw [show (eCallTo g).length = 5 from rfl] at d5
  refine (sl_hoare (is := [.aluImm .add 4 16, .pop 0]) (show Dec ([0x48, 0x83, 0xC4, 0x10] ++ ePop 0) _ by
      refine .cons 4 (by decide) (fun _ _ => rfl) (.cons 1 (by decide) (fun _ _ => rfl) .nil)) hc
    (show slRun (m.reg 4) 6 _ (upd m.reg 0 (vget m v), [vget m v, vget m t, m.reg 0]) = some (m.reg, []) by simp [slRun, slStep, upd_upd, e0])
    code _ base _ (by omega) d5 m4 p4 s4).mono fun m5 ⟨p5, s5⟩ => ⟨?_, ?_, fun x hx => s5.oth x (by omega)⟩
  · rw [p5, lE, lC]; show _ + 5 = _; omega
  · funext p
    by_cases h4 : p = 4
    · subst h4; have := s5.rsp; simpa using this
    · exact s5.regs p h4

/-! ## The code at a block operation -/

/-- `l`, where it is. -/
def HAt (code : List UInt8) (base a : Nat) (l : List UInt8) (P Q : X → Prop) : Prop :=
  base ≤ a → ∀ rest, code.drop (a - base) = l ++ rest → ∀ m : X, m.rip = a → P m → Reaches code base (fun m' => m'.rip = a + l.length ∧ Q m') m

theorem HAt.seq {code : List UInt8} {base a : Nat} {l1 l2 : List UInt8} {P Q R : X → Prop} (h1 : HAt code base a l1 P Q)
    (h2 : HAt code base (a + l1.length) l2 Q R) : HAt code base a (l1 ++ l2) P R := fun hb rest hd m hm hp => by
  rw [List.append_assoc] at hd
  refine (h1 hb _ hd m hm hp).trans fun m1 ⟨r1, q1⟩ => ?_
  exact (h2 (by omega) rest (drop_at hb hd) m1 r1 q1).mono fun m2 ⟨r2, q2⟩ => ⟨by rw [r2, List.length_append]; omega, q2⟩

/-- A triple keeps the FS base. -/
theorem Hoare.hat {code : List UInt8} {base a : Nat} {l : List UInt8} {P Q : X → Prop} (h : Hoare l P Q) (F : UInt64) :
    HAt code base a l (fun m => P m ∧ m.fs = F) (fun m => Q m ∧ m.fs = F) := fun hb rest hd m hm hp =>
  (h code rest base a hb hd m hm hp.1).keepFs.mono fun _ ⟨⟨r, q⟩, e⟩ => ⟨r, q, e.trans hp.2⟩

/-- The pushes of `guardsT` and their call. -/
theorem ask_h {code rest : List UInt8} {base a T : Nat} {off : Int} {F : UInt64} {R : Nat → UInt64} (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) (hb : base ≤ a)
    (hd : code.drop (a - base) = eCallTo off ++ ([0x48, 0x83, 0xC4, 0x10] ++ rest)) (hT : ((a + 5 : Nat) : Int) + off = T) (hR : GuardAt code base T) (ha : a + 5 < 2 ^ 64)
    (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 5 ≤ cap) (hw : ∀ A ∈ guardWords, ∀ i : Nat, i < 8 → Off sp cap (F + A + i.toUInt64).toNat)
    {t v : UInt64} (hg : guardLets M F t v = true) (hm : m.rip = a) (hF : m.fs = F) (hS : SAt sp M cap (R, v :: t :: st) m) :
    Reaches code base (fun m' => m'.rip = a + 9 ∧ SAt sp M cap (R, st) m' ∧ m'.fs = F) m := by
  subst hF
  refine (callGuard h1 h2 hb hd hT hR ha hc hl hw hg hm hS).keepFs.trans fun m1 ⟨⟨r1, s1⟩, f1⟩ => ?_
  have hd1 : code.drop (a + 5 - base) = [0x48, 0x83, 0xC4, 0x10] ++ rest := drop_at (pre := eCallTo off) hb hd
  exact (sl_hoare (is := [.aluImm .add 4 16]) (show Dec [0x48, 0x83, 0xC4, 0x10] _ by dec) hc
    (show slRun sp cap _ (R, v :: t :: st) = some (R, st) by simp [slRun, slStep]) code rest base (a + 5) (by omega) hd1 m1 r1 s1).keepFs.mono
    fun m2 ⟨⟨r2, s2⟩, f2⟩ => ⟨r2, s2, f2.trans f1⟩

/-- Past `soloT`: no second thread, or at the question. -/
theorem lives_h {code rest G : List UInt8} {base a k : Nat} {P : X → Prop} (hb : base ≤ a) (hd : code.drop (a - base) = soloT ++ (eJccTo 4 k ++ G) ++ rest) (hk : k < 2 ^ 31)
    (hm : m.rip = a) (h1 : (read64 m.mem livesA).toUInt32 = 0 → ∀ m', m'.rip = a + 14 + k → m'.reg = m.reg → m'.mem = m.mem → m'.fs = m.fs → Reaches code base P m')
    (h2 : (read64 m.mem livesA).toUInt32 ≠ 0 → ∀ m', m'.rip = a + 14 → m'.reg = m.reg → m'.mem = m.mem → m'.fs = m.fs → Reaches code base P m') : Reaches code base P m := by
  rw [List.append_assoc] at hd
  refine (seg_lives code _ base a hb hd m hm).keepFs.trans fun m1 ⟨⟨p1, g1, e1, z1⟩, f1⟩ => ?_
  have d2 := drop_at hb hd
  rw [List.append_assoc] at d2
  rw [show soloT.length = 8 from rfl] at d2
  rw [show livesT.length = 8 from rfl] at p1
  refine (reach_jcc .e (off := k) (by omega) (by omega) (by omega) d2 p1).trans fun m2 e2 => ?_
  subst e2
  by_cases h0 : (read64 m.mem livesA).toUInt32 = 0
  · refine h1 h0 _ ?_ g1 e1 f1
    show jccTo _ _ _ _ = _
    unfold jccTo
    rw [ite_eq_left (show Cc.e.holds m1 = true by show m1.zf = true; rw [z1, h0]; rfl)]; omega
  · refine h2 h0 _ ?_ g1 e1 f1
    show jccTo _ _ _ _ = _
    unfold jccTo
    rw [ite_eq_right (show ¬ Cc.e.holds m1 = true by show ¬ m1.zf = true; rw [z1]; simpa using h0)]

/-- At a word fill. -/
theorem guard1_h {code : List UInt8} {base a T : Nat} {g : Int} {F : UInt64} {R : Nat → UInt64} (h1 : -2 ^ 31 ≤ g) (h2 : g < 2 ^ 31) 
    (hT : ((a + 21 : Nat) : Int) + g = T) (hR : GuardAt code base T) (ha : a + 21 < 2 ^ 64) (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 5 ≤ cap)
    (ho : ∀ i : Nat, i < 8 → Off sp cap (livesA + i.toUInt64).toNat)
    (hg : (read64 M livesA).toUInt32 = 0 ∨ (∀ A ∈ guardWords, ∀ i : Nat, i < 8 → Off sp cap (F + A + i.toUInt64).toNat) ∧ guardLets M F (R 7) (R 0) = true) :
    HAt code base a (soloT ++ (eJccTo 4 (11 : Nat) ++ guard1T g)) (fun m => SAt sp M cap (R, st) m ∧ m.fs = F) (fun m => SAt sp M cap (R, st) m ∧ m.fs = F) := by
  intro hb rest hd m hm ⟨hS, hF⟩
  have lG : (soloT ++ (eJccTo 4 (11 : Nat) ++ guard1T g)).length = 25 := rfl
  rw [lG]
  have eq : read64 m.mem livesA = read64 M livesA := Stk.abs hS ho
  refine lives_h hb hd (by decide) hm (fun h0 m1 r1 g1 e1 f1 => .done ⟨by rw [r1], hS.same g1 e1, f1.trans hF⟩) fun h0 m1 r1 g1 e1 f1 => ?_
  obtain ⟨hw, hl'⟩ := hg.resolve_left (by rw [← eq]; exact h0)
  have hd1 : code.drop (a + 14 - base) = [0x57, 0x50] ++ (eCallTo g ++ ([0x48, 0x83, 0xC4, 0x10] ++ rest)) := by
    have := drop_at (pre := soloT ++ eJccTo 4 (11 : Nat)) (tl := guard1T g ++ rest) hb (by rw [hd]; simp only [List.append_assoc])
    rw [show (soloT ++ eJccTo 4 (11 : Nat)).length = 14 from rfl] at this
    rw [this]; simp only [guard1T, eCallTo, List.append_assoc, List.cons_append, List.nil_append]
  refine (sl_hoare (is := [.push 7, .push 0]) (show Dec [0x57, 0x50] _ by dec) hc
    (show slRun sp cap _ (R, st) = some (R, R 0 :: R 7 :: st) by simp [slRun, slStep, show st.length < cap by omega, show st.length + 1 < cap by omega])
    code _ base (a + 14) (by omega) hd1 m1 r1 (hS.same g1 e1)).keepFs.trans fun m2 ⟨⟨r2, s2⟩, f2⟩ => ?_
  have hd2 : code.drop (a + 16 - base) = eCallTo g ++ ([0x48, 0x83, 0xC4, 0x10] ++ rest) := drop_at (pre := [0x57, 0x50]) (by omega) hd1
  exact ask_h h1 h2 (by omega) hd2 (by rw [← hT]) hR (by omega) hc hl hw hl' r2 (f2.trans (f1.trans hF)) s2

/-- The loop of a word move: `n` words from RSI on, each into the object in RDI. -/
theorem ask_loop {code rest : List UInt8} {base a T : Nat} {g : Int} {F : UInt64} (h1 : -2 ^ 31 ≤ g) (h2 : g < 2 ^ 31) (hb : base ≤ a)
    (hd : code.drop (a - base) = guardsT g ++ rest) (hT : ((a + 22 : Nat) : Int) + g = T) (hR : GuardAt code base T) (ha : a + 40 < 2 ^ 64)
    (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 5 ≤ cap) (hw : ∀ A ∈ guardWords, ∀ i : Nat, i < 8 → Off sp cap (F + A + i.toUInt64).toNat)
    {P : X → Prop} : ∀ (n : Nat) (R : Nat → UInt64) (m : X), (R 1).toNat = n → m.rip = a + 5 → m.fs = F → SAt sp M cap (R, st) m →
      (∀ i : Nat, i < n → (∀ j : Nat, j < 8 → Off sp cap (R 6 + UInt64.ofNat (8 * i) + j.toUInt64).toNat) ∧ guardLets M F (R 7) (read64 M (R 6 + UInt64.ofNat (8 * i))) = true) →
      (∀ (R' : Nat → UInt64) (m' : X), m'.rip = a + 38 → m'.fs = F → SAt sp M cap (R', st) m' → (∀ p, p ≠ 1 → p ≠ 6 → R' p = R p) → Reaches code base P m') →
      Reaches code base P m := by
  have lG : (guardsT g).length = 40 := rfl
  intro n
  induction n with
  | zero =>
    intro R m hn hm hF hS _ hP
    refine stepAt hd hb (o := 5) (by omega) (i := .test 1 1) (len := 3) rfl hm ⟨_, .test⟩ fun m1 hx => ?_
    cases hx
    refine jccAt hd hb (o := 8) (cc := .e) (t := ((a + 8 : Nat) : Int) + 6 + 24) (n := 6) (by omega) rfl rfl (fun _ => ?_) (fun h => ?_)
    · exact hP R _ (by show ((a + 8 : Nat) + 6 + 24 : Int).toNat = _; omega) hF ⟨hS.regs, hS.rsp, hS.words, hS.len, hS.oth⟩ fun _ _ _ => rfl
    · have h' : (Alu.flags .and (m.reg 1) (m.reg 1)).1 = false := h
      rw [test_z, hS.regs 1 (by decide)] at h'
      exact absurd hn (of_decide_eq_false h')
  | succ n ih =>
    intro R m hn hm hF hS hg hP
    refine stepAt hd hb (o := 5) (by omega) (i := .test 1 1) (len := 3) rfl hm ⟨_, .test⟩ fun m1 hx => ?_
    cases hx
    refine jccAt hd hb (o := 8) (cc := .e) (t := ((a + 8 : Nat) : Int) + 6 + 24) (n := 6) (by omega) rfl rfl (fun h => ?_) (fun _ => ?_)
    · have h' : (Alu.flags .and (m.reg 1) (m.reg 1)).1 = true := h
      rw [test_z, hS.regs 1 (by decide)] at h'
      have h0 : (R 1).toNat = 0 := of_decide_eq_true h'
      omega
    obtain ⟨hO, hG⟩ := hg 0 (by omega)
    rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at hO hG
    -- push rdi ; push [rsi]
    refine stepAt hd hb (o := 14) (by omega) (i := .push 7) (len := 1) rfl rfl ⟨_, .push⟩ fun m2 hx => ?_
    cases hx
    have s2 := SAt.pushW (m := m) (m' := { m with rip := a + 14 + 1, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (m.reg 7) }) hc hS (w := R 7) (by omega) rfl (by rw [show R 7 = m.reg 7 from (hS.regs 7 (by decide)).symm])
    refine stepAt hd hb (o := 15) (by omega) (i := .pushM 6) (len := 2) rfl rfl ⟨_, .pushM⟩ fun m3 hx => ?_
    cases hx
    have e6 : m.reg 6 = R 6 := hS.regs 6 (by decide)
    have w3 : read64 (write64 m.mem (m.reg 4 - 8) (m.reg 7)) (upd m.reg 4 (m.reg 4 - 8) 6) = read64 M (R 6) := by
      rw [upd_ne (by decide), e6]; exact Stk.abs s2 hO
    have s3 := SAt.pushW (w := read64 M (R 6))
      (m' := { m with rip := a + 15 + 2, reg := upd (upd m.reg 4 (m.reg 4 - 8)) 4 (upd m.reg 4 (m.reg 4 - 8) 4 - 8), mem := write64 (write64 m.mem (m.reg 4 - 8) (m.reg 7)) (upd m.reg 4 (m.reg 4 - 8) 4 - 8) (read64 (write64 m.mem (m.reg 4 - 8) (m.reg 7)) (upd m.reg 4 (m.reg 4 - 8) 6)) })
      hc s2 (by simp only [List.length_cons]; omega) rfl (by rw [← w3])
    have hd2 : code.drop (a + 17 - base) = eCallTo g ++ ([0x48, 0x83, 0xC4, 0x10] ++ ([0x48, 0x83, 0xC6, 0x08, 0x48, 0xFF, 0xC9] ++ ([0xE9, 0xDF, 0xFF, 0xFF, 0xFF, 0x5E, 0x59] ++ rest))) := by
      have := drop_at (pre := (guardsT g).take 17) (tl := (guardsT g).drop 17 ++ rest) hb (by rw [hd, ← List.append_assoc, List.take_append_drop])
      rw [show ((guardsT g).take 17).length = 17 from rfl] at this
      rw [this]; simp only [guardsT, eCallTo, List.append_assoc, List.cons_append, List.nil_append]; rfl
    refine (ask_h h1 h2 (by omega) hd2 (by rw [← hT]) hR (by omega) hc hl hw hG ?_ ?_ ?_ (R := R)).trans fun m4 ⟨r4, s4, f4⟩ => ?_
    · show a + 15 + 2 = _; omega
    · exact hF
    · exact s3.same rfl rfl
    have hd3 : code.drop (a + 26 - base) = [0x48, 0x83, 0xC6, 0x08, 0x48, 0xFF, 0xC9] ++ ([0xE9, 0xDF, 0xFF, 0xFF, 0xFF, 0x5E, 0x59] ++ rest) :=
      drop_at (pre := eCallTo g ++ [0x48, 0x83, 0xC4, 0x10]) (a := a + 17) (by omega) (by rw [hd2]; simp only [List.append_assoc])
    refine stepAt hd hb (o := 26) (by omega) (i := .aluImm .add 6 8) (len := 4) rfl r4 ⟨_, .aluImm (by decide)⟩ fun m5 hx => ?_
    cases hx
    refine stepAt hd hb (o := 30) (by omega) (i := .dec 1) (len := 3) rfl rfl ⟨_, .dec⟩ fun m6 hx => ?_
    cases hx
    refine stepAt hd hb (o := 33) (by omega) (i := .jmp (((a + 33 : Nat) : Int) + 5 + (-33))) (len := 5) rfl rfl ⟨_, .jmp⟩ fun m7 hx => ?_
    cases hx
    have hlt := toNat_lt64 (R 1)
    refine ih (upd (upd R 6 (R 6 + 8)) 1 (R 1 - 1)) _ ?_ ?_ f4 ?_ (fun i hi => ?_) (fun R' m' r' f' s' k' => hP R' m' r' f' s' fun p p1 p6 => by rw [k' p p1 p6, upd_ne p1, upd_ne p6])
    · rw [upd_eq, UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega
    · show (((a + 33 : Nat) : Int) + 5 + (-33)).toNat = _; omega
    · refine ⟨fun p hp => ?_, ?_, s4.words, s4.len, s4.oth⟩
      · show upd (upd m4.reg 6 (Alu.add.val (m4.reg 6) 8)) 1 (upd m4.reg 6 (Alu.add.val (m4.reg 6) 8) 1 - 1) p = _
        have e1 : m4.reg 1 = R 1 := s4.regs 1 (by decide)
        have e6 : m4.reg 6 = R 6 := s4.regs 6 (by decide)
        rw [upd_ne (by decide : (1 : Nat) ≠ 6), e1, e6]
        simp only [upd]; split
        · rfl
        · split
          · rfl
          · exact s4.regs p hp
      · exact s4.rsp
    · have := hg (i + 1) (by omega)
      rw [upd_ne (by decide), upd_eq, upd_ne (by decide : (7 : Nat) ≠ 1), upd_ne (by decide : (7 : Nat) ≠ 6)]
      rw [show R 6 + 8 + UInt64.ofNat (8 * i) = R 6 + UInt64.ofNat (8 * (i + 1)) by
        rw [show 8 * (i + 1) = 8 + 8 * i by omega, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl]
      exact this

/-- At a word move: `sar rcx, 1` words from RSI on. -/
theorem guards_h {code : List UInt8} {base a T : Nat} {g : Int} {F : UInt64} {R : Nat → UInt64} (h1 : -2 ^ 31 ≤ g) (h2 : g < 2 ^ 31)
    (hT : ((a + 36 : Nat) : Int) + g = T) (hR : GuardAt code base T) (ha : a + 54 < 2 ^ 64) (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 7 ≤ cap)
    (ho : ∀ i : Nat, i < 8 → Off sp cap (livesA + i.toUInt64).toNat)
    (hs : ∀ i : Nat, i < 8 * (sarW (R 1) 1).toNat → Off sp cap (R 6 + UInt64.ofNat i).toNat)
    (hg : (read64 M livesA).toUInt32 = 0 ∨ (∀ A ∈ guardWords, ∀ i : Nat, i < 8 → Off sp cap (F + A + i.toUInt64).toNat) ∧
      ∀ i : Nat, i < (sarW (R 1) 1).toNat → guardLets M F (R 7) (read64 M (R 6 + UInt64.ofNat (8 * i))) = true) :
    HAt code base a (soloT ++ (eJccTo 4 (40 : Nat) ++ guardsT g)) (fun m => SAt sp M cap (R, st) m ∧ m.fs = F) (fun m => SAt sp M cap (R, st) m ∧ m.fs = F) := by
  intro hb rest hd m hm ⟨hS, hF⟩
  have lG : (soloT ++ (eJccTo 4 (40 : Nat) ++ guardsT g)).length = 54 := rfl
  rw [lG]
  have eq : read64 m.mem livesA = read64 M livesA := Stk.abs hS ho
  refine lives_h hb hd (by decide) hm (fun h0 m1 r1 g1 e1 f1 => .done ⟨by rw [r1], hS.same g1 e1, f1.trans hF⟩) fun h0 m1 r1 g1 e1 f1 => ?_
  obtain ⟨hw, hl'⟩ := hg.resolve_left (by rw [← eq]; exact h0)
  have hd1 : code.drop (a + 14 - base) = guardsT g ++ rest :=
    drop_at (pre := soloT ++ eJccTo 4 (40 : Nat)) hb (by rw [hd]; simp only [List.append_assoc])
  have hd2 : code.drop (a + 14 - base) = [0x51, 0x56, 0x48, 0xD1, 0xF9] ++ ((guardsT g).drop 5 ++ rest) := hd1
  refine (sl_hoare (is := [.push 1, .push 6, .shImm .sar 1 1]) (show Dec [0x51, 0x56, 0x48, 0xD1, 0xF9] _ by dec) hc
    (show slRun sp cap _ (R, st) = some (upd R 1 (sarW (R 1) 1), R 6 :: R 1 :: st) by
      simp only [slRun, slStep, List.length_cons, Option.bind_some]; simp [show st.length < cap by omega, show st.length + 1 < cap by omega]; rfl)
    code _ base (a + 14) (by omega) hd2 m1 r1 (hS.same g1 e1)).keepFs.trans fun m2 ⟨⟨r2, s2⟩, f2⟩ => ?_
  refine ask_loop h1 h2 (by omega) hd1 (by rw [← hT]) hR (by omega) hc (by simp only [List.length_cons]; omega) hw _ _ m2 rfl r2 (f2.trans (f1.trans hF)) s2
    (fun i hi => ?_) fun R' m3 r3 f3 s3 k3 => ?_
  · rw [upd_eq] at hi
    rw [upd_ne (by decide), upd_ne (by decide)]
    refine ⟨fun j hj => ?_, hl' i hi⟩
    have := hs (8 * i + j) (by omega)
    rwa [UInt64.ofNat_add, ← UInt64.add_assoc] at this
  · have hd3 : code.drop (a + 14 + 38 - base) = [0x5E, 0x59] ++ rest := by
      have := drop_at (pre := (guardsT g).take 38) (tl := (guardsT g).drop 38 ++ rest) (a := a + 14) (base := base) (by omega) (by rw [hd1, ← List.append_assoc, List.take_append_drop])
      exact this
    refine (sl_hoare (is := [.pop 6, .pop 1]) (show Dec [0x5E, 0x59] _ by dec) hc
      (show slRun sp cap _ (R', R 6 :: R 1 :: st) = some (upd (upd R' 6 (R 6)) 1 (R 1), st) by simp [slRun, slStep])
      code rest base _ (by omega) hd3 m3 r3 s3).keepFs.mono fun m4 ⟨⟨r4, s4⟩, f4⟩ => ⟨r4, s4.regEq fun p _ => ?_, f4.trans f3⟩
    simp only [upd]; split
    · rename_i h; rw [h]
    · split
      · rename_i h; rw [h]
      · exact ((k3 p ‹_› ‹_›).trans (upd_ne ‹_› _)).symm
end
end Mvmproof
