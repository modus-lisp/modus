import Mvmproof.Proofs.FpPart

/-!
# Lanes

A lane's address is built as a byte's is (`seg_addrG`), the index scaled by 4 or 8; three
operands staged on the stack for `f32-store`; and the lanes' loads and stores.
-/
namespace Mvmproof

/-- The scaling of an index. -/
theorem scl_seg (four : Bool) {r : Nat} (hr : r = 0 ∨ r = 13) :
    Seg (sclT four r) (fun m m' => m'.reg = upd m.reg r (scl four (m.reg r)) ∧ m'.mem = m.mem) := by
  have hr' : R16 r := by rcases hr with rfl | rfl <;> decide
  have s2 : Seg (eShImm 4 r 2) (fun m m' => m'.reg = upd m.reg r (m.reg r <<< 2) ∧ m'.mem = m.mem) :=
    (seg_shImm .shl hr' (n := 2) (by decide)).mono fun _ _ h => h
  cases four
  · exact s2.mono fun _ _ h => h
  · refine ((seg_shImm .sar hr' (n := 1) (by decide)).seq s2).mono fun m m' ⟨m1, h1, h2⟩ => ⟨?_, h2.2.trans h1.2⟩
    rw [h2.1, h1.1, upd_eq, upd_upd, sar1]; rfl

/-- The lane's address less 7 into RAX. -/
theorem lane_seg (mv four : Bool) {o i : Nat} (ho : okReg o) (hi : okReg i) : Seg (laneT mv four o i) (fun m m2 => Room8 m →
    m2.reg = upd m.reg 0 (vget m o + scl four (vget m i)) ∧ Push1 m m2) := by
  have ix : Seg (if mv ∧ phys i = some 0 then eMovRR 0 0 else loadV i 0) (fun m m1 => Upd 0 (vget m i) m m1) := by
    split
    · rename_i h
      refine (seg_movRR (by decide : R16 0) (by decide : R16 0)).mono fun m m1 e => ?_
      rw [vget_phys h.2]
      exact ⟨by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩
    · exact seg_loadV (by decide)
  refine (seg_addrG ho hi ix fun r hr => scl_seg four hr).cast ?_
  unfold laneT; rfl

theorem f_ld32 (here : Nat) (rest : List UInt8) : fetch here ([0x8B, 0x40, 0x07] ++ rest) = some (.loadZ 4 0 0 (sx8 7), 3) := rfl
theorem f_st32 (here : Nat) (rest : List UInt8) : fetch here ([0x44, 0x89, 0x68, 0x07] ++ rest) = some (.storeN 4 0 (sx8 7) 13, 4) := rfl
theorem f_st32c (here : Nat) (rest : List UInt8) : fetch here ([0x89, 0x48, 0x07] ++ rest) = some (.storeN 4 0 (sx8 7) 1, 3) := rfl

theorem ld32_seg : Seg [0x8B, 0x40, 0x07] (fun m m' => m'.reg = upd m.reg 0 (readZ m.mem (m.reg 0 + 7) 4) ∧ m'.mem = m.mem) :=
  Seg.oneX (fun h r => f_ld32 h r) (fun _ => ⟨_, .loadZ⟩) (fun _ _ hx => by cases hx; rfl)
    (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)
theorem st32_seg : Seg [0x44, 0x89, 0x68, 0x07] (StR 0 (sx8 7) 13 4) :=
  Seg.oneX (fun h r => f_st32 h r) (fun _ => ⟨_, .storeN⟩) (fun _ _ hx => by cases hx; rfl)
    (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)
theorem st32c_seg : Seg [0x89, 0x48, 0x07] (fun m m' => m'.reg = m.reg ∧ m'.mem = writeN m.mem (m.reg 0 + 7) (m.reg 1) 4) :=
  Seg.oneX (fun h r => f_st32c h r) (fun _ => ⟨_, .storeN⟩) (fun _ _ hx => by cases hx; rfl)
    (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem f_ldLane {f : Nat} (hf : f < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse7 0xF2 0x10 (xp f) ++ rest) = some (.sse (.loadSd (xp f) 0 (sx8 7)), (eSse7 0xF2 0x10 (xp f)).length) := by
  xregs hf <;> rfl
theorem f_stLane (four : Bool) {f : Nat} (hf : f < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse7 (if four then 0xF3 else 0xF2) 0x11 (xp f) ++ rest) =
      some (.sse (.storeS (if four then 4 else 8) 0 (sx8 7) (xp f)), (eSse7 (if four then 0xF3 else 0xF2) 0x11 (xp f)).length) := by
  cases four <;> xregs hf <;> rfl

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m m1 m2 : X}

theorem Push1.below (h : Push1 m m1) (hr : 40 ≤ (m.reg 4).toNat) : ∀ x, Below m 40 x → m1.mem x = m.mem x := fun x hx => by
  rcases h with h | ⟨w, h⟩ <;> rw [h]
  have := sub8_toNat (r := m.reg 4) (by omega)
  have := toNat_lt64 (m.reg 4)
  unfold Below at hx
  exact wr_byte _ _ (by omega) (by omega)

theorem ARep.r40 (_ : ARep c K A m) (hz : c.room m 40) : 40 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega

/-- RAX is a lane's address less 7: the activation is as it was but for VR, and the lane's bytes are the spec's. -/
theorem ARep.lane {four : Bool} {o i : Nat} (hA : ARep c K A m) (hz : c.room m 40) (ho : okReg o) (hi : okReg i)
    (ko : K o = false) (ki : K i = false)
    (h : Room8 m → m1.reg = upd m.reg 0 (vget m o + scl four (vget m i)) ∧ Push1 m m1) :
    ARep c (fun v => K v || v == 16) { A with s := A.s.clobber } m1 ∧ m1.reg 0 + 7 = laneA four (A.s.reg o) (A.s.reg i) ∧
    (∀ p, p ≠ 0 → m1.reg p = m.reg p) := by
  obtain ⟨r1, w1⟩ := h (hA.stackOk hz).room8
  rw [hA.regs o ho ko, hA.regs i hi ki] at r1
  exact ⟨hA.scratch hz (fun p hp => by rw [r1, upd_ne hp]) (w1.below (hA.r40 hz)), by rw [r1, upd_eq]; rfl, fun p hp => by rw [r1, upd_ne hp]⟩

/-- The program's bytes read the same. -/
theorem ARep.heapZ (hA : ARep c K A m) {a : UInt64} {n : Nat} (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64)) :
    readZ m.mem a n = readZ A.s.mem a n := readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
theorem ARep.heap64 (hA : ARep c K A m) {a : UInt64} (hO : ∀ i : Nat, i < 8 → c.O (a + i.toUInt64)) :
    read64 m.mem a = read64 A.s.mem a := read64_agree fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2

/-- Bytes of the program's stored: RAX and the flags may change, and the 40 bytes below RSP. -/
theorem ARep.put (hA : ARep c K A m) (hz : c.room m 40) {a v : UInt64} {n : Nat} (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64))
    (hr : ∀ p, p ≠ 0 → m2.reg p = m.reg p) {M : Nat → UInt8} (hM : ∀ x, Below m 40 x → M x = m.mem x) (hm : m2.mem = writeN M a v n) :
    ARep c (fun v => K v || v == 16) { A with s := A.s.put a v n } m2 :=
  (hA.scratch (m' := { m2 with mem := M }) hz hr hM).window (m' := m2) hO rfl rfl hm

/-- RAX to Vd by a move that is always there. -/
theorem toDest_seg {d : Nat} (hd : okReg d) : Seg (eMovRR (dest d) 0 ++ storeScratch d) (fun m m' => ∀ c K A, ARep c K A m →
    ARep c (fun v => (K v || v == 16) && v != d) (A.set d (m.reg 0)) m') := by
  by_cases h : dest d = 0
  · refine ((seg_movRR (by decide : R16 0) (by decide : R16 0)).seq (fromRax_seg hd)).cast (by unfold fromRax; rw [h]; rfl) |>.mono ?_
    intro m m' ⟨m1, h1, h2⟩ c K A hA
    have r1 : m1.reg = m.reg := by rw [h1]; exact upd_self _ _
    rw [← r1]
    exact h2 c K A (hA.same r1 (by rw [h1]) (by rw [h1]; rfl))
  · exact (fromRax_seg hd).cast (by unfold fromRax; rw [if_neg h])

end

/-! ## In a template that saved RCX and RDX -/

section
variable {m m1 m2 : X} {k : UInt64}

/-- One word pushed and popped again. -/
theorem Scr.push1 (h : Scr m 16 m1) (hr : ∀ p, p ≠ 0 → m2.reg p = m1.reg p) (hp : Push1 m1 m2) (hx : m2.xmm = m1.xmm) : Scr m 16 m2 := by
  rcases hp with e | ⟨w, e⟩
  · exact h.step (fun p h0 _ _ => hr p h0) e fun q _ _ => by rw [hx]
  have r40 := h.room
  have hlt := toNat_lt64 (m.reg 4)
  have e24 : m1.reg 4 - 8 = m.reg 4 - 24 := by rw [h.rsp, sub_sub']; rfl
  have t24 : (m.reg 4 - 24).toNat = _ := subk_toNat r40 (by decide)
  have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat r40 (by decide)
  have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat r40 (by decide)
  simp only [UInt64.reduceToNat] at t8 t16 t24
  rw [e24] at e
  refine ⟨r40, fun p h0 h1 h2 h4 => (hr p h0).trans (h.regs p h0 h1 h2 h4), (hr 4 (by decide)).trans h.rsp, ?_, ?_, fun x hb => ?_, fun q h0 h1 => by rw [hx]; exact h.xmm q h0 h1⟩
  · rw [e, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.s1
  · rw [e, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.s2
  · unfold Below at hb
    rw [e, wr_byte _ _ (by omega) (by omega)]; exact h.mem x hb

theorem Scr.room8 (h : Scr m 16 m1) (hs : SlotsUp m) : Room8 m1 := fun v hv => by
  obtain ⟨a1, a2⟩ := hs v hv
  have r40 := h.room
  have e5 : vslot m1 v = vslot m v := by unfold vslot; rw [h.regs 5 (by decide) (by decide) (by decide) (by decide)]
  have e24 : m1.reg 4 - 8 = m.reg 4 - 24 := by rw [h.rsp, sub_sub']; rfl
  have t24 : (m.reg 4 - 24).toNat = _ := subk_toNat r40 (by decide)
  simp only [UInt64.reduceToNat] at t24
  have := toNat_lt64 (vslot m v)
  rw [e5, e24]
  constructor <;> simp only [UInt64.toNat_sub, Nat.reducePow] at * <;> omega
/-- A slot of the three (`j` up from RSP) filled from Vv, when it is not VR. -/
theorem slot_seg {v : Nat} (hv : okReg v) {st : List UInt8} {j : UInt64} (hj : j = 0 ∨ j = 8 ∨ j = 16)
    (hst : Seg st (fun m m' => m'.reg = m.reg ∧ m'.mem = write64 m.mem (m.reg 4 + j) (m.reg 0))) :
    FSeg (slotT v st) (fun m1 m2 => ∀ m, Scr m 40 m1 → SlotsUp m → (∀ p, p ≠ 0 → p ≠ 4 → m1.reg p = m.reg p) →
      read64 m1.mem (m.reg 4 - 40 + j) = m.reg 0 →
      Scr m 40 m2 ∧ (∀ p, p ≠ 0 → p ≠ 4 → m2.reg p = m.reg p) ∧ read64 m2.mem (m.reg 4 - 40 + j) = vget m v ∧
      ∀ i : UInt64, i = 0 ∨ i = 8 ∨ i = 16 → i ≠ j → read64 m2.mem (m.reg 4 - 40 + i) = read64 m1.mem (m.reg 4 - 40 + i)) := by
  unfold slotT
  split
  · rename_i hp
    exact Seg.nil.toF.mono fun m1 m2 ⟨h, _⟩ m S _ hr h0 => by subst h; exact ⟨S, hr, by rw [vget_phys hp]; exact h0, fun _ _ _ => rfl⟩
  · rename_i hp
    refine ((seg_loadV (v := v) (by decide : R16 0)).toF.seq hst.toF).mono fun m1 m3 ⟨m2, ⟨h2, x2⟩, ⟨r3, e3⟩, x3⟩ m S hs hr _ => ?_
    have S2 : Scr m 40 m2 := S.step (fun p h0 _ _ => by rw [h2.1, upd_ne h0]) h2.2.1 fun q _ _ => by rw [x2]
    have va : m2.reg 0 = vget m v := by
      rw [h2.1, upd_eq]; refine S.vget hs hv fun p hp' hpv => hr p (fun e => hp (e ▸ hpv)) (by omega)
    have r40 := S.room
    have hlt := toNat_lt64 (m.reg 4)
    have t40 : (m.reg 4 - 40).toNat = _ := subk_toNat r40 (by decide)
    have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat r40 (by decide)
    have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat r40 (by decide)
    simp only [UInt64.reduceToNat] at t40 t8 t16
    have at_ : ∀ i : UInt64, i = 0 ∨ i = 8 ∨ i = 16 → (m.reg 4 - 40 + i).toNat = (m.reg 4).toNat - 40 + i.toNat ∧ i.toNat ≤ 16 := fun i hi => by
      have : i.toNat ≤ 16 := by rcases hi with rfl | rfl | rfl <;> decide
      rw [UInt64.toNat_add, t40]; omega
    have tj := at_ j hj
    rw [S2.rsp, va] at e3
    refine ⟨⟨r40, fun p h0 h1 h2 h4 => by rw [r3]; exact S2.regs p h0 h1 h2 h4, by rw [r3]; exact S2.rsp, ?_, ?_, fun x hb => ?_,
      fun q h0 h1 => by rw [x3]; exact S2.xmm q h0 h1⟩, fun p h0 h4 => by rw [r3, h2.1, upd_ne h0]; exact hr p h0 h4, by rw [e3, read64_write64],
      fun i hi hij => ?_⟩
    · rw [e3, rd_other _ _ (by omega) (by omega) (by omega)]; exact S2.s1
    · rw [e3, rd_other _ _ (by omega) (by omega) (by omega)]; exact S2.s2
    · unfold Below at hb
      rw [e3, wr_byte _ _ (by omega) (by omega)]; exact S2.mem x hb
    · have ti := at_ i hi
      have : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat := by
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first | (exact absurd rfl hij) | decide
      rw [e3, rd_other _ _ (by omega) (by omega) (by omega), h2.2.1]

theorem st16_seg : Seg [0x48, 0x89, 0x44, 0x24, 0x10] (fun m m' => m'.reg = m.reg ∧ m'.mem = write64 m.mem (m.reg 4 + 16) (m.reg 0)) :=
  (rl_seg (is := [.store 4 16 0]) (by dec) (Q := fun s s' => s'.1 = s.1 ∧ s'.2 = write64 s.2 (s.1 4 + 16) (s.1 0))
    fun ⟨R, M⟩ => ⟨_, rfl, rfl, rfl⟩).mono fun _ _ h => h
theorem st0_seg : Seg [0x48, 0x89, 0x04, 0x24] (fun m m' => m'.reg = m.reg ∧ m'.mem = write64 m.mem (m.reg 4 + 0) (m.reg 0)) :=
  (rl_seg (is := [.store 4 0 0]) (by dec) (Q := fun s s' => s'.1 = s.1 ∧ s'.2 = write64 s.2 (s.1 4 + 0) (s.1 0))
    fun ⟨R, M⟩ => ⟨_, rfl, rfl, rfl⟩).mono fun _ _ h => h

/-- `f32-store`'s operands. -/
theorem stage3_seg {a b v : Nat} (ha : okReg a) (hb : okReg b) (hv : okReg v) : FSeg (stage3T a b v) (fun m1 m2 => ∀ m, Scr m 16 m1 →
    SlotsUp m → (∀ p, p ≠ 4 → m1.reg p = m.reg p) →
    Scr m 32 m2 ∧ read64 m2.mem (m.reg 4 - 24) = vget m a ∧ read64 m2.mem (m.reg 4 - 32) = vget m b ∧ m2.reg 0 = vget m v) := by
  unfold stage3T
  split
  · refine (((push0_seg.toF.seq (push0_seg.toF.seq push0_seg.toF) : FSeg [0x50, 0x50, 0x50] _)).seq ((slot_seg ha (.inr (.inr rfl)) st16_seg).seq
      ((slot_seg hb (.inr (.inl rfl)) st8_seg).seq ((slot_seg hv (.inl rfl) st0_seg).seq (seg_pop (by decide : R16 0) (by decide)).toF)))).mono ?_
    intro m1 m8 ⟨m4, ⟨m2, ⟨⟨r2, e2⟩, x2⟩, m3, ⟨⟨r3, e3⟩, x3⟩, ⟨r4, e4⟩, x4⟩, m5, h5, m6, h6, m7, h7, h8, x8⟩ m S1 hs hr
    obtain ⟨S2, p2⟩ := S1.push (.inl rfl) r2 e2 x2
    obtain ⟨S3, p3⟩ := S2.push (.inr (.inl rfl)) r3 e3 x3
    obtain ⟨S4, p4⟩ := S3.push (.inr (.inr rfl)) r4 e4 x4
    have r40 := S1.room
    have hlt := toNat_lt64 (m.reg 4)
    have t40 : (m.reg 4 - 40).toNat = _ := subk_toNat r40 (by decide)
    have t32 : (m.reg 4 - 32).toNat = _ := subk_toNat r40 (by decide)
    have t24 : (m.reg 4 - 24).toNat = _ := subk_toNat r40 (by decide)
    simp only [UInt64.reduceToNat] at t40 t32 t24
    have a16 : m.reg 4 - 40 + 16 = m.reg 4 - 24 := by apply u64_eq; rw [UInt64.toNat_add, t40, t24]; simp only [UInt64.reduceToNat]; omega
    have a8 : m.reg 4 - 40 + 8 = m.reg 4 - 32 := by apply u64_eq; rw [UInt64.toNat_add, t40, t32]; simp only [UInt64.reduceToNat]; omega
    have a0 : m.reg 4 - 40 + 0 = m.reg 4 - 40 := UInt64.add_zero _
    have q1 : ∀ p, p ≠ 4 → m1.reg p = m.reg p := hr
    have q2 : ∀ p, p ≠ 4 → m2.reg p = m.reg p := fun p h => by rw [r2, upd_ne h]; exact q1 p h
    have q3 : ∀ p, p ≠ 4 → m3.reg p = m.reg p := fun p h => by rw [r3, upd_ne h]; exact q2 p h
    have q4 : ∀ p, p ≠ 4 → m4.reg p = m.reg p := fun p h => by rw [r4, upd_ne h]; exact q3 p h
    have e33 : m3.reg 4 - 8 = m.reg 4 - 40 := by rw [S3.rsp, sub_sub']; rfl
    have e22 : m2.reg 4 - 8 = m.reg 4 - 32 := by rw [S2.rsp, sub_sub']; rfl
    have w0 : read64 m4.mem (m.reg 4 - 40) = m.reg 0 := (p4 : read64 m4.mem (m.reg 4 - 40) = _).trans (q3 0 (by decide))
    have w8 : read64 m4.mem (m.reg 4 - 32) = m.reg 0 := by
      rw [e4, e33, rd_other _ _ (by omega) (by omega) (by omega)]
      exact (p3 : read64 m3.mem (m.reg 4 - 32) = _).trans (q2 0 (by decide))
    have w16 : read64 m4.mem (m.reg 4 - 24) = m.reg 0 := by
      rw [e4, e33, rd_other _ _ (by omega) (by omega) (by omega), e3, e22, rd_other _ _ (by omega) (by omega) (by omega)]
      exact (p2 : read64 m2.mem (m.reg 4 - 24) = _).trans (q1 0 (by decide))
    obtain ⟨S5, q5, v5, o5⟩ := h5 m S4 hs (fun p _ h4 => q4 p h4) (by rw [a16]; exact w16)
    obtain ⟨S6, q6, v6, o6⟩ := h6 m S5 hs q5 (by rw [o5 8 (by simp) (by decide), a8]; exact w8)
    obtain ⟨S7, q7, v7, o7⟩ := h7 m S6 hs q6 (by rw [o6 0 (by simp) (by decide), o5 0 (by simp) (by decide), a0]; exact w0)
    have e8 : m8.mem = m7.mem := by rw [h8]
    have r8 : m8.reg = upd (upd m7.reg 4 (m7.reg 4 + 8)) 0 (read64 m7.mem (m7.reg 4)) := by rw [h8]
    have S8 : Scr m 32 m8 := S7.pop (k' := 32) a8 (by rw [r8, upd_ne (by decide), upd_eq]) (fun p h0 _ _ h4 => by rw [r8, upd_ne h0, upd_ne h4]) e8 x8
    refine ⟨S8, ?_, ?_, ?_⟩
    · rw [e8, ← a16, o7 16 (by simp) (by decide), o6 16 (by simp) (by decide)]; exact v5
    · rw [e8, ← a8, o7 8 (by simp) (by decide)]; exact v6
    · rw [r8, upd_eq, S7.rsp, ← a0]; exact v7
  · rename_i hc
    refine ((seg_loadV (v := a) (by decide : R16 0)).toF.seq (push0_seg.toF.seq ((seg_loadV (v := b) (by decide : R16 0)).toF.seq
      (push0_seg.toF.seq (seg_loadV (v := v) (by decide : R16 0)).toF)))).mono ?_
    intro m1 m6 ⟨m2, ⟨h2, x2⟩, m3, ⟨⟨r3, e3⟩, x3⟩, m4, ⟨h4, x4⟩, m5, ⟨⟨r5, e5⟩, x5⟩, h6, x6⟩ m hS hs hr
    have S2 : Scr m 16 m2 := hS.step (fun p h0 _ _ => by rw [h2.1, upd_ne h0]) h2.2.1 fun q _ _ => by rw [x2]
    obtain ⟨S3, p3⟩ := S2.push (.inl rfl) r3 e3 x3
    have S4 : Scr m 24 m4 := S3.step (fun p h0 _ _ => by rw [h4.1, upd_ne h0]) h4.2.1 fun q _ _ => by rw [x4]
    obtain ⟨S5, p5⟩ := S4.push (.inr (.inl rfl)) r5 e5 x5
    have S6 : Scr m 32 m6 := S5.step (fun p h0 _ _ => by rw [h6.1, upd_ne h0]) h6.2.1 fun q _ _ => by rw [x6]
    have va : m2.reg 0 = vget m a := by
      rw [h2.1, upd_eq]; exact hS.vget hs ha fun p hp _ => hr p (by omega)
    have q3 : ∀ p, p ≠ 0 → p ≠ 4 → m3.reg p = m.reg p := fun p h0 h => by rw [r3, upd_ne h, h2.1, upd_ne h0]; exact hr p h
    have vb : m4.reg 0 = vget m b := by
      rw [h4.1, upd_eq]; refine S3.vget hs hb fun p hp hpb => ?_
      by_cases h0 : p = 0
      · subst h0
        have : phys a = some 0 := Classical.byContradiction fun h => hc (.inl ⟨hpb, h⟩)
        rw [r3, upd_ne (by decide), va, vget_phys this]
      · exact q3 p h0 (by omega)
    have vv : m6.reg 0 = vget m v := by
      rw [h6.1, upd_eq]; refine S5.vget hs hv fun p hp hpv => ?_
      by_cases h0 : p = 0
      · subst h0
        have : phys b = some 0 := Classical.byContradiction fun h => hc (.inr ⟨hpv, .inr h⟩)
        rw [r5, upd_ne (by decide), vb, vget_phys this]
      · rw [r5, upd_ne (by omega), h4.1, upd_ne h0]; exact q3 p h0 (by omega)
    refine ⟨S6, ?_, ?_, vv⟩
    · have r40 := hS.room
      have t24 : (m.reg 4 - 24).toNat = _ := subk_toNat r40 (by decide)
      have t32 : (m.reg 4 - 32).toNat = _ := subk_toNat r40 (by decide)
      simp only [UInt64.reduceToNat] at t24 t32
      have hlt := toNat_lt64 (m.reg 4)
      have e4 : m4.reg 4 - 8 = m.reg 4 - 32 := by rw [S4.rsp, sub_sub']; rfl
      rw [h6.2.1, e5, e4, rd_other _ _ (by omega) (by omega) (by omega), h4.2.1]
      exact (p3 : read64 m3.mem (m.reg 4 - 24) = _).trans va
    · rw [h6.2.1]; exact (p5 : read64 m5.mem (m.reg 4 - 32) = _).trans vb

end

/-! ## Singles in a 64-bit word -/

theorem low_single (x : UInt64) (s : UInt32) : (x &&& 0xFFFFFFFF00000000 ||| s.toUInt64).toUInt32 = s := by
  apply UInt32.toNat_inj.mp
  have hs : s.toNat < 2 ^ 32 := s.toNat_lt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_or, UInt64.toNat_and, UInt32.toNat_toUInt64, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  simp only [UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.and_zero, Nat.zero_or]; omega

theorem and_single (x : UInt64) : x &&& 0xFFFFFFFF = x.toUInt32.toUInt64 := by
  apply u64_eq
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- Four bytes stored are the low half's. -/
theorem writeN4 (M : Nat → UInt8) (a : UInt64) {v w : UInt64} (h : v.toUInt32 = w.toUInt32) : writeN M a v 4 = writeN M a w 4 := by
  have e : v.toNat % 2 ^ 32 = w.toNat % 2 ^ 32 := by
    rw [← UInt64.toNat_toUInt32, ← UInt64.toNat_toUInt32, h]
  funext x
  simp only [writeN]
  split
  · rename_i hx
    apply UInt8.toNat_inj.mp
    generalize UInt64.ofNat x - a = d at hx
    have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
      have := hx.1
      have : d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 := by omega
      rcases this with h | h | h | h
      · exact .inl (u64_eq h)
      · exact .inr (.inl (u64_eq h))
      · exact .inr (.inr (.inl (u64_eq h)))
      · exact .inr (.inr (.inr (u64_eq h)))
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceMul, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at * <;> omega
  · rfl

theorem readZ_u32 (M : Nat → UInt8) (a : UInt64) : (readZ M a 4).toUInt32.toUInt64 = readZ M a 4 := by
  rw [← and_single]; apply u64_eq
  rw [UInt64.toNat_and]
  refine (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt ?_)
  unfold readZ
  simp only [List.range, List.range.loop, List.foldr]
  rw [UInt64.toNat_ofNat']
  have := (M (a + (0 : Nat).toUInt64).toNat).toNat_lt; have := (M (a + (1 : Nat).toUInt64).toNat).toNat_lt
  have := (M (a + (2 : Nat).toUInt64).toNat).toNat_lt; have := (M (a + (3 : Nat).toUInt64).toNat).toNat_lt
  omega

end Mvmproof
