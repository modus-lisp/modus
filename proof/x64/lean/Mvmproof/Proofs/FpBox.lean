import Mvmproof.Proofs.Fp

/-!
# Making a box

The boxed float templates save RCX and RDX on the stack and work in RAX, RCX, RDX, xmm0 and xmm1
(`Scr`).  Their last part is one: the double in an FP register goes into a new box at R12
(`box_seg`), and what that leaves is the activation with the box (`ARep.boxed`).
-/
namespace Mvmproof
variable [Gca]

/-! ## The box in memory -/

theorem boxMem_congr {sg : Bool} {M M' : Nat → UInt8} {x : Nat} (a w : UInt64) (h : M x = M' x) : boxMem sg M a w x = boxMem sg M' a w x := by
  simp only [boxMem, write64, h]

theorem boxMem_other {sg : Bool} (M : Nat → UInt8) (a w : UInt64) {x : UInt64} (h : 48 ≤ (x - a).toNat) : boxMem sg M a w x.toNat = M x.toNat := by
  have k : ∀ b : UInt64, b.toNat ≤ 40 → 8 ≤ (x - (a + b)).toNat := fun b hb => by
    have := toNat_lt64 x; have := toNat_lt64 a
    simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.reducePow] at *; omega
  unfold boxMem
  rw [write64_other _ _ _ _ (k 40 (by decide)), write64_other _ _ _ _ (k 32 (by decide)), write64_other _ _ _ _ (k 24 (by decide)),
    write64_other _ _ _ _ (k 16 (by decide)), write64_other _ _ _ _ (by omega)]

theorem part_chunk {w k : UInt64} : sarW (part w k) 1 &&& 0xFFFF = w >>> k &&& 0xFFFF := by
  unfold part sarW
  apply UInt64.toBitVec_inj.mp
  show (((w >>> k &&& 0xFFFF).toBitVec <<< 1).sshiftRight 1) &&& 0xFFFF = (w >>> k &&& 0xFFFF).toBitVec
  have hx : (w >>> k &&& 0xFFFF).toBitVec.toNat < 65536 := by
    show (w >>> k &&& 0xFFFF).toNat < _; rw [and16]; omega
  generalize (w >>> k &&& 0xFFFF).toBitVec = x at hx
  have e : ((x <<< 1).sshiftRight 1).toNat = x.toNat := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, decide_eq_false_iff_not]; omega)]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [BitVec.eq_of_toNat_eq e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans (Nat.mod_eq_of_lt hx)

theorem or4 {a b c d : Nat} (hb : b < 65536) (hc : c < 65536) (hd : d < 65536) :
    2 ^ 48 * a ||| (2 ^ 32 * b ||| (2 ^ 16 * c ||| d)) = 2 ^ 48 * a + (2 ^ 32 * b + (2 ^ 16 * c + d)) := by
  have e1 := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := d) (by omega) c
  have e2 := Nat.two_pow_add_eq_or_of_lt (i := 32) (b := 2 ^ 16 * c + d) (by omega) b
  have e3 := Nat.two_pow_add_eq_or_of_lt (i := 48) (b := 2 ^ 32 * b + (2 ^ 16 * c + d)) (by omega) a
  rw [← e1, ← e2, ← e3]

theorem shl_nat (x k : UInt64) (n : Nat) (hk : k.toNat = n) (hn : n < 64) (h : 2 ^ n * x.toNat < 2 ^ 64) : (x <<< k).toNat = 2 ^ n * x.toNat := by
  rw [UInt64.toNat_shiftLeft, hk, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem parts (w : UInt64) : ((w >>> 48 &&& 0xFFFF) <<< 48 ||| (w >>> 32 &&& 0xFFFF) <<< 32 ||| (w >>> 16 &&& 0xFFFF) <<< 16 |||
    (w >>> 0 &&& 0xFFFF)) = w := by
  have hw := toNat_lt64 w
  have h1 : (w >>> 48 &&& 0xFFFF).toNat = w.toNat / 2 ^ 48 % 65536 := by rw [and16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : (w >>> 32 &&& 0xFFFF).toNat = w.toNat / 2 ^ 32 % 65536 := by rw [and16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h3 : (w >>> 16 &&& 0xFFFF).toNat = w.toNat / 2 ^ 16 % 65536 := by rw [and16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h4 : (w >>> 0 &&& 0xFFFF).toNat = w.toNat % 65536 := by
    rw [and16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; show w.toNat / 2 ^ 0 % _ = _; rw [Nat.pow_zero, Nat.div_one]
  apply UInt64.toNat_inj.mp
  rw [UInt64.or_assoc, UInt64.or_assoc, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, shl_nat _ 48 48 rfl (by decide) (by omega),
    shl_nat _ 32 32 rfl (by decide) (by omega), shl_nat _ 16 16 rfl (by decide) (by omega), or4 (by omega) (by omega) (by omega)]
  omega

/-- What a new box holds is what is read back. -/
theorem fbits_boxMem (sg : Bool) (M : Nat → UInt8) (a w : UInt64) : fbits (boxMem sg M a w) (a + 9) = w := by
  have dj : ∀ i j : UInt64, i.toNat ≤ 40 → j.toNat ≤ 40 → i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat → Dj (a + i) (a + j) := by
    intro i j hi hj h
    have := toNat_lt64 a
    constructor <;> simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.reducePow] at * <;> omega
  have e : ∀ i j : UInt64, a + i + j = a + (i + j) := fun i j => UInt64.add_assoc ..
  unfold fbits chunk
  rw [e, e, e, e, show (9 + 7 : UInt64) = 16 from rfl, show (9 + 15 : UInt64) = 24 from rfl, show (9 + 23 : UInt64) = 32 from rfl,
    show (9 + 31 : UInt64) = 40 from rfl]
  unfold boxMem
  rw [read64_write64_dj _ _ (dj 40 16 (by decide) (by decide) (by decide)), read64_write64_dj _ _ (dj 32 16 (by decide) (by decide) (by decide)),
    read64_write64_dj _ _ (dj 24 16 (by decide) (by decide) (by decide)), read64_write64,
    read64_write64_dj _ _ (dj 40 24 (by decide) (by decide) (by decide)), read64_write64_dj _ _ (dj 32 24 (by decide) (by decide) (by decide)),
    read64_write64, read64_write64_dj _ _ (dj 40 32 (by decide) (by decide) (by decide)), read64_write64, read64_write64]
  rw [part_chunk, part_chunk, part_chunk, part_chunk]; exact parts w

/-! ## The machine while a template works -/

/-- The spill slots are at or above RSP, and do not wrap. -/
def SlotsUp (m : X) : Prop := ∀ v, spilled v = true → (m.reg 4).toNat ≤ (vslot m v).toNat ∧ (vslot m v).toNat + 8 ≤ 2 ^ 64

/-- From `m`: RCX and RDX pushed, `k` bytes in all; RAX, RCX, RDX, xmm0, xmm1 and the flags anything. -/
structure Scr (m : X) (k : UInt64) (m1 : X) : Prop where
  room : 40 ≤ (m.reg 4).toNat
  regs : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 4 → m1.reg p = m.reg p
  rsp : m1.reg 4 = m.reg 4 - k
  s1 : read64 m1.mem (m.reg 4 - 8) = m.reg 1
  s2 : read64 m1.mem (m.reg 4 - 16) = m.reg 2
  mem : ∀ x, Below m 40 x → m1.mem x = m.mem x
  xmm : ∀ q, q ≠ 0 → q ≠ 1 → m1.xmm q = m.xmm q

section
variable {m m1 m2 : X} {k : UInt64}

theorem Scr.step (h : Scr m k m1) (hr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → m2.reg p = m1.reg p) (hm : m2.mem = m1.mem)
    (hx : ∀ q, q ≠ 0 → q ≠ 1 → m2.xmm q = m1.xmm q) : Scr m k m2 :=
  ⟨h.room, fun p h0 h1 h2 h4 => (hr p h0 h1 h2).trans (h.regs p h0 h1 h2 h4), (hr 4 (by decide) (by decide) (by decide)).trans h.rsp,
    by rw [hm]; exact h.s1, by rw [hm]; exact h.s2, fun x hb => by rw [hm]; exact h.mem x hb, fun q h0 h1 => (hx q h0 h1).trans (h.xmm q h0 h1)⟩

/-- A vreg reads the same while RAX, RCX and RDX are. -/
theorem Scr.vget (h : Scr m k m1) (hs : SlotsUp m) {v : Nat} (hv : okReg v)
    (hr : ∀ p, p = 0 ∨ p = 1 ∨ p = 2 → phys v = some p → m1.reg p = m.reg p) : vget m1 v = vget m v := by
  cases hp : phys v with
  | some p =>
    rw [vget_phys hp, vget_phys hp]
    by_cases hc : p = 0 ∨ p = 1 ∨ p = 2
    · exact hr p hc hp
    · exact h.regs p (by omega) (by omega) (by omega) (phys_ne hp).1
  | none =>
    obtain ⟨h1, h2⟩ := hs v (phys_none hv hp)
    have hr := h.room
    rw [vget_spill hp, vget_spill hp, show vslot m1 v = vslot m v by unfold vslot; rw [h.regs 5 (by decide) (by decide) (by decide) (by decide)]]
    exact rd_congr h2 fun x hx _ => h.mem x (.inr (by omega))

theorem ARep.slotsUp {c : Ctx} {K : Nat → Bool} {A : Act} (h : ARep c K A m) : SlotsUp m := fun v hv => by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg hb
  have sl := slot_toNat (m := m) hv (by rw [h.bp]; omega)
  have := spilled_range hv
  rw [h.bp] at sl; omega

theorem subk_toNat {r k : UInt64} (h : 40 ≤ r.toNat) (hk : k.toNat ≤ 40) : (r - k).toNat = r.toNat - k.toNat := by
  have := toNat_lt64 r
  rw [UInt64.toNat_sub]; omega

/-- RAX pushed at `r - k - 8`, `k` 16, 24 or 32. -/
theorem Scr.push (h : Scr m k m1) (hk : k = 16 ∨ k = 24 ∨ k = 32) (hr : m2.reg = upd m1.reg 4 (m1.reg 4 - 8))
    (hm : m2.mem = write64 m1.mem (m1.reg 4 - 8) (m1.reg 0)) (hx : m2.xmm = m1.xmm) :
    Scr m (k + 8) m2 ∧ read64 m2.mem (m.reg 4 - (k + 8)) = m1.reg 0 := by
  have e : m1.reg 4 - 8 = m.reg 4 - (k + 8) := by rw [h.rsp, sub_sub']
  rw [e] at hr hm
  have hr40 := h.room
  have t : (m.reg 4 - (k + 8)).toNat = (m.reg 4).toNat - (k + 8).toNat := subk_toNat hr40 (by rcases hk with rfl | rfl | rfl <;> decide)
  have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat hr40 (by decide)
  have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat hr40 (by decide)
  have hlt := toNat_lt64 (m.reg 4)
  have kb : 24 ≤ (k + 8).toNat ∧ (k + 8).toNat ≤ 40 := by rcases hk with rfl | rfl | rfl <;> decide
  simp only [UInt64.reduceToNat] at t8 t16
  refine ⟨⟨hr40, fun p h0 h1 h2 h4 => by rw [hr, upd_ne h4]; exact h.regs p h0 h1 h2 h4, by rw [hr, upd_eq], ?_, ?_, fun x hb => ?_, fun q h0 h1 => by rw [hx]; exact h.xmm q h0 h1⟩, ?_⟩
  · rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.s1
  · rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.s2
  · unfold Below at hb
    rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.mem x hb
  · rw [hm, read64_write64]
end

theorem save_dec : Dec saveT [.push 1, .push 2] := by dec

theorem save_seg : Seg saveT (fun m m' => m'.xmm = m.xmm → 40 ≤ (m.reg 4).toNat → Scr m 16 m' ∧ ∀ p, p ≠ 4 → m'.reg p = m.reg p) := by
  refine (rl_seg save_dec (Q := fun s s' => s'.1 = upd (upd s.1 4 (s.1 4 - 8)) 4 (s.1 4 - 8 - 8) ∧
    s'.2 = write64 (write64 s.2 (s.1 4 - 8) (s.1 1)) (s.1 4 - 8 - 8) (s.1 2)) fun ⟨R, M⟩ => ⟨_, rfl, rfl, rfl⟩).mono ?_
  intro m m' ⟨h1, h2⟩ hx hr
  simp only at h1 h2
  rw [sub8_8] at h1 h2
  have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat hr (by decide)
  have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat hr (by decide)
  have hlt := toNat_lt64 (m.reg 4)
  simp only [UInt64.reduceToNat] at t8 t16
  have rp : ∀ p, p ≠ 4 → m'.reg p = m.reg p := fun p h => by rw [h1, upd_ne h, upd_ne h]
  refine ⟨⟨hr, fun p _ _ _ h => rp p h, by rw [h1, upd_eq], ?_, by rw [h2, read64_write64], fun x hb => ?_, fun q _ _ => by rw [hx]⟩, rp⟩
  · rw [h2, rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · unfold Below at hb
    rw [h2, wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]

/-! ## Two operands on the stack -/

theorem push0_seg : Seg [0x50] (fun m m' => m'.reg = upd m.reg 4 (m.reg 4 - 8) ∧ m'.mem = write64 m.mem (m.reg 4 - 8) (m.reg 0)) :=
  (seg_push (by decide : R16 0)).mono fun m m' h => ⟨by rw [h], by rw [h]⟩

theorem st8_seg : Seg [0x48, 0x89, 0x44, 0x24, 0x08] (fun m m' => m'.reg = m.reg ∧ m'.mem = write64 m.mem (m.reg 4 + 8) (m.reg 0)) := by
  refine (rl_seg (is := [.store 4 8 0]) (by dec) (Q := fun s s' => s'.1 = s.1 ∧ s'.2 = write64 s.2 (s.1 4 + 8) (s.1 0))
    fun ⟨R, M⟩ => ⟨_, rfl, rfl, rfl⟩).mono fun _ _ h => h

theorem stage_seg {a b : Nat} (ha : okReg a) (hb : okReg b) : FSeg (stageT a b) (fun m1 m2 => ∀ m, Scr m 16 m1 → SlotsUp m →
    (∀ p, p ≠ 4 → m1.reg p = m.reg p) →
    Scr m 32 m2 ∧ read64 m2.mem (m.reg 4 - 24) = vget m a ∧ read64 m2.mem (m.reg 4 - 32) = vget m b) := by
  unfold stageT
  split
  · rename_i hc
    refine ((push0_seg.toF.seq push0_seg.toF : FSeg [0x50, 0x50] _).seq ((seg_loadV (v := a) (by decide : R16 0)).toF.seq st8_seg.toF)).mono ?_
    intro m1 m5 ⟨m3, ⟨m2, ⟨⟨r2, e2⟩, x2⟩, ⟨r3, e3⟩, x3⟩, m4, ⟨h4, x4⟩, ⟨r5, e5⟩, x5⟩ m hS hs hr
    obtain ⟨S2, _⟩ := hS.push (.inl rfl) r2 e2 x2
    obtain ⟨S3, p3⟩ := S2.push (.inr (.inl rfl)) r3 e3 x3
    have S4 : Scr m 32 m4 := S3.step (fun p h0 _ _ => by rw [h4.1, upd_ne h0]) h4.2.1 fun q _ _ => by rw [x4]
    have r40 := hS.room
    have t24 : (m.reg 4 - 24).toNat = _ := subk_toNat r40 (by decide)
    have t32 : (m.reg 4 - 32).toNat = _ := subk_toNat r40 (by decide)
    have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat r40 (by decide)
    have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat r40 (by decide)
    simp only [UInt64.reduceToNat] at t8 t16 t24 t32
    have hlt := toNat_lt64 (m.reg 4)
    have r3e : ∀ p, p ≠ 4 → m3.reg p = m.reg p := fun p h => by rw [r3, upd_ne h, r2, upd_ne h]; exact hr p h
    have at24 : m4.reg 4 + 8 = m.reg 4 - 24 := by
      rw [S4.rsp]; apply u64_eq
      rw [t24, UInt64.toNat_add, t32]; simp only [UInt64.reduceToNat]; omega
    have va : m4.reg 0 = vget m a := by
      rw [h4.1, upd_eq]; exact S3.vget hs ha fun p hp _ => r3e p (by omega)
    rw [at24, va] at e5
    refine ⟨⟨r40, fun p h0 h1 h2 h4' => by rw [r5]; exact S4.regs p h0 h1 h2 h4', by rw [r5]; exact S4.rsp, ?_, ?_, fun x hb' => ?_,
      fun q h0 h1 => by rw [x5]; exact S4.xmm q h0 h1⟩, by rw [e5, read64_write64], ?_⟩
    · rw [e5, rd_other _ _ (by omega) (by omega) (by omega)]; exact S4.s1
    · rw [e5, rd_other _ _ (by omega) (by omega) (by omega)]; exact S4.s2
    · unfold Below at hb'
      rw [e5, wr_byte _ _ (by omega) (by omega)]; exact S4.mem x hb'
    · rw [e5, rd_other _ _ (by omega) (by omega) (by omega), h4.2.1, vget_phys hc.1]
      refine (p3 : read64 m3.mem (m.reg 4 - 32) = _).trans ?_
      rw [r2, upd_ne (by decide)]; exact hr 0 (by decide)
  · rename_i hc
    refine ((seg_loadV (v := a) (by decide : R16 0)).toF.seq (push0_seg.toF.seq ((seg_loadV (v := b) (by decide : R16 0)).toF.seq push0_seg.toF))).mono ?_
    intro m1 m5 ⟨m2, ⟨h2, x2⟩, m3, ⟨⟨r3, e3⟩, x3⟩, m4, ⟨h4, x4⟩, ⟨r5, e5⟩, x5⟩ m hS hs hr
    have S2 : Scr m 16 m2 := hS.step (fun p h0 _ _ => by rw [h2.1, upd_ne h0]) h2.2.1 fun q _ _ => by rw [x2]
    obtain ⟨S3, p3⟩ := S2.push (.inl rfl) r3 e3 x3
    have S4 : Scr m 24 m4 := S3.step (fun p h0 _ _ => by rw [h4.1, upd_ne h0]) h4.2.1 fun q _ _ => by rw [x4]
    obtain ⟨S5, p5⟩ := S4.push (.inr (.inl rfl)) r5 e5 x5
    have va : m2.reg 0 = vget m a := by
      rw [h2.1, upd_eq]; exact hS.vget hs ha fun p hp _ => hr p (by omega)
    have r3e : ∀ p, p ≠ 0 → p ≠ 4 → m3.reg p = m.reg p := fun p h0 h => by rw [r3, upd_ne h, h2.1, upd_ne h0]; exact hr p h
    have vb : m4.reg 0 = vget m b := by
      rw [h4.1, upd_eq]; refine S3.vget hs hb fun p hp hpb => ?_
      by_cases h0 : p = 0
      · subst h0
        -- Vb is VR, so Va is too
        have : phys a = some 0 := Classical.byContradiction fun h => hc ⟨hpb, h⟩
        rw [r3, upd_ne (by decide), va, vget_phys this]
      · exact r3e p h0 (by omega)
    refine ⟨S5, ?_, p5.trans vb⟩
    have r40 := hS.room
    have t24 : (m.reg 4 - 24).toNat = _ := subk_toNat r40 (by decide)
    have t32 : (m.reg 4 - 32).toNat = _ := subk_toNat r40 (by decide)
    simp only [UInt64.reduceToNat] at t24 t32
    have hlt := toNat_lt64 (m.reg 4)
    have e4 : m4.reg 4 - 8 = m.reg 4 - 32 := by rw [S4.rsp, sub_sub']; rfl
    rw [e5, e4, rd_other _ _ (by omega) (by omega) (by omega), h4.2.1]
    exact (p3 : read64 m3.mem (m.reg 4 - 24) = _).trans va

/-- `pop rax`, and the bits of the box it points to. -/
theorem popbits_seg : Seg ([0x58] ++ bitsT) (fun m m' => m'.reg 1 = fbits m.mem (read64 m.mem (m.reg 4)) ∧ m'.reg 4 = m.reg 4 + 8 ∧
    (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 4 → m'.reg p = m.reg p) ∧ m'.mem = m.mem) := by
  refine (((seg_pop (by decide : R16 0) (by decide)) : Seg [0x58] _).seq bits_seg).mono fun m m' ⟨m1, h1, h2, h3, h4⟩ => ?_
  have r1 : m1.reg = upd (upd m.reg 4 (m.reg 4 + 8)) 0 (read64 m.mem (m.reg 4)) := by rw [h1]
  have e1 : m1.mem = m.mem := by rw [h1]
  exact ⟨by rw [h2, r1, upd_eq, e1], by rw [h3 4 (by decide) (by decide), r1, upd_ne (by decide), upd_eq],
    fun p p0 p1 p2 p4 => by rw [h3 p p1 p2, r1, upd_ne p0, upd_ne p4], h4.trans e1⟩

/-- A word popped. -/
theorem Scr.pop {m m1 m2 : X} {k k' : UInt64} (h : Scr m k m1) (hk : m.reg 4 - k + 8 = m.reg 4 - k') (h4 : m2.reg 4 = m1.reg 4 + 8)
    (hr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 4 → m2.reg p = m1.reg p) (hm : m2.mem = m1.mem) (hx : m2.xmm = m1.xmm) : Scr m k' m2 :=
  ⟨h.room, fun p h0 h1 h2 h4 => (hr p h0 h1 h2 h4).trans (h.regs p h0 h1 h2 h4), by rw [h4, h.rsp, hk],
    by rw [hm]; exact h.s1, by rw [hm]; exact h.s2, fun x hb => by rw [hm]; exact h.mem x hb, fun q h0 h1 => by rw [hx]; exact h.xmm q h0 h1⟩

/-- A box of the program's reads the same. -/
theorem Scr.bits {c : Ctx} {K : Nat → Bool} {A : Act} {m m1 : X} {k p : UInt64} (h : Scr m k m1) (hA : ARep c K A m) (hz : c.room m 40)
    (hO : ∀ i : Nat, i < 32 → c.O (p + 7 + i.toUInt64)) : fbits m1.mem p = fbits A.s.mem p :=
  fbits_congr fun i hi => (h.mem _ (hA.sOut hz (hO i hi).1)).trans (hA.heap _ (hO i hi).1 (hO i hi).2)

/-! ## The box -/

theorem head_seg (sg : Bool) : Seg (headT sg) (fun m m' => m'.reg = upd m.reg 1 (headW sg) ∧ m'.mem = write64 m.mem (m.reg 12) (headW sg)) := by
  refine (rl_seg (is := [.movImm 1 (headW sg), .store 12 0 1]) (.cons 10 (by cases sg <;> decide) (fun _ _ => by cases sg <;> rfl) (by cases sg <;> dec))
    (Q := fun s s' => s'.1 = upd s.1 1 (headW sg) ∧ s'.2 = write64 s.2 (s.1 12) (headW sg)) fun ⟨R, M⟩ => ⟨_, rfl, rfl, ?_⟩).mono fun _ _ h => h
  show write64 M (R 12 + 0) (headW sg) = _
  rw [UInt64.add_zero]

def chunksI : List Instr := [.movRR 2 1, .shImm .shr 2 48, .shImm .shl 2 1, .store 12 16 2,
  .movRR 2 1, .shImm .shl 2 16, .shImm .shr 2 48, .shImm .shl 2 1, .store 12 24 2,
  .movRR 2 1, .shImm .shl 2 32, .shImm .shr 2 48, .shImm .shl 2 1, .store 12 32 2,
  .movRR 2 1, .shImm .shl 2 48, .shImm .shr 2 48, .shImm .shl 2 1, .store 12 40 2]
theorem chunks_dec : Dec chunksT chunksI := by dec

theorem pt0 (w : UInt64) : w >>> (48 &&& 63) <<< (1 &&& 63) = part w 48 := by
  have := toNat_lt64 w
  unfold part; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, and16, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega
theorem pt1 (w : UInt64) : w <<< (16 &&& 63) >>> (48 &&& 63) <<< (1 &&& 63) = part w 32 := by
  unfold part; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, and16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega
theorem pt2 (w : UInt64) : w <<< (32 &&& 63) >>> (48 &&& 63) <<< (1 &&& 63) = part w 16 := by
  unfold part; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, and16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega
theorem pt3 (w : UInt64) : w <<< (48 &&& 63) >>> (48 &&& 63) <<< (1 &&& 63) = part w 0 := by
  unfold part; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, and16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega

theorem chunks_seg : Seg chunksT (fun m m' => (∀ p, p ≠ 2 → m'.reg p = m.reg p) ∧
    m'.mem = write64 (write64 (write64 (write64 m.mem (m.reg 12 + 16) (part (m.reg 1) 48)) (m.reg 12 + 24) (part (m.reg 1) 32))
      (m.reg 12 + 32) (part (m.reg 1) 16)) (m.reg 12 + 40) (part (m.reg 1) 0)) := by
  refine (rl_seg chunks_dec (Q := fun s s' => (∀ p, p ≠ 2 → s'.1 p = s.1 p) ∧
    s'.2 = write64 (write64 (write64 (write64 s.2 (s.1 12 + 16) (part (s.1 1) 48)) (s.1 12 + 24) (part (s.1 1) 32))
      (s.1 12 + 32) (part (s.1 1) 16)) (s.1 12 + 40) (part (s.1 1) 0))
    fun ⟨R, M⟩ => ⟨_, rfl, fun p h => ?_, ?_⟩).mono fun _ _ h => h
  · simp only [upd, h, ↓reduceIte]
  · simp only
    rw [← pt0, ← pt1, ← pt2, ← pt3]; rfl

theorem past_seg : Seg (pastT ++ backT) (fun m m' => m'.reg 0 = m.reg 12 + 9 ∧ m'.reg 12 = m.reg 12 + 48 ∧
    m'.reg 4 = m.reg 4 + 8 + 8 ∧ m'.reg 2 = read64 m.mem (m.reg 4) ∧ m'.reg 1 = read64 m.mem (m.reg 4 + 8) ∧
    (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 4 → p ≠ 12 → m'.reg p = m.reg p) ∧ m'.mem = m.mem) := by
  refine (rl_seg (is := [.lea 0 12 9, .aluImm .add 12 48, .pop 2, .pop 1]) (by dec) (Q := fun s s' => s'.1 0 = s.1 12 + 9 ∧ s'.1 12 = s.1 12 + 48 ∧
    s'.1 4 = s.1 4 + 8 + 8 ∧ s'.1 2 = read64 s.2 (s.1 4) ∧ s'.1 1 = read64 s.2 (s.1 4 + 8) ∧
    (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 4 → p ≠ 12 → s'.1 p = s.1 p) ∧ s'.2 = s.2)
    fun ⟨R, M⟩ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun p h0 h1 h2 h4 h12 => ?_, rfl⟩).mono fun _ _ h => h
  simp only [upd, h0, h1, h2, h4, h12, ↓reduceIte]

theorem opt_mark (gc : Bool) : Seg (if gc then markT false 12 else []) (fun mA mB => ∀ (C : UInt64 → Prop) (m : X),
    (gc = true → Coll C m ∧ mA.reg 4 = m.reg 4 - 16 ∧ BitIn C false mA.mem (mA.reg 12)) →
    mB.reg = mA.reg ∧ (∀ x, ¬ C x → 8 ≤ (x - (mA.reg 4 - 8)).toNat → 8 ≤ (x - (mA.reg 4 - 16)).toNat →
      8 ≤ (x - (mA.reg 4 - 24)).toNat → mB.mem x.toNat = mA.mem x.toNat) ∧
    (gc = true → ∀ x, C x → mB.mem x.toNat = setBit false mA.mem (mA.reg 12) x.toNat)) := by
  cases gc
  · exact Seg.nil.mono fun mA mB h C m _ => by subst h; exact ⟨rfl, fun _ _ _ _ _ => rfl, nofun⟩
  · exact (mark_far false).mono fun mA mB h C m hc => by
      obtain ⟨h1, h2, h3⟩ := hc rfl
      obtain ⟨a, b, t⟩ := h C m 16 (.inr rfl) h1 h2 h3
      exact ⟨a, b, fun _ => t⟩

/-- After it: the box made from `w`, its address in RAX, the rest as in `m`. -/
structure Boxed (gc : Bool) (C : UInt64 → Prop) (sg : Bool) (m : X) (w : UInt64) (m' : X) : Prop where
  rax : m'.reg 0 = m.reg 12 + 9
  r12 : m'.reg 12 = m.reg 12 + 48
  regs : ∀ p, p ≠ 0 → p ≠ 12 → m'.reg p = m.reg p
  mem : ∀ x : UInt64, Below m 40 x.toNat → ¬ C x → m'.mem x.toNat = boxMem sg m.mem (m.reg 12) w x.toNat
  tab : gc = true → ∀ x : UInt64, C x → m'.mem x.toNat = setBit false (boxMem sg m.mem (m.reg 12) w) (m.reg 12) x.toNat
  xmm : ∀ q, q ≠ 0 → q ≠ 1 → m'.xmm q = m.xmm q

theorem f_movqR {q : Nat} (hq : q = 0 ∨ ∃ f, f < 12 ∧ q = xp f) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0x66] true 0x7E q 1 ++ rest) = some (.sse (.movqR 1 q), (eSse [0x66] true 0x7E q 1).length) := by
  rcases hq with rfl | ⟨f, hf, rfl⟩
  · rfl
  · xregs hf <;> rfl

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X} {gc : Bool} {w : UInt64}

/-- What the box's code asks: its bytes are the program's, and its start bit is in `C`, which is apart from the stack and from the words
that say where the bitmaps are. -/
structure BoxAt (gc : Bool) (E : Env) (C : UInt64 → Prop) (s : S) : Prop where
  o : ∀ i : Nat, i < 48 → E.O (s.reg 17 + i.toUInt64)
  cfg : gc = true → ∀ i : Nat, i < 48 → ∀ a ∈ cfgWords, 8 ≤ (s.reg 17 + i.toUInt64 - a).toNat
  bit : gc = true → BitIn C false s.mem (s.reg 17)
  out : ∀ x, C x → x.toNat < E.lo ∨ E.hi ≤ x.toNat
  nc : gc = true → ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → ¬ C (a + i.toUInt64)

theorem BoxOk.at (h : BoxOk gc c.toEnv A.s) (hap : c.Apart) (hcf : gc = true → c.Cfg) : BoxAt gc c.toEnv c.G A.s :=
  ⟨h.1, fun g => (h.2 g).1, fun g => (h.2 g).2, fun x hx => hap x hx.1, fun g a ha i hi q => (hcf g a ha i hi).2 q.1⟩

/-- The box's bitmap word. -/
def BoxBit (s : S) (x : UInt64) : Prop := (x - bitWord false s.mem (s.reg 17)).toNat < 8

theorem BoxM.at (h : BoxM c.toEnv A.s) : BoxAt gc c.toEnv (BoxBit A.s) A.s :=
  ⟨h.o, fun _ => h.cfg, fun _ i hi => by show (_ - _ : UInt64).toNat < 8; rw [add_sub_left', toU hi]; exact hi, fun x hx => (h.bit x hx).1.1, fun _ a ha i hi q => by
    have := (h.bit _ q).2.1 a ha
    rw [add_sub_left', toU hi] at this; omega⟩

/-- Where the box goes. -/
theorem BoxAt.far {C : UInt64 → Prop} (h : BoxAt gc c.toEnv C A.s) {x : UInt64} (hx : ¬ c.O x) : 48 ≤ (x - A.s.reg 17).toNat :=
  outside fun i hi e => hx (e ▸ h.o i hi)

theorem ARep.va (h : ARep c K A m) (hk : K 17 = false) : m.reg 12 = A.s.reg 17 := h.regs 17 (by decide) hk

theorem box_seg (gc sg : Bool) {q : Nat} (hq : q = 0 ∨ ∃ f, f < 12 ∧ q = xp f) : FSeg (boxT gc sg q) (fun m1 m' => ∀ c K A m,
    ARep c K A m → c.room m 40 → (gc = true → c.Cfg) → ∀ C, BoxAt gc c.toEnv C A.s → K 17 = false → Scr m 16 m1 →
    Boxed gc C sg m (m1.xmm q).lo m') := by
  refine ((head_seg sg).toF.seq ((FSeg.sse (f_movqR hq)).seq (chunks_seg.toF.seq ((opt_mark gc).toF.seq past_seg.toF)))).mono ?_
  intro m1 m' ⟨m2, ⟨⟨r2, e2⟩, x2⟩, m3, ⟨n, h3⟩, m4, ⟨⟨r4, e4⟩, x4⟩, m5, ⟨H5, x5⟩, ⟨f0, f12, f4, f2, f1, fr, fm⟩, x6⟩
    c K A m hA hz hcf C hB hk hS
  subst h3
  have hlo : c.lo + 40 ≤ (m.reg 4).toNat := hz
  have htop : (m.reg 4).toNat ≤ c.hi := by have := hA.geo; have := hA.top; omega
  have va := hA.va hk
  have r40 := hS.room
  have hlt := toNat_lt64 (m.reg 4)
  have m12 : m1.reg 12 = m.reg 12 := hS.regs 12 (by decide) (by decide) (by decide) (by decide)
  have r3 : ∀ p, p ≠ 1 → ((FI.movqR 1 q).exec n m2).reg p = m1.reg p := fun p h => by
    show upd m2.reg 1 _ p = _; rw [upd_ne h, r2, upd_ne h]
  have r31 : ((FI.movqR 1 q).exec n m2).reg 1 = (m1.xmm q).lo := by show upd m2.reg 1 (m2.xmm q).lo 1 = _; rw [upd_eq, x2]
  have em4 : m4.mem = boxMem sg m1.mem (m.reg 12) (m1.xmm q).lo := by
    rw [e4, r3 12 (by decide), r31, m12]; show write64 (write64 (write64 (write64 m2.mem _ _) _ _) _ _) _ _ = _
    rw [e2, m12]; rfl
  have r4' : ∀ p, p ≠ 1 → p ≠ 2 → m4.reg p = m1.reg p := fun p h1 h2 => by rw [r4 p h2, r3 p h1]
  have r44 : m4.reg 4 = m.reg 4 - 16 := by rw [r4' 4 (by decide) (by decide)]; exact hS.rsp
  have r412 : m4.reg 12 = m.reg 12 := by rw [r4' 12 (by decide) (by decide)]; exact m12
  -- the mark
  have cw : gc = true → ∀ b ∈ cfgWords, read64 m4.mem b = read64 m.mem b := fun hg b hb => read64_agree fun i hi => by
    have ho := hcf hg b hb i hi
    rw [em4, va, boxMem_other _ _ _ (outside fun j hj e => ?_), hS.mem _ (hA.sOut hz ho.1)]
    have := hB.cfg hg j hj b hb
    rw [e, add_sub_left', toU hi] at this; omega
  have hbit : gc = true → BitIn C false m4.mem (m.reg 12) := fun hg => by
    rw [va]
    exact (hB.bit hg).congr fun b hb => (cw hg b hb).trans (hA.cfgRead (hcf hg) hb)
  obtain ⟨r5, e5, t5⟩ := H5 C m fun hg => ⟨hA.coll_of hz hB.out (hcf hg) (hB.nc hg), r44, by rw [r412]; exact hbit hg⟩
  -- a byte outside the tables and the words pushed for the mark
  have e5' : ∀ x : UInt64, ¬ C x → x.toNat + 40 < (m.reg 4).toNat ∨ (m.reg 4).toNat ≤ x.toNat + 16 → m5.mem x.toNat = boxMem sg m1.mem (m.reg 12) (m1.xmm q).lo x.toNat := by
    intro x hx hb
    have := toNat_lt64 x
    rw [e5 x hx, em4] <;> rw [r44] <;> simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] <;> omega
  -- the two saved words
  have st : ∀ x : UInt64, c.lo ≤ x.toNat → x.toNat < c.hi → (m.reg 4).toNat ≤ x.toNat + 16 → m5.mem x.toNat = m1.mem x.toNat := by
    intro x h1 h2 h3
    have hT : ¬ C x := fun h => by have := hB.out x h; omega
    rw [e5' x hT (.inr h3), va, boxMem_other _ _ _ (hB.far fun h => by have := h.1; omega)]
  have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat r40 (by decide)
  have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat r40 (by decide)
  simp only [UInt64.reduceToNat] at t8 t16
  have w1 : read64 m5.mem (m.reg 4 - 8) = m.reg 1 := by
    rw [← hS.s1]; refine read64_agree fun i hi => ?_
    have : (m.reg 4 - 8 + i.toUInt64).toNat = (m.reg 4).toNat - 8 + i := by rw [UInt64.toNat_add, toU hi, t8]; omega
    exact st _ (by omega) (by omega) (by omega)
  have w2 : read64 m5.mem (m.reg 4 - 16) = m.reg 2 := by
    rw [← hS.s2]; refine read64_agree fun i hi => ?_
    have : (m.reg 4 - 16 + i.toUInt64).toNat = (m.reg 4).toNat - 16 + i := by rw [UInt64.toNat_add, toU hi, t16]; omega
    exact st _ (by omega) (by omega) (by omega)
  have r54 : m5.reg 4 = m.reg 4 - 16 := by rw [r5, r44]
  have a8 : m.reg 4 - 16 + 8 = m.reg 4 - 8 := by
    apply u64_eq; rw [UInt64.toNat_add, t16, t8]; simp only [UInt64.reduceToNat]; omega
  have r512 : m5.reg 12 = m.reg 12 := by rw [r5, r412]
  refine ⟨by rw [f0, r512], by rw [f12, r512], fun p h0 h12 => ?_, fun x hb hx => ?_, fun hg x hx => ?_, fun p h0 h1 => ?_⟩
  · by_cases p1 : p = 1
    · subst p1; rw [f1, r54, a8, w1]
    by_cases p2 : p = 2
    · subst p2; rw [f2, r54, w2]
    by_cases p4 : p = 4
    · subst p4; rw [f4, r54, a8, UInt64.sub_add_cancel]
    rw [fr p h0 p1 p2 p4 h12, r5, r4' p p1 p2]; exact hS.regs p h0 p1 p2 p4
  · have hb' := hb; unfold Below at hb'
    rw [fm, e5' x hx (by omega)]
    exact boxMem_congr _ _ (hS.mem _ hb)
  · have e : ∀ y, C y → m4.mem y.toNat = boxMem sg m.mem (m.reg 12) (m1.xmm q).lo y.toNat := fun y hy => by
      rw [em4]; exact boxMem_congr _ _ (hS.mem _ (hA.sOut hz (hB.out y hy)))
    have cw' : ∀ b ∈ cfgWords, read64 m4.mem b = read64 (boxMem sg m.mem (m.reg 12) (m1.xmm q).lo) b := fun b hb => read64_agree fun i hi => by
      rw [em4]; exact boxMem_congr _ _ (hS.mem _ (hA.sOut hz (hcf hg b hb i hi).1))
    rw [fm, t5 hg x hx, r412]
    exact setBit_congr cw' ((hbit hg).congr fun b hb => (cw' b hb).symm) e (e x hx)
  · rw [x6, x5, x4]; show m2.xmm p = _; rw [x2]; exact hS.xmm p h0 h1

/-- The activation with the box, its address still in RAX. -/
theorem ARep.boxed {sg : Bool} {C : UInt64 → Prop} {N : Nat → UInt8} (h : ARep c K A m) (hz : c.room m 40) (hB : BoxAt gc c.toEnv C A.s) (hk : K 17 = false)
    (hb : Boxed gc C sg m w m') (hH : ∀ x, c.H x → ¬ C x) (hN : ∀ x, c.O x → m'.mem x.toNat = N x.toNat) : ARep c (fun v => K v || v == 16)
      { A with s := ⟨upd A.s.reg 17 (A.s.reg 17 + 48), none, none, N⟩ } m' := by
  have va := h.va hk
  have hlo : c.lo + 40 ≤ (m.reg 4).toNat := hz
  have h1 : ARep c (fun v => K v || v == 16) A m := h.mono fun v _ hv => by simp only [Bool.or_eq_false_iff] at hv; exact hv.1
  have o4 := hb.regs 4 (by decide) (by decide)
  have o5 := hb.regs 5 (by decide) (by decide)
  have out : ∀ x : UInt64, ¬ c.O x → ¬ C x → Below m 40 x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x ho hg hbl => by
    rw [hb.mem x hbl hg, va, boxMem_other _ _ _ (hB.far ho)]
  have held : ∀ x, Held c m x → m'.mem x.toNat = m.mem x.toNat := fun x hx => by
    have := hx.1; have := hx.2.1
    exact out x (fun ho => by have := ho.1; omega) (fun hg => by have := hB.out x hg; omega) (.inr hx.1)
  refine (h1.finish (s' := ⟨upd A.s.reg 17 (A.s.reg 17 + 48), none, none, N⟩) (ds := []) (k := fun _ => false) (s0' := ⟨vget m', none, none, m'.mem⟩) ⟨fun v hv hk' => ?_, fun x hx => ?_, rfl, rfl⟩
    (fun _ _ _ => rfl) ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ o4 o5 (hb.regs 13 (by decide) (by decide)) (fun _ _ => rfl) held
    fun x hx => out x (fun ho => ho.2 hx.1) (hH x hx) (h.sOut hz hx.2.2)).mono fun v _ hv => ?_
  · have k' : K v = false ∧ v ≠ 16 := by simpa [kdef] using hk'
    show vget m' v = upd A.s.reg 17 _ v
    cases hp : phys v with
    | some p =>
      rw [vget_phys hp]
      by_cases h12 : p = 12
      · subst h12
        have : v = 17 := phys_inj hp (show phys 17 = some 12 from rfl)
        subst this; rw [upd_eq, hb.r12, va]
      · have h17 : v ≠ 17 := fun e => by subst e; cases hp; exact h12 rfl
        have h0 : p ≠ 0 := fun e => by subst e; exact k'.2 (phys_zero hp)
        rw [upd_ne h17, hb.regs p h0 h12, ← vget_phys (m := m) hp]; exact h.regs v hv k'.1
    | none =>
      have hs := phys_none hv hp
      have := spilled_range hs
      rw [upd_ne (by omega), ← h.regs v hv k'.1, vget_spill hp, vget_spill hp, vslot_regs o5]
      refine read64_agree fun i hi => ?_
      have ⟨l, u⟩ := h.slotIn hs hi
      exact out _ (fun ho => by have := ho.1; omega) (fun hg => by have := hB.out _ hg; omega) (.inr l)
  · exact hN x hx
  · simpa [kdef] using hv

end

/-- The box, and its address to Vd; with `t` the program follows the bitmap, and finds the bit in it. -/
theorem boxTo_seg (gc t sg : Bool) {q d : Nat} (hq : q = 0 ∨ ∃ f, f < 12 ∧ q = xp f) (hd : okReg d ∧ d ≠ 17) :
    FSeg (boxT gc sg q ++ fromRax d) (fun m1 m' => ∀ c K A m,
      ARep c K A m → c.room m 40 → c.Apart → (gc = true → c.Cfg) → BoxC gc t c.toEnv A.s → K 17 = false → Scr m 16 m1 → FRep A.fp m →
      ARep c (fun v => (K v || v == 16) && v != d) ((A.box sg d (m1.xmm q).lo).bit t (A.s.reg 17)) m' ∧ FRep A.fp m') := by
  refine ((box_seg gc sg hq).seq (fromRax_seg hd.1).toF).mono fun m1 m' ⟨m2, h2, h3, x3⟩ c K A m hA hz hap hcf hB hk hS hF => ?_
  have va := hA.va hk
  have key : ∃ N : Nat → UInt8, (A.box sg d (m1.xmm q).lo).bit t (A.s.reg 17) = ({ A with s := ⟨upd A.s.reg 17 (A.s.reg 17 + 48), none, none, N⟩ } : Act).set d (A.s.reg 17 + 9) ∧
      ∃ C, Boxed gc C sg m (m1.xmm q).lo m2 ∧ ARep c (fun v => K v || v == 16) { A with s := ⟨upd A.s.reg 17 (A.s.reg 17 + 48), none, none, N⟩ } m2 := by
    have eA : ∀ N : Nat → UInt8, ({ A with s := ⟨upd A.s.reg 17 (A.s.reg 17 + 48), none, none, N⟩ } : Act).set d (A.s.reg 17 + 9) =
        { A with s := { A.s.alloc d (A.s.reg 17 + 9) 48 with mem := N } } := fun N => by
      unfold Act.set S.alloc S.set S.clobber
      simp only [Act.mk.injEq, S.mk.injEq, and_self, and_true, true_and]
      funext v
      simp only [upd]
      by_cases h1 : v = d
      · simp only [h1, hd.2, ↓reduceIte]
      · simp only [h1, ↓reduceIte]; rfl
    cases t with
    | false =>
      have hB' : BoxOk gc c.toEnv A.s := hB
      have at_ := hB'.at hap hcf
      have b := h2 c K A m hA hz hcf _ at_ hk hS
      refine ⟨boxMem sg A.s.mem (A.s.reg 17) (m1.xmm q).lo, (eA _).symm, _, b, hA.boxed hz at_ hk b (fun x hx g => g.2.1 hx) fun x hx => ?_⟩
      rw [b.mem x (hA.sOut hz hx.1) (fun hg => hx.2 hg.1), va]
      exact boxMem_congr _ _ (hA.heap x hx.1 hx.2)
    | true =>
      obtain ⟨hg, hB'⟩ : gc = true ∧ BoxM c.toEnv A.s := hB
      have at_ : BoxAt gc c.toEnv (BoxBit A.s) A.s := hB'.at
      have b := h2 c K A m hA hz hcf _ at_ hk hS
      refine ⟨setBit false (boxMem sg A.s.mem (A.s.reg 17) (m1.xmm q).lo) (A.s.reg 17), (eA _).symm, _, b,
        hA.boxed hz at_ hk b (fun x hx g => (hB'.bit x g).1.2 hx.1) fun x hx => ?_⟩
      have e : ∀ y, c.O y → boxMem sg m.mem (A.s.reg 17) (m1.xmm q).lo y.toNat = boxMem sg A.s.mem (A.s.reg 17) (m1.xmm q).lo y.toNat := fun y hy =>
        boxMem_congr _ _ (hA.heap y hy.1 hy.2)
      have cw : ∀ b ∈ cfgWords, read64 (boxMem sg A.s.mem (A.s.reg 17) (m1.xmm q).lo) b = read64 A.s.mem b := fun b hb => read64_agree fun i hi =>
        boxMem_other _ _ _ (outside fun j hj e => by
          have := hB'.cfg j hj b hb
          rw [e, add_sub_left', toU hi] at this; omega)
      have bi := (at_.bit hg).congr cw
      by_cases q' : BoxBit A.s x
      · rw [b.tab hg x q', va]
        exact setBit_congr (fun b hb => read64_agree fun i hi => e _ (hcf hg b hb i hi)) bi (fun y hy => e y (hB'.bit y hy).1) (e x hx)
      · rw [b.mem x (hA.sOut hz hx.1) q', va, setBit_out bi q']; exact e x hx
  obtain ⟨N, eN, C, b, hA2⟩ := key
  have := h3 c _ _ hA2
  rw [b.rax, va, ← eN] at this
  exact ⟨this.mono fun v _ hv => by revert hv; cases K v <;> cases (v == 16) <;> simp,
    fun f w hf => by rw [x3, b.xmm _ (by unfold xp; omega) (by unfold xp; omega)]; exact hF f w hf⟩

end Mvmproof
