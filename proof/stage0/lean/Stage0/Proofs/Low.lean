import Stage0.Proofs.Safe

/-!
# An instruction of the 32-bit code

`Low H Z n m`: `n` steps are safe from any CPU state that `M32.lean`'s machine sees as `m`, with the segments and tables the first
instructions leave.  `low_go` is one instruction of it.  Then: the stop's two instructions, and a dword of memory.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false

variable {H : Hw} {Z : Mode}

/-- What the first instructions leave, and no other changes: flat segments, the ROM's GDT, an empty interrupt table. -/
structure Flat (s : Start.S) : Prop where
  cs : s.cs.flat
  ds : (s.seg 3).flat
  gdtr : s.gdtr = ⟨Rom.gdt, 31⟩
  idt : s.idtr.limit = 0
  rflags : s.eflags &&& ~~~arithFlags = 2

/-- The address `k` bytes into the start code. -/
abbrev K (k : Nat) : Nat := Rom.base + (0xF000 + k)

def Low (H : Hw) (Z : Mode) (n : Nat) (m : S32) : Prop := ∀ s, Flat s → s.m32 m.cr3 m.cr4 m.efer = m → Safe H Z n (.low s m.cr3 m.cr4 m.efer)

theorem program_length : Rom.program.length = 11248 := by decide +kernel

theorem start_length : Rom.start.length = 310 := by decide +kernel

theorem start_dec (H : Hw) {k : Nat} (hk : k ≤ 310) : ∃ rest, H.rom.drop (0xF000 + k) = (Rom.start.map Piece.byte).drop k ++ rest := by
  have e : ∃ t, H.rom = Rom.program.map Piece.byte ++ (List.replicate (0xF000 - 11248) (.byte 0) ++ (Rom.start.map Piece.byte ++ t)) := by
    unfold Hw.rom Rom.file Rom.fill
    rw [Nat.sub_self, List.replicate_zero, List.nil_append]
    unfold Rom.fill
    rw [Nat.zero_add, program_length, List.map_append, List.append_assoc, List.map_append, List.map_append, List.map_replicate]
    exact ⟨_, rfl⟩
  obtain ⟨t, e⟩ := e
  refine ⟨t, ?_⟩
  have hs : (Rom.start.map Piece.byte).length = 310 := by rw [List.length_map, start_length]
  have hp : (Rom.program.map Piece.byte).length = 11248 := by rw [List.length_map, program_length]
  have hr : (List.replicate (0xF000 - 11248) (Piece.byte 0)).length = 0xF000 - 11248 := List.length_replicate
  rw [e, ← List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_append, hp, hr]; omega), List.nil_append,
    List.length_append, hp, hr, show 0xF000 + k - (11248 + (0xF000 - 11248)) = k by omega, List.drop_append_of_le_length (by omega)]

/-- No gate in an empty table. -/
theorem noGate_low {s : Start.S} (h : s.idtr.limit = 0) {cr3 cr4 : UInt32} {efer : UInt64} : ¬ (W.low s cr3 cr4 efer).Gate H := by
  rintro ⟨v, _, n, hn, hl, _⟩
  rw [h] at hl; omega

/-- What `n` bytes at `a` must be to be touched: on the launch's pages, not the secrets'. -/
def Tame (a n : Nat) : Prop := n = 0 ∨ (0x800000 ≤ a ∧ a + n ≤ 0x811000)

theorem low_in {m : S32} {s : Start.S} (f : Flat s) (hm : s.m32 m.cr3 m.cr4 m.efer = m) {k : Nat} (hr : m.eip = K k) (h1 : 38 ≤ k) (h2 : k < 272) :
    s.eip = K k ∧ In32 s ∧ ip s = K k := by
  have e : s.eip = K k := by rw [← hr, ← hm]; rfl
  have b := f.cs.1
  have i : ip s = K k := by unfold ip; rw [b, e, Nat.zero_add]
  refine ⟨e, ⟨?_, ?_, f.cs, f.ds⟩, i⟩
  · rw [i]; unfold Rom.code32 K Rom.base; omega
  · rw [i]; unfold Rom.gdt K Rom.base; omega

/-- EFLAGS with the two flags `M32.lean` has, and the rest as in `e`. -/
theorem flag_bits (e : UInt32) (z c : Bool) :
    (((e &&& ~~~arithFlags) ||| ((if z then 0x40 else 0 : UInt32) ||| (if c then 1 else 0))) &&& 0x40 != 0) = z ∧
    (((e &&& ~~~arithFlags) ||| ((if z then 0x40 else 0 : UInt32) ||| (if c then 1 else 0))) &&& 1 != 0) = c ∧
    ((e &&& ~~~arithFlags) ||| ((if z then 0x40 else 0 : UInt32) ||| (if c then 1 else 0))) &&& ~~~arithFlags = e &&& ~~~arithFlags := by
  have g : ∀ v m : UInt32, ((e &&& ~~~arithFlags) ||| v) &&& m = (e &&& (~~~arithFlags &&& m)) ||| (v &&& m) := fun v m => by
    rw [← UInt32.and_assoc]
    apply UInt32.eq_of_toBitVec_eq; ext i; simp [Bool.and_or_distrib_right]
  rw [g, g, g]
  have a : (~~~arithFlags &&& (0x40 : UInt32)) = 0 := by decide
  have b : (~~~arithFlags &&& (1 : UInt32)) = 0 := by decide
  have d : (~~~arithFlags &&& ~~~arithFlags) = ~~~arithFlags := by decide
  rw [a, b, d, UInt32.and_zero, UInt32.zero_or, UInt32.zero_or]
  have t : ∀ x : UInt32, x ||| 0 = x := fun x => by rw [UInt32.or_zero]
  cases z <;> cases c <;> (refine ⟨by decide, by decide, ?_⟩; exact t _)

/-- One instruction. -/
theorem low_step (own : ∀ p, launched p → H.rmp p = true) {n k len : Nat} {m : S32} (i : I32) (hr : m.eip = K k) (h1 : 38 ≤ k) (h2 : k < 272)
    (hd : ∀ rest, decode32 (K k) ((Rom.start.map Piece.byte).drop k ++ rest) = some (i, len)) (hh : i ≠ .hlt) (ht : Tame (touches m i).1 (touches m i).2)
    (hex : ∃ m', Exec32 H.cpu (K k + len) i m m') (h : ∀ m', Exec32 H.cpu (K k + len) i m m' → Low H Z n m') : Low H Z (n + 1) m := by
  intro s f hm
  obtain ⟨e, hin, hip⟩ := low_in f hm hr h1 h2
  have hd' : decode32 s.eip (H.rom.drop (s.eip - Rom.base)) = some (i, len) := by
    obtain ⟨rest, hrest⟩ := start_dec H (by omega : k ≤ 310)
    rw [e, Nat.add_sub_cancel_left, hrest]; exact hd rest
  have tame : ∀ j < (touches m i).2, 0x800000 ≤ (touches m i).1 + j ∧ (touches m i).1 + j < 0x811000 := fun j hj => by unfold Tame at ht; omega
  have pages : ∀ j < (touches (s.m32 m.cr3 m.cr4 m.efer) i).2, H.rmp (pageOf (.ofNat ((touches (s.m32 m.cr3 m.cr4 m.efer) i).1 + j))) = true := by
    rw [hm]; intro j hj
    have := tame j hj
    refine own _ ?_
    unfold launched; rw [page_toNat, UInt64.toNat_ofNat']; omega
  obtain ⟨m1, hx1⟩ := hex
  refine Safe.step ⟨.inl ?_, ?_⟩ (noGate_low f.idt) ?_ fun w hk => ?_
  · show Rom.base ≤ ip s ∧ ip s < 2 ^ 32
    rw [hip]; unfold K Rom.base; omega
  · intro i' len' _ hd2 j hj
    rw [hd'] at hd2; cases hd2
    rw [hm] at hj ⊢
    have := tame j hj
    unfold Secret; omega
  · refine ⟨.low { s with eip := m1.eip, reg := m1.reg, mem := m1.mem, cr0 := m1.cr0, eflags := (s.eflags &&& ~~~arithFlags) ||| ((if m1.zf then 0x40 else 0) ||| (if m1.cf then 1 else 0)) } m1.cr3 m1.cr4 m1.efer,
      .code32 hin hd' pages (by rw [hm, e]; exact hx1) ⟨?_, rfl, rfl, rfl, rfl, (flag_bits s.eflags m1.zf m1.cf).2.2⟩⟩
    unfold Start.S.m32
    obtain ⟨z, c, _⟩ := flag_bits s.eflags m1.zf m1.cf
    simp only [z, c]
  · cases hk with
    | start h' => exact absurd hin h'
    | hlt32 _ hd2 => rw [hd'] at hd2; cases hd2; exact absurd rfl hh
    | far _ hb =>
      exfalso
      obtain ⟨b0, b1, b2, b3, s0, s1, r, hb, _⟩ := hb
      rw [hb] at hd'
      simp [bytes, decode32] at hd'
    | code32 _ hd2 _ hx hw =>
      rw [hd'] at hd2; cases hd2
      rw [hm, e] at hx
      refine h _ hx _ ⟨by rw [hw.cs]; exact f.cs, by rw [hw.seg]; exact f.ds, by rw [hw.gdtr]; exact f.gdtr, by rw [hw.idtr]; exact f.idt, hw.rflags.trans f.rflags⟩ hw.m32

/-- The same, not counted. -/
theorem low_go (own : ∀ p, launched p → H.rmp p = true) {n k len : Nat} {m : S32} (i : I32) (hr : m.eip = K k) (h1 : 38 ≤ k) (h2 : k < 272)
    (hd : ∀ rest, decode32 (K k) ((Rom.start.map Piece.byte).drop k ++ rest) = some (i, len)) (hh : i ≠ .hlt) (ht : Tame (touches m i).1 (touches m i).2)
    (hex : ∃ m', Exec32 H.cpu (K k + len) i m m') (h : ∀ m', Exec32 H.cpu (K k + len) i m m' → Low H Z n m') : Low H Z n m :=
  fun s f hm => (low_step own i hr h1 h2 hd hh ht hex h s f hm).pred

/-- The stop: for ever. -/
theorem halt_low (own : ∀ p, launched p → H.rmp p = true) : ∀ (n : Nat) (m : S32), m.eip = K 89 → Low H Z n m := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ n ih =>
    intro m hr s f hm
    obtain ⟨e, hin, hip⟩ := low_in f hm hr (by decide) (by decide)
    have hd' : decode32 s.eip (H.rom.drop (s.eip - Rom.base)) = some (.hlt, 1) := by
      obtain ⟨rest, hrest⟩ := start_dec H (by decide : 89 ≤ 310)
      rw [e, Nat.add_sub_cancel_left, hrest]; rfl
    refine Safe.step ⟨.inl ?_, ?_⟩ (noGate_low f.idt) ⟨_, .hlt32 hin hd'⟩ fun w hk => ?_
    · show Rom.base ≤ ip s ∧ ip s < 2 ^ 32
      rw [hip]; decide
    · intro i' len' _ hd2 j hj
      rw [hd'] at hd2; cases hd2; exact absurd hj (Nat.not_lt_zero _)
    · cases hk with
      | start h' => exact absurd hin h'
      | far _ hb =>
        exfalso
        obtain ⟨b0, b1, b2, b3, s0, s1, r, hb, _⟩ := hb
        rw [hb] at hd'
        simp [bytes, decode32] at hd'
      | code32 _ hd2 _ hx => rw [hd'] at hd2; cases hd2; cases hx
      | hlt32 _ hd2 =>
        rw [hd'] at hd2; cases hd2
        have next : Low H Z n { m with eip := K 90 } := low_go own (.jmp ((K 89 : Nat) : Int)) rfl (by decide) (by decide) (len := 2) (fun _ => rfl) (by decide) (.inl rfl) ⟨_, .jmp⟩
          fun m' hx => by cases hx; exact ih _ rfl
        refine next { s with eip := s.eip + 1 } ⟨f.cs, f.ds, f.gdtr, f.idt, f.rflags⟩ ?_
        have hm' := hm
        rw [e]
        unfold Start.S.m32 at hm ⊢
        cases m
        simp only [S32.mk.injEq] at hm ⊢
        exact ⟨trivial, hm.2⟩

/-! ## A dword -/

/-- The dword at `a`, a number. -/
def dw (m : Nat → UInt8) (a : Nat) : Nat := (m a).toNat + 256 * (m (a + 1)).toNat + 65536 * (m (a + 2)).toNat + 16777216 * (m (a + 3)).toNat

theorem read32_toNat (m : Nat → UInt8) (a : Nat) : (read32 m a).toNat = dw m a := by
  unfold read32 dw
  have h0 := (m a).toNat_lt; have h1 := (m (a + 1)).toNat_lt; have h2 := (m (a + 2)).toNat_lt; have h3 := (m (a + 3)).toNat_lt
  rw [UInt32.toNat_ofNat']; omega

theorem write32_at (m : Nat → UInt8) (a : Nat) (v : UInt32) {i : Nat} (hi : i < 4) : (write32 m a v (a + i)).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  unfold write32
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 8 * i < 32), Nat.shiftRight_eq_div_pow]

theorem dw_write (m : Nat → UInt8) (a : Nat) (v : UInt32) : dw (write32 m a v) a = v.toNat := by
  unfold dw
  have h0 := write32_at m a v (i := 0) (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, write32_at m a v (i := 1) (by decide), write32_at m a v (i := 2) (by decide), write32_at m a v (i := 3) (by decide)]
  have := v.toNat_lt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]; omega

theorem write32_off (m : Nat → UInt8) {a x : Nat} (v : UInt32) (h : x < a ∨ a + 4 ≤ x) : write32 m a v x = m x := by
  unfold write32; rw [ite_eq_right (by omega)]

theorem dw_off (m : Nat → UInt8) {a b : Nat} (v : UInt32) (h : b + 4 ≤ a ∨ a + 4 ≤ b) : dw (write32 m a v) b = dw m b := by
  unfold dw
  rw [write32_off m v (by omega), write32_off m v (by omega), write32_off m v (by omega), write32_off m v (by omega)]

end Stage0.Proofs
