import Stage0.Proofs.Low

/-!
# The 32-bit code

From SEV_STATUS to the far jump: the C-bit's place from the CPUID page, the page tables, the registers that turn 64-bit mode on.
`start32`: whatever the host has put in the CPUID page, it gets to the far jump with all of that right (`Ready`), or halts.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false

variable {H : Hw} {Z : Mode}

/-- The high half of a page table entry with the C-bit. -/
abbrev Hi (H : Hw) : Nat := 2 ^ (H.cpos - 32)

/-- The three levels of tables as far as they are made: `i` PDPT entries, `j` page directory entries. -/
structure Made (H : Hw) (mem : Nat → UInt8) (i j : Nat) : Prop where
  l4 : dw mem 0x800000 = 0x801023 ∧ dw mem 0x800004 = Hi H
  l3 : ∀ k < i, dw mem (0x801000 + 8 * k) = 0x802023 + 0x1000 * k ∧ dw mem (0x801004 + 8 * k) = Hi H
  l2 : ∀ k < j, dw mem (0x802000 + 8 * k) = 0xE3 + 0x200000 * k ∧ dw mem (0x802004 + 8 * k) = Hi H

/-- What the code needs from the C-bit on.  `m0`: the memory at the start. -/
structure Mid (H : Hw) (m0 : Nat → UInt8) (reg : Nat → UInt32) (mem : Nat → UInt8) (cr0 cr4 : UInt32) : Prop where
  c1 : 32 ≤ H.cpos
  c2 : H.cpos < 52
  esi : (reg 6).toNat = Hi H
  rom : ∀ x, 0xFFFF0000 ≤ x → mem x = m0 x
  cbit : dw mem 0x806010 = 0 ∧ dw mem 0x806014 = Hi H
  cr0 : cr0 = 0x11 ∨ cr0 = 0x60000011
  cr4 : cr4 &&& 0x1000 = 0

/-- At the far jump, from a start with CR0 `c0` (protected mode already on), CR4 `c4` and EFER `e`. -/
structure Ready (H : Hw) (m0 : Nat → UInt8) (c0 c4 : UInt32) (e : UInt64) (m : S32) : Prop where
  eip : m.eip = K 260
  c1 : 32 ≤ H.cpos
  c2 : H.cpos < 52
  rom : ∀ x, 0xFFFF0000 ≤ x → m.mem x = m0 x
  cbit : dw m.mem 0x806010 = 0 ∧ dw m.mem 0x806014 = Hi H
  l4 : dw m.mem 0x800000 = 0x801023 ∧ dw m.mem 0x800004 = Hi H
  l3 : ∀ k < 4, dw m.mem (0x801000 + 8 * k) = 0x802023 + 0x1000 * k ∧ dw m.mem (0x801004 + 8 * k) = Hi H
  l2 : ∀ k < 2048, dw m.mem (0x802000 + 8 * k) = 0xE3 + 0x200000 * k ∧ dw m.mem (0x802004 + 8 * k) = if k = 3 then 0 else Hi H
  cr0 : m.cr0 &&& 0x80000001 = 0x80000001 ∧ m.cr0 = c0 ||| 0x80000000
  cr3 : m.cr3 = 0x800000
  cr4 : m.cr4 &&& 0x1020 = 0x20 ∧ m.cr4 = c4 ||| 0x20
  efer : m.efer = e ||| 0x100

/-! ## The instructions, one rule each

The machine's state is written out, `k` bytes into the start code; the rule leads back from the state after the instruction. -/

section
variable (own : ∀ p, launched p → H.rmp p = true) {n : Nat} {r : Nat → UInt32} {z c : Bool} {mem : Nat → UInt8} {c0 c3 c4 : UInt32} {e : UInt64}
include own

/-- `k` is in the start code, where `i`, of `len` bytes, is; and the next is at `k'`. -/
def Here (k k' : Nat) (i : I32) : Prop :=
  38 ≤ k ∧ k < 272 ∧ ∃ len, k' = k + len ∧ ∀ rest, decode32 (K k) ((Rom.start.map Piece.byte).drop k ++ rest) = some (i, len)

theorem rule {k k' : Nat} {i : I32} (hk : Here k k' i) (hh : i ≠ .hlt) (ht : Tame (touches ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ i).1 (touches ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ i).2)
    (hex : ∃ m', Exec32 H.cpu (K k') i ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ m') (h : ∀ m', Exec32 H.cpu (K k') i ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ m' → Low H Z n m') :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ := by
  obtain ⟨h1, h2, len, rfl, hd⟩ := hk
  rw [show K (k + len) = K k + len by unfold K; omega] at hex h
  exact low_go own i rfl h1 h2 hd hh ht hex h

variable {k k' : Nat}

theorem r_li {d : Nat} {v : UInt32} (hk : Here k k' (.movImm d v)) (h : Low H Z n ⟨K k', upd32 r d v, z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .movImm⟩ fun m' hx => by cases hx; exact h
theorem r_rr {d s : Nat} (hk : Here k k' (.movRR d s)) (h : Low H Z n ⟨K k', upd32 r d (r s), z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .movRR⟩ fun m' hx => by cases hx; exact h
theorem r_alu {op : Alu32} {d : Nat} {v : UInt32} (hk : Here k k' (.alu op d v)) (ho : op ≠ .cmp)
    (h : ∀ z c, Low H Z n ⟨K k', upd32 r d (op.val (r d) v), z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .alu (zf := false) (cf := false) ho⟩ fun m' hx => by
    cases hx with
    | alu => exact h _ _
    | cmp => exact absurd rfl ho
theorem r_cmpi {d : Nat} {v : UInt32} (hk : Here k k' (.alu .cmp d v))
    (h : Low H Z n ⟨K k', r, r d == v, decide (r d < v), mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .cmp⟩ fun m' hx => by
    cases hx with
    | alu h => exact absurd rfl h
    | cmp => exact h
theorem r_shl {d : Nat} (hk : Here k k' (.shlCl d)) (h : ∀ z c, Low H Z n ⟨K k', upd32 r d (r d <<< (r 1 &&& 31)), z, c, mem, c0, c3, c4, e⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .shlCl (zf := false) (cf := false)⟩ fun m' hx => by cases hx; exact h _ _
/-- A conditional jump to `t` bytes into the start code. -/
theorem r_jcc {cc : Cc32} {t : Nat} (hk : Here k k' (.jcc cc ((K t : Nat) : Int))) (h1 : cc.holds z c = true → Low H Z n ⟨K t, r, z, c, mem, c0, c3, c4, e⟩)
    (h2 : cc.holds z c = false → Low H Z n ⟨K k', r, z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .jcc⟩ fun m' hx => by
    cases hx
    cases hc : cc.holds z c
    · simp only [Bool.false_eq_true, ite_false]; exact h2 hc
    · simp only [ite_true, Int.toNat_natCast]; exact h1 hc
theorem r_jmp {t : Nat} (hk : Here k k' (.jmp ((K t : Nat) : Int))) (h : Low H Z n ⟨K t, r, z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .jmp⟩ fun m' hx => by cases hx; exact h
theorem r_loop {t : Nat} (hk : Here k k' (.loop ((K t : Nat) : Int))) (h1 : r 1 - 1 ≠ 0 → Low H Z n ⟨K t, upd32 r 1 (r 1 - 1), z, c, mem, c0, c3, c4, e⟩)
    (h2 : r 1 - 1 = 0 → Low H Z n ⟨K k', upd32 r 1 (r 1 - 1), z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .loop⟩ fun m' hx => by
    cases hx
    by_cases hc : r 1 - 1 = 0
    · have : (r 1 - 1 != 0) = false := by rw [hc]; rfl
      simp only [this, Bool.false_eq_true, ite_false]; exact h2 hc
    · have : (r 1 - 1 != 0) = true := by rw [bne_iff_ne]; exact hc
      simp only [this, ite_true, Int.toNat_natCast]; exact h1 hc
theorem r_sti {a : Nat} {v : UInt32} (hk : Here k k' (.movAbsImm a v)) (ht : 0x800000 ≤ a ∧ a + 4 ≤ 0x811000) (h : Low H Z n ⟨K k', r, z, c, write32 mem a v, c0, c3, c4, e⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inr ht) ⟨_, .movAbsImm (by omega)⟩ fun m' hx => by cases hx; exact h
theorem r_str {a s : Nat} (hk : Here k k' (.movAbsR a s)) (ht : 0x800000 ≤ a ∧ a + 4 ≤ 0x811000) (h : Low H Z n ⟨K k', r, z, c, write32 mem a (r s), c0, c3, c4, e⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inr ht) ⟨_, .movAbsR (by omega)⟩ fun m' hx => by cases hx; exact h
theorem r_stm {b s a : Nat} {v : UInt32} (hk : Here k k' (.movMemR b v s)) (ha : (r b + v).toNat = a) (ht : 0x800000 ≤ a ∧ a + 4 ≤ 0x811000)
    (h : Low H Z n ⟨K k', r, z, c, write32 mem a (r s), c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ := by
  subst ha
  exact rule own hk (by intro h; cases h) (.inr ht) ⟨_, .movMemR (by show (r b + v).toNat + 4 ≤ _; omega)⟩ fun m' hx => by cases hx; exact h
theorem r_lda {a d : Nat} (hk : Here k k' (.movRAbs d a)) (ht : 0x800000 ≤ a ∧ a + 4 ≤ 0x811000) (h : Low H Z n ⟨K k', upd32 r d (read32 mem a), z, c, mem, c0, c3, c4, e⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inr ht) ⟨_, .movRAbs⟩ fun m' hx => by cases hx; exact h
theorem r_ldm {b d a : Nat} {v : UInt32} (hk : Here k k' (.movRMem d b v)) (ha : (r b + v).toNat = a) (ht : 0x800000 ≤ a ∧ a + 4 ≤ 0x811000)
    (h : Low H Z n ⟨K k', upd32 r d (read32 mem a), z, c, mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ := by
  subst ha
  exact rule own hk (by intro h; cases h) (.inr ht) ⟨_, .movRMem⟩ fun m' hx => by cases hx; exact h
theorem r_cmpm {b a : Nat} {v w : UInt32} (hk : Here k k' (.cmpMem b v w)) (ha : (r b + v).toNat = a) (ht : 0x800000 ≤ a ∧ a + 4 ≤ 0x811000)
    (h : Low H Z n ⟨K k', r, read32 mem a == w, decide (read32 mem a < w), mem, c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ := by
  subst ha
  exact rule own hk (by intro h; cases h) (.inr ht) ⟨_, .cmpMem⟩ fun m' hx => by cases hx; exact h
theorem r_getcr {d q : Nat} (hk : Here k k' (.movFromCr d q)) (h : Low H Z n ⟨K k', upd32 r d (if q = 0 then c0 else if q = 3 then c3 else c4), z, c, mem, c0, c3, c4, e⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .movFromCr⟩ fun m' hx => by cases hx; exact h
theorem r_setcr {s q : Nat} (hk : Here k k' (.movToCr q s))
    (h : Low H Z n ⟨K k', r, z, c, mem, if q = 0 then r s else c0, if q = 3 then r s else c3, if q = 4 then r s else c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .movToCr⟩ fun m' hx => by cases hx; exact h
theorem r_wrmsr (hk : Here k k' .wrmsr) (h1 : r 1 = 0xC0000080) (h : Low H Z n ⟨K k', r, z, c, mem, c0, c3, c4, ((r 2).toUInt64 <<< 32) ||| (r 0).toUInt64⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ :=
  rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .wrmsr h1⟩ fun m' hx => by cases hx; exact h
theorem r_efer (hk : Here k k' .rdmsr) (h1 : r 1 = 0xC0000080) (h : Low H Z n ⟨K k', upd32 (upd32 r 0 e.toUInt32) 2 (e >>> 32).toUInt32, z, c, mem, c0, c3, c4, e⟩) :
    Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ := by
  have hn : ¬ (r 1 = 0xC0010131 ∧ H.cpu.statusFaults = true) := fun h => by rw [h1] at h; exact absurd h.1 (by decide)
  refine rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .rdmsr (mem' := mem) (fun h => absurd h hn) (fun _ => rfl)⟩ fun m' hx => ?_
  cases hx with
  | rdmsr _ hm =>
    have hm := hm hn
    subst hm
    simp only [h1, ite_true]; exact h
/-- SEV_STATUS: if it says 7, the memory is as it was. -/
theorem r_status (hk : Here k k' .rdmsr) (h1 : r 1 = 0xC0010131)
    (h : ∀ v d mem', (v = 7 → mem' = mem) → Low H Z n ⟨K k', upd32 (upd32 r 0 v) 2 d, z, c, mem', c0, c3, c4, e⟩) : Low H Z n ⟨K k, r, z, c, mem, c0, c3, c4, e⟩ := by
  refine rule own hk (by intro h; cases h) (.inl rfl) ⟨_, .rdmsr (mem' := mem) (fun h _ _ => rfl) (fun _ => rfl)⟩ fun m' hx => ?_
  cases hx with
  | rdmsr _ hm =>
    simp only [h1, ite_true, show (0xC0010131 : UInt32) = 0xC0000080 ↔ False by decide, ite_false]
    refine h _ _ _ fun h7 => hm fun hf => ?_
    unfold Cpu.status at h7
    rw [hf.2, ite_eq_left rfl] at h7; exact absurd h7 (by decide)

end

/-- What is `k` bytes into the start code. -/
macro "here" : term => `(⟨by decide, by decide, _, rfl, fun _ => rfl⟩)

theorem Made.off {mem : Nat → UInt8} {i j : Nat} (d : Made H mem i j) (hi : i ≤ 4) {a : Nat} {v : UInt32}
    (h : (0x801000 + 8 * i ≤ a ∧ a + 4 ≤ 0x802000) ∨ 0x802000 + 8 * j ≤ a) : Made H (write32 mem a v) i j := by
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact d.l4
  · rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact d.l3 k hk
  · rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact d.l2 k hk

theorem Mid.store {m0 : Nat → UInt8} {reg reg' : Nat → UInt32} {mem : Nat → UInt8} {cr0 cr4 : UInt32} (d : Mid H m0 reg mem cr0 cr4) {a : Nat} {v : UInt32} (h : a + 4 ≤ 0x806010)
    (hr : reg' 6 = reg 6) : Mid H m0 reg' (write32 mem a v) cr0 cr4 :=
  ⟨d.c1, d.c2, by rw [hr]; exact d.esi, fun x hx => by rw [write32_off _ _ (by omega)]; exact d.rom x hx,
    by rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact d.cbit, d.cr0, d.cr4⟩

theorem Mid.regs {m0 : Nat → UInt8} {reg reg' : Nat → UInt32} {mem : Nat → UInt8} {cr0 cr4 : UInt32} (d : Mid H m0 reg mem cr0 cr4) (hr : reg' 6 = reg 6) : Mid H m0 reg' mem cr0 cr4 :=
  { d with esi := by rw [hr]; exact d.esi }

/-! ## 64-bit mode -/

theorem absorb (a b : UInt32) : (a ||| b) &&& b = b ∧ a &&& b ||| b = b := by
  constructor <;> (apply UInt32.eq_of_toBitVec_eq; ext i; simp; try (cases a.toBitVec[i] <;> simp))

theorem four (x : UInt32) (h : x &&& 0x1000 = 0) : (x ||| 0x20) &&& 0x1020 = 0x20 := by
  have e : (0x1020 : UInt32) = 0x1000 ||| 0x20 := by decide
  rw [e]
  have t : ∀ a b c : UInt32, a &&& (b ||| c) = a &&& b ||| a &&& c := fun a b c => by
    apply UInt32.eq_of_toBitVec_eq; ext i; simp [Bool.and_or_distrib_left]
  rw [UInt32.and_comm, t, UInt32.and_comm, ← e, UInt32.and_comm x, UInt32.and_comm _ x, e, t, h, UInt32.zero_or, show (0x1000 ||| 0x20) &&& (0x20 : UInt32) = 0x20 by decide]
  exact (absorb x 0x20).2

/-- EFER, read in two halves, and written back with LME. -/
theorem lme (e : UInt64) : ((e >>> 32).toUInt32.toUInt64 <<< 32) ||| (e.toUInt32 ||| 0x100).toUInt64 = e ||| 0x100 := by
  rw [UInt32.toUInt64_or, ← UInt64.or_assoc, show (0x100 : UInt32).toUInt64 = 0x100 by decide]
  congr 1
  apply UInt64.toNat_inj.mp
  have he := e.toNat_lt
  have h1 : ((e >>> 32).toUInt32.toUInt64 <<< 32).toNat = 2 ^ 32 * (e.toNat / 2 ^ 32) := by
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]; omega
  rw [UInt64.toNat_or, h1, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]; omega

theorem to_far (own : ∀ p, launched p → H.rmp p = true) {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} (h : ∀ n m, Ready H m0 c0 c4 e m → Low H Z n m) {n : Nat} {r : Nat → UInt32} {z c : Bool} {mem : Nat → UInt8}
    {c3 : UInt32} (d : Mid H m0 r mem c0 c4) (t : Made H mem 4 2048) : Low H Z n ⟨K 208, r, z, c, mem, c0, c3, c4, e⟩ := by
  refine r_sti own (k' := 218) (a := 0x80201C) (v := 0) here (by decide) ?_
  refine r_getcr own (k' := 221) (d := 0) (q := 4) here ?_
  refine r_alu own (k' := 224) (op := .or) (d := 0) (v := 0x20) here (by decide) fun _ _ => ?_
  refine r_setcr own (k' := 227) (q := 4) (s := 0) here ?_
  refine r_li own (k' := 232) (d := 0) (v := 0x800000) here ?_
  refine r_setcr own (k' := 235) (q := 3) (s := 0) here ?_
  refine r_li own (k' := 240) (d := 1) (v := 0xC0000080) here ?_
  refine r_efer own (k' := 242) here rfl ?_
  refine r_alu own (k' := 247) (op := .or) (d := 0) (v := 0x100) here (by decide) fun _ _ => ?_
  refine r_wrmsr own (k' := 249) here rfl ?_
  refine r_getcr own (k' := 252) (d := 0) (q := 0) here ?_
  refine r_alu own (k' := 257) (op := .or) (d := 0) (v := 0x80000000) here (by decide) fun _ _ => ?_
  refine r_setcr own (k' := 260) (q := 0) (s := 0) here ?_
  refine h n _ ⟨rfl, d.c1, d.c2, fun x hx => ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_, ?_, rfl, ⟨four c4 d.cr4, rfl⟩, lme e⟩
  · show write32 mem 0x80201C 0 x = _
    rw [write32_off _ _ (by omega)]; exact d.rom x hx
  · show dw (write32 mem 0x80201C 0) _ = 0 ∧ dw (write32 mem 0x80201C 0) _ = _
    rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact d.cbit
  · show dw (write32 mem 0x80201C 0) _ = _ ∧ dw (write32 mem 0x80201C 0) _ = _
    rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact t.l4
  · show dw (write32 mem 0x80201C 0) _ = _ ∧ dw (write32 mem 0x80201C 0) _ = _
    rw [dw_off _ _ (by omega), dw_off _ _ (by omega)]; exact t.l3 k hk
  · show dw (write32 mem 0x80201C 0) _ = _ ∧ dw (write32 mem 0x80201C 0) _ = _
    rw [dw_off _ _ (by omega)]
    refine ⟨(t.l2 k hk).1, ?_⟩
    split
    · rename_i h; subst h; exact dw_write mem 0x80201C 0
    · rw [dw_off _ _ (by omega)]; exact (t.l2 k hk).2
  · refine ⟨?_, rfl⟩
    show (c0 ||| 0x80000000) &&& 0x80000001 = _
    rcases d.cr0 with rfl | rfl <;> decide

/-! ## The page tables -/

/-- The page directories' loop, `j` entries made. -/
theorem pd_loop (own : ∀ p, launched p → H.rmp p = true) {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} (h : ∀ n m, Ready H m0 c0 c4 e m → Low H Z n m) {n : Nat} {c3 : UInt32} :
    ∀ (g j : Nat) (r : Nat → UInt32) (z c : Bool) (mem : Nat → UInt8), j + g + 1 = 2048 → (r 7).toNat = 0x802000 + 8 * j → (r 0).toNat = 0xE3 + 0x200000 * j →
      Mid H m0 r mem c0 c4 → Made H mem 4 j → Low H Z n ⟨K 187, r, z, c, mem, c0, c3, c4, e⟩ := by
  intro g
  induction g with
  | zero | succ g ih =>
    intro j r z c mem hj h7 h0 d t
    refine r_stm own (k' := 189) (b := 7) (v := 0) (s := 0) (a := 0x802000 + 8 * j) here (by rw [UInt32.add_zero]; exact h7) (by omega) ?_
    refine r_stm own (k' := 192) (b := 7) (v := 4) (s := 6) (a := 0x802004 + 8 * j) here (by rw [UInt32.toNat_add, h7, show (4 : UInt32).toNat = 4 from rfl]; omega) (by omega) ?_
    refine r_alu own (k' := 197) (op := .add) (d := 0) (v := 0x200000) here (by decide) fun _ _ => ?_
    refine r_alu own (k' := 200) (op := .add) (d := 7) (v := 8) here (by decide) fun _ _ => ?_
    refine r_cmpi own (k' := 206) (d := 7) (v := 0x806000) here ?_
    have e7 : (r 7 + 8).toNat = 0x802000 + 8 * (j + 1) := by rw [UInt32.toNat_add, h7, show (8 : UInt32).toNat = 8 from rfl]; omega
    have d' : Mid H m0 (upd32 (upd32 r 0 (r 0 + 0x200000)) 7 (r 7 + 8)) (write32 (write32 mem (0x802000 + 8 * j) (r 0)) (0x802004 + 8 * j) (r 6)) c0 c4 :=
      (d.store (reg' := r) (by omega) rfl).store (by omega) rfl
    have t' : Made H (write32 (write32 mem (0x802000 + 8 * j) (r 0)) (0x802004 + 8 * j) (r 6)) 4 (j + 1) := by
      have o := (t.off (v := r 0) (a := 0x802000 + 8 * j) (by decide) (.inr (by omega))).off (v := r 6) (a := 0x802004 + 8 * j) (by decide) (.inr (by omega))
      refine ⟨o.l4, o.l3, fun k hk => ?_⟩
      rcases (by omega : k < j ∨ k = j) with h | rfl
      · exact o.l2 k h
      · rw [dw_write, dw_off _ _ (by omega), dw_write]; exact ⟨h0, d.esi⟩
    refine r_jcc own (k' := 208) (cc := .b) (t := 187) here (fun hc => ?_) fun hc => ?_
    · have hc : decide (r 7 + 8 < 0x806000) = true := hc
      rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt, e7, show (0x806000 : UInt32).toNat = 0x806000 from rfl] at hc
      first
      | omega
      | exact ih (j + 1) _ _ _ _ (by omega) e7 (by show (r 0 + 0x200000).toNat = _; rw [UInt32.toNat_add, h0, show (0x200000 : UInt32).toNat = 0x200000 from rfl]; omega) d' t'
    · have hc : decide (r 7 + 8 < 0x806000) = false := hc
      rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt, e7, show (0x806000 : UInt32).toNat = 0x806000 from rfl] at hc
      have : j + 1 = 2048 := by omega
      rw [this] at t'
      exact to_far own h d' t'

/-- The PDPT's loop, `i` entries made. -/
theorem pdpt_loop (own : ∀ p, launched p → H.rmp p = true) {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} (h : ∀ n m, Ready H m0 c0 c4 e m → Low H Z n m) {n : Nat} {c3 : UInt32} :
    ∀ (g i : Nat) (r : Nat → UInt32) (z c : Bool) (mem : Nat → UInt8), i + g + 1 = 4 → (r 7).toNat = 0x801000 + 8 * i → (r 0).toNat = 0x802023 + 0x1000 * i →
      Mid H m0 r mem c0 c4 → Made H mem i 0 → Low H Z n ⟨K 156, r, z, c, mem, c0, c3, c4, e⟩ := by
  intro g
  induction g with
  | zero | succ g ih =>
    intro i r z c mem hi h7 h0 d t
    refine r_stm own (k' := 158) (b := 7) (v := 0) (s := 0) (a := 0x801000 + 8 * i) here (by rw [UInt32.add_zero]; exact h7) (by omega) ?_
    refine r_stm own (k' := 161) (b := 7) (v := 4) (s := 6) (a := 0x801004 + 8 * i) here (by rw [UInt32.toNat_add, h7, show (4 : UInt32).toNat = 4 from rfl]; omega) (by omega) ?_
    refine r_alu own (k' := 166) (op := .add) (d := 0) (v := 0x1000) here (by decide) fun _ _ => ?_
    refine r_alu own (k' := 169) (op := .add) (d := 7) (v := 8) here (by decide) fun _ _ => ?_
    refine r_cmpi own (k' := 175) (d := 7) (v := 0x801020) here ?_
    have e7 : (r 7 + 8).toNat = 0x801000 + 8 * (i + 1) := by rw [UInt32.toNat_add, h7, show (8 : UInt32).toNat = 8 from rfl]; omega
    have d' : Mid H m0 (upd32 (upd32 r 0 (r 0 + 0x1000)) 7 (r 7 + 8)) (write32 (write32 mem (0x801000 + 8 * i) (r 0)) (0x801004 + 8 * i) (r 6)) c0 c4 :=
      (d.store (reg' := r) (by omega) rfl).store (by omega) rfl
    have t' : Made H (write32 (write32 mem (0x801000 + 8 * i) (r 0)) (0x801004 + 8 * i) (r 6)) (i + 1) 0 := by
      have o := (t.off (v := r 0) (a := 0x801000 + 8 * i) (by omega) (.inl (by omega))).off (v := r 6) (a := 0x801004 + 8 * i) (by omega) (.inl (by omega))
      refine ⟨o.l4, fun k hk => ?_, o.l2⟩
      rcases (by omega : k < i ∨ k = i) with h | rfl
      · exact o.l3 k h
      · rw [dw_write, dw_off _ _ (by omega), dw_write]; exact ⟨h0, d.esi⟩
    refine r_jcc own (k' := 177) (cc := .b) (t := 156) here (fun hc => ?_) fun hc => ?_
    · have hc : decide (r 7 + 8 < 0x801020) = true := hc
      rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt, e7, show (0x801020 : UInt32).toNat = 0x801020 from rfl] at hc
      first
      | omega
      | exact ih (i + 1) _ _ _ _ (by omega) e7 (by show (r 0 + 0x1000).toNat = _; rw [UInt32.toNat_add, h0, show (0x1000 : UInt32).toNat = 0x1000 from rfl]; omega) d' t'
    · have hc : decide (r 7 + 8 < 0x801020) = false := hc
      rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt, e7, show (0x801020 : UInt32).toNat = 0x801020 from rfl] at hc
      have : i + 1 = 4 := by omega
      rw [this] at t'
      refine r_li own (k' := 182) (d := 7) (v := 0x802000) here ?_
      refine r_li own (k' := 187) (d := 0) (v := 0xE3) here ?_
      exact pd_loop own h 2047 0 _ _ _ _ (by omega) rfl rfl (d'.regs rfl) t'

/-! ## The C-bit -/

/-- From the entry found, its EBX in EAX. -/
theorem found (own : ∀ p, launched p → H.rmp p = true) {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} (h : ∀ n m, Ready H m0 c0 c4 e m → Low H Z n m) {n : Nat} {r : Nat → UInt32} {z c : Bool} {mem : Nat → UInt8}
    {c3 : UInt32} (hc : (r 0 &&& 63).toNat = H.cpos) (hm : ∀ x, 0xFFFF0000 ≤ x → mem x = m0 x) (h0 : c0 = 0x11 ∨ c0 = 0x60000011) (h4 : c4 &&& 0x1000 = 0) :
    Low H Z n ⟨K 92, r, z, c, mem, c0, c3, c4, e⟩ := by
  refine r_alu own (k' := 95) (op := .and) (d := 0) (v := 63) here (by decide) fun _ _ => ?_
  refine r_cmpi own (k' := 98) (d := 0) (v := 32) here ?_
  refine r_jcc own (k' := 100) (cc := .b) (t := 89) here (fun _ => halt_low own _ _ rfl) fun h1 => ?_
  refine r_cmpi own (k' := 103) (d := 0) (v := 52) here ?_
  refine r_jcc own (k' := 105) (cc := .ae) (t := 89) here (fun _ => halt_low own _ _ rfl) fun h2 => ?_
  have l1 : ¬ (r 0 &&& 63) < 32 := by simpa [Cc32.holds, upd32, Alu32.val] using h1
  have l2 : (r 0 &&& 63) < 52 := by simpa [Cc32.holds, upd32, Alu32.val] using h2
  rw [UInt32.lt_iff_toNat_lt, hc] at l1 l2
  have l1 : ¬ H.cpos < 32 := l1
  have l2 : H.cpos < 52 := l2
  refine r_rr own (k' := 107) (d := 1) (s := 0) here ?_
  refine r_li own (k' := 112) (d := 6) (v := 1) here ?_
  refine r_shl own (k' := 114) (d := 6) here fun _ _ => ?_
  let q := r 0 &&& 63
  let r' := upd32 (upd32 (upd32 (upd32 r 0 q) 1 q) 6 1) 6 (1 <<< (q &&& 31))
  have esi : (r' 6).toNat = Hi H := by
    show ((1 : UInt32) <<< (q &&& 31)).toNat = _
    have : (q &&& 31).toNat = H.cpos - 32 := by
      rw [UInt32.toNat_and, show q.toNat = H.cpos from hc, show (31 : UInt32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [UInt32.toNat_shiftLeft, this, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : H.cpos - 32 < 32), Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  show Low H Z n ⟨K 114, r', _, _, mem, c0, c3, c4, e⟩
  refine r_sti own (k' := 124) (a := 0x806010) (v := 0) here (by decide) ?_
  refine r_str own (k' := 130) (a := 0x806014) (s := 6) here (by decide) ?_
  refine r_sti own (k' := 140) (a := 0x800000) (v := 0x801023) here (by decide) ?_
  refine r_str own (k' := 146) (a := 0x800004) (s := 6) here (by decide) ?_
  refine r_li own (k' := 151) (d := 7) (v := 0x801000) here ?_
  refine r_li own (k' := 156) (d := 0) (v := 0x802023) here ?_
  have d : Mid H m0 r' (write32 (write32 mem 0x806010 0) 0x806014 (r' 6)) c0 c4 :=
    ⟨by omega, l2, esi, fun x hx => by rw [write32_off _ _ (by omega), write32_off _ _ (by omega)]; exact hm x hx,
      ⟨by rw [dw_off _ _ (by omega), dw_write]; rfl, by rw [dw_write]; exact esi⟩, h0, h4⟩
  refine pdpt_loop own h 3 0 _ _ _ _ (by omega) rfl rfl ((d.store (reg' := r') (by omega) rfl).store (by omega) rfl)
    ⟨⟨by rw [dw_off _ _ (by omega), dw_write]; rfl, by rw [dw_write]; exact esi⟩, fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩

/-- The CPUID page's entries, `i` of them looked at. -/
theorem scan (own : ∀ p, launched p → H.rmp p = true) {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} (h : ∀ n m, Ready H m0 c0 c4 e m → Low H Z n m) {n : Nat} {c3 : UInt32}
    (hl : (read32 m0 0x810000).toNat ≤ 64)
    (hid : ∀ i, i < (read32 m0 0x810000).toNat → i < 64 → leafOf m0 i = 0x8000001F → (ebxOf m0 i &&& 63).toNat = H.cpos)
    (h0 : c0 = 0x11 ∨ c0 = 0x60000011) (h4 : c4 &&& 0x1000 = 0) :
    ∀ (g i : Nat) (r : Nat → UInt32) (z c : Bool), i + g + 1 = (read32 m0 0x810000).toNat → (r 7).toNat = 0x810010 + 48 * i → (r 1).toNat = g + 1 →
      Low H Z n ⟨K 71, r, z, c, m0, c0, c3, c4, e⟩ := by
  intro g
  induction g with
  | zero | succ g ih =>
    intro i r z c hg h7 h1
    refine r_cmpm own (k' := 77) (b := 7) (v := 0) (w := 0x8000001F) (a := 0x810010 + 48 * i) here (by rw [UInt32.add_zero]; exact h7) (by omega) ?_
    refine r_jcc own (k' := 79) (cc := .ne) (t := 84) here (fun _ => ?_) fun hf => ?_
    · refine r_alu own (k' := 87) (op := .add) (d := 7) (v := 48) here (by decide) fun _ _ => ?_
      refine r_loop own (k' := 89) (t := 71) here (fun hz => ?_) fun _ => halt_low own _ _ rfl
      have e1 : (r 1 - 1).toNat = (r 1).toNat - 1 := UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; show 1 ≤ _; omega)
      first
      | exact absurd (UInt32.toNat_inj.mp (show (r 1 - 1).toNat = (0 : UInt32).toNat by rw [e1, h1]; rfl)) hz
      | exact ih (i + 1) _ _ _ (by omega) (by show (r 7 + 48).toNat = _; rw [UInt32.toNat_add, h7, show (48 : UInt32).toNat = 48 from rfl]; omega)
          (by show (r 1 - 1).toNat = _; rw [e1, h1]; omega)
    · refine r_ldm own (k' := 82) (d := 0) (b := 7) (v := 28) (a := 0x810010 + 48 * i + 28) here (by rw [UInt32.toNat_add, h7, show (28 : UInt32).toNat = 28 from rfl]; omega) (by omega) ?_
      refine r_jmp own (k' := 84) (t := 92) here ?_
      have hf : leafOf m0 i = 0x8000001F := by
        show read32 m0 (0x810010 + 48 * i) = _
        simpa [Cc32.holds] using hf
      exact found own h (hid i (by omega) (by omega) hf) (fun _ _ => rfl) h0 h4

/-- **The 32-bit code gets to the far jump with everything right, or halts.** -/
theorem start32 (own : ∀ p, launched p → H.rmp p = true) {m0 : Nat → UInt8} {c0 c4 : UInt32} {e : UInt64} (h : ∀ n m, Ready H m0 c0 c4 e m → Low H Z n m) (n : Nat) (r : Nat → UInt32) (z c : Bool) (c3 : UInt32)
    (hid : ∀ i, i < (read32 m0 0x810000).toNat → i < 64 → leafOf m0 i = 0x8000001F → (ebxOf m0 i &&& 63).toNat = H.cpos)
    (h0 : c0 = 0x11 ∨ c0 = 0x60000011) (h4 : c4 &&& 0x1000 = 0) : Low H Z n ⟨K 38, r, z, c, m0, c0, c3, c4, e⟩ := by
  refine r_li own (k' := 43) (d := 1) (v := 0xC0010131) here ?_
  refine r_status own (k' := 45) here rfl fun v d mem' hm => ?_
  refine r_cmpi own (k' := 48) (d := 0) (v := 7) here ?_
  refine r_jcc own (k' := 50) (cc := .ne) (t := 89) here (fun _ => halt_low own _ _ rfl) fun hv => ?_
  have hv : v = 7 := by simpa [Cc32.holds, upd32] using hv
  rw [hm hv]
  refine r_lda own (k' := 56) (d := 1) (a := 0x810000) here (by decide) ?_
  refine r_cmpi own (k' := 59) (d := 1) (v := 65) here ?_
  refine r_jcc own (k' := 61) (cc := .ae) (t := 89) here (fun _ => halt_low own _ _ rfl) fun h1 => ?_
  refine r_cmpi own (k' := 64) (d := 1) (v := 0) here ?_
  refine r_jcc own (k' := 66) (cc := .e) (t := 89) here (fun _ => halt_low own _ _ rfl) fun h2 => ?_
  have l1 : read32 m0 0x810000 < 65 := by simpa [Cc32.holds, upd32] using h1
  have l2 : ¬ read32 m0 0x810000 = 0 := by simpa [Cc32.holds, upd32] using h2
  rw [UInt32.lt_iff_toNat_lt, show (65 : UInt32).toNat = 65 from rfl] at l1
  have l2 : (read32 m0 0x810000).toNat ≠ 0 := fun h => l2 (UInt32.toNat_inj.mp h)
  refine r_li own (k' := 71) (d := 7) (v := 0x810010) here ?_
  exact scan own h (by omega) hid h0 h4 ((read32 m0 0x810000).toNat - 1) 0 _ _ _ (by omega) rfl (by show (read32 m0 0x810000).toNat = _; omega)

end Stage0.Proofs
