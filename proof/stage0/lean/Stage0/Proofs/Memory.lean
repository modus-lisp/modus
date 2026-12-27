import Stage0.Proofs.Code

/-!
# The CPU's memory in 64-bit mode

What stage 0's page tables say (`Tables`), that they map as the statement asks (`walk_ok`), and what holds of the memory
from the far jump to the hand-over (`Inv`), whatever the program loads and stores.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false

/-! ## The page tables -/

/-- The tables: a PML4 entry, four PDPT entries, 2048 entries of 2 MB, all with the C-bit but the one for 0x600000. -/
structure Tables (cpos : Nat) (m : UInt64 → UInt8) : Prop where
  l4 : word m 0x800000 = 0x801023 + 2 ^ cpos
  l3 : ∀ i < 4, word m (0x801000 + 8 * i) = 0x802023 + 0x1000 * i + 2 ^ cpos
  l2 : ∀ k < 2048, word m (0x802000 + 8 * k) = 0xE3 + 0x200000 * k + if k = 3 then 0 else 2 ^ cpos

/-- What `walk` takes from an entry with the C-bit: the address, the bit, the flags. -/
theorem entry_c {cpos l : Nat} (h1 : 32 ≤ cpos) (hl : l < 2 ^ 32) :
    (l + 2 ^ cpos) % 2 ^ cpos = l ∧ ((l + 2 ^ cpos) / 2 ^ cpos % 2 == 1) = true ∧ (plain cpos (l + 2 ^ cpos) ↔ l % 32 = 3) ∧ (l + 2 ^ cpos) / 128 % 2 = l / 128 % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, cpos = 32 + d := ⟨cpos - 32, by omega⟩
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have e : 2 ^ (32 + d) = 4294967296 * 2 ^ d := Nat.pow_add 2 32 d
  have hlt : l < 2 ^ (32 + d) := by rw [e]; omega
  refine ⟨by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt], ?_, ?_, by rw [e]; omega⟩
  · rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hlt]; rfl
  · unfold plain; rw [Nat.pow_succ, e]; omega

theorem entry_s {cpos l : Nat} (h1 : 32 ≤ cpos) (hl : l < 2 ^ 32) :
    l % 2 ^ cpos = l ∧ (l / 2 ^ cpos % 2 == 1) = false ∧ (plain cpos l ↔ l % 32 = 3) := by
  have : 2 ^ 32 ≤ 2 ^ cpos := Nat.pow_le_pow_right (by decide) h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; exact ⟨rfl, rfl, by unfold plain; rw [Nat.pow_succ]; omega⟩

set_option maxRecDepth 16384 in
theorem walk_ok {cpos : Nat} {m : UInt64 → UInt8} (h1 : 32 ≤ cpos) (t : Tables cpos m) {va : Nat} (hv : va < 2 ^ 32) :
    walk cpos m 0x800000 va = some (va, !decide (0x600000 ≤ va ∧ va < 0x800000)) := by
  have c0 : (0x800000 : UInt32).toNat / 4096 * 4096 + 8 * (va / 2 ^ 39 % 512) = 0x800000 := by
    have : (0x800000 : UInt32).toNat = 0x800000 := rfl
    omega
  have hi : va / 2 ^ 30 % 512 < 4 := by omega
  have hk : va / 2 ^ 21 < 2048 := by omega
  obtain ⟨a, -, c, d⟩ := entry_c (l := 0x801023) h1 (by omega)
  obtain ⟨a', -, c', d'⟩ := entry_c (l := 0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) h1 (by omega)
  have c1 : 0x801023 / 4096 * 4096 + 8 * (va / 2 ^ 30 % 512) = 0x801000 + 8 * (va / 2 ^ 30 % 512) := by omega
  have c2 : (0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) / 4096 * 4096 + 8 * (va / 2 ^ 21 % 512) = 0x802000 + 8 * (va / 2 ^ 21) := by omega
  have f0 : ¬ 0x801023 / 128 % 2 = 1 := by omega
  have f1 : 0x801023 % 32 = 3 := by omega
  have f2 : (0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) % 32 = 3 := by omega
  have f3 : ¬ (0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) / 128 % 2 = 1 := by omega
  have f4 : (0xE3 + 0x200000 * (va / 2 ^ 21)) % 32 = 3 := by omega
  have f5 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 128 % 2 = 1 := by omega
  have f6 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 4096 * 4096 % 2 ^ 21 = 0 := by omega
  have f7 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 4096 * 4096 + va % 2 ^ 21 = va := by omega
  have hl : 0xE3 + 0x200000 * (va / 2 ^ 21) < 2 ^ 32 := by omega
  have t3 := t.l3 _ hi
  have t2 := t.l2 _ hk
  unfold walk
  simp only [c0, t.l4, a, c, d, c1, f0, f1, t3, a', c', d', c2, f2, f3, ite_false, not_true_eq_false, or_false]
  by_cases h3 : va / 2 ^ 21 = 3
  · obtain ⟨p, q, r⟩ := entry_s h1 hl
    rw [ite_eq_left h3, Nat.add_zero] at t2
    have g : (0x600000 ≤ va ∧ va < 0x800000) := by omega
    simp only [t2, p, q, r, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_true g, Bool.not_true]
  · obtain ⟨p, q, r, s⟩ := entry_c h1 hl
    rw [ite_eq_right h3] at t2
    have g : ¬ (0x600000 ≤ va ∧ va < 0x800000) := by omega
    simp only [t2, p, q, r, s, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_false g, Bool.not_false]

/-! ## What holds throughout -/

/-- What stays so in 64-bit mode. -/
structure Inv (H : Hw) (Z : Mode) (c : C) : Prop where
  mode : c.mode = Z
  cr3 : c.cr3 = 0x800000
  idt : c.idtr.limit = 0
  tables : Tables H.cpos c.st.mem
  rom : ∀ i < 0x10000, c.st.mem (.ofNat (Rom.base + i)) = (Rom.file H.hash).getD i 0
  own : ∀ p, launched p → c.st.rmp p = true
  shared : ∀ x : UInt64, x.toNat < 2 ^ 32 → (c.st.shared x = true ↔ In 0x600000 0x200000 x)
  only : ∀ p, c.st.rmp p = true → launched p ∨ Ev.pvalidate p 0 1 ∈ c.st.trace
  secret : ∀ a ∈ c.st.seen, a.write = false → ¬ Secret a.addr.toNat

theorem Inv.unshared {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {x : UInt64} (hx : x.toNat < 2 ^ 32) (hn : ¬ In 0x600000 0x200000 x) : c.st.shared x = false := by
  rw [Bool.eq_false_iff]; exact fun e => hn ((h.shared x hx).mp e)

theorem Inv.mapped {H : Hw} {Z : Mode} (hp : 32 ≤ H.cpos) {c : C} (h : Inv H Z c) : c.Mapped H := by
  intro x hx
  rw [h.cr3, walk_ok hp h.tables hx]
  congr 3
  rw [Bool.eq_iff_iff, decide_eq_true_eq, h.shared x hx]
  unfold In; omega

theorem Inv.noGate {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) : ¬ (W.high c).Gate H := by
  rintro ⟨v, _, n, hn, hl, _⟩
  rw [h.idt] at hl; omega

/-- A place nothing depends on: not a table, not the ROM. -/
def Free (x : UInt64) : Prop := x.toNat < 0x800000 ∨ (0x806000 ≤ x.toNat ∧ x.toNat < 0xFFFF0000)

theorem Tables.congr {cpos : Nat} {m m' : UInt64 → UInt8} (t : Tables cpos m) (h : ∀ x : UInt64, ¬ Free x → m' x = m x) : Tables cpos m' := by
  have e : ∀ a, 0x800000 ≤ a → a + 8 ≤ 0x806000 → word m' a = word m a := fun a h1 h2 =>
    word_congr fun i hi => h _ (by unfold Free; rw [UInt64.toNat_ofNat']; omega)
  exact ⟨by rw [e _ (by decide) (by decide)]; exact t.l4, fun i hi => by rw [e _ (by omega) (by omega)]; exact t.l3 i hi,
    fun k hk => by rw [e _ (by omega) (by omega)]; exact t.l2 k hk⟩

/-- `c'` is `c` but for registers, and what a load, a store to a free place or a request to the host changes. -/
theorem Inv.next' {H : Hw} {Z : Mode} {c c' : C} (h : Inv H Z c) (h1 : c'.cr3 = c.cr3) (h2 : c'.idtr = c.idtr) (hz : c'.mode = c.mode)
    (h3 : ∀ x, ¬ Free x → c'.st.mem x = c.st.mem x) (h4 : ∀ p, c.st.rmp p = true → c'.st.rmp p = true)
    (ho : ∀ p, c'.st.rmp p = true → c.st.rmp p = true ∨ Ev.pvalidate p 0 1 ∈ c'.st.trace) (ht : ∀ e ∈ c.st.trace, e ∈ c'.st.trace) (h5 : c'.st.shared = c.st.shared)
    (h6 : ∃ l, c'.st.seen = c.st.seen ++ l ∧ ∀ a ∈ l, a.write = false → ¬ Secret a.addr.toNat) : Inv H Z c' := by
  obtain ⟨l, e, hl⟩ := h6
  refine ⟨hz.trans h.mode, h1.trans h.cr3, by rw [h2]; exact h.idt, h.tables.congr h3, fun i hi => ?_, fun p hp => h4 p (h.own p hp), fun x hx => by rw [h5]; exact h.shared x hx,
    fun p hp => ?_, fun a ha => ?_⟩
  · rw [h3 _ (by unfold Free Rom.base; rw [UInt64.toNat_ofNat']; omega)]; exact h.rom i hi
  · rcases ho p hp with h' | h'
    exacts [(h.only p h').imp id (ht _), .inr h']
  · rw [e] at ha
    rcases List.mem_append.mp ha with h' | h'
    exacts [h.secret a h', hl a h']

/-- The same, no page validated. -/
theorem Inv.next {H : Hw} {Z : Mode} {c c' : C} (h : Inv H Z c) (h1 : c'.cr3 = c.cr3) (h2 : c'.idtr = c.idtr) (hz : c'.mode = c.mode)
    (h3 : ∀ x, ¬ Free x → c'.st.mem x = c.st.mem x) (h4 : c'.st.rmp = c.st.rmp) (ht : ∀ e ∈ c.st.trace, e ∈ c'.st.trace) (h5 : c'.st.shared = c.st.shared)
    (h6 : ∃ l, c'.st.seen = c.st.seen ++ l ∧ ∀ a ∈ l, a.write = false → ¬ Secret a.addr.toNat) : Inv H Z c' :=
  h.next' h1 h2 hz h3 (fun _ h => by rw [h4]; exact h) (fun _ h => .inl (by rw [← h4]; exact h)) ht h5 h6

/-- The events are the same, or one more. -/
macro "keep" : term => `(by first | exact fun _ h => h | exact fun _ h => List.mem_append_left _ h)

/-- Only registers, RIP, flags or the MSR changed. -/
theorem Inv.regs {H : Hw} {Z : Mode} {c c' : C} (h : Inv H Z c) (h1 : c'.cr3 = c.cr3) (h2 : c'.idtr = c.idtr) (h3 : c'.st = c.st)
    (hz : c'.mode = c.mode := by rfl) : Inv H Z c' :=
  h.next h1 h2 hz (fun _ _ => by rw [h3]) (by rw [h3]) (fun _ h => by rw [h3]; exact h) (by rw [h3]) ⟨[], by rw [h3, List.append_nil], fun _ h => nomatch h⟩

/-! ## A quadword -/

/-- The quadword at `a`. -/
def rd (m : UInt64 → UInt8) (a : UInt64) : UInt64 := .ofNat (word m a.toNat)

theorem word_lt (m : UInt64 → UInt8) (a : Nat) : word m a < 2 ^ 64 := by
  rw [word_def]
  have := fun x : UInt64 => (m x).toNat_lt
  have h0 := this (.ofNat (a + 0)); have h1 := this (.ofNat (a + 1)); have h2 := this (.ofNat (a + 2)); have h3 := this (.ofNat (a + 3))
  have h4 := this (.ofNat (a + 4)); have h5 := this (.ofNat (a + 5)); have h6 := this (.ofNat (a + 6)); have h7 := this (.ofNat (a + 7))
  omega

theorem rd_toNat (m : UInt64 → UInt8) (a : UInt64) : (rd m a).toNat = word m a.toNat := by
  unfold rd; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (word_lt _ _)]

theorem or_byte {v : UInt64} {b : UInt8} (k : Nat) (hk : k < 8) (h : v.toNat < 2 ^ (8 * k)) :
    (v ||| b.toUInt64 <<< UInt64.ofNat (8 * k)).toNat = v.toNat + 2 ^ (8 * k) * b.toNat := by
  have e : (b.toUInt64 <<< UInt64.ofNat (8 * k)).toNat = 2 ^ (8 * k) * b.toNat := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 64), UInt8.toNat_toUInt64,
      Nat.shiftLeft_eq, Nat.mul_comm]
    refine Nat.mod_eq_of_lt ?_
    have := b.toNat_lt
    calc 2 ^ (8 * k) * b.toNat < 2 ^ (8 * k) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left this (Nat.pow_pos (by decide))
      _ = 2 ^ (8 * k + 8) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt64.toNat_or, e, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem add_ofNat {a : UInt64} (i : Nat) : a + .ofNat i = .ofNat (a.toNat + i) := by rw [UInt64.ofNat_add, UInt64.ofNat_toNat]

theorem load64_val {s : St} {a : UInt64} (h : ∀ i < 8, s.shared (a + .ofNat i) = false) :
    Prim.load64 a s = .ok (rd s.mem a) { s with nload := s.nload + 1, seen := s.seen ++ Prim.touch s false a 8 } := by
  unfold Prim.load64
  have b : ∀ i < 8, Prim.byteSeen s (a + .ofNat i) = s.mem (.ofNat (a.toNat + i)) := fun i hi => by
    unfold Prim.byteSeen; rw [h i hi, add_ofNat]; rfl
  dsimp only
  rw [b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide)]
  refine congrArg (fun v => EStateM.Result.ok v _) ?_
  apply UInt64.toNat_inj.mp
  rw [rd_toNat, word_def]
  generalize s.mem (.ofNat (a.toNat + 0)) = b0, s.mem (.ofNat (a.toNat + 1)) = b1, s.mem (.ofNat (a.toNat + 2)) = b2, s.mem (.ofNat (a.toNat + 3)) = b3,
    s.mem (.ofNat (a.toNat + 4)) = b4, s.mem (.ofNat (a.toNat + 5)) = b5, s.mem (.ofNat (a.toNat + 6)) = b6, s.mem (.ofNat (a.toNat + 7)) = b7
  have l0 := b0.toNat_lt; have l1 := b1.toNat_lt; have l2 := b2.toNat_lt; have l3 := b3.toNat_lt
  have l4 := b4.toNat_lt; have l5 := b5.toNat_lt; have l6 := b6.toNat_lt
  have e0 : (b0.toUInt64 <<< UInt64.ofNat (8 * 0)).toNat = b0.toNat := by
    show (b0.toUInt64 <<< (0 : UInt64)).toNat = _
    rw [UInt64.shiftLeft_zero, UInt8.toNat_toUInt64]
  have e1 := or_byte (v := b0.toUInt64 <<< UInt64.ofNat (8 * 0)) (b := b1) 1 (by decide) (by omega)
  have e2 := or_byte (b := b2) 2 (by decide) (by rw [e1]; omega)
  have e3 := or_byte (b := b3) 3 (by decide) (by rw [e2, e1]; omega)
  have e4 := or_byte (b := b4) 4 (by decide) (by rw [e3, e2, e1]; omega)
  have e5 := or_byte (b := b5) 5 (by decide) (by rw [e4, e3, e2, e1]; omega)
  have e6 := or_byte (b := b6) 6 (by decide) (by rw [e5, e4, e3, e2, e1]; omega)
  have e7 := or_byte (b := b7) 7 (by decide) (by rw [e6, e5, e4, e3, e2, e1]; omega)
  rw [e7, e6, e5, e4, e3, e2, e1, e0]; omega

theorem store64_val (a v : UInt64) (s : St) : Prim.store64 a v s = .ok () { s with mem := wr s.mem a v, trace := s.trace ++ [.store a 8], seen := s.seen ++ Prim.touch s true a 8 } := rfl

theorem rd_wr {m : UInt64 → UInt8} {a v : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) : rd (wr m a v) a = v := by
  apply UInt64.toNat_inj.mp
  rw [rd_toNat]
  have := word_wr (m := m) (v := v) h
  rwa [UInt64.ofNat_toNat] at this

theorem rd_wr_ne {m : UInt64 → UInt8} {a b v : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    rd (wr m a v) b = rd m b := by
  apply UInt64.toNat_inj.mp
  rw [rd_toNat, rd_toNat]
  have := word_wr_ne (m := m) (v := v) ha hb h
  rwa [UInt64.ofNat_toNat] at this

theorem wr_off {m : UInt64 → UInt8} {a v x : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : wr m a v x = m x := by
  have := wr_ne (m := m) (v := v) ha x.toNat_lt h
  rwa [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at this

/-! ## The program's own pages -/

theorem fine_of {s : St} {a : UInt64} {n : Nat} (h1 : a.toNat + n ≤ 2 ^ 32) (h2 : ∀ i < n, s.shared (a + .ofNat i) = true ∨ s.rmp (pageOf (a + .ofNat i)) = true) :
    fine s a n = true := by
  unfold fine
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨h1, fun i hi => by rw [Bool.or_eq_true]; exact h2 i (List.mem_range.mp hi)⟩

theorem offset {a : UInt64} {n i : Nat} (h : a.toNat + n ≤ 2 ^ 32) (hi : i < n) : (a + .ofNat i : UInt64).toNat = a.toNat + i := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

theorem mem_touch {s : St} {w : Bool} {a : UInt64} {n : Nat} {x : Access} (h : x ∈ Prim.touch s w a n) :
    ∃ i < n, x = ⟨a + .ofNat i, w, s.rmp (pageOf (a + .ofNat i))⟩ := by
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, e.symm⟩

/-- `n` bytes from `a` in what the launch validated, the secrets page aside. -/
def Mine (a : UInt64) (n : Nat) : Prop := (0x800000 ≤ a.toNat ∧ a.toNat + n ≤ 0x811000) ∨ (0xFFFF0000 ≤ a.toNat ∧ a.toNat + n ≤ 2 ^ 32)

theorem Mine.fine {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {a : UInt64} {n : Nat} (m : Mine a n) : Stage0.fine c.st a n = true := by
  have hl : a.toNat + n ≤ 2 ^ 32 := by unfold Mine at m; omega
  refine fine_of hl fun i hi => .inr (h.own _ ?_)
  have := offset hl hi
  unfold launched; unfold Mine at m; rw [page_toNat, this]; omega

theorem Mine.unshared {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {a : UInt64} {n : Nat} (m : Mine a n) : ∀ i < n, c.st.shared (a + .ofNat i) = false := by
  intro i hi
  have hl : a.toNat + n ≤ 2 ^ 32 := by unfold Mine at m; omega
  have := offset hl hi
  unfold Mine at m
  exact h.unshared (by omega) (by unfold In; omega)

/-- `c` after a load of `n` bytes at `a`. -/
def loaded (c : C) (a : UInt64) (n : Nat) : C := { c with st := { c.st with nload := c.st.nload + 1, seen := c.st.seen ++ Prim.touch c.st false a n } }
/-- `c` after a store of the quadword `v` at `a`. -/
def stored (c : C) (a v : UInt64) : C := { c with st := { c.st with mem := wr c.st.mem a v, trace := c.st.trace ++ [.store a 8], seen := c.st.seen ++ Prim.touch c.st true a 8 } }

theorem load_mine {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {a : UInt64} (m : Mine a 8) : c.load64 a = some (rd c.st.mem a, loaded c a 8) := by
  unfold C.load64
  rw [m.fine h, ite_eq_left rfl, load64_val (m.unshared h)]; rfl

theorem Inv.loaded {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {a : UInt64} {n : Nat} (m : Mine a n) : Inv H Z (loaded c a n) := by
  refine h.next rfl rfl rfl (fun _ _ => rfl) rfl keep rfl ⟨_, rfl, fun x hx _ => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_touch hx
  have := offset (a := a) (by unfold Mine at m; omega) hi
  show ¬ Secret (a + .ofNat i : UInt64).toNat
  unfold Secret; unfold Mine at m; omega

/-- The stack. -/
def Stk (a : UInt64) : Prop := 0x808000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x810000

theorem Stk.mine {a : UInt64} (h : Stk a) : Mine a 8 := by unfold Stk at h; unfold Mine; omega

theorem store_stk {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {a v : UInt64} (m : Stk a) : c.store64 a v = some (stored c a v) := by
  unfold C.store64
  rw [m.mine.fine h, decide_eq_true (by unfold Stk at m; unfold Rom.base; omega : a.toNat + 8 ≤ Rom.base)]; rfl

theorem Inv.stored {H : Hw} {Z : Mode} {c : C} (h : Inv H Z c) {a v : UInt64} (m : Stk a) : Inv H Z (stored c a v) := by
  refine h.next rfl rfl rfl (fun x hx => wr_off (by unfold Stk at m; omega) (by unfold Free at hx; unfold Stk at m; omega)) rfl keep rfl ⟨_, rfl, fun x hx hw => ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_touch hx
  cases hw

end Stage0.Proofs
