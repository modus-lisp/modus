import Keyproof.Proof.Tac

/-! # Loads and stores, written out -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- Memory after a store of the `n` low bytes of `v` at `a`. -/
def wr (m : UInt64 → UInt8) (a : UInt64) (n v : Nat) : UInt64 → UInt8 :=
  fun x => if (x - a).toNat < n then UInt8.ofNat (v / 256 ^ (x - a).toNat) else m x

/-- The `n` bytes at `a`, little-endian, as `C.ld` reads them. -/
def rd (m : UInt64 → UInt8) (a : UInt64) (n : Nat) : Nat := (List.range n).foldr (fun i acc => (m (a + .ofNat i)).toNat + 256 * acc) 0

def ldE (a : UInt64) (n : Nat) : List Acc := (List.range n).map fun i => ⟨a + .ofNat i, false, 0⟩
def stE (a : UInt64) (n v : Nat) : List Acc := (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩

theorem ld_ok {c : C} {a : UInt64} {n : Nat} (h : ∀ i < n, c.ok (a + .ofNat i) = true) : c.ld a n = some (rd c.mem a n, ldE a n) := by
  unfold C.ld; rw [if_pos (List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi))]; rfl

def NotCode (x : UInt64) : Prop := ¬ (codePage ≤ x.toNat ∧ x.toNat < codePage + 0x1000)

theorem st_ok {c : C} {a : UInt64} {n v : Nat} (h : ∀ i < n, c.ok (a + .ofNat i) = true ∧ NotCode (a + .ofNat i)) :
    c.st a n v = some ({ c with mem := wr c.mem a n v }, stE a n v) := by
  unfold C.st
  rw [if_pos (List.all_eq_true.mpr fun i hi => by
    obtain ⟨h1, h2⟩ := h i (List.mem_range.mp hi); unfold NotCode at h2
    simp only [h1, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega)]
  rfl

/-- The stack: `[s - d, s + 8)`, `s` = RSP, in private RAM, not a `Sec` byte, not the code page. -/
def StackOK (c : C) (d : Nat) : Prop :=
  d ≤ (c.reg 4).toNat ∧ (c.reg 4).toNat + 8 < 2 ^ 32 ∧
    ∀ k < d + 8, InRam ((c.reg 4).toNat - d + k) ∧ ¬ Sec ((c.reg 4).toNat - d + k) ∧
      ¬ (codePage ≤ (c.reg 4).toNat - d + k ∧ (c.reg 4).toNat - d + k < codePage + 0x1000)

theorem toNat_add_small (x : UInt64) (i : Nat) (h : x.toNat + i < 2 ^ 64) : (x + .ofNat i).toNat = x.toNat + i := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  have : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem toNat_sub_small (x : UInt64) (k : Nat) (h : k ≤ x.toNat) : (x - .ofNat k).toNat = x.toNat - k := by
  have hk : k < 2 ^ 64 := by have := x.toNat_lt; omega
  rw [UInt64.toNat_sub_of_le]
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]; exact h

/-- Bytes `[s - j, s - j + n)` of the stack, for `j ≤ d`, `n ≤ j + 8`. -/
theorem stack_bytes {c : C} {d : Nat} (hs : StackOK c d) (j n : Nat) (hj : j ≤ d) (hn : n ≤ j + 8) (i : Nat) (hi : i < n) :
    let x := c.reg 4 - .ofNat j + .ofNat i
    x.toNat = (c.reg 4).toNat - j + i ∧ InRam x.toNat ∧ ¬ Sec x.toNat ∧ NotCode x := by
  obtain ⟨hd, hb, hk⟩ := hs
  have e1 : (c.reg 4 - .ofNat j).toNat = (c.reg 4).toNat - j := toNat_sub_small _ _ (by omega)
  have e2 : (c.reg 4 - .ofNat j + .ofNat i).toNat = (c.reg 4).toNat - j + i := by
    rw [toNat_add_small _ _ (by rw [e1]; omega), e1]
  have := hk (d - j + i) (by omega)
  have e3 : (c.reg 4).toNat - d + (d - j + i) = (c.reg 4).toNat - j + i := by omega
  rw [e3] at this
  exact ⟨e2, by rw [e2]; exact this.1, by rw [e2]; exact this.2.1, by unfold NotCode; rw [e2]; exact this.2.2⟩

theorem stack_bytes0 {c : C} {d : Nat} (hs : StackOK c d) (i : Nat) (hi : i < 8) :
    let x := c.reg 4 + .ofNat i
    x.toNat = (c.reg 4).toNat + i ∧ InRam x.toNat ∧ ¬ Sec x.toNat ∧ NotCode x := by
  have := stack_bytes hs 0 8 (Nat.zero_le _) (by omega) i hi
  rw [show c.reg 4 - UInt64.ofNat 0 = c.reg 4 by rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero], Nat.sub_zero] at this
  exact this

/-- A `ret`. -/
theorem reach_ret {H : Hw} {P : C → Prop} {c : C} {d : Nat} {next : UInt64}
    (hs : step1 H c = exec H next c .ret ∧ GDec c .ret 1) (hnext : next = c.rip + .ofNat 1) (hin : Inside c)
    (hok : RamOK c) (hst : StackOK c d) (hz : UInt64.ofNat (rd c.mem (c.reg 4) 8) ∉ zr)
    (k : ∃ c'', Reach H ({ c with rip := UInt64.ofNat (rd c.mem (c.reg 4) 8), reg := fun q => if q = 4 then c.reg 4 + 8 else c.reg q } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hld : ({ c with rip := next } : C).ld (c.reg 4) 8 = some (rd c.mem (c.reg 4) 8, ldE (c.reg 4) 8) :=
    ld_ok (fun i hi => hok _ (stack_bytes0 hst i hi).2.1)
  have hx : exec H next c .ret = some ({ c with rip := .ofNat (rd c.mem (c.reg 4) 8), reg := fun q => if q = 4 then c.reg 4 + 8 else c.reg q },
      ldE (c.reg 4) 8) := by
    simp only [exec, hld]; rfl
  refine reach_step hs hnext hin (fun i hi => (stack_bytes0 hst i hi).2.2.1) (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k⟩

/-- The state a `call` leaves. -/
def afterCall (s : C) (t next : UInt64) : C :=
  { s with rip := t, reg := (fun q => if q = 4 then s.reg 4 - 8 else s.reg q), mem := wr s.mem (s.reg 4 - 8) 8 next.toNat }

/-- A `call`. -/
theorem reach_call {H : Hw} {P : C → Prop} {c : C} {d : Nat} {next t : UInt64}
    (hs : step1 H c = exec H next c (.call t) ∧ GDec c (.call t) 5) (hnext : next = c.rip + .ofNat 5) (hin : Inside c)
    (hok : RamOK c) (hst : StackOK c d) (hd : 8 ≤ d) (hz : t ∉ zr)
    (k : ∃ c'', Reach H (afterCall c t next) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hb := fun i (hi : i < 8) => stack_bytes hst 8 8 hd (by omega) i hi
  have hst8 : ({ c with rip := next } : C).st (c.reg 4 - 8) 8 next.toNat =
      some ({ ({ c with rip := next } : C) with mem := wr c.mem (c.reg 4 - 8) 8 next.toNat }, stE (c.reg 4 - 8) 8 next.toNat) :=
    st_ok (fun i hi => ⟨hok _ (hb i hi).2.1, (hb i hi).2.2.2⟩)
  have hx : exec H next c (.call t) = some ({ c with rip := t, reg := (fun q => if q = 4 then c.reg 4 - 8 else c.reg q), mem := wr c.mem (c.reg 4 - 8) 8 next.toNat }, stE (c.reg 4 - 8) 8 next.toNat) := by
    simp only [exec, hst8]; rfl
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k⟩

theorem reach_then {H : Hw} {P : C → Prop} {c c1 : C} (h : Reach H c c1) (k : ∃ c', Reach H c1 c' ∧ P c') :
    ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨c', h2, hp⟩ := k
  exact ⟨c', h.trans h2, hp⟩

theorem wr_wr (m : UInt64 → UInt8) (a : UInt64) (n v w : Nat) : wr (wr m a n v) a n w = wr m a n w := by
  funext x; simp only [wr]; split <;> rfl

theorem add_sub_self' (a b : UInt64) : a + b - a = b := by rw [UInt64.add_comm, UInt64.add_sub_cancel]

theorem rd_wr8 (m : UInt64 → UInt8) (a : UInt64) (v : Nat) (hv : v < 2 ^ 64) : rd (wr m a 8 v) a 8 = v := by
  have h : ∀ i : Nat, i < 8 → (a + UInt64.ofNat i - a).toNat = i := by
    intro i hi; rw [add_sub_self']; simp; omega
  simp only [rd, wr, List.range, List.range.loop, List.foldr]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  simp only [Nat.reduceLT, ite_true, UInt8.toNat_ofNat']
  omega

@[simp] theorem rd_wr8' (m : UInt64 → UInt8) (a v : UInt64) : UInt64.ofNat (rd (wr m a 8 v.toNat) a 8) = v := by
  rw [rd_wr8 _ _ _ v.toNat_lt, UInt64.ofNat_toNat]

/-- `wr` of a stack slot changes no code byte and no other place. -/
theorem wr_other (m : UInt64 → UInt8) (a : UInt64) (n v : Nat) (x : UInt64) (h : ¬ (x - a).toNat < n) : wr m a n v x = m x := by
  simp [wr, h]

theorem wr_stack_code {c : C} {d : Nat} (hst : StackOK c d) (hd : 8 ≤ d) (v : Nat) (x : UInt64) (hx : ¬ NotCode x) :
    wr c.mem (c.reg 4 - 8) 8 v x = c.mem x := by
  apply wr_other
  intro hlt
  have hb := stack_bytes hst 8 8 hd (by omega) _ hlt
  simp only at hb
  rw [show (UInt64.ofNat 8 : UInt64) = 8 from rfl] at hb
  rw [show c.reg 4 - 8 + UInt64.ofNat (x - (c.reg 4 - 8)).toNat = x by rw [UInt64.ofNat_toNat, u64_add_sub]] at hb
  exact hx hb.2.2.2

end Keyproof.Proof
