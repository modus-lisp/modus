import Keyproof.Proof.Br

/-! # PUSH, POP, and MOV to and from memory -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

theorem code_wr_not {c : C} (hc : CodeOK c) (a : UInt64) (n v : Nat) (hn : ∀ i < n, NotCode (a + .ofNat i)) :
    CodeOK { c with mem := wr c.mem a n v } := by
  intro i hi
  simp only
  rw [wr_other]
  · exact hc i hi
  · intro hl
    have := hn _ hl
    rw [UInt64.ofNat_toNat, u64_add_sub] at this
    exact code_addr i hi this

theorem reach_named {H : Hw} {P : C → Prop} (c : C) (k : ∀ S, S = c → ∃ c', Reach H S c' ∧ P c') :
    ∃ c', Reach H c c' ∧ P c' := k c rfl

theorem stack_of_reg {c s : C} {d : Nat} (h : s.reg 4 = c.reg 4) (hs : StackOK c d) : StackOK s d := by
  unfold StackOK; rw [h]; exact hs

/-- DEC of a 32-bit register.  (Proved by `rw`: `simp` closing this by `rfl`, or `congrArg`, sends the kernel into a deep
recursion.) -/
theorem dec_val (x : Nat) (h0 : 0 < x) (h : x < 2 ^ 32) : (x + mask W.d - 1) % mask W.d = x - 1 := by
  simp only [mask, W.bits]; omega

theorem dec_eq (x : Nat) (h0 : 0 < x) (h : x < 2 ^ 32) :
    UInt64.ofNat ((some ((x + mask W.d - 1) % mask W.d)).getD 0 % mask W.d) = UInt64.ofNat (x - 1) := by
  have e : (x + mask W.d - 1) % mask W.d % mask W.d = x - 1 := by simp only [mask, W.bits]; omega
  rw [Option.getD_some, e]

theorem cond_jnz (f : Flags) : cond f 5 = !f.zf := rfl
theorem szp_zf (w : W) (r : Nat) (a b u : Bool) : (szp w r a b u).zf = decide (r = 0) := rfl

/-- A PUSH. -/
theorem reach_push {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {s len d : Nat}
    (hs : step1 H c = exec H next c (.push s) ∧ GDec c (.push s) len) (hnext : next = c.rip + .ofNat len) (hin : Inside c)
    (hok : RamOK c) (hst : StackOK c d) (hd : 8 ≤ d) (hz : next ∉ zr) (hc : CodeOK c)
    (k : CodeOK ({ c with mem := wr c.mem (c.reg 4 - 8) 8 (c.reg s).toNat } : C) →
      ∃ c'', Reach H ({ c with rip := next, reg := (fun q => if q = 4 then c.reg 4 - 8 else c.reg q), mem := wr c.mem (c.reg 4 - 8) 8 (c.reg s).toNat } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hb := fun i (hi : i < 8) => stack_bytes hst 8 8 hd (by omega) i hi
  have hst8 : ({ c with rip := next } : C).st (c.reg 4 - 8) 8 (c.reg s).toNat =
      some ({ ({ c with rip := next } : C) with mem := wr c.mem (c.reg 4 - 8) 8 (c.reg s).toNat }, stE (c.reg 4 - 8) 8 (c.reg s).toNat) :=
    st_ok (fun i hi => ⟨hok _ (hb i hi).2.1, (hb i hi).2.2.2⟩)
  have hx : exec H next c (.push s) = some ({ c with rip := next, reg := (fun q => if q = 4 then c.reg 4 - 8 else c.reg q), mem := wr c.mem (c.reg 4 - 8) 8 (c.reg s).toNat }, stE (c.reg 4 - 8) 8 (c.reg s).toNat) := by
    simp only [exec, hst8]; rfl
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  refine ⟨fun h => absurd h hz, k ?_⟩
  exact code_wr_not hc _ 8 _ (fun i hi => (hb i hi).2.2.2)

/-- A POP. -/
theorem reach_pop {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {r len d : Nat}
    (hs : step1 H c = exec H next c (.pop r) ∧ GDec c (.pop r) len) (hnext : next = c.rip + .ofNat len) (hin : Inside c)
    (hok : RamOK c) (hst : StackOK c d) (hz : next ∉ zr)
    (k : ∃ c'', Reach H ({ c with rip := next, reg := (fun q => if q = r then UInt64.ofNat (rd c.mem (c.reg 4) 8) else if q = 4 then c.reg 4 + 8 else c.reg q) } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hld : ({ c with rip := next } : C).ld (c.reg 4) 8 = some (rd c.mem (c.reg 4) 8, ldE (c.reg 4) 8) :=
    ld_ok (fun i hi => hok _ (stack_bytes0 hst i hi).2.1)
  have hx : exec H next c (.pop r) = some ({ c with rip := next, reg := (fun q => if q = r then UInt64.ofNat (rd c.mem (c.reg 4) 8) else if q = 4 then c.reg 4 + 8 else c.reg q) }, ldE (c.reg 4) 8) := by
    simp only [exec, hld]; rfl
  refine reach_step hs hnext hin (fun i hi => (stack_bytes0 hst i hi).2.2.1) (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k⟩

/-- A load into a general register. -/
theorem reach_load {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {w : W} {r len : Nat} {a : Addr}
    (hs : step1 H c = exec H next c (.mov w (.reg r) (.mem a)) ∧ GDec c (.mov w (.reg r) (.mem a)) len)
    (hnext : next = c.rip + .ofNat len) (hin : Inside c) (hok : RamOK c) (hw : w ≠ .b)
    (hb : ∀ i < w.bits / 8, InRam (c.ea next a + .ofNat i).toNat ∧ ¬ Sec (c.ea next a + .ofNat i).toNat) (hz : next ∉ zr)
    (k : ∃ c'', Reach H ({ c with rip := next, reg := (fun q => if q = r then UInt64.ofNat (rd c.mem (c.ea next a) (w.bits / 8) % mask w) else c.reg q) } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hld : ({ c with rip := next } : C).ld (c.ea next a) (w.bits / 8) = some (rd c.mem (c.ea next a) (w.bits / 8), ldE (c.ea next a) (w.bits / 8)) :=
    ld_ok (fun i hi => hok _ (hb i hi).1)
  have hx : exec H next c (.mov w (.reg r) (.mem a)) = some ({ c with rip := next, reg := (fun q => if q = r then UInt64.ofNat (rd c.mem (c.ea next a) (w.bits / 8) % mask w) else c.reg q) }, ldE (c.ea next a) (w.bits / 8) ++ []) := by
    simp only [exec, C.get, C.put]
    rw [show C.ea { c with rip := next } next a = c.ea next a from rfl, hld]
    simp [hw, C.set]
  refine reach_step hs hnext hin (fun i hi => (hb i hi).2) (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k⟩

/-- A store of a general register, or of an immediate, of 32 bits. -/
theorem reach_st32 {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {len : Nat} {a : Addr} {s : Opd}
    (hs : step1 H c = exec H next c (.mov .d (.mem a) s) ∧ GDec c (.mov .d (.mem a) s) len)
    (hnext : next = c.rip + .ofNat len) (hin : Inside c) (hok : RamOK c) (hsrc : ∀ b, s ≠ .mem b)
    (hb : ∀ i < 4, InRam (c.ea next a + .ofNat i).toNat ∧ NotCode (c.ea next a + .ofNat i)) (hz : next ∉ zr) (hc : CodeOK c)
    (v : Nat) (hv : c.get next .d s = some (v, []))
    (k : CodeOK ({ c with mem := wr c.mem (c.ea next a) 4 v } : C) →
      ∃ c'', Reach H ({ c with rip := next, mem := wr c.mem (c.ea next a) 4 v } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hst : ({ c with rip := next } : C).st (c.ea next a) 4 v =
      some ({ ({ c with rip := next } : C) with mem := wr c.mem (c.ea next a) 4 v }, stE (c.ea next a) 4 v) :=
    st_ok (fun i hi => ⟨hok _ (hb i hi).1, (hb i hi).2⟩)
  have hv' : ({ c with rip := next } : C).get next .d s = some (v, []) := by
    cases s with
    | reg r => simpa [C.get] using hv
    | imm x => simpa [C.get] using hv
    | mem b => exact absurd rfl (hsrc b)
  have hx : exec H next c (.mov .d (.mem a) s) = some ({ c with rip := next, mem := wr c.mem (c.ea next a) 4 v }, [] ++ stE (c.ea next a) 4 v) := by
    simp only [exec]
    rw [hv']
    simp only [Option.bind_eq_bind, Option.bind_some, C.put]
    rw [show C.ea { c with rip := next } next a = c.ea next a from rfl]
    simp only [W.bits, Nat.reduceDiv]
    rw [hst]; rfl
  refine reach_step hs hnext hin (by cases s with
    | mem b => exact absurd rfl (hsrc b)
    | _ => trivial) (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k (code_wr_not hc _ 4 _ (fun i hi => (hb i hi).2))⟩

end Keyproof.Proof
