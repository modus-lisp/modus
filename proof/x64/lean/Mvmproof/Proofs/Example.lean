import Mvmproof.Proofs.Call

/-!
# A program that meets the assumptions

Two functions, the first calling the second with a word pushed on the stack across the call.
`exPlaced` and `exRuns` show that `function_returns` is about something; `ex_ok` is its result.

    0: push V0;  add V0 V0 V1;  call 1;  pop V1;  add VR VR V1;  ret
    1: add VR V0 V1;  ret
-/
namespace Mvmproof

def exProg : Prog where
  fn
    | 0 => some ⟨8, [.fr (.push 0), .op (.add 0 0 1), .call 1, .fr (.pop 1), .op (.add 16 16 1), .ret]⟩
    | 1 => some ⟨0, [.op (.add 16 0 1), .ret]⟩
    | _ => none
  ptr _ := none

/-- The second function's code starts at 0x40. -/
def exCode : List UInt8 :=
  let f0 := prologueT 8 ++ ePush 6 ++ emit (.add 0 0 1) ++ eCallTo 0x28 ++ ePop 7 ++ emit (.add 16 16 1) ++ retT
  f0 ++ List.replicate (0x40 - f0.length) 0x90 ++ prologueT 0 ++ emit (.add 16 0 1) ++ retT

def exEnt : Nat → Nat
  | 0 => 0x400000 | _ => 0x400040

def exAdr (f i : Nat) : Nat := 0x400000 + (match f with
  | 0 => [15, 16, 19, 24, 25, 28, 37] | 1 => [76, 82, 91] | _ => []).getD i 0

theorem exPlaced : Placed exProg false exCode 0x400000 exEnt exEnt exAdr where
  pad _ _ _ := .inl rfl
  pro f F h := by
    match f, h with
    | 0, h => cases h; exact ⟨by decide, by decide, by decide, exCode.drop 15, by decide⟩
    | 1, h => cases h; exact ⟨by decide, by decide, by decide, exCode.drop 76, by decide⟩
  ins f F pc i h hi := by
    match f, h with
    | 0, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 16, by decide⟩
      | 1, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 19, by decide⟩
      | 2, hi => cases hi; exact ⟨0x28, ⟨by decide, by decide⟩, by decide, by decide, by decide, exCode.drop 24, by decide⟩
      | 3, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 25, by decide⟩
      | 4, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 28, by decide⟩
      | 5, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 37, by decide⟩
    | 1, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 82, by decide⟩
      | 1, hi => cases hi; exact ⟨by decide, by decide, exCode.drop 91, by decide⟩
  low f i := by
    unfold exAdr
    have : ∀ l : List Nat, (∀ x ∈ l, x < 100) → l.getD i 0 < 100 := fun l h => by
      rw [List.getD_eq_getElem?_getD]
      cases e : l[i]? with
      | none => decide
      | some x => exact h x (List.mem_of_getElem? e)
    have := this (match f with | 0 => [15, 16, 19, 24, 25, 28, 37] | 1 => [76, 82, 91] | _ => [])
      (by split <;> decide)
    omega
  ptr w g h := by cases h

/-- V0 and V1 are the arguments; nothing else is known. -/
def exK : Nat → Bool := fun v => !(v == 0 || v == 1)

theorem canAdd {E : Env} {K : Nat → Bool} {s : S} {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b)
    (ka : K a = false) (kb : K b = false) : Can false E K s (.add d a b) :=
  ⟨⟨hd, ha, hb⟩, by simp [uses, ka, kb], nofun, nofun, nofun, nofun, nofun⟩

theorem exRuns (E : Env) (s : S) (up : List (Option UInt64)) : ∃ r Kr,
    Runs E exProg false 0 0 400 ⟨s.clobber, [], fun _ => none, up, none, 0, 0, [], fun _ => none⟩ exK (.ret r Kr []) ∧ Kr 16 = false ∧
      r.reg 16 = s.reg 0 + s.reg 1 + s.reg 1 + s.reg 0 ∧ r.mem = s.mem := by
  refine ⟨_, _, .fr rfl (Nat.le_of_ble_eq_true rfl) rfl (show (0 : Nat) < 20 by decide) (fun _ h => nomatch h) rfl <|
    .op rfl (Nat.le_of_ble_eq_true rfl) rfl rfl (canAdd (by decide) (by decide) (by decide) rfl rfl) rfl <|
    .call rfl (Nat.le_of_ble_eq_true rfl) rfl
      (.op rfl (Nat.le_of_ble_eq_true rfl) rfl rfl (canAdd (by decide) (by decide) (by decide) rfl rfl) rfl <| .ret rfl (Nat.le_of_ble_eq_true rfl) rfl rfl) <|
    .fr rfl (Nat.le_of_ble_eq_true rfl) rfl (show (1 : Nat) < 20 by decide) (fun _ h => nomatch h) rfl <|
    .op rfl (Nat.le_of_ble_eq_true rfl) rfl rfl (canAdd (by decide) (by decide) (by decide) rfl rfl) rfl <|
    .ret rfl (Nat.le_of_ble_eq_true rfl) rfl rfl, rfl, rfl, rfl⟩

/-- Called with `a` in RSI and `b` in RDI, 400 bytes of stack and no handler armed, the code returns
with `2a + 2b` in RAX, the kernel not asked for anything. -/
theorem ex_ok {E : Env} (hap : E.Apart) (hw : E.Hw) {s : S} {m : X} (hr : m.rip = 0x400000)
    (hE : Entry E 8 exK s [] m) (hz : (m.reg 4).toNat = E.lo + 400) (h0 : read64 m.mem (E.fs + hDepth) = 0) : ReachesK E.kern exCode 0x400000 (fun m' l =>
      l = [] ∧ m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      m'.reg 0 = m.reg 6 + m.reg 7 + m.reg 7 + m.reg 6) m [] := by
  obtain ⟨r, Kr, h, hk, hv, _⟩ := exRuns E s []
  refine (function_returns exPlaced hap hw nofun rfl h (.inl hr) hE nofun hz (L := [frameAt m.mem (E.fs + hArmed)])
    rfl (by decide) ⟨h0, fun i hi => absurd hi (by simp), fun f hf => by simp at hf; subst hf; rfl⟩ (l := []) trivial).mono
      fun m' l' ⟨hl, h1, h2, _, _, h5, _⟩ => ⟨List.eq_nil_of_length_eq_zero hl.length, h1, h2, ?_⟩
  rw [h5 16 0 rfl (by decide) hk, hv, ← hE.regs 0 (by decide) rfl, ← hE.regs 1 (by decide) rfl]; rfl

end Mvmproof
