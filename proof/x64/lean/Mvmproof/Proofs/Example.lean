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
  lab _ _ _ h := by cases h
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

/-! ## A switch away and back

    0: save-ctx V4;  cmp V4 0;  bne 4;  restore-ctx V1;  mov VR V4;  ret

The first way through, V4 is 0 and the function switches to the context V1 names; when something switches
back to the context it saved, V4 is 2 and it returns that. -/

def swProg : Prog where
  fn
    | 0 => some ⟨0, [.saveCtx 4, .op (.cmpImm 4 0), .br .bne 4, .restoreCtx 1, .op (.mov 16 4), .ret]⟩
    | _ => none
  ptr _ := none
  lab w := if w = 0x400034 then some (0, 0) else none

def swCode : List UInt8 :=
  prologueT 0 ++ ctxSaveT 4 ++ emit (.cmpImm 4 0) ++ brBytes .bne 32 ++ ctxLoadT 1 ++ emit (.mov 16 4) ++ retT

def swAdr (_ i : Nat) : Nat := 0x400000 + [12, 65, 69, 75, 107, 110, 119].getD i 0

set_option maxRecDepth 8000 in
theorem swPlaced : Placed swProg false swCode 0x400000 (fun _ => 0x400000) (fun _ => 0x400000) swAdr where
  pad _ _ _ := .inl rfl
  pro f F h := by
    match f, h with
    | 0, h => cases h; exact ⟨by decide, by decide, by decide, swCode.drop 12, by decide⟩
  ins f F pc i h hi := by
    match f, h with
    | 0, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, swCode.drop 65, by decide⟩
      | 1, hi => cases hi; exact ⟨by decide, by decide, swCode.drop 69, by decide⟩
      | 2, hi => cases hi; exact ⟨32, ⟨by decide, by decide⟩, by decide, by decide, by decide, swCode.drop 75, by decide⟩
      | 3, hi => cases hi; exact ⟨by decide, by decide, swCode.drop 107, by decide⟩
      | 4, hi => cases hi; exact ⟨by decide, by decide, swCode.drop 110, by decide⟩
      | 5, hi => cases hi; exact ⟨by decide, by decide, swCode.drop 119, by decide⟩
  low f i := by
    unfold swAdr
    have : ∀ l : List Nat, (∀ x ∈ l, x < 200) → l.getD i 0 < 200 := fun l h => by
      rw [List.getD_eq_getElem?_getD]
      cases e : l[i]? with
      | none => decide
      | some x => exact h x (List.mem_of_getElem? e)
    have := this [12, 65, 69, 75, 107, 110, 119] (by decide)
    omega
  ptr w g h := by cases h
  lab w f p h := by
    unfold swProg at h; dsimp only at h
    split at h
    · next e => cases h; exact ⟨_, 4, rfl, rfl, by rw [e]; decide⟩
    · cases h

/-- V1 and V4 are known. -/
def swK : Nat → Bool := fun v => !(v == 1 || v == 4)

/-- With 400 bytes of stack, V4 naming an area of the program's, and the outside switching back to
what `save-ctx` put there, the function returns 2. -/
theorem swRuns (E : Env) (s : S) (up : List (Option UInt64)) (hlo : E.lo + 400 < 2 ^ 64)
    (hO : ∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (s.reg 4 + o + i.toUInt64))
    (hl : ∀ i : Nat, i < 8 → E.O (schedLock + i.toUInt64)) (ha : E.aside (E.kern 0))
    (h0 : (E.kern 0).reg 0 = 0x400034) (h5 : (E.kern 0).reg 5 = UInt64.ofNat (E.lo + 392)) (h4 : (E.kern 0).reg 4 = UInt64.ofNat (E.lo + 296)) :
    ∃ r Kr w, Runs E swProg false 0 0 400 ⟨s.clobber, [], fun _ => none, up, none, 0, 0, [], fun _ => none⟩ swK (.ret r Kr w) ∧
      Kr 16 = false ∧ r.reg 16 = 2 := by
  have e2 : (UInt64.ofNat (E.lo + 392)).toNat = E.lo + 392 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have e6 : (UInt64.ofNat (E.lo + 296)).toNat = E.lo + 296 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have cn : ∀ (K : Nat → Bool) (s : S), K 4 = false → Can false E K s (.cmpImm 4 0) := fun K s h =>
    ⟨show okReg 4 by decide, by simp [uses, h], nofun, nofun, nofun, nofun, nofun⟩
  have cm : ∀ (K : Nat → Bool) (s : S), K 4 = false → Can false E K s (.mov 16 4) := fun K s h =>
    ⟨show okReg 16 ∧ okReg 4 by decide, by simp [uses, h], nofun, nofun, nofun, nofun, nofun⟩
  have fit : Fits 0 ([] : List (Option UInt64)).length 400 := Nat.le_of_ble_eq_true rfl
  refine ⟨_, _, _, .resume (p := 0) (q := 4) (len := 0) rfl fit
    (.saveCtx (ip := 0x400034) (bp := UInt64.ofNat (E.lo + 392)) (sp := UInt64.ofNat (E.lo + 296)) rfl fit rfl (by decide) rfl rfl hO rfl
      (by rw [e2]) (by rw [e2, e6]; rfl) <|
      .op rfl fit rfl rfl (cn _ _ rfl) rfl <| .brNext rfl fit rfl rfl trivial (by simp [uses]) rfl <|
      .restoreCtx rfl fit rfl (by decide) rfl hl ha)
    (Nat.le_refl _) rfl rfl (by decide) (show swProg.lab ((E.kern 0).reg 0) = _ by rw [h0]; rfl)
    (show ((E.kern 0).reg 5).toNat + 8 = _ by rw [h5, e2]) (Nat.le_refl _)
    (show ((E.kern 0).reg 4).toNat + frameBytes 0 + 8 * 0 = ((E.kern 0).reg 5).toNat by rw [h4, h5, e2, e6]; rfl)
    (.op rfl fit rfl rfl (cn _ _ rfl) rfl <| .brJump rfl fit rfl rfl trivial (by simp [uses]) rfl <|
      .op rfl fit rfl rfl (cm _ _ rfl) rfl <| .ret rfl fit rfl rfl) nofun, rfl, rfl⟩

/-- The bytes, run: called with 400 bytes of stack and no handler armed, V4 naming the area, the code
switches away once and returns 2. -/
theorem sw_ok {E : Env} (hap : E.Apart) (hw : E.Hw) {s : S} {m : X} (hr : m.rip = 0x400000)
    (hE : Entry E 0 swK s [] m) (hz : (m.reg 4).toNat = E.lo + 400) (h0 : read64 m.mem (E.fs + hDepth) = 0)
    (hO : ∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (s.reg 4 + o + i.toUInt64))
    (hl : ∀ i : Nat, i < 8 → E.O (schedLock + i.toUInt64)) (ha : E.aside (E.kern 0))
    (k0 : (E.kern 0).reg 0 = 0x400034) (k5 : (E.kern 0).reg 5 = UInt64.ofNat (E.lo + 392)) (k4 : (E.kern 0).reg 4 = UInt64.ofNat (E.lo + 296)) :
    ReachesK E.kern swCode 0x400000 (fun m' _ =>
      m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧ m'.reg 0 = 2) m [] := by
  have hlo : E.lo + 400 < 2 ^ 64 := by have := toNat_lt64 (m.reg 4); omega
  obtain ⟨r, Kr, w, h, hk, hv⟩ := swRuns E s [] hlo hO hl ha k0 k5 k4
  refine (function_returns swPlaced hap hw nofun rfl h (.inl hr) hE nofun hz (L := [frameAt m.mem (E.fs + hArmed)])
    rfl (by decide) ⟨h0, fun i hi => absurd hi (by simp), fun f hf => by simp at hf; subst hf; rfl⟩ (l := []) trivial).mono
      fun m' l' ⟨_, h1, h2, _, _, h5, _⟩ => ⟨h1, h2, ?_⟩
  rw [h5 16 0 rfl (by decide) hk, hv]

end Mvmproof
