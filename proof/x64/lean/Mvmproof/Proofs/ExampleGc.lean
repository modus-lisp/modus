import Mvmproof.Proofs.Example

/-!
# A collection in a callee

    0: push V4;  call 1;  pop V1;  add VR VR V1;  add VR VR V4;  ret
    1: gc-check;  mov VR V0;  ret

There is no room at the check.  The collection makes `ρ w` of each word `w` it scans; function 1 finds `ρ` of its argument, and function 0,
back from the call, `ρ` of the word it pushed and of V4, in RBX all the while.  `gc_ok`: what the bytes do.  `gcAns_swept`: such an answer exists.
-/
namespace Mvmproof
/-- Where the check's call goes. -/
local instance : Gca := ⟨0x40015A, false⟩
local instance : Hosted := ⟨rfl⟩

def gcProg : Prog where
  fn
    | 0 => some ⟨0, [.fr (.push 4), .call 1, .fr (.pop 1), .op (.add 16 16 1), .op (.add 16 16 4), .ret]⟩
    | 1 => some ⟨0, [.op .gcCheck, .op (.mov 16 0), .ret]⟩
    | _ => none
  ptr _ := none

/-- The second function's code starts at 0x40; the collector is said to be 0x100 bytes on from the call of it. -/
def gcCode : List UInt8 :=
  let f0 := prologueT 0 ++ ePush 3 ++ eCallTo 0x2E ++ ePop 7 ++ emit (.add 16 16 1) ++ emit (.add 16 16 4) ++ retT
  f0 ++ List.replicate (0x40 - f0.length) 0x90 ++ prologueT 0 ++ gcCheckT (eCallTo 0x100) ++ emit (.mov 16 0) ++ retT

def gcEnt : Nat → Nat
  | 0 => 0x400000 | _ => 0x400040

def gcAdr (f i : Nat) : Nat := 0x400000 + (match f with
  | 0 => [12, 13, 18, 19, 22, 25, 34] | 1 => [76, 90, 93, 102] | _ => []).getD i 0

theorem gcAdr_lt (f i : Nat) : gcAdr f i < 0x400000 + 200 := by
  unfold gcAdr
  have : ∀ l : List Nat, (∀ x ∈ l, x < 200) → l.getD i 0 < 200 := fun l h => by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[i]? with
    | none => decide
    | some x => exact h x (List.mem_of_getElem? e)
  have := this (match f with | 0 => [12, 13, 18, 19, 22, 25, 34] | 1 => [76, 90, 93, 102] | _ => [])
    (by split <;> decide)
  omega

theorem gcPlaced : Placed gcProg false gcCode 0x400000 gcEnt gcEnt gcAdr where
  pad _ _ _ := .inl rfl
  lab _ _ _ h := by cases h
  pro f F h := by
    match f, h with
    | 0, h => cases h; exact ⟨by decide, .inl ⟨by decide, by decide, gcCode.drop 12, by decide⟩⟩
    | 1, h => cases h; exact ⟨by decide, .inl ⟨by decide, by decide, gcCode.drop 76, by decide⟩⟩
  ins f F pc i h hi := by
    match f, h with
    | 0, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 13, by decide⟩
      | 1, hi => cases hi; exact ⟨0x2E, ⟨by decide, by decide⟩, by decide, by decide, by decide, gcCode.drop 18, by decide⟩
      | 2, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 19, by decide⟩
      | 3, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 22, by decide⟩
      | 4, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 25, by decide⟩
      | 5, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 34, by decide⟩
    | 1, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨(eCallTo 0x100).drop 1, ⟨by decide, _, fun _ => rfl, by decide⟩, by decide, by decide, gcCode.drop 90, by decide⟩
      | 1, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 93, by decide⟩
      | 2, hi => cases hi; exact ⟨by decide, by decide, gcCode.drop 102, by decide⟩
  low f i := by have := gcAdr_lt f i; omega
  ptr w g h := by cases h
  sig f F p h hi := by
    have hm := List.mem_of_getElem? hi
    rcases f with _ | _ | f <;> first | (cases h; done) | (cases h; simp at hm)

/-- V0, V4, VA and VL are known. -/
def gcK : Nat → Bool := fun v => !(v == 0 || v == 4 || v == 17 || v == 18)

/-- Function 1, called with one word pushed.  No room (VA not below VL), and after the collection there is. -/
theorem gcRuns1 (E : Env) {A : Act} {K : Nat → Bool} (h0 : A.w = []) (hs : A.stack = []) (hh : A.hd = A.hd0) (k0 : K 0 = false) (k7 : K 17 = false) (k8 : K 18 = false)
    (full : slt (A.s.reg 17) (A.s.reg 18) = false) {z : Nat} (hz : 200 ≤ z) (sw : E.Swept z (E.kern 0)) (room : slt ((E.kern 0).reg 12) ((E.kern 0).reg 14) = true) :
    ∃ r Kr rg M b, Runs E gcProg false 1 0 z A K (.moved (E.kern 0).mv (.ret r Kr A.sb [.gc rg M b])) ∧
      Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (E.kern 0).mv (A.s.reg 0) ∧ r.reg 17 = (E.kern 0).reg 12 := by
  obtain ⟨s, st, sl, up, cv, hd, hd0, w, fp, sb⟩ := A
  dsimp only at h0 hs hh full; subst h0 hs hh
  have ft : Fits 0 ([] : List (Option UInt64)).length z := by show 96 + 8 * 0 + 8 + 8 * 0 + 40 ≤ z; omega
  have g1 : step s .gcCheck = .gc s.clobber := by show check _ _ = _; unfold check; rw [full]; rfl
  have g2 : ∀ s : S, slt (s.reg 17) (s.reg 18) = true → step s .gcCheck = .next s.clobber := fun s h => by
    show check _ _ = _; unfold check; rw [if_pos h]
  have cm : ∀ (K : Nat → Bool) (s : S), K 0 = false → Can false E K s (.mov 16 0) := fun K s h =>
    ⟨show okReg 16 ∧ okReg 0 by decide, by simp [uses, h], nofun, nofun, nofun, nofun⟩
  have u : ∀ v ∈ uses .gcCheck, K v = false := by simp [uses, k7, k8]
  have run := Runs.gcGo (E := E) (P := gcProg) (gc := false) (f := 1) (pc := 0) (z := z) (K := K) (o := .gcCheck)
    (A := ⟨s, [], sl, up, cv, hd, hd, [], fp, sb⟩) rfl ft rfl trivial u g1 sw (g2 _ room)
    (.op (o := .mov 16 0) rfl ft rfl rfl (cm _ _ (by simp [kAfter, kdef, defs, kO, k0])) nofun rfl <| .ret rfl ft rfl rfl)
  refine ⟨_, _, _, _, _, run, ?_, ?_, rfl, rfl⟩
  · simp [kAfter, kdef, defs, kO, clob, spilled]
  · simp [kAfter, kdef, defs, kO, clob, k7, spilled]

/-- Function 0 after the call. -/
theorem gcRuns2 (E : Env) {A : Act} {K : Nat → Bool} {w : UInt64} (hs : A.stack = [some w]) (hh : A.hd = A.hd0) (k4 : K 4 = false) (k6 : K 16 = false) :
    ∃ r Kr, Runs E gcProg false 0 2 400 A K (.ret r Kr A.sb A.w) ∧ Kr 16 = false ∧ Kr 17 = K 17 ∧ r.reg 16 = A.s.reg 16 + w + A.s.reg 4 ∧ r.reg 17 = A.s.reg 17 := by
  obtain ⟨s, st, sl, up, cv, hd, hd0, lg, fp, sb⟩ := A
  dsimp only at hs hh; subst hs hh
  have ft0 : Fits 0 ([] : List (Option UInt64)).length 400 := Nat.le_of_ble_eq_true rfl
  have ft1 : ∀ w, Fits 0 ([w] : List (Option UInt64)).length 400 := fun _ => Nat.le_of_ble_eq_true rfl
  have run := Runs.fr (E := E) (P := gcProg) (gc := false) (f := 0) (pc := 2) (z := 400) (K := K) (o := .pop 1)
    (A := ⟨s, [some w], sl, up, cv, hd, hd, lg, fp, sb⟩) rfl (ft1 _) rfl (show (1 : Nat) < 20 by decide) (fun _ h => nomatch h) rfl <|
    .op (o := .add 16 16 1) rfl ft0 rfl rfl (canAdd (by decide) (by decide) (by decide) (by simp [kF, k6, spilled]) (by simp [kF, spilled])) nofun rfl <|
    .op (o := .add 16 16 4) rfl ft0 rfl rfl (canAdd (by decide) (by decide) (by decide) (by simp [kF, k6, kAfter, kdef, defs, kO, clob, spilled]) (by simp [kF, k4, kAfter, kdef, defs, kO, clob, spilled])) nofun rfl <|
    .ret rfl ft0 rfl rfl
  refine ⟨_, _, run, ?_, ?_, rfl, rfl⟩
  · simp [kF, k6, kAfter, kdef, defs, kO, clob, spilled]
  · simp [kF, kAfter, kdef, defs, kO, clob, spilled]

/-- Function 0, called. -/
theorem gcRuns (E : Env) (s : S) (up : List (Option UInt64)) (b : Bases) (full : slt (s.reg 17) (s.reg 18) = false)
    (sw : E.Swept 400 (E.kern 0)) (room : slt ((E.kern 0).reg 12) ((E.kern 0).reg 14) = true) : ∃ r Kr rg M b',
    Runs E gcProg false 0 0 400 ⟨s.clobber, [], fun _ => none, up, none, 0, 0, [], fun _ => none, b⟩ gcK (.moved (E.kern 0).mv (.ret r Kr b [.gc rg M b'])) ∧
      Kr 16 = false ∧ Kr 17 = false ∧ r.reg 16 = (E.kern 0).mv (s.reg 0) + (E.kern 0).mv (s.reg 4) + (E.kern 0).mv (s.reg 4) ∧ r.reg 17 = (E.kern 0).reg 12 := by
  have ft0 : Fits 0 ([] : List (Option UInt64)).length 400 := Nat.le_of_ble_eq_true rfl
  have ft1 : ∀ w, Fits 0 ([w] : List (Option UInt64)).length 400 := fun _ => Nat.le_of_ble_eq_true rfl
  have sw' : E.Swept 280 (E.kern 0) := ⟨sw.top, ⟨sw.al.1, by have := sw.al.2; omega⟩, sw.own, sw.oth⟩
  let A1 : Act := ⟨s.clobber, [some (s.reg 4)], fun _ => none, up, none, 0, 0, [], fun _ => none, b⟩
  let K1 := kF gcK ⟨s.clobber, [], fun _ => none, up, none, 0, 0, [], fun _ => none, b⟩ (.push 4)
  obtain ⟨r, Kr, rg, M, b', h, h1, h2, h3, h4⟩ := gcRuns1 E (A := A1.sub _) (K := fun v => K1 v || spilled v) rfl rfl rfl rfl rfl rfl full (by decide) sw' room
  obtain ⟨r2, Kr2, g, g1, g2, g3, g4⟩ := gcRuns2 E (A := (A1.mv (E.kern 0).mv).back r b [.gc rg M b']) (K := kBack K1 Kr) (w := (E.kern 0).mv (s.reg 4)) rfl rfl rfl h1
  refine ⟨r2, Kr2, rg, M, b', .fr (o := .push 4) rfl ft0 rfl (show (4 : Nat) < 20 by decide) (fun v h => ?_) rfl <| .callG (A := A1) (K := K1) rfl (ft1 _) rfl h g, g1, g2.trans h2, ?_, g4.trans h4⟩
  · cases h
  · rw [g3]; show r.reg 16 + _ + _ = _; rw [h3]; rfl

/-- The bytes, run: `a` in RSI and `b` in RBX, no room below R14; the code returns with `ρ a + ρ b + ρ b` in RAX, `ρ b` in RBX and R12 the new
allocation pointer, to `ρ` of the return address. -/
theorem gc_ok {E : Env} (hap : E.Apart) (hw : E.Hw) (hmv : ∀ i f pc, (E.kern i).mv (.ofNat (gcAdr f pc)) = .ofNat (gcAdr f pc)) (hkr : ∀ i w, E.ra w → (E.kern i).mv w = w)
    {s : S} {b : Bases} {m : X} (hr : m.rip = 0x400000) (hE : Entry E 0 gcK s [] b m) (hz : (m.reg 4).toNat = E.lo + 400)
    (h0 : read64 m.mem (E.fs + hDepth) = 0) (tw : E.Tws (m.reg 4).toNat m.mem) (full : slt (m.reg 12) (m.reg 14) = false)
    (sw : E.Swept 400 (E.kern 0)) (room : slt ((E.kern 0).reg 12) ((E.kern 0).reg 14) = true) :
    ReachesK E.kern gcCode 0x400000 (fun m' _ =>
      m'.rip = ((E.kern 0).mv (read64 m.mem (m.reg 4))).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      m'.reg 0 = (E.kern 0).mv (m.reg 6) + (E.kern 0).mv (m.reg 3) + (E.kern 0).mv (m.reg 3) ∧
      m'.reg 3 = (E.kern 0).mv (m.reg 3) ∧ m'.reg 12 = (E.kern 0).reg 12) m [] := by
  have r17 : m.reg 12 = s.reg 17 := hE.regs 17 (by decide) rfl
  have r18 : m.reg 14 = s.reg 18 := hE.regs 18 (by decide) rfl
  have r0 : m.reg 6 = s.reg 0 := hE.regs 0 (by decide) rfl
  have r4 : m.reg 3 = s.reg 4 := hE.regs 4 (by decide) rfl
  have top := hE.top; have big := hE.big
  obtain ⟨r, Kr, rg, M, b', h, k16, k17, e16, e17⟩ := gcRuns E s [] b (by rw [← r17, ← r18]; exact full) sw room
  refine (function_returns gcPlaced hap hw nofun hmv hkr rfl h (.inl hr) hE nofun hz (L := [frameAt m.mem (E.fs + hArmed)])
    rfl (by decide) ⟨h0, fun i hi => absurd hi (by simp), fun f hf => by simp at hf; subst hf; rfl, bare_no⟩ tw (l := []) trivial).mono
      fun m' l' ⟨_, al, h1, h2, _, h4, h5, _⟩ => ⟨h1.trans ?_, h2, ?_, h4, ?_⟩
  · exact congrArg UInt64.toNat (mvMem_read (a := m.reg 4) al (Nat.le_refl _) (by simp only [List.length_nil] at top; omega) big)
  · rw [h5 16 0 rfl (by decide) k16, e16, r0, r4]
  · rw [h5 17 12 rfl (by decide) k17, e17]

/-- A collection that moved the object at 0x40000009 to 0x50000009, and made room. -/
def gcAns : Ans :=
  { ret := 0, reg := fun p => if p = 12 then 0x10000 else 0x20000, mv := fun w => if w = 0x40000009 then 0x50000009 else w, top := 0x70001000 }

def gcE : Env := { lo := 0x70000000, hi := 0x70001000, T := fun x => hByte (x - 0x100000000).toNat, fs := 0x100000000, kern := fun _ => gcAns }

/-- What `gc_ok` asks of the outside can be had. -/
theorem gcAns_swept : gcE.Apart ∧ gcE.Hw ∧ (∀ i f pc, (gcE.kern i).mv (.ofNat (gcAdr f pc)) = .ofNat (gcAdr f pc)) ∧ (∀ i w, gcE.ra w → (gcE.kern i).mv w = w) ∧ (∀ b M, gcE.Tws b M) ∧
    gcE.Swept 400 (gcE.kern 0) ∧ slt ((gcE.kern 0).reg 12) ((gcE.kern 0).reg 14) = true ∧ (gcE.kern 0).mv 0x40000009 = 0x50000009 := by
  have fsN : ∀ o, hByte o → (0x100000000 + UInt64.ofNat o : UInt64).toNat = 0x100000000 + o ∧ (0x100000000 + UInt64.ofNat o - 0x100000000 : UInt64).toNat = o := fun o h => by
    rw [hByte_h] at h
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow]; omega
  refine ⟨fun x h => .inr ?_, ⟨bare_no, fun o ho => ?_⟩, fun i f pc => ?_, nofun, fun _ _ => ⟨nofun, nofun⟩, ⟨rfl, ⟨by decide, by decide⟩, fun w h1 h2 => ?_, fun x h => absurd rfl h⟩, by decide, by decide⟩
  · have h : hByte (x - 0x100000000).toNat := h
    have e : (x - 0x100000000 : UInt64).toNat = _ := UInt64.toNat_sub x _
    show 0x70001000 ≤ x.toNat
    rw [hByte_h] at h; simp only [UInt64.reduceToNat, Nat.reducePow] at e; omega
  · obtain ⟨h1, h2⟩ := fsN o ho
    have e : hByte (0x100000000 + UInt64.ofNat o - 0x100000000 : UInt64).toNat := by rw [h2]; exact ho
    exact ⟨show hByte _ from e, e, .inr (by show 0x70001000 ≤ (0x100000000 + UInt64.ofNat o : UInt64).toNat; rw [h1]; omega)⟩
  · refine if_neg fun h => ?_
    have := congrArg UInt64.toNat h
    have lt := gcAdr_lt f pc
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    simp only [UInt64.reduceToNat] at this; omega
  · refine if_neg fun h => ?_
    rw [h] at h1; exact absurd h1 (by decide)

end Mvmproof
