import Mvmproof.Proofs.Weave

/-!
# Two stacks that switch to each other

    0: save-ctx V4;  cmp V4 0;  bne 4;  restore-ctx V1;  mov VR V4;  ret
    1: restore-ctx V4

Function 0 starts on one stack with V4 naming the area `aA` and V1 the area `aB`.  In `aB` is a context
nobody saved: function 1 on the other stack, its V4 `aA`.  The first switch begins it, and it switches straight
back.  `pair_ok`: every run of the machine from there returns from function 0 with 2 in VR.  Nothing is asked of
the outside (compare `sw_ok`) but that a collector, if there is one, does what `Lay.Coll` says.
-/
namespace Mvmproof
variable [Gca] [Hosted]

def aA : UInt64 := 0x60000000
def aB : UInt64 := 0x60000040

def pairProg : Prog where
  fn
    | 0 => some ⟨0, [.saveCtx 4, .op (.cmpImm 4 0), .br .bne 4, .restoreCtx 1, .op (.mov 16 4), .ret]⟩
    | 1 => some ⟨0, [.restoreCtx 4]⟩
    | _ => none
  ptr _ := none
  lab w := if w = 0x400034 then some (0, 0) else none

def pairCode : List UInt8 :=
  let f0 := prologueT 0 ++ ctxSaveT 4 ++ emit (.cmpImm 4 0) ++ brBytes .bne 32 ++ ctxLoadT 1 ++ emit (.mov 16 4) ++ retT
  f0 ++ List.replicate (0x80 - f0.length) 0x90 ++ prologueT 0 ++ ctxLoadT 4

def pairEnt : Nat → Nat
  | 0 => 0x400000 | _ => 0x400080

def pairAdr (f i : Nat) : Nat := 0x400000 + (match f with
  | 0 => [12, 65, 69, 75, 107, 110, 119] | 1 => [140, 172] | _ => []).getD i 0

theorem pairAdr_lt (f i : Nat) : pairAdr f i < 0x400000 + 200 := by
  unfold pairAdr
  have : ∀ l : List Nat, (∀ x ∈ l, x < 200) → l.getD i 0 < 200 := fun l h => by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[i]? with
    | none => decide
    | some x => exact h x (List.mem_of_getElem? e)
  have := this (match f with | 0 => [12, 65, 69, 75, 107, 110, 119] | 1 => [140, 172] | _ => []) (by split <;> decide)
  omega

set_option maxRecDepth 8000 in
theorem pairPlaced : Placed pairProg false pairCode 0x400000 pairEnt pairEnt pairAdr where
  pad _ _ _ := .inl rfl
  pro f F h := by
    match f, h with
    | 0, h => cases h; exact ⟨by decide, .inl ⟨by decide, by decide, pairCode.drop 12, by decide⟩⟩
    | 1, h => cases h; exact ⟨by decide, .inl ⟨by decide, by decide, pairCode.drop 140, by decide⟩⟩
  ins f F pc i h hi := by
    match f, h with
    | 0, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, pairCode.drop 65, by decide⟩
      | 1, hi => cases hi; exact ⟨by decide, by decide, pairCode.drop 69, by decide⟩
      | 2, hi => cases hi; exact ⟨32, ⟨by decide, by decide⟩, by decide, by decide, by decide, pairCode.drop 75, by decide⟩
      | 3, hi => cases hi; exact ⟨by decide, by decide, pairCode.drop 107, by decide⟩
      | 4, hi => cases hi; exact ⟨by decide, by decide, pairCode.drop 110, by decide⟩
      | 5, hi => cases hi; exact ⟨by decide, by decide, pairCode.drop 119, by decide⟩
    | 1, h =>
      cases h
      match pc, hi with
      | 0, hi => cases hi; exact ⟨by decide, by decide, pairCode.drop 172, by decide⟩
  low f i := by have := pairAdr_lt f i; omega
  ptr w g h := by cases h
  sig f F p h hi := by
    have hm := List.mem_of_getElem? hi
    rcases f with _ | _ | f <;> first | (cases h; done) | (cases h; simp at hm)
  lab w f p h := by
    unfold pairProg at h; dsimp only at h
    split at h
    · next e => cases h; exact ⟨_, 4, rfl, rfl, by rw [e]; decide⟩
    · cases h

/-- The first stack is `false`'s, FS 0 there; the other's window is 0x20000 on.  Code is below 0x10000000. -/
def pairY : Lay Bool where
  lo | false => 0x70000000 | true => 0x71000000
  hi | false => 0x70000200 | true => 0x71000200
  fs | false => 0 | true => 0x20000
  tab _ := False
  ra w := w.toNat < 0x10000000

theorem pairOk : pairY.Ok where
  stk {j k x} h := by
    cases j <;> cases k <;> first | exact absurd rfl h | (unfold Lay.stk pairY; dsimp only; omega)
  win {j k x} h := by
    cases j <;> cases k <;> first | exact absurd rfl h | (unfold Lay.win pairY; simp only [hByte_h, UInt64.toNat_sub, UInt64.reduceToNat]; have := toNat_lt64 x; omega)
  sw {j k x} := by
    cases j <;> cases k <;> (unfold Lay.stk Lay.win pairY; simp only [hByte_h, UInt64.toNat_sub, UInt64.reduceToNat]; have := toNat_lt64 x; omega)
  ts h := h.elim
  al j := by cases j <;> decide
  par _ := rfl
  pal {j _ _} h := by cases h; cases j <;> decide

/-- The two areas, and the lock. -/
theorem pairO {x : UInt64} (h : (0x60000000 ≤ x.toNat ∧ x.toNat < 0x60000080) ∨ (0x10000FC0 ≤ x.toNat ∧ x.toNat < 0x10000FC8)) : pairY.O x := by
  rintro (h' | ⟨j, h' | h'⟩)
  · exact h'
  · cases j <;> (unfold Lay.stk pairY at h'; dsimp only at h'; omega)
  · cases j <;> (unfold Lay.win pairY at h'; simp only [hByte_h, UInt64.toNat_sub, UInt64.reduceToNat] at h'; have := toNat_lt64 x; omega)

theorem pairO8 {a : UInt64} (h : (0x60000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x60000080) ∨ a.toNat = 0x10000FC0) (i : Nat) (hi : i < 8) :
    pairY.O (a + i.toUInt64) := pairO (by
  have : (a + i.toUInt64).toNat = a.toNat + i := by
    rw [UInt64.toNat_add, show i.toUInt64.toNat = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega)

theorem pairA {a : UInt64} (h : a = aA ∨ a = aB) : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → pairY.O (a + o + i.toUInt64) := by
  intro o ho i hi
  refine pairO8 (.inl ?_) i hi
  rcases h with rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl | rfl <;> decide)

theorem rdO {M M' : Nat → UInt8} (h : ∀ x, pairY.O x → M x.toNat = M' x.toNat) {a : UInt64} (ha : 0x60000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x60000080) :
    read64 M a = read64 M' a := rd_congr (by omega) fun x h1 h2 => by
  have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have := h (UInt64.ofNat x) (pairO (by rw [e]; omega)); rwa [e] at this

def pairD : Bool → Strand
  | false => ⟨0, 400, 0, [⟨0, 0, 0⟩]⟩
  | true => ⟨1, 400, 0, [⟨0, 0, 0⟩]⟩

/-- Where it starts. -/
structure PairStart (m : X) : Prop where
  rip : m.rip = 0x400000
  rsp : m.reg 4 = 0x70000190
  v4 : m.reg 3 = aA
  v1 : m.reg 7 = aB
  sp : read64 m.mem aB = 0x71000190
  bx : read64 m.mem (aB + 0x18) = aA
  ip : read64 m.mem (aB + 0x28) = 0x400080
  ret : (read64 m.mem (m.reg 4)).toNat < 0x10000000
  win : ∀ j, Win (pairY.fs j) [⟨0, 0, 0⟩] m.mem

/-- There is such a machine. -/
theorem pairStart : ∃ m, PairStart m := by
  let M := write64 (write64 (write64 (fun _ => 0) aB 0x71000190) (aB + 0x18) aA) (aB + 0x28) 0x400080
  have z : ∀ a : UInt64, a.toNat + 8 ≤ 0x60000000 → read64 M a = 0 := fun a ha => by
    have q1 : aB.toNat = 0x60000040 := rfl
    have q2 : (aB + 0x18).toNat = 0x60000058 := rfl
    have q3 : (aB + 0x28).toNat = 0x60000068 := rfl
    show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega)]
    rfl
  refine ⟨{ rip := 0x400000, reg := fun | 4 => 0x70000190 | 3 => aA | 7 => aB | _ => 0, zf := false, sf := false, cf := false, of := false, mem := M }, ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun j => ?_⟩⟩
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by decide) (by decide) (by decide), rd_other _ _ (by decide) (by decide) (by decide), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by decide) (by decide) (by decide), read64_write64]
  · exact read64_write64 ..
  · show (read64 M 0x70000190).toNat < _
    have q1 : aB.toNat = 0x60000040 := rfl
    have q2 : (aB + 0x18).toNat = 0x60000058 := rfl
    have q3 : (aB + 0x28).toNat = 0x60000068 := rfl
    show (read64 (write64 _ _ _) _).toNat < _
    rw [rd_other _ _ (by decide) (by decide) (by decide), rd_other _ _ (by decide) (by decide) (by decide), rd_other _ _ (by decide) (by decide) (by decide)]
    decide
  · refine ⟨?_, fun i hi => absurd hi (by simp), fun f hf => ?_, bare_no⟩
    · cases j <;> exact z _ (by decide)
    · simp at hf; subst hf
      unfold frameAt
      cases j <;> (rw [z _ (by decide), z _ (by decide), z _ (by decide)])

/-- The answer hands function 0 back what its `save-ctx` saved. -/
def Back (a : Ans) : Prop := a.reg 0 = 0x400034 ∧ a.reg 5 = 0x70000188 ∧ a.reg 4 = 0x70000128

/-- Function 0's switch: to what is in `aB`, its own context in `aA`. -/
def Ev0 (e : Ev) : Prop := ∃ a r M b, e = .away a r M b ∧ r 4 = some 0x71000190 ∧ r 0 = some 0x400080 ∧ r 3 = some aA ∧
  read64 M aA = 0x70000128 ∧ read64 M (aA + 0x28) = 0x400034 ∧ read64 M (aA + 0x38) = 0x70000188

/-- Function 1's: to what is in `aA`. -/
def Ev1 (e : Ev) : Prop := ∃ a r M b, e = .away a r M b ∧ r 4 = some 0x70000128 ∧ r 0 = some 0x400034 ∧ r 5 = some 0x70000188

def Good0 (κ : Nat → Ans) (s : Stt) (e : Ends) : Prop :=
  Runs (pairY.env false κ) pairProg false 0 0 400 (s.act 0) spilled e ∧ (∃ v, e.log = [v] ∧ Ev0 v) ∧
    ((∃ r Kr b w, e = .moved (κ 0).mv (.ret r Kr b w) ∧ Kr 16 = false ∧ r.reg 16 = 2) ∨ (∃ w, e = .off w) ∧ ¬ Back (κ 0))

def Good1 (κ : Nat → Ans) (s : Stt) (e : Ends) : Prop :=
  Runs (pairY.env true κ) pairProg false 1 0 400 (s.act 0) spilled e ∧ (∃ v, e.log = [v] ∧ Ev1 v)

theorem lockO {j : Bool} {κ : Nat → Ans} (i : Nat) (hi : i < 8) : (pairY.env j κ).O (schedLock + i.toUInt64) :=
  Lay.env_O.mpr (pairO8 (.inr rfl) i hi)

theorem good0 {m : X} (hm : PairStart m) {κ : Nat → Ans} (hκ : ∀ k, pairY.Good false (κ k)) : ∃ e, Good0 κ m.stt e := by
  have fit : Fits 0 ([] : List (Option UInt64)).length 400 := Nat.le_of_ble_eq_true rfl
  have cn : ∀ (E : Env) (K : Nat → Bool) (s : S), K 4 = false → Can false E K s (.cmpImm 4 0) := fun E K s h =>
    ⟨show okReg 4 by decide, by simp [uses, h], nofun, nofun, nofun, nofun⟩
  have cm : ∀ (E : Env) (K : Nat → Bool) (s : S), K 4 = false → Can false E K s (.mov 16 4) := fun E K s h =>
    ⟨show okReg 16 ∧ okReg 4 by decide, by simp [uses, h], nofun, nofun, nofun, nofun⟩
  have h4 : (m.stt.act 0).s.reg 4 = aA := hm.v4
  have h1 : (m.stt.act 0).s.reg 1 = aB := hm.v1
  have o4 : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → (pairY.env false κ).O ((m.stt.act 0).s.reg 4 + o + i.toUInt64) :=
    fun o ho i hi => Lay.env_O.mpr (by rw [h4]; exact pairA (.inl rfl) o ho i hi)
  have o1 : ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → (pairY.env false κ).O ((m.stt.act 0).s.reg 1 + o + i.toUInt64) :=
    fun o ho i hi => Lay.env_O.mpr (by rw [h1]; exact pairA (.inr rfl) o ho i hi)
  -- the memory at the switch, and what is read of it
  have key : ∀ (r : Nat → Option UInt64) (M : Nat → UInt8) (a : UInt64) (b : Bases) (x : UInt64),
      M = ctxWords m.mem ((m.stt.act 0).s.reg 4) 0x70000128 x 0x70000188 0x400034 →
      r 4 = some (read64 M ((m.stt.act 0).s.reg 1)) → r 0 = some (read64 M ((m.stt.act 0).s.reg 1 + 0x28)) →
      r 3 = some (read64 M ((m.stt.act 0).s.reg 1 + 0x18)) → Ev0 (.away a r (write64 M schedLock 0) b) := by
    intro r M a b x hM r4 r0 r3
    rw [h4] at hM; rw [h1] at r4 r0 r3
    have w : ∀ (c : UInt64), (0x60000040 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x60000080) → read64 M c = read64 m.mem c := fun c hc => by
      have q1 : aA.toNat = 0x60000000 := rfl
      have q2 : (aA + 0x18).toNat = 0x60000018 := rfl
      have q3 : (aA + 0x38).toNat = 0x60000038 := rfl
      have q4 : (aA + 0x28).toNat = 0x60000028 := rfl
      rw [hM, ctxWords, rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega),
        rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega)]
    refine ⟨a, r, _, b, rfl, by rw [r4, w _ (by decide), hm.sp], by rw [r0, w _ (by decide), hm.ip], by rw [r3, w _ (by decide), hm.bx], ?_, ?_, ?_⟩
    · rw [rd_other _ _ (by decide) (by decide) (by decide), hM, ctxWords, rd_other _ _ (by decide) (by decide) (by decide),
        rd_other _ _ (by decide) (by decide) (by decide), rd_other _ _ (by decide) (by decide) (by decide), read64_write64]
    · rw [rd_other _ _ (by decide) (by decide) (by decide), hM, ctxWords, read64_write64]
    · rw [rd_other _ _ (by decide) (by decide) (by decide), hM, ctxWords, rd_other _ _ (by decide) (by decide) (by decide), read64_write64]
  by_cases hb : Back (κ 0)
  · obtain ⟨b0, b5, b4⟩ := hb
    have run := Runs.resume (E := pairY.env false κ) (P := pairProg) (gc := false) (f := 0) (pc := 0) (z := 400) (K := spilled) (A := m.stt.act 0) (p := 0) (q := 4) (len := 0) rfl fit
      (.saveCtx (ip := 0x400034) (bp := 0x70000188) (sp := 0x70000128) rfl fit rfl (by decide) rfl rfl o4 rfl rfl rfl <|
        .op rfl fit rfl rfl (cn _ _ _ rfl) nofun rfl <| .brNext rfl fit rfl rfl trivial (by simp [uses]) rfl <|
        .restoreCtx rfl fit rfl (by decide) rfl o1 lockO ((hκ 0).held (by rw [b4]; decide) (by decide)))
      (Nat.le_refl _) rfl rfl (by decide) (show pairProg.lab ((κ 0).reg 0) = _ by rw [b0]; rfl)
      (show ((κ 0).reg 5).toNat + 8 = _ by rw [b5]; rfl) (Nat.le_refl _)
      (show ((κ 0).reg 4).toNat + frameBytes 0 + 8 * 0 = ((κ 0).reg 5).toNat by rw [b4, b5]; rfl)
      (.op rfl fit rfl rfl (cn _ _ _ rfl) nofun rfl <| .brJump rfl fit rfl rfl trivial (by simp [uses]) rfl <|
        .op rfl fit rfl rfl (cm _ _ _ rfl) nofun rfl <| .ret rfl fit rfl rfl) nofun
    refine ⟨_, run, ⟨_, rfl, ?_⟩, .inl ⟨_, _, _, _, rfl, rfl, rfl⟩⟩
    exact key _ _ _ _ _ rfl rfl rfl rfl
  · refine ⟨_, .saveCtx (ip := 0x400034) (bp := 0x70000188) (sp := 0x70000128) rfl fit rfl (by decide) rfl rfl o4 rfl rfl rfl <|
        .op rfl fit rfl rfl (cn _ _ _ rfl) nofun rfl <| .brNext rfl fit rfl rfl trivial (by simp [uses]) rfl <|
        .restoreOff rfl fit rfl (by decide) rfl o1 lockO, ⟨_, rfl, ?_⟩, .inr ⟨⟨_, rfl⟩, hb⟩⟩
    exact key _ _ _ _ _ rfl rfl rfl rfl

/-- What function 1 finds. -/
structure In1 (s : Stt) : Prop where
  v4 : s.reg 3 = aA
  sp : read64 s.mem aA = 0x70000128
  ip : read64 s.mem (aA + 0x28) = 0x400034
  bp : read64 s.mem (aA + 0x38) = 0x70000188

theorem good1 {s : Stt} (hs : In1 s) {κ : Nat → Ans} : ∃ e, Good1 κ s e := by
  have h4 : (s.act 0).s.reg 4 = aA := hs.v4
  refine ⟨_, .restoreOff rfl (Nat.le_of_ble_eq_true rfl) rfl (by decide) rfl
    (fun o ho i hi => Lay.env_O.mpr (by rw [h4]; exact pairA (.inl rfl) o ho i hi)) lockO, _, rfl, _, _, _, _, rfl, ?_, ?_, ?_⟩
  · show some (read64 s.mem ((s.act 0).s.reg 4)) = _; rw [h4, hs.sp]
  · show some (read64 s.mem ((s.act 0).s.reg 4 + 0x28)) = _; rw [h4, hs.ip]
  · show some (read64 s.mem ((s.act 0).s.reg 4 + 0x38)) = _; rw [h4, hs.bp]

open Classical in
noncomputable def pairR : Bool → (Nat → Ans) → Stt → Ends
  | false, κ, s => if h : ∃ e, Good0 κ s e then h.choose else .off []
  | true, κ, s => if h : ∃ e, Good1 κ s e then h.choose else .off []

theorem pairR0 {m : X} (hm : PairStart m) {κ : Nat → Ans} (hκ : ∀ k, pairY.Good false (κ k)) : Good0 κ m.stt (pairR false κ m.stt) := by
  have h := good0 hm hκ
  have e : pairR false κ m.stt = h.choose := dif_pos h
  rw [e]; exact h.choose_spec
theorem pairR1 {s : Stt} (hs : In1 s) {κ : Nat → Ans} : Good1 κ s (pairR true κ s) := by
  have h := good1 hs (κ := κ)
  have e : pairR true κ s = h.choose := dif_pos h
  rw [e]; exact h.choose_spec

theorem pairNoCall (j : Bool) (κ : Nat → Ans) (s : Stt) (c : KCall) (M : Nat → UInt8) (w : List Ev) : pairR j κ s ≠ .off (.call c M :: w) := by
  intro h
  cases j with
  | false =>
    by_cases q : ∃ e, Good0 κ s e
    · obtain ⟨-, ⟨v, l1, _, _, _, _, l2, -⟩, -⟩ := q.choose_spec
      rw [← show pairR false κ s = q.choose from dif_pos q, h, l2] at l1; cases l1
    · rw [show pairR false κ s = .off [] from dif_neg q] at h; cases h
  | true =>
    by_cases q : ∃ e, Good1 κ s e
    · obtain ⟨-, v, l1, _, _, _, _, l2, -⟩ := q.choose_spec
      rw [← show pairR true κ s = q.choose from dif_pos q, h, l2] at l1; cases l1
    · rw [show pairR true κ s = .off [] from dif_neg q] at h; cases h

theorem Next.one {w : List Ev} {v e : Ev} {l0 l : List Ev} (hw : w = [v]) (h : Next w l0 e l) : l0 = [] ∧ e = v ∧ l = [] := by
  obtain ⟨es, h1, h2, -⟩ := h
  have := h2.length_le
  rw [hw, List.length_cons, List.length_singleton] at this
  have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst hl
  have : [e] = [v] := (h2.eq_of_length (by rw [hw]; rfl)).trans hw
  exact ⟨(List.append_eq_nil_iff.mp h1.symm).2, (List.cons.inj this).1, rfl⟩

/-- The three places the switches lead: function 0 begun, function 1 begun, function 0 back. -/
theorem pairAt {m : X} (hm : PairStart m) {κ : Bool → Nat → Ans} {st : Bool → Stt} (hκ : ∀ j k, pairY.Good j (κ j k)) (h0 : st false = m.stt)
    {hh : Bool → Option (List Ev)} {i : Bool} (h : Chain pairY pairEnt pairEnt pairD (fun j => pairR j (κ j) (st j)) κ st false hh i) :
    (i = false ∧ hh false = some [] ∧ hh true = none) ∨
    (i = true ∧ hh false = some [] ∧ hh true = some [] ∧ In1 (st true)) ∨
    (i = false ∧ (∃ e, hh false = some [e]) ∧ hh true ≠ none ∧ Back (κ false 0)) := by
  have G0 : Good0 (κ false) (st false) (pairR false (κ false) (st false)) := h0 ▸ pairR0 hm (hκ false)
  obtain ⟨-, ⟨v0, lg0, E0⟩, -⟩ := G0
  induction h with
  | start => exact .inl ⟨rfl, rfl, rfl⟩
  | @back hh i j li lj a r M b l a' r' M' b' l' sp _ hi hN hsp hst hj hN' hr hM hb ih =>
    rcases ih with ⟨rfl, f1, f2⟩ | ⟨rfl, f1, f2, I⟩ | ⟨rfl, ⟨e, f1⟩, f2, _⟩
    · obtain ⟨-, rfl', -⟩ := hN.one lg0
      obtain ⟨_, _, _, _, e, r4, -⟩ := E0
      rw [← rfl'] at e; cases e
      rw [r4] at hsp; cases hsp
      cases j with
      | false => exact absurd hst (by unfold Lay.stk pairY; decide)
      | true => rw [f2] at hj; cases hj
    · obtain ⟨v1, lg1, E1⟩ := (pairR1 I (κ := κ true)).2
      obtain ⟨-, rfl', -⟩ := hN.one lg1
      obtain ⟨_, _, _, _, e, r4, r0, r5⟩ := E1
      rw [← rfl'] at e; cases e
      rw [r4] at hsp; cases hsp
      cases j with
      | true => exact absurd hst (by unfold Lay.stk pairY; decide)
      | false =>
        obtain ⟨-, -, e'⟩ := hN'.one lg0
        subst e'
        exact .inr (.inr ⟨rfl, ⟨_, rfl⟩, by show hh true ≠ none; rw [f2]; nofun, hr _ _ r0, hr _ _ r5, hr _ _ r4⟩)
    · rw [f1] at hi; cases hi; exact absurd (hN.one lg0).1 nofun
  | @first hh i j li a r M b l sp ip _ hi hN hsp hs4 hip hent hj hr hM hb ih =>
    rcases ih with ⟨rfl, f1, f2⟩ | ⟨rfl, f1, f2, I⟩ | ⟨rfl, ⟨e, f1⟩, f2, _⟩
    · obtain ⟨-, rfl', -⟩ := hN.one lg0
      obtain ⟨_, _, _, _, e, r4, r0, r3, m1, m2, m3⟩ := E0
      rw [← rfl'] at e; cases e
      cases j with
      | false => rw [f1] at hj; cases hj
      | true =>
        exact .inr (.inl ⟨rfl, f1, rfl, hr _ _ r3, (rdO hM (by decide)).trans m1, (rdO hM (by decide)).trans m2, (rdO hM (by decide)).trans m3⟩)
    · cases j
      · rw [f1] at hj; cases hj
      · rw [f2] at hj; cases hj
    · rw [f1] at hi; cases hi; exact absurd (hN.one lg0).1 nofun

/-- Nobody asks for a collection. -/
theorem pairNoGc {m : X} (hm : PairStart m) {κ : Bool → Nat → Ans} {st : Bool → Stt} (hκ : ∀ j k, pairY.Good j (κ j k)) (h0 : st false = m.stt)
    {hh : Bool → Option (List Ev)} {i : Bool} (hc : Chain pairY pairEnt pairEnt pairD (fun j => pairR j (κ j) (st j)) κ st false hh i)
    {li l : List Ev} {r : Roots} {M : Nat → UInt8} {b : Bases} : ¬ Next (pairR i (κ i) (st i)).log li (.gc r M b) l := by
  intro hN
  obtain ⟨-, ⟨v0, lg0, E0⟩, -⟩ := (h0 ▸ pairR0 hm (hκ false) : Good0 (κ false) (st false) (pairR false (κ false) (st false)))
  rcases pairAt hm hκ h0 hc with ⟨rfl, -⟩ | ⟨rfl, -, -, I⟩ | ⟨rfl, -⟩
  · obtain ⟨_, _, _, _, e, -⟩ := E0
    have := (hN.one lg0).2.1; rw [e] at this; cases this
  · obtain ⟨v1, lg1, _, _, _, _, e, -⟩ := (pairR1 I (κ := κ true)).2
    have := (hN.one lg1).2.1; rw [e] at this; cases this
  · obtain ⟨_, _, _, _, e, -⟩ := E0
    have := (hN.one lg0).2.1; rw [e] at this; cases this

theorem pairWeave {m : X} (hm : PairStart m) : Weave pairY pairProg false pairEnt pairEnt pairD pairR false m where
  ok := pairOk
  cfg := nofun
  size j := by cases j <;> decide
  al j := by cases j <;> decide
  win j := by have := hm.win j; cases j <;> exact ⟨rfl, by decide, this⟩
  tw j := ⟨by cases j <;> decide, fun a h => by have h1 : pairY.hi j ≤ a.toNat := h.2.1; have := h.2.2; omega⟩
  sp0 := by rw [hm.rsp]; rfl
  ip0 := .inl hm.rip
  runs κ st hκ h0 hh j hc hj _ := by
    rcases pairAt hm hκ h0 hc with ⟨rfl, -⟩ | ⟨rfl, -, -, I⟩ | ⟨rfl, ⟨e, f1⟩, -⟩
    · rw [h0]; exact (pairR0 hm (hκ false)).1
    · exact (pairR1 I).1
    · rw [f1] at hj; cases hj
  to κ st hκ h0 hh i li a r M b l hc hi hN := by
    obtain ⟨-, ⟨v0, lg0, E0⟩, -⟩ := (h0 ▸ pairR0 hm (hκ false) : Good0 (κ false) (st false) (pairR false (κ false) (st false)))
    rcases pairAt hm hκ h0 hc with ⟨rfl, f1, f2⟩ | ⟨rfl, f1, f2, I⟩ | ⟨rfl, ⟨e, f1⟩, f2, _⟩
    · obtain ⟨-, e', -⟩ := hN.one lg0
      obtain ⟨_, _, _, _, e, r4, r0, -⟩ := E0
      rw [← e'] at e; cases e
      exact ⟨_, _, true, r4, r0, .inl ⟨f2, rfl, .inl rfl⟩⟩
    · obtain ⟨v1, lg1, E1⟩ := (pairR1 I (κ := κ true)).2
      obtain ⟨-, e', -⟩ := hN.one lg1
      obtain ⟨_, _, _, _, e, r4, r0, -⟩ := E1
      rw [← e'] at e; cases e
      exact ⟨_, _, false, r4, r0, .inr ⟨by rw [f1]; nofun, by unfold Lay.stk pairY; decide, fun _ _ => ⟨_, rfl, by decide⟩⟩⟩
    · rw [f1] at hi; cases hi; exact absurd (hN.one lg0).1 nofun
  scan κ st hκ h0 hh i li r M b l hc hi hN := (pairNoGc hm hκ h0 hc hN).elim
  stays κ st hκ h0 hh i l hc hi e := by
    obtain ⟨-, ⟨v0, lg0, E0⟩, alt⟩ := (h0 ▸ pairR0 hm (hκ false) : Good0 (κ false) (st false) (pairR false (κ false) (st false)))
    rcases pairAt hm hκ h0 hc with ⟨rfl, f1, f2⟩ | ⟨rfl, f1, f2, I⟩ | ⟨rfl, _, _, B⟩
    · rw [f1] at hi; cases hi; rw [e] at lg0; cases lg0
    · obtain ⟨v1, lg1, _⟩ := (pairR1 I (κ := κ true)).2
      rw [f2] at hi; cases hi; rw [e] at lg1; cases lg1
    · rcases alt with ⟨_, _, _, _, e', _⟩ | ⟨-, nb⟩
      · rw [e] at e'; cases e'
      · exact nb B

/-- **Every run returns 2**, whatever the kernel, the clock, the flags after them, and the collector (that there is none called is not said). -/
theorem pair_ok {m : X} (hm : PairStart m) {C : X → Ans → Prop}
    (hC : ∀ {i m a}, CallAt pairCode 0x400000 m → m.fs = pairY.fs i → pairY.stk i (m.reg 4) → C m a → pairY.Coll i m a)
    {run : Nat → X} (h0 : run 0 = m) (hx : Exe pairY.O C pairCode 0x400000 run) :
    ∃ n, (run n).rip = (read64 m.mem (m.reg 4)).toNat ∧ (run n).reg 4 = m.reg 4 + 8 ∧ (run n).reg 0 = 2 := by
  have hra : ∀ f pc, pairY.ra (.ofNat (pairAdr f pc)) := fun f pc => by
    have := pairPlaced.low f pc
    have lt : pairAdr f pc < 0x400000 + 200 := pairAdr_lt f pc
    show (UInt64.ofNat _).toNat < _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  rcases weave (pairWeave hm) pairPlaced hra hC hx (.inr pairNoCall) h0 (js := [false, true]) (fun j => by cases j <;> decide) with
    ⟨κ, st, n, i, hh, l, es, hκ, s0, hc, hi, hl, hes, hoff, hp⟩ | ⟨κ, st, n, i, hh, li, l, r, M, b, hκ, s0, hc, hi, hN, -⟩
  case inr =>
    exact (pairNoGc hm hκ (by rw [s0]) hc hN).elim
  have hs : (st false).stt = m.stt := by rw [s0]
  obtain ⟨-, ⟨v0, lg0, E0⟩, alt⟩ := (hs ▸ pairR0 hm (hκ false) : Good0 (κ false) (st false).stt (pairR false (κ false) (st false).stt))
  rcases pairAt hm hκ hs hc with ⟨rfl, f1, f2⟩ | ⟨rfl, f1, f2, I⟩ | ⟨rfl, _, _, B⟩
  · rw [f1] at hi; cases hi
    obtain ⟨_, _, _, _, e, _⟩ := E0
    rw [lg0, List.append_nil] at hl
    exact absurd (by rw [e]; trivial) (hes v0 (by rw [← hl]; exact List.mem_singleton_self _))
  · rw [f2] at hi; cases hi
    obtain ⟨v1, lg1, E1⟩ := (pairR1 I (κ := κ true)).2
    obtain ⟨_, _, _, _, e, _⟩ := E1
    rw [lg1, List.append_nil] at hl
    exact absurd (by rw [e]; trivial) (hes v1 (by rw [← hl]; exact List.mem_singleton_self _))
  · rcases alt with ⟨r, Kr, b, w, e, k, v⟩ | ⟨-, nb⟩
    · rw [e] at hp
      obtain ⟨al, h1, h2, -, -, h5, -⟩ := hp
      rw [s0] at h1 h2 al
      have r4 := hm.rsp
      refine ⟨n, h1.trans (congrArg UInt64.toNat ((mvMem_read (a := m.reg 4) al (Nat.le_refl _) (show _ ≤ pairY.hi false by rw [r4]; decide) (by decide)).trans ((hκ false 0).ra _ hm.ret))), h2, by rw [h5 16 0 rfl (by decide) k, v]⟩
    · exact absurd B nb

end Mvmproof
