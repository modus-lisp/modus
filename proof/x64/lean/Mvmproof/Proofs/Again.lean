import Mvmproof.Proofs.Raise
import Mvmproof.Proofs.CheckT

/-!
# The second question of a check

A check that finds no room calls the collector and asks the same again.  `again_ok`: if what is asked for ends below the end of the space the run goes on after the check, with the limit moved up if the budget was in the way
(`raise_ok`); if not, the process ends with a message.  `againN_ok`, `againR_ok` and `againV_ok` say it for the instructions' own code: a size that is known, a count in a register, and a count in VR.
Other threads may run meanwhile (`Rch`): no other writes the count, if it is in memory, nor what the routine reads.
-/
namespace Mvmproof.Gcp
open Mvmproof

variable [Gca]

/-- At `h` the `call` with the offset bytes `g` goes to `B`. -/
def Calls (B h : Nat) (g : List UInt8) : Prop := g.length = 4 ∧ ∃ t : Int, (∀ r, fetch h (0xE8 :: g ++ r) = some (.call t, 5)) ∧ t.toNat = B

/-- The limit after the second question: `l` before, `e` is where what is asked for ends. -/
def lim2 (l f n e : Nat) : Nat := if e < l then l else min (e + 0x20000000) (gEnd f n)

/-- On after the check: the registers `R`, but the limit moved if it had to be; all else as it was but for three words below RSP. -/
structure Went (l f n : Nat) (e : UInt64) (fin : Nat) (m : X) (R : Nat → UInt64) (m' : X) : Prop where
  room : e.toNat < gEnd f n
  rip : m'.rip = fin
  reg : m'.reg = upd R 14 (UInt64.ofNat (lim2 l f n e.toNat))
  mem : ∀ y, Off (m.reg 4) 3 y → m'.mem y = m.mem y
  same : _root_.Mvmproof.Same m m'

omit [Gca] in
/-- What is asked for ends below the limit it goes on with, and that is not above the end of the space. -/
theorem lim2_ok {l f n e : Nat} (hl : l ≤ gEnd f n) (h : e < gEnd f n) : e < lim2 l f n e ∧ l ≤ lim2 l f n e ∧ lim2 l f n e ≤ gEnd f n := by
  unfold lim2; split <;> omega

section
variable [Oth] {code rest g pre : List UInt8} {base a B f n l : Nat} {m : X} {E : X → UInt64} {Q : X → Prop}

theorem again_ok (hT : CAt code base B none raT) (hB : B ≠ gcA) (hp : SegT Q pre (fun m m1 => m1.reg = upd m.reg 0 (E m) ∧ m1.mem = m.mem)) (hb : base ≤ a)
    (hd : code.drop (a - base) = checkT pre 0 5 (0xE8 :: g) ++ rest) (hg : Calls B (a + (pre.length + 9)) g) (hx : a + (pre.length + 9) + 5 < 2 ^ 64) (hm : m.rip = a)
    (h : Rgd m.mem (m.reg 4) m.gs f n) (h14 : m.reg 14 = UInt64.ofNat l) (hl : l ≤ gEnd f n) (he : (E m).toNat < 2 ^ 63) (hq : Q m) :
    Rch code base (fun m' => Went l f n (E m) (a + (pre.length + 9) + 5) m (upd m.reg 0 (E m)) m' ∨ gEnd f n ≤ (E m).toNat ∧ Unfit code base m') m := by
  obtain ⟨g4, t, hf, ht⟩ := hg
  have gl : gEnd f n < 2 ^ 63 := by have := h.lt; unfold gEnd; omega
  have nl : (UInt64.ofNat l).toNat = l := on (by omega)
  refine (reach_checkT (r := 0) (by decide) (by decide) hp hb hd hm hq).keepX.trans fun m2 ⟨⟨m1, ⟨r1, e1⟩, r2, e2, hr⟩, sm⟩ => ?_
  have r3 := r2.trans r1; have e3 := e2.trans e1
  rw [r1, upd_eq, upd_ne (by decide), h14] at hr
  have st : slt (E m) (UInt64.ofNat l) = decide ((E m).toNat < l) := by
    rw [slt_toNat, nl]
    by_cases c : (E m).toNat < l
    · rw [decide_eq_true c]; apply decide_eq_true; split <;> split <;> omega
    · rw [decide_eq_false c]; apply decide_eq_false; split <;> split <;> omega
  rw [st] at hr
  by_cases c : (E m).toNat < l
  · rw [decide_eq_true c, ite_eq_left rfl] at hr
    refine .done (.inl ⟨by omega, hr, ?_, fun y _ => by rw [e3], sm⟩)
    rw [r3, lim2, ite_eq_left c, ← h14]
    funext p
    by_cases p14 : p = 14
    · subst p14; rw [upd_eq, upd_ne (by decide)]
    · rw [upd_ne p14]
  rw [decide_eq_false c, ite_eq_right (by decide)] at hr
  -- the call
  have dc : code.drop (a + (pre.length + 9) - base) = 0xE8 :: g ++ rest := by
    have := drop_at (pre := pre ++ eAlu 0x39 0 14 ++ eJccTo 12 5) hb (by rw [hd]; simp only [checkT, List.append_assoc]; rfl)
    rwa [List.length_append, List.length_append, eAlu_length, eJccTo_length, Nat.add_assoc] at this
  have r4 : m2.reg 4 = m.reg 4 := by rw [r3]; rfl
  refine Rch.atF hr (by omega) (by rw [dc]; exact hf _) (tameW (q := (m2.reg 4 - 8, 8)) rfl (stk_free h.fit (k := 0) (by decide) (by rw [r4]; rfl))) ⟨_, .call (by rw [ht]; exact hB)⟩ fun m3 h3 => ?_
  cases h3
  have hc := h.fit.le
  have H : Pt B (m.reg 4) 3 (Sgs m2) 0 m.mem m2.reg [UInt64.ofNat (a + (pre.length + 9) + 5)] { m2 with rip := t.toNat, reg := upd m2.reg 4 (m2.reg 4 - 8), mem := write64 m2.mem (m2.reg 4 - 8) (UInt64.ofNat (a + (pre.length + 9) + 5)) } := by
    have K0 : SAt (m.reg 4) m.mem 3 (m2.reg, []) m2 := ⟨fun _ _ => rfl, r4.trans (UInt64.sub_zero _).symm, trivial, Nat.zero_le _, fun _ _ => by rw [e3]⟩
    have K := K0.pushW (w := UInt64.ofNat (a + (pre.length + 9) + 5)) (m' := { m2 with rip := t.toNat, reg := upd m2.reg 4 (m2.reg 4 - 8), mem := write64 m2.mem (m2.reg 4 - 8) (UInt64.ofNat (a + (pre.length + 9) + 5)) })
      hc (by decide) rfl rfl
    exact .mkh hT.hb ht ⟨fun _ _ => rfl, K.rsp, K.words, K.len, K.oth⟩ (fun p _ h2 => upd_ne h2 _) (Sgs.upd (m := m2) rfl fun p hp => upd_ne (by omega) _)
  refine (raise_ok hT (h := by
    show Rgd m.mem (m.reg 4) m2.gs f n
    rw [sm.2.2]; exact h) (by rw [r3]; exact he) H).mono fun m4 h4 => ?_
  rw [show m2.reg 0 = E m by rw [r3]; rfl] at h4
  rcases h4 with ⟨h1, h2, h3, h5, h6, h7, h8⟩ | h4
  · refine .inl ⟨h1, h2.trans (on hx), ?_, h7, ?_⟩
    · funext p
      by_cases p14 : p = 14
      · subst p14; rw [upd_eq, h5, lim2, ite_eq_right c]
      rw [upd_ne p14, ← r3]
      by_cases p4 : p = 4
      · subst p4; rw [h3, r3]; rfl
      by_cases p16 : p < 16
      · exact h6 p p16 p4 p14
      have := congrFun (congrArg (fun z : Sgt => z.2.2.2) h8) (p - 15)
      dsimp only [Sgs] at this
      rwa [show p - 15 + 15 = p by omega] at this
    · exact Same.next ⟨congrArg (·.1) h8, congrArg (·.2.2.1) h8, congrArg (·.2.1) h8⟩ sm
  · exact .inr h4

omit [Oth] in
/-- The code of two questions: the second one's. -/
theorem second {pre g0 c rest code : List UInt8} {base a : Nat} (hb : base ≤ a) (h0 : g0.length = 5) (hd : code.drop (a - base) = checksT pre g0 (some c) ++ rest) :
    code.drop (a + (pre.length + 9) + 5 - base) = checkT pre 0 5 c ++ rest := by
  have := drop_at (pre := checkT pre 0 (5 + (pre.length + 9) + 5) g0) (tl := checkT pre 0 5 c ++ rest) hb (by rw [hd]; simp only [checksT, List.append_assoc])
  rwa [checkT_length, h0, ← Nat.add_assoc] at this

/-- **`gc-check-n`**, after a collection that left the free pointer at `q`. -/
theorem againN_ok {k q : Nat} {g0 : List UInt8} (hT : CAt code base B none raT) (hB : B ≠ gcA) (k0 : 0 < k) (k1 : k < 2 ^ 31) (hb : base ≤ a) (h0 : g0.length = 5)
    (hd : code.drop (a - base) = gcCheckNT k g0 (some (0xE8 :: g)) ++ rest) :
    let p := (eLea 0 12 k).length + 9
    Calls B (a + p + 5 + p) g → a + p + 5 + p + 5 < 2 ^ 64 → m.rip = a + p + 5 →
    Rgd m.mem (m.reg 4) m.gs f n → m.reg 12 = UInt64.ofNat q → m.reg 14 = UInt64.ofNat l → l ≤ gEnd f n → q + k < 2 ^ 63 →
    Rch code base (fun m' => Went l f n (UInt64.ofNat (q + k)) (a + (gcCheckNT k g0 (some (0xE8 :: g))).length) m (upd m.reg 0 (UInt64.ofNat (q + k))) m' ∨ gEnd f n ≤ q + k ∧ Unfit code base m') m := by
  intro p hg hx hm h h12 h14 hl he
  have e : m.reg 12 + UInt64.ofNat k = UInt64.ofNat (q + k) := by rw [h12, UInt64.ofNat_add]
  have := again_ok (E := fun m => m.reg 12 + UInt64.ofNat k) hT hB (Q := fun _ => True) (segT_leaN (by decide) (by decide) k0 k1) (by omega) (second hb h0 hd) hg hx hm h h14 hl (by rw [e, on (by omega)]; exact he) trivial
  rw [e, on (show q + k < 2 ^ 64 by omega)] at this
  refine this.mono fun m' h => h.imp_left fun h => ?_
  rwa [show a + (gcCheckNT k g0 (some (0xE8 :: g))).length = a + p + 5 + p + 5 by
    show a + (checkT _ _ _ _ ++ checkT _ _ _ _).length = _
    rw [List.length_append, checkT_length, checkT_length, h0, List.length_cons, hg.1]; omega]

/-- **`gc-check-r`**, the count in a register but VR. -/
theorem againR_ok {r kind : Nat} {g0 : List UInt8} (hT : CAt code base B none raT) (hB : B ≠ gcA) (h16 : r ≠ 16) (hb : base ≤ a) (h0 : g0.length = 5)
    (hd : code.drop (a - base) = gcCheckRT r kind g0 (some (0xE8 :: g)) ++ rest) :
    let p := (checkEndT r kind).length + 9
    let e := checkEnd (m.reg 12) (vget m r) kind
    Calls B (a + p + 5 + p) g → a + p + 5 + p + 5 < 2 ^ 64 → m.rip = a + p + 5 →
    Rgd m.mem (m.reg 4) m.gs f n → m.reg 14 = UInt64.ofNat l → l ≤ gEnd f n → e.toNat < 2 ^ 63 → (phys r = none → Nin Oth.D (vslot m r, 8)) →
    Rch code base (fun m' => Went l f n e (a + (gcCheckRT r kind g0 (some (0xE8 :: g))).length) m (upd m.reg 0 e) m' ∨ gEnd f n ≤ e.toNat ∧ Unfit code base m') m := by
  intro p e hg hx hm h h14 hl he hv
  have hr0 : phys r ≠ some 0 := fun h => h16 (phys_zero h)
  have eT : gcCheckRT r kind g0 (some (0xE8 :: g)) = checksT (checkEndT r kind) g0 (some (0xE8 :: g)) := by
    unfold gcCheckRT; rw [ite_eq_right hr0, ite_eq_right hr0, List.nil_append, List.append_nil]
  rw [eT] at hd ⊢
  refine (again_ok (E := fun m => checkEnd (m.reg 12) (vget m r) kind) hT hB (segT_checkEndT hr0) (by omega) (second hb h0 hd) hg hx hm h h14 hl he hv).mono fun m' h => h.imp_left fun h => ?_
  rwa [show a + (checksT (checkEndT r kind) g0 (some (0xE8 :: g))).length = a + p + 5 + p + 5 by
    show a + (checkT _ _ _ _ ++ checkT _ _ _ _).length = _
    rw [List.length_append, checkT_length, checkT_length, h0, List.length_cons, hg.1]; omega]

/-- **`gc-check-r`, the count in VR**: it is the word at RSP, and is popped after the check. -/
theorem againV_ok {kind : Nat} {g0 : List UInt8} (hT : CAt code base B none raT) (hB : B ≠ gcA) (hb : base ≤ a) (h0 : g0.length = 5)
    (hd : code.drop (a - base) = gcCheckRT 16 kind g0 (some (0xE8 :: g)) ++ rest) :
    let p := (checkEndT 16 kind).length + 9
    let c := read64 m.mem (m.reg 4)
    let e := checkEnd (m.reg 12) c kind
    Calls B (a + 1 + p + 5 + p) g → a + 1 + p + 5 + p + 5 < 2 ^ 64 → m.rip = a + 1 + p + 5 → (m.reg 4).toNat + 8 ≤ 2 ^ 64 →
    Rgd m.mem (m.reg 4) m.gs f n → m.reg 14 = UInt64.ofNat l → l ≤ gEnd f n → e.toNat < 2 ^ 63 → Nin Oth.D (m.reg 4, 8) →
    Rch code base (fun m' => Went l f n e (a + (gcCheckRT 16 kind g0 (some (0xE8 :: g))).length) m (upd (upd m.reg 0 c) 4 (m.reg 4 + 8)) m' ∨ gEnd f n ≤ e.toNat ∧ Unfit code base m') m := by
  intro p c e hg hx hm hs h h14 hl he hv
  have eT : gcCheckRT 16 kind g0 (some (0xE8 :: g)) = ePush 0 ++ checksT (checkEndT 16 kind) g0 (some (0xE8 :: g)) ++ ePop 0 := rfl
  have lT : (checksT (checkEndT 16 kind) g0 (some (0xE8 :: g))).length = p + 5 + p + 5 := by
    show (checkT _ _ _ _ ++ checkT _ _ _ _).length = _
    rw [List.length_append, checkT_length, checkT_length, h0, List.length_cons, hg.1]; omega
  rw [eT, List.append_assoc, List.append_assoc] at hd
  have d1 := drop_at hb hd
  rw [show (ePush 0).length = 1 from rfl] at d1
  have dp := drop_at (by omega) d1
  rw [lT] at dp
  refine (again_ok (E := fun m => checkEnd (m.reg 12) (read64 m.mem (m.reg 4)) kind) hT hB (segT_checkEndT0 rfl) (by omega) (second (by omega) h0 d1) hg hx hm h h14 hl he hv).trans fun m1 h1 => ?_
  rcases h1 with h1 | h1
  rotate_left
  · exact .done (.inr h1)
  have r4 : m1.reg 4 = m.reg 4 := by rw [h1.reg]; rfl
  have top : read64 m1.mem (m1.reg 4) = c := by
    rw [r4]; exact read64_agree fun i hi => h1.mem _ (by
      have := an (a := (m.reg 4).toNat) (i := i) (by omega); rw [UInt64.ofNat_toNat] at this
      unfold Off; omega)
  refine (segT_pop code rest base (a + 1 + (p + 5 + p + 5)) (by omega) dp m1 (h1.rip.trans (by omega)) (by show Nin Oth.D (m1.reg 4, 8); rw [r4]; exact hv)).keepX.mono fun m2 ⟨⟨r2, h2, e2⟩, s2⟩ => .inl ⟨h1.room, ?_, ?_, fun y hy => ?_, s2.next h1.same⟩
  · rw [r2, eT, List.length_append, List.length_append, lT, show (ePush 0).length = 1 from rfl]; omega
  · rw [h2, top, r4, h1.reg]
    funext p
    by_cases p0 : p = 0
    · subst p0; rfl
    by_cases p4 : p = 4
    · subst p4; rfl
    by_cases p14 : p = 14
    · subst p14; rfl
    simp only [upd, p0, p4, p14, ite_false]
  · rw [e2]; exact h1.mem y hy
end
end Mvmproof.Gcp
