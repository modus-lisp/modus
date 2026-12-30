import Shim.Proof.C.HFr

/-!
# C: host twins, the steps handled one by one

`fr_step`: a step whose frame lemma (`HFr.lean`) says how run 2's RAX, RDX and flags follow from run 1's.  Then each of the
instructions `HCls.lean` names (`specA`, `specT`, `specS`), with what the kinds there (`HCond.lean`) give: what both runs do is
the same, or one of them is ending the guest (`End0`), which no run of `HostIndependent` reaches.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- What ends a run but a refusal: TERMINATE, or just after a PVALIDATE that failed. -/
def termL : List Nat := (Bytes.starts.filter fun o => 0x283C ≤ o ∧ o < 0x285B).flatMap fun o => [blobAt + o, low o]
def End0 (s : S) : Prop := PvFailed s ∨ s.rip.toNat ∈ termL

theorem end0_of {s0 s : S} (h : ¬ Ending s0 s) : ¬ End0 s := fun e => h (by
  rcases e with e | e
  · exact .inr (.inl e)
  · exact .inr (.inr e))

theorem rf_self (s : S) : s.rf (s.reg 0) (s.reg 2) s.fl = s := by
  have e : (fun r => if r = 0 then s.reg 0 else if r = 2 then s.reg 2 else s.reg r) = s.reg := by
    funext r; by_cases h0 : r = 0 <;> by_cases h2 : r = 2 <;> simp_all
  simp only [S.rf, S.rw, S.rh, e]

/-- From a frame lemma at the state's own values: what the step leaves RAX, RDX and the flags. -/
theorem fr_self {H : Hw} {next : UInt64} {s s' : S} {i : I} {A B : S → UInt64} {F : S → Keyproof.Flags}
    (hfr : exec H next (s.rf (s.reg 0) (s.reg 2) s.fl) i = (exec H next s i).map (fun s' => s'.rf (A s') (B s') (F s')))
    (h : exec H next s i = some s') : s'.reg 0 = A s' ∧ s'.reg 2 = B s' ∧ s'.fl = F s' := by
  rw [rf_self, h, Option.map_some, Option.some.injEq] at hfr
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun s => s.reg 0) hfr; simpa [S.rf] using this
  · have := congrArg (fun s => s.reg 2) hfr; simpa [S.rf] using this
  · have := congrArg S.fl hfr; simpa [S.rf] using this

/-- What a site's proof is given: the twins, the kind at the first's instruction, both steps, and neither ending. -/
structure Ctx (H : Hw) (pv : Nat → UInt64) (t1 t2 t1' t2' : S) : Prop where
  ag : Ag t1 t2
  k : (kindAt t1.rip.toNat).holds t1 t2
  h1 : Known H (.run t1) (.run t1')
  h2 : Known (H.pv pv) (.run t2) (.run t2')
  n1 : ¬ End0 t1'
  n2 : ¬ End0 t2'

def Goal (t1' t2' : S) : Prop := Ag t1' t2' ∧ (kindAt t1'.rip.toNat).holds t1' t2'

/-- **A step through a frame.** -/
theorem fr_step {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} {i : I} {len : Nat} (hag : Ag t1 t2)
    (hd : decode t1.rip t1.fetch = some (i, len)) (hw : ∀ q, i ≠ .wrcr 3 q) (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate)
    (hnw : i ≠ .wrmsr) (h1 : Known H (.run t1) (.run t1')) (h2 : Known (H.pv pv) (.run t2) (.run t2')) (hld : LdP t1 t1')
    {A B : S → UInt64} {F : S → Keyproof.Flags}
    (hfr : exec H (t1.rip + .ofNat len) (t1.rf (t2.reg 0) (t2.reg 2) t2.fl) i =
      (exec H (t1.rip + .ofNat len) t1 i).map (fun s' => s'.rf (A s') (B s') (F s'))) :
    exec H (t1.rip + .ofNat len) t1 i = some t1' ∧ Ag t1' t2' ∧ t2'.reg 0 = A t1' ∧ t2'.reg 2 = B t1' ∧ t2'.fl = F t1' := by
  have e2 := ag_rw hag
  have hd2 : decode t2.rip t2.fetch = some (i, len) := by rw [decode_ag hag]; exact hd
  have x1 := known_exec hd hw h1
  have x2 := known_exec hd2 hw h2
  rw [hag.rip] at x2
  have x3 := tw_step (pv := pv) t2.msr t2.st.host t2.st.hostMem hfr x1 hld hn
  rw [← e2, if_neg hnw] at x3
  rw [x3, Option.some.injEq] at x2
  subst x2
  exact ⟨x1, rw_ag _ _ _ _ _ _ _, by simp, by simp, by simp⟩

theorem tn {N : Nat} (h : N < 2 ^ 64) : (UInt64.ofNat N).toNat = N := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem nxt {t t' : S} {N len : Nat} (hr : t.rip = .ofNat N) (h : t'.rip = t.rip + .ofNat len) (hb : N + len < 2 ^ 64) :
    t'.rip.toNat = N + len := by
  rw [h, hr, UInt64.toNat_add, tn (by omega), tn (by omega), Nat.mod_eq_of_lt hb]

/-- A kind but `eqM` holds of twins after a step that changes neither's RAX, RDX or flags. -/
theorem holds_keep {k : Kd} (hk : k ≠ .eqM) {t1 t2 t1' t2' : S} (h : k.holds t1 t2) (a0 : t1'.reg 0 = t1.reg 0)
    (a2 : t1'.reg 2 = t1.reg 2) (af : t1'.fl = t1.fl) (b0 : t2'.reg 0 = t2.reg 0) (b2 : t2'.reg 2 = t2.reg 2) (bf : t2'.fl = t2.fl) :
    k.holds t1' t2' := by
  cases k <;> simp_all [Kd.holds, B32]

/-- **A step that keeps RAX, RDX and the flags** (its frame lemma maps them through). -/
theorem keep_step {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} {i : I} {len : Nat} (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (i, len)) (hw : ∀ q, i ≠ .wrcr 3 q) (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate)
    (hnw : i ≠ .wrmsr) (hld : exec H (t1.rip + .ofNat len) t1 i = some t1' → LdP t1 t1')
    (hfr : ∀ a b f, exec H (t1.rip + .ofNat len) (t1.rf a b f) i = (exec H (t1.rip + .ofNat len) t1 i).map (·.rf a b f))
    {k : Kd} (hk : k ≠ .eqM) (hkk : (kindAt t1.rip.toNat).holds t1 t2 → k.holds t1 t2) :
    exec H (t1.rip + .ofNat len) t1 i = some t1' ∧ Ag t1' t2' ∧ k.holds t1' t2' := by
  have x1 := known_exec hd hw c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd hw hn hnw c.h1 c.h2 (hld x1) (hfr _ _ _)
  obtain ⟨s0, s2, sf⟩ := fr_self (hfr _ _ _) x1
  have g0 : t2'.reg 0 = t2.reg 0 := by simp [e0, S.rf]
  have g2 : t2'.reg 2 = t2.reg 2 := by simp [e2, S.rf]
  have gf : t2'.fl = t2.fl := by simp [ef, S.rf]
  have s0' : t1'.reg 0 = t1.reg 0 := by simp [s0, S.rf]
  have s2' : t1'.reg 2 = t1.reg 2 := by simp [s2, S.rf]
  have sf' : t1'.fl = t1.fl := by simp [sf, S.rf]
  exact ⟨x1, hag, holds_keep hk (hkk c.k) s0' s2' sf' g0 g2 gf⟩

/-- A conditional jump, on both: each goes where its flags say. -/
theorem jcc_both {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} {cc len : Nat} {T : UInt64} (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (.k (.jcc cc T), len)) :
    t1' = { t1.after [] with rip := if Keyproof.cond t1.fl cc then T else t1.rip + .ofNat len } ∧
    t2' = { t2.after [] with rip := if Keyproof.cond t2.fl cc then T else t1.rip + .ofNat len } := by
  have x1 := known_exec hd (by simp) c.h1
  have x2 := known_exec (by rw [decode_ag c.ag]; exact hd) (by simp) c.h2
  rw [ex_jcc] at x1 x2
  rw [c.ag.rip] at x2
  exact ⟨(Option.some.inj x1).symm, (Option.some.inj x2).symm⟩

theorem ag_jmp {t1 t2 : S} (h : Ag t1 t2) (r : UInt64) : Ag { t1.after [] with rip := r } { t2.after [] with rip := r } := by
  rw [ag_rw h]; exact rw_ag _ _ _ _ _ _ _

/-- **A step that keeps RAX, RDX and the flags, to a place whose kind they give.** -/
theorem keep_site {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} {i : I} {len : Nat} (c : Ctx H pv t1 t2 t1' t2')
    (hd : decode t1.rip t1.fetch = some (i, len)) (hw : ∀ q, i ≠ .wrcr 3 q) (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate)
    (hnw : i ≠ .wrmsr) (hld : exec H (t1.rip + .ofNat len) t1 i = some t1' → LdP t1 t1')
    (hfr : ∀ a b f, exec H (t1.rip + .ofNat len) (t1.rf a b f) i = (exec H (t1.rip + .ofNat len) t1 i).map (·.rf a b f))
    {N : Nat} (k k' : Kd) (hr : t1.rip = .ofNat N) (hN : N < 2 ^ 64) (hkN : kindAt N = k) (hk' : k' ≠ .eqM)
    (himp : ∀ s1 s2 : S, k.holds s1 s2 → k'.holds s1 s2)
    (hk1 : exec H (t1.rip + .ofNat len) t1 i = some t1' → kindAt t1'.rip.toNat = k') : Goal t1' t2' := by
  obtain ⟨x1, hag, hk⟩ := keep_step (k := k') c hd hw hn hnw hld hfr hk' (fun h => by
    rw [hr, tn hN, hkN] at h; exact himp _ _ h)
  exact ⟨hag, by rw [hk1 x1]; exact hk⟩

theorem jmp_rip {H : Hw} {next T : UInt64} {s s' : S} (h : exec H next s (.k (.jmp T)) = some s') : s'.rip = T := by
  simp [exec, Keyproof.exec, isSse] at h; first | done | rw [← h]

theorem call_rip {H : Hw} {next T : UInt64} {s s' : S} (h : exec H next s (.k (.call T)) = some s') : s'.rip = T := by
  simp only [exec, Keyproof.exec, isSse, Bool.false_and, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨c3, e3⟩, hq, h2⟩ := obind_some h2
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  simp only [Keyproof.C.st] at hq
  split at hq
  · simp only [Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq; rfl
  · simp at hq

theorem term_283C : blobAt + 0x283C ∈ termL := by decide +kernel
theorem term_1983C : 0x1983C ∈ termL := by decide +kernel

/-! ## The flags of a CMP or TEST of 32 bits -/

theorem m32 : Keyproof.mask .d = 2 ^ 32 := rfl

theorem fz_congr {k : Keyproof.Alu} {H : Hw} {a a' b b' : Nat} (ha : a % 2 ^ 32 = a' % 2 ^ 32) (hb : b % 2 ^ 32 = b' % 2 ^ 32) :
    fz k H a b = fz k H a' b' := by simp only [fz, m32, ha, hb]

theorem fzA_congr {k : Keyproof.Alu} {H : Hw} {a a' : Nat} {v : UInt64} (ha : a % 2 ^ 32 = a' % 2 ^ 32) :
    fzA k H a v = fzA k H a' v := by simp only [fzA, m32, ha]

theorem zf_test {H : Hw} {a : Nat} (h : (fz .test H a a).zf = true) : a % 2 ^ 32 = 0 := by
  simp only [fz, Keyproof.aluVal, Keyproof.szp, m32, Nat.and_self, decide_eq_true_eq] at h; exact h

theorem zf_cmp {H : Hw} {a b : Nat} (hb : b < 2 ^ 32) (h : (fz .cmp H a b).zf = true) : a % 2 ^ 32 = b := by
  simp only [fz, Keyproof.aluVal, Keyproof.szp, m32, decide_eq_true_eq, Nat.mod_eq_of_lt hb] at h
  have := Nat.mod_lt a (show 0 < 2 ^ 32 by decide)
  omega

theorem zfA_cmp {H : Hw} {a : Nat} {v : UInt64} (hb : v.toNat < 2 ^ 32) (h : (fzA .cmp H a v).zf = true) : a % 2 ^ 32 = v.toNat := by
  simp only [fzA, Keyproof.aluVal, Keyproof.szp, m32] at h
  have h := of_decide_eq_true h
  have := Nat.mod_lt a (show 0 < 2 ^ 32 by decide)
  omega

theorem eq_of_b32 {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) (h : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) : x = y := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact UInt64.toNat_inj.mp h

/-! ## A jump of TERMINATE's windows: neither takes it, so both had ZF -/

theorem jnz_win {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} (c : Ctx H pv t1 t2 t1' t2') {T : UInt64}
    (hT : T.toNat ∈ termL) (hd : decode t1.rip t1.fetch = some (.k (.jcc 5 T), 6)) :
    t1.fl.zf = true ∧ t2.fl.zf = true ∧ t1' = { t1.after [] with rip := t1.rip + .ofNat 6 } ∧
      t2' = { t2.after [] with rip := t1.rip + .ofNat 6 } := by
  obtain ⟨e1, e2⟩ := jcc_both c hd
  have z1 : t1.fl.zf = true := by
    cases hz : t1.fl.zf
    · exfalso; apply c.n1; rw [e1]; right
      simp only [Keyproof.cond, hz]
      exact hT
    · rfl
  have z2 : t2.fl.zf = true := by
    cases hz : t2.fl.zf
    · exfalso; apply c.n2; rw [e2]; right
      simp only [Keyproof.cond, hz]
      exact hT
    · rfl
  simp only [Keyproof.cond, z1, z2] at e1 e2
  exact ⟨z1, z2, e1, e2⟩

theorem jnz_site {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (k' : Kd)
    (hr : t1.rip = .ofNat N) (hN : N + 6 < 2 ^ 64) {T : UInt64} (hT : T.toNat ∈ termL)
    (hd : decode t1.rip t1.fetch = some (.k (.jcc 5 T), 6)) (hkN : kindAt (N + 6) = k') (hk' : k' ≠ .eqM)
    (h : t1.fl.zf = true → t2.fl.zf = true → (kindAt N).holds t1 t2 → k'.holds t1 t2) : Goal t1' t2' := by
  obtain ⟨z1, z2, e1, e2⟩ := jnz_win c hT hd
  have hk := c.k
  rw [hr, tn (by omega)] at hk
  subst e1 e2
  refine ⟨ag_jmp c.ag _, ?_⟩
  rw [show ({ t1.after [] with rip := t1.rip + .ofNat 6 } : S).rip.toNat = N + 6 from nxt hr rfl hN, hkN]
  exact holds_keep hk' (h z1 z2 hk) rfl rfl rfl rfl rfl rfl

/-! ## Steps 0 to 5: the sites one by one -/

section sitesA
variable {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S}

theorem hk_at {t1 t2 : S} {N : Nat} {k : Kd} (hk : (kindAt t1.rip.toNat).holds t1 t2) (hr : t1.rip = .ofNat N) (hN : N < 2 ^ 64)
    (hkN : kindAt N = k) : k.holds t1 t2 := by rw [hr, tn hN, hkN] at hk; exact hk

/-- MOV BL, v in a window: RAX, RDX and the flags kept. -/
theorem s_movbl (c : Ctx H pv t1 t2 t1' t2') {N : Nat} {v : UInt8} (k : Kd) (hr : t1.rip = .ofNat N) (hN : N + 2 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.movR8 3 v, 2)) (hkN : kindAt N = k) (hk2 : kindAt (N + 2) = k) (hk : k ≠ .eqM) :
    Goal t1' t2' :=
  keep_site c hd (by simp) (by simp) (by simp) (fun x => ldp_noLoad _ _ _ x rfl) (fun _ _ _ => fr_movR8 3 v (by decide))
    k k hr (by omega) hkN hk (fun _ _ h => h) (fun x => by rw [nxt hr (exec_rip _ _ _ x rfl) hN, hk2])

/-- 0x71, CMP EAX, v (step 2's check of the GHCB MSR's answer): c1 to c3. -/
theorem s_cmpA (c : Ctx H pv t1 t2 t1' t2') {N : Nat} {v : UInt64} (hv : v.toNat < 2 ^ 32) (hr : t1.rip = .ofNat N)
    (hN : N + 5 < 2 ^ 64) (hd : decode t1.rip t1.fetch = some (.aluA .cmp .d v, 5)) (hkN : kindAt N = .c1)
    (hk2 : kindAt (N + 5) = .c3) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hf⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_aluA_cmp (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) v)
  obtain ⟨s0, s2, sf⟩ := fr_self (fr_aluA_cmp (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) v) x1
  try simp only [S.rf, rw_reg0, rw_reg2, rw_fl] at e0 e2 ef s0 s2 sf
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  refine ⟨⟨by rw [s2]; exact b1, by rw [e2]; exact b2⟩, fun z1 z2 => ?_⟩
  rw [sf] at z1; rw [ef] at z2
  have q1 := zfA_cmp hv z1; have q2 := zfA_cmp hv z2
  have e : t2.reg 0 = t1.reg 0 := eq_of_b32 a2 a1 (by rw [q1, q2])
  rw [e0, s0, ef, sf, e]
  exact ⟨rfl, rfl⟩

/-- TEST EDX, EDX: c4 to c5. -/
theorem s_testdx (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 2 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.k (.alu .test .d (.reg 2) (.reg 2)), 2)) (hkN : kindAt N = .c4)
    (hk2 : kindAt (N + 2) = .c5) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨⟨b1, b2⟩, h0, hf⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_test (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) 2 (.inr rfl))
  obtain ⟨s0, s2, sf⟩ := fr_self (fr_test (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) 2 (.inr rfl)) x1
  try simp only [S.rf, rw_reg0, rw_reg2, rw_fl, show (2 : Nat) ≠ 0 by decide, if_false] at e0 e2 ef s0 s2 sf
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  refine ⟨by rw [e0, s0, h0], fun z1 z2 => ?_⟩
  rw [sf] at z1; rw [ef] at z2
  have q1 := zf_test z1; have q2 := zf_test z2
  have e : t2.reg 2 = t1.reg 2 := eq_of_b32 b2 b1 (by rw [q1, q2])
  rw [e2, s2, ef, sf, e]
  exact ⟨rfl, rfl⟩

/-- 0x258, AND EAX, 0xFFF: c1 to c2. -/
theorem s_and (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 5 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.aluA .and .d 4095, 5)) (hkN : kindAt N = .c1) (hk2 : kindAt (N + 5) = .c2) :
    Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, e2, -⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_aluA_and (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) 4095)
  obtain ⟨s0, s2, -⟩ := fr_self (fr_aluA_and (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) 4095) x1
  try simp only [S.rf, rw_reg0, rw_reg2, rw_fl] at e0 e2 s0 s2
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  have hlt : ∀ a : Nat, (UInt64.ofNat ((a % Keyproof.mask .d) &&& (4095 : UInt64).toNat)).toNat < 2 ^ 32 := fun a => by
    rw [tn]
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ⟨⟨by rw [s0]; exact hlt _, by rw [e0]; exact hlt _⟩, ⟨by rw [s2]; exact b1, by rw [e2]; exact b2⟩⟩

/-- 0x25D, CMP EAX, 21: c2 to c3. -/
theorem s_cmp21 (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 3 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.k (.alu .cmp .d (.reg 0) (.imm 21)), 3)) (hkN : kindAt N = .c2)
    (hk2 : kindAt (N + 3) = .c3) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_cmp0 (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) 21)
  obtain ⟨s0, s2, sf⟩ := fr_self (fr_cmp0 (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) 21) x1
  try simp only [S.rf, rw_reg0, rw_reg2, rw_fl] at e0 e2 ef s0 s2 sf
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  refine ⟨⟨by rw [s2]; exact b1, by rw [e2]; exact b2⟩, fun z1 z2 => ?_⟩
  rw [sf] at z1; rw [ef] at z2
  have q1 := zf_cmp (by decide) z1; have q2 := zf_cmp (by decide) z2
  have e : t2.reg 0 = t1.reg 0 := eq_of_b32 a2 a1 (by rw [q1, q2])
  rw [e0, s0, ef, sf, e]
  exact ⟨rfl, rfl⟩

/-- 0x28CF, TEST EAX, EAX (IO-INFO's check of the GHCB's answer): r0 to r0j. -/
theorem s_testax (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 2 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.k (.alu .test .d (.reg 0) (.reg 0)), 2)) (hkN : kindAt N = .r0)
    (hk2 : kindAt (N + 2) = .r0j) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h2, -⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, -, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_test (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) 0 (.inl rfl))
  obtain ⟨-, s2, sf⟩ := fr_self (fr_test (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) 0 (.inl rfl)) x1
  simp only [S.rf, rw_reg0, rw_reg2, rw_fl, if_true] at e2 ef s2 sf
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  refine ⟨by rw [e2, s2, h2], fun z1 z2 => ?_⟩
  rw [sf] at z1 ⊢; rw [ef] at z2 ⊢
  have q1 := zf_test z1; have q2 := zf_test z2
  exact fz_congr (by rw [q1, q2]) (by rw [q1, q2])

end sitesA

/-! ## The host's answers: VMGEXIT, RDMSR, PVALIDATE, a shared load; and MOV CR3 -/

section host
variable {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S}

/-- VMGEXIT, with the same GHCB MSR: to a place of kind `eq`. -/
theorem s_vmgexit (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 4 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.vmgexit, 4)) (hkN : kindAt N = .eqM) (hk2 : kindAt (N + 4) = .eq) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h0, h2, hf, hm⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  have x2 := known_exec (by rw [decode_ag c.ag]; exact hd) (by simp) c.h2
  rw [c.ag.rip, ag_rh c.ag h0 h2 hf, hm, fr_vmgexit, x1, Option.map_some, Option.some.injEq] at x2
  subst x2
  refine ⟨rh_ag _ _ _ _, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  exact ⟨rfl, rfl, rfl⟩

/-- RDMSR of the GHCB MSR: to a place of kind `c1`. -/
theorem s_rdmsr (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 2 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.rdmsr, 2)) (hkN : kindAt N = .eq) (hk2 : kindAt (N + 2) = .c1) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h0, h2, hf⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  have x2 := known_exec (by rw [decode_ag c.ag]; exact hd) (by simp) c.h2
  rw [c.ag.rip, ag_rh c.ag h0 h2 hf, fr_rdmsr, x1, Option.map_some, Option.some.injEq] at x2
  have x1' : exec H (t1.rip + .ofNat 2) (t1.rh t1.msr t1.st.host t1.st.hostMem) .rdmsr = some t1' := x1
  rw [show H = H.pv H.pvalidate from rfl, fr_rdmsr, x1, Option.map_some, Option.some.injEq] at x1'
  subst x2
  refine ⟨rw_ag _ _ _ _ _ _ _, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  have hlo : ∀ q : UInt64, (q &&& 0xFFFFFFFF).toNat < 2 ^ 32 := fun q => by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hhi : ∀ q : UInt64, (q >>> (32 : UInt64)).toNat < 2 ^ 32 := fun q => by
    rw [UInt64.toNat_shiftRight]; have := q.toNat_lt; simp only [show (32 : UInt64).toNat % 64 = 32 from rfl]
    rw [Nat.shiftRight_eq_div_pow]; omega
  have e0 : t1'.reg 0 = t1.msr &&& 0xFFFFFFFF := by rw [← x1']; simp
  have e2 : t1'.reg 2 = t1.msr >>> (32 : UInt64) := by rw [← x1']; simp
  refine ⟨⟨by rw [e0]; exact hlo _, by simp; exact hlo _⟩, ⟨by rw [e2]; exact hhi _, by simp; exact hhi _⟩, by simp⟩

/-- PVALIDATE, neither failing (or the run is ending): to a place of kind `eq`. -/
theorem s_pvalidate (c : Ctx H pv t1 t2 t1' t2') (hr : t1.rip = .ofNat (bA 0x1F2))
    (hd : decode t1.rip t1.fetch = some (.pvalidate, 4)) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by decide) (show kindAt (bA 0x1F2) = .eq by decide)
  obtain ⟨h0, h2, hf⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  have x2 := known_exec (by rw [decode_ag c.ag]; exact hd) (by simp) c.h2
  rw [c.ag.rip] at x2
  have hpf : ∀ {H' : Hw} {t t' : S}, t.rip = .ofNat (bA 0x1F2) → exec H' (t.rip + .ofNat 4) t .pvalidate = some t' → ¬ End0 t' →
      H'.pvalidate t.npv &&& 0xFFFFFFFF = 0 := by
    intro H' t t' hr' hx hn
    obtain ⟨hrp, hc⟩ := pv_res hx
    by_cases hne : H'.pvalidate t.npv &&& 0xFFFFFFFF = 0
    · exact hne
    exfalso; apply hn; left
    refine ⟨?_, ?_⟩
    · rw [hrp, hr', show (UInt64.ofNat (bA 0x1F2) + .ofNat 4) = .ofNat (blobAt + 0x1F6) from rfl, tn (by decide)]; simp
    · rw [hc hne, UInt64.and_assoc, show (0xFFFFFFFF : UInt64) &&& 0xFFFFFFFF = 0xFFFFFFFF from rfl]; exact hne
  have p1 := hpf hr x1 c.n1
  have p2 := hpf (by rw [c.ag.rip]; exact hr) (by rw [c.ag.rip]; exact x2) c.n2
  rw [show (H.pv pv).pvalidate = pv from rfl, c.ag.npv] at p2
  rw [ag_rh c.ag h0 h2 hf, fr_pvalidate p1 p2, x1, Option.map_some, Option.some.injEq] at x2
  subst x2
  refine ⟨rh_ag _ _ _ _, ?_⟩
  rw [(pv_res x1).1, hr, show (UInt64.ofNat (bA 0x1F2) + .ofNat 4) = .ofNat (blobAt + 0x1F6) from rfl, tn (by decide),
    show kindAt (blobAt + 0x1F6) = .eq by decide]
  exact ⟨rfl, rfl, rfl⟩

/-- MOV CR3, RAX. -/
theorem s_cr3 (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 3 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.wrcr 3 0, 3)) (hkN : kindAt N = .eq) (hk2 : kindAt (N + 3) = .eq) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h0, h2, hf⟩ := hk
  obtain ⟨hag, r2, r1, f2, f1, -, -⟩ := cr3_step c.ag (.inr h0) hd c.h1 c.h2
  refine ⟨hag, ?_⟩
  obtain ⟨sh, -, e⟩ := known_cr3 hd c.h1
  rw [e, show ({ t1 with rip := t1.rip + .ofNat 3, cr3 := t1.reg 0, st := { t1.st with shared := sh } } : S).rip.toNat = N + 3 from
    nxt hr rfl hN, hk2]
  rw [← e]
  exact ⟨by rw [r2, r1, h0], by rw [r2, r1, h2], by rw [f2, f1, hf]⟩

/-- A load of RAX from shared bytes (IO-INFO's reads of the GHCB): from `eq` or `r0`, to `r0`. -/
theorem s_ldsh (c : Ctx H pv t1 t2 t1' t2') {N : Nat} {disp : UInt64} (hr : t1.rip = .ofNat N) (hN : N + 8 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.k (.mov .q (.reg 0) (.mem ⟨none, none, disp, false⟩)), 8))
    (hkN : kindAt N = .eq ∨ kindAt N = .r0) (hk2 : kindAt (N + 8) = .r0) : Goal t1' t2' := by
  have hk := c.k; rw [hr, tn (by omega)] at hk
  have h2f : t2.reg 2 = t1.reg 2 ∧ t2.fl = t1.fl := by
    rcases hkN with e | e <;> rw [e] at hk
    · exact ⟨hk.2.1, hk.2.2⟩
    · exact hk
  have x1 := known_exec hd (by simp) c.h1
  have x2 := known_exec (by rw [decode_ag c.ag]; exact hd) (by simp) c.h2
  rw [c.ag.rip] at x2
  obtain ⟨hag, a2, af, b2, bf⟩ := ag_ldsh ⟨rfl, rfl⟩ c.ag x1 x2
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  exact ⟨by rw [b2, a2, h2f.1], by rw [bf, af, h2f.2]⟩

end host

/-! ## PUTS's loop over IO-INFO's answer -/

section puts
variable {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S}

/-- MOVZX EAX, byte [RSI], of private bytes: `r0` to `eq`. -/
theorem s_movzx (c : Ctx H pv t1 t2 t1' t2') {N : Nat} (hr : t1.rip = .ofNat N) (hN : N + 3 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.movzx 0 (.mem ⟨some 6, none, 0, false⟩), 3)) (hkN : kindAt N = .r0)
    (hk2 : kindAt (N + 3) = .eq)
    (hld : exec H (t1.rip + .ofNat 3) t1 (.movzx 0 (.mem ⟨some 6, none, 0, false⟩)) = some t1' → LdP t1 t1') : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h2, hf⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (hld x1)
    (fr_movzx0 (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) 0)
  obtain ⟨-, s2, sf⟩ := fr_self (fr_movzx0 (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) 0) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  exact ⟨e0, by rw [e2, s2, h2], by rw [ef, sf, hf]⟩

/-- INC or DEC of a register but RAX and RDX, with the same flags: kind `r0` to `r0`. -/
theorem s_inc (c : Ctx H pv t1 t2 t1' t2') {N len : Nat} {inc : Bool} {w : Keyproof.W} {d : Nat} (hdd : d ≠ 0 ∧ d ≠ 2)
    (hw : w ≠ .b) (hr : t1.rip = .ofNat N) (hN : N + len < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.k (.incdec inc w (.reg d)), len)) (hkN : kindAt N = .r0)
    (hk2 : kindAt (N + len) = .r0) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h2, hf⟩ := hk
  have x1 := known_exec hd (by simp) c.h1
  have hfr := fr_incr (H := H) (next := t1.rip + .ofNat len) (s := t1) (a := t2.reg 0) (b := t2.reg 2) inc w d hdd hw
  rw [← hf] at hfr
  obtain ⟨-, hag, -, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl) hfr
  obtain ⟨-, s2, -⟩ := fr_self (fr_incr (a := t1.reg 0) (b := t1.reg 2) inc w d hdd hw) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  exact ⟨by rw [e2, s2, h2], ef⟩

end puts

/-! ## STOP's sites -/

section stop
variable {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S}

/-- A step to a place of kind `x`, where nothing is asked of RAX, RDX and the flags. -/
theorem to_x (c : Ctx H pv t1 t2 t1' t2') {i : I} {len : Nat} (hd : decode t1.rip t1.fetch = some (i, len))
    (hw : ∀ q, i ≠ .wrcr 3 q) (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate) (hnw : i ≠ .wrmsr)
    (hld : exec H (t1.rip + .ofNat len) t1 i = some t1' → LdP t1 t1') {A B : S → UInt64} {F : S → Keyproof.Flags}
    (hfr : exec H (t1.rip + .ofNat len) (t1.rf (t2.reg 0) (t2.reg 2) t2.fl) i =
      (exec H (t1.rip + .ofNat len) t1 i).map (fun s' => s'.rf (A s') (B s') (F s')))
    (hk2 : exec H (t1.rip + .ofNat len) t1 i = some t1' → kindAt t1'.rip.toNat = .x) : Goal t1' t2' := by
  have x1 := known_exec hd hw c.h1
  obtain ⟨-, hag, -⟩ := fr_step c.ag hd hw hn hnw c.h1 c.h2 (hld x1) hfr
  exact ⟨hag, by rw [hk2 x1]; trivial⟩

theorem lowbyte (a : UInt64) (v : UInt8) : ((a &&& 0xFFFFFFFFFFFFFF00) ||| v.toUInt64) &&& 0xFF = v.toUInt64 &&& 0xFF := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right, BitVec.and_assoc]
  have : (0xFFFFFFFFFFFFFF00 : UInt64).toBitVec &&& (0xFF : UInt64).toBitVec = 0 := by decide
  rw [this, show (0 : BitVec 64) = 0#64 from rfl, BitVec.and_zero, BitVec.zero_or]

/-- A stub's MOV AL, v: `x` to `xa`. -/
theorem s_stub0 (c : Ctx H pv t1 t2 t1' t2') {N : Nat} {v : UInt8} (hr : t1.rip = .ofNat N) (hN : N + 2 < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (.movR8 0 v, 2)) (hk2 : kindAt (N + 2) = .xa) : Goal t1' t2' := by
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, -⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_al (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) v)
  obtain ⟨s0, -⟩ := fr_self (fr_al (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) v) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  show t2'.reg 0 &&& 0xFF = t1'.reg 0 &&& 0xFF
  rw [e0, s0, lowbyte, lowbyte]

/-- 0x19702, MOVZX R12D, AL: `xa` to `x`. -/
theorem s_movzxAl (c : Ctx H pv t1 t2 t1' t2') (hr : t1.rip = .ofNat 0x19702)
    (hd : decode t1.rip t1.fetch = some (.movzx 12 (.reg 0), 4)) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by decide) (show kindAt 0x19702 = .xa by decide)
  have x1 := known_exec hd (by simp) c.h1
  exact to_x c hd (by simp) (by simp) (by simp) (fun x => ldp_noLoad _ _ _ x rfl) (fr_movzxAl hk)
    (fun x => by rw [nxt hr (exec_rip _ _ _ x rfl) (by decide)]; decide)

/-- An ALU operation on a register but RAX and RDX: its flags are of what both have. -/
theorem s_alu (c : Ctx H pv t1 t2 t1' t2') {N len : Nat} {k : Keyproof.Alu} {w : Keyproof.W} {d : Nat} {o : Keyproof.Opd}
    (hdd : d ≠ 0 ∧ d ≠ 2) (hw : w ≠ .b) (ho : o = .imm 0 ∨ o = .reg d ∨ ∃ v, o = .imm v) (hr : t1.rip = .ofNat N)
    (hN : N + len < 2 ^ 64) (hd : decode t1.rip t1.fetch = some (.k (.alu k w (.reg d) o), len)) (k0 k1 : Kd)
    (hkN : kindAt N = k0) (hk2 : kindAt (N + len) = k1)
    (himp : ∀ s1 s2 : S, k0.holds s1 s2 → s2.reg 0 = s1.reg 0 ∨ k1 = .y ∨ k1 = .eq) (hk1 : k1 = .y ∨ k1 = .z2 ∨ k1 = .eq)
    (hz : k1 = .eq → ∀ s1 s2 : S, k0.holds s1 s2 → s2.reg 0 = s1.reg 0 ∧ s2.reg 2 = s1.reg 2) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  have x1 := known_exec hd (by simp) c.h1
  have hnl : noLoad (.k (.alu k w (.reg d) o)) = true := by rcases ho with rfl | rfl | ⟨v, rfl⟩ <;> rfl
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 hnl)
    (fr_alu (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) k w d o hdd hw ho)
    -- (no load: o is a register or a constant)
  obtain ⟨s0, s2, -⟩ := fr_self (fr_alu (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) k w d o hdd hw ho) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  try simp only [S.rf, rw_reg0, rw_reg2] at e0 e2 s0 s2
  rcases hk1 with rfl | rfl | rfl
  · exact ef
  · rcases himp _ _ hk with h | h | h
    · exact ⟨by rw [e0, s0, h], ef⟩
    · cases h
    · cases h
  · obtain ⟨h0, h2⟩ := hz rfl _ _ hk
    exact ⟨by rw [e0, s0, h0], by rw [e2, s2, h2], ef⟩

/-- XOR EAX, EAX or XOR EDX, EDX. -/
theorem s_xor (c : Ctx H pv t1 t2 t1' t2') {N : Nat} {r : Nat} (hr0 : r = 0 ∨ r = 2) (hr : t1.rip = .ofNat N)
    (hN : N + 2 < 2 ^ 64) (hd : decode t1.rip t1.fetch = some (.k (.alu .xor .d (.reg r) (.reg r)), 2)) (k0 k1 : Kd)
    (hkN : kindAt N = k0) (hk2 : kindAt (N + 2) = k1)
    (h : ∀ s1 s2 s1' s2' : S, k0.holds s1 s2 → (r = 0 → s1'.reg 0 = 0 ∧ s2'.reg 0 = 0) →
      (r = 2 → s1'.reg 2 = 0 ∧ s2'.reg 2 = 0 ∧ s1'.reg 0 = s1.reg 0 ∧ s2'.reg 0 = s2.reg 0) → k1.holds s1' s2') : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  have x1 := known_exec hd (by simp) c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd (by simp) (by simp) (by simp) c.h1 c.h2 (ldp_noLoad _ _ _ x1 rfl)
    (fr_xor (a := t2.reg 0) (b := t2.reg 2) (f := t2.fl) r hr0)
  obtain ⟨s0, s2, sf⟩ := fr_self (fr_xor (a := t1.reg 0) (b := t1.reg 2) (f := t1.fl) r hr0) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 rfl) hN, hk2]
  try simp only [S.rf, rw_reg0, rw_reg2, rw_fl] at e0 e2 ef s0 s2 sf
  refine h _ _ _ _ hk (fun e => ?_) (fun e => ?_)
  · subst e; simp only [if_true] at e0 s0 ef sf; exact ⟨s0, e0⟩
  · subst e; simp only [if_true, show (2 : Nat) ≠ 0 by decide, if_false] at e0 s0 e2 s2
    exact ⟨s2, e2, s0, e0⟩

/-- MOV EAX, a register or a constant: RAX the same after; `r0` to `eq`. -/
theorem s_setax (c : Ctx H pv t1 t2 t1' t2') {N len : Nat} {i : I} (hr : t1.rip = .ofNat N) (hN : N + len < 2 ^ 64)
    (hd : decode t1.rip t1.fetch = some (i, len)) (hi : noLoad i = true ∧ isCF i = false)
    (hw : ∀ q, i ≠ .wrcr 3 q) (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate) (hnw : i ≠ .wrmsr)
    (hfr : ∀ a b f, exec H (t1.rip + .ofNat len) (t1.rf a b f) i = (exec H (t1.rip + .ofNat len) t1 i).map (fun s' => s'.rf (s'.reg 0) b f))
    (hkN : kindAt N = .r0) (hk2 : kindAt (N + len) = .eq) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨h2, hf⟩ := hk
  have x1 := known_exec hd hw c.h1
  obtain ⟨-, hag, e0, e2, ef⟩ := fr_step c.ag hd hw hn hnw c.h1 c.h2 (ldp_noLoad _ _ _ x1 hi.1) (hfr _ _ _)
  obtain ⟨-, s2, sf⟩ := fr_self (hfr _ _ _) x1
  refine ⟨hag, ?_⟩
  rw [nxt hr (exec_rip _ _ _ x1 hi.2) hN, hk2]
  exact ⟨e0, by rw [e2, s2, h2], by rw [ef, sf, hf]⟩

/-- A conditional jump with the same flags, both places of kind `k`. -/
theorem s_jcc (c : Ctx H pv t1 t2 t1' t2') {N len cc : Nat} {T : UInt64} (k : Kd) (hk0 : k ≠ .eqM) (hr : t1.rip = .ofNat N)
    (hN : N + len < 2 ^ 64) (hd : decode t1.rip t1.fetch = some (.k (.jcc cc T), len)) (hkN : kindAt N = k)
    (hf : k.holds t1 t2 → t2.fl = t1.fl) (hkT : kindAt T.toNat = k) (hk2 : kindAt (N + len) = k) : Goal t1' t2' := by
  have hk := hk_at c.k hr (by omega) hkN
  obtain ⟨e1, e2⟩ := jcc_both c hd
  rw [hf hk] at e2
  subst e1 e2
  refine ⟨ag_jmp c.ag _, ?_⟩
  by_cases h : Keyproof.cond t1.fl cc
  · simp only [h, if_true]; rw [hkT]; exact holds_keep hk0 hk rfl rfl rfl rfl rfl rfl
  · have e : (t1.rip + UInt64.ofNat len).toNat = N + len := by
      rw [hr, UInt64.toNat_add, tn (by omega), tn (by omega), Nat.mod_eq_of_lt hN]
    simp only [h, Bool.false_eq_true, if_false, e, hk2]
    exact holds_keep hk0 hk rfl rfl rfl rfl rfl rfl

end stop

end Shim.Proof.C
