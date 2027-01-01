import Shim.Proof.C.HDec

/-!
# C: frames -- the twins' instructions with RAX, RDX or the flags other than the first run's

`S.rf s a b f`: `s` with RAX `a`, RDX `b` and the flags `f`.  For each form of instruction where the twins' RAX, RDX or flags may
differ: what it does with them other (the result's, as a function of the first run's).
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- `s` with RAX, RDX and the flags `a`, `b`, `f`. -/
def _root_.Shim.S.rf (s : S) (a b : UInt64) (f : Keyproof.Flags) : S := s.rw a b f s.msr s.st.host s.st.hostMem

@[simp] theorem aluVal_cmp1 (w : Keyproof.W) (x y : Nat) (u : Bool) : (Keyproof.aluVal .cmp w x y u).1 = none := rfl
@[simp] theorem aluVal_test1 (w : Keyproof.W) (x y : Nat) (u : Bool) : (Keyproof.aluVal .test w x y u).1 = none := rfl

@[simp] theorem aluVal_xor1 (w : Keyproof.W) (x : Nat) (u : Bool) : (Keyproof.aluVal .xor w x x u).1 = some 0 := by
  simp [Keyproof.aluVal]

variable {H : Hw} {next : UInt64} {s : S} {a b : UInt64} {f : Keyproof.Flags}

macro "frs" : tactic => `(tactic| (simp [exec, Keyproof.exec, isSse, S.rf, S.rw, S.rh, S.after, S.kc, S.sseOn, S.set,
  Keyproof.C.get, Keyproof.C.put, Keyproof.C.set, Keyproof.C.setX, Keyproof.C.ld, Keyproof.C.st, Keyproof.C.ea, S.ld,
  Keyproof.C.flags, S.see, S.ok, *] <;> (try split) <;> (try simp) <;> (try split) <;> (try simp) <;> (try (refine ⟨?_, ?_⟩)) <;>
  (try (funext q; by_cases hq0 : q = 0 <;> by_cases hq2 : q = 2 <;> by_cases hq4 : q = 4 <;> (try by_cases hqd : q = d) <;> simp_all <;> (try (intro e; subst e; simp_all)))) <;> (try rfl)))

theorem fr_jmp (t : UInt64) : exec H next (s.rf a b f) (.k (.jmp t)) = (exec H next s (.k (.jmp t))).map (·.rf a b f) := by frs
theorem fr_call (t : UInt64) : exec H next (s.rf a b f) (.k (.call t)) = (exec H next s (.k (.call t))).map (·.rf a b f) := by frs
theorem fr_ret : exec H next (s.rf a b f) (.k .ret) = (exec H next s (.k .ret)).map (·.rf a b f) := by frs
theorem fr_ld4 (d : Nat) (disp : UInt64) (hd : d ≠ 0 ∧ d ≠ 2) :
    exec H next (s.rf a b f) (.k (.mov .q (.reg d) (.mem ⟨some 4, none, disp, false⟩))) =
      (exec H next s (.k (.mov .q (.reg d) (.mem ⟨some 4, none, disp, false⟩)))).map (·.rf a b f)   := by
  obtain ⟨hd0, hd2⟩ := hd
  frs
theorem fr_ldr (d : Nat) (disp : UInt64) (hd : d ≠ 0 ∧ d ≠ 2) :
    exec H next (s.rf a b f) (.k (.mov .q (.reg d) (.mem ⟨none, none, disp, true⟩))) =
      (exec H next s (.k (.mov .q (.reg d) (.mem ⟨none, none, disp, true⟩)))).map (·.rf a b f)   := by
  obtain ⟨hd0, hd2⟩ := hd
  frs
theorem fr_lea (d : Nat) (disp : UInt64) (hd : d ≠ 0 ∧ d ≠ 2) :
    exec H next (s.rf a b f) (.k (.lea d ⟨none, none, disp, true⟩)) = (exec H next s (.k (.lea d ⟨none, none, disp, true⟩))).map (·.rf a b f)   := by
  obtain ⟨hd0, hd2⟩ := hd
  frs
theorem fr_pxor (d x : Nat) (imm : UInt8) :
    exec H next (s.rf a b f) (.k (.xop .pxor d x imm)) = (exec H next s (.k (.xop .pxor d x imm))).map (·.rf a b f) := by
  frs
theorem fr_movR8 (d : Nat) (v : UInt8) (hd : d ≠ 0 ∧ d ≠ 2) :
    exec H next (s.rf a b f) (.movR8 d v) = (exec H next s (.movR8 d v)).map (·.rf a b f)   := by
  obtain ⟨hd0, hd2⟩ := hd
  frs
theorem fr_cli : exec H next (s.rf a b f) .cli = (exec H next s .cli).map (·.rf a b f) := by frs
theorem fr_cld : exec H next (s.rf a b f) .cld = (exec H next s .cld).map (·.rf a b f) := by frs
theorem fr_rdcr (d : Nat) (hd : d ≠ 0 ∧ d ≠ 2) :
    exec H next (s.rf a b f) (.rdcr d 2) = (exec H next s (.rdcr d 2)).map (·.rf a b f)   := by
  obtain ⟨hd0, hd2⟩ := hd
  frs
theorem fr_jcc (cc : Nat) (t : UInt64) :
    exec H next (s.rf a b s.fl) (.k (.jcc cc t)) = (exec H next s (.k (.jcc cc t))).map (fun s' => s'.rf a b s'.fl) := by frs
theorem fr_incr (inc : Bool) (w : Keyproof.W) (d : Nat) (hd : d ≠ 0 ∧ d ≠ 2) (hw : w ≠ .b) :
    exec H next (s.rf a b s.fl) (.k (.incdec inc w (.reg d))) = (exec H next s (.k (.incdec inc w (.reg d)))).map (fun s' => s'.rf a b s'.fl) := by
  obtain ⟨hd0, hd2⟩ := hd
  cases w <;> simp at hw <;> frs
theorem fr_rot (left : Bool) (d n : Nat) (hd : d ≠ 0 ∧ d ≠ 2) :
    exec H next (s.rf a b s.fl) (.rot left d n) = (exec H next s (.rot left d n)).map (fun s' => s'.rf a b s'.fl) := by
  obtain ⟨hd0, hd2⟩ := hd
  frs
theorem fr_alu (k : Keyproof.Alu) (w : Keyproof.W) (d : Nat) (o : Keyproof.Opd) (hd : d ≠ 0 ∧ d ≠ 2) (hw : w ≠ .b)
    (ho : o = .imm 0 ∨ o = .reg d ∨ ∃ v, o = .imm v) :
    exec H next (s.rf a b f) (.k (.alu k w (.reg d) o)) = (exec H next s (.k (.alu k w (.reg d) o))).map (fun s' => s'.rf a b s'.fl) := by
  obtain ⟨hd0, hd2⟩ := hd
  rcases ho with rfl | rfl | ⟨v, rfl⟩ <;> cases w <;> simp at hw <;> cases k <;> frs
theorem fr_mov0r (w : Keyproof.W) (r : Nat) (hr : r ≠ 0 ∧ r ≠ 2) (hw : w ≠ .b) :
    exec H next (s.rf a b f) (.k (.mov w (.reg 0) (.reg r))) = (exec H next s (.k (.mov w (.reg 0) (.reg r)))).map (fun s' => s'.rf (s'.reg 0) b f) := by
  obtain ⟨hr0, hr2⟩ := hr
  cases w <;> simp at hw <;> frs
theorem fr_mov0i (w : Keyproof.W) (v : UInt64) (hw : w ≠ .b) :
    exec H next (s.rf a b f) (.k (.mov w (.reg 0) (.imm v))) = (exec H next s (.k (.mov w (.reg 0) (.imm v)))).map (fun s' => s'.rf (s'.reg 0) b f) := by
  cases w <;> simp at hw <;> frs
theorem fr_movzx0 (disp : UInt64) :
    exec H next (s.rf a b f) (.movzx 0 (.mem ⟨some 6, none, disp, false⟩)) =
      (exec H next s (.movzx 0 (.mem ⟨some 6, none, disp, false⟩))).map (fun s' => s'.rf (s'.reg 0) b f) := by frs
/-! ## Those that read RAX, RDX or the flags -/

/-- The flags a CMP or TEST of 32 bits leaves, of `a` and `b` (keyproof's `alu`). -/
def fz (k : Keyproof.Alu) (H : Hw) (a b : Nat) : Keyproof.Flags :=
  (Keyproof.aluVal k .d (a % Keyproof.mask .d) (b % Keyproof.mask .d)
    (H.k.undef Keyproof.undefAluAf (.ofNat (a % Keyproof.mask .d)) (.ofNat (b % Keyproof.mask .d)))).2
/-- Those of the shim's `aluA` with EAX `a`. -/
def fzA (k : Keyproof.Alu) (H : Hw) (a : Nat) (v : UInt64) : Keyproof.Flags :=
  (Keyproof.aluVal k .d (a % Keyproof.mask .d) v.toNat (H.undef Keyproof.undefAluAf (.ofNat (a % Keyproof.mask .d)) v)).2

theorem fr_aluA_cmp (v : UInt64) : exec H next (s.rf a b f) (.aluA .cmp .d v) =
    (exec H next s (.aluA .cmp .d v)).map (fun s' => s'.rf a b (fzA .cmp H a.toNat v)) := by
  simp [exec, S.rf, S.rw, S.rh, fzA, Keyproof.aluVal]
theorem fr_aluA_and (v : UInt64) : exec H next (s.rf a b f) (.aluA .and .d v) =
    (exec H next s (.aluA .and .d v)).map (fun s' => s'.rf (.ofNat ((a.toNat % Keyproof.mask .d) &&& v.toNat)) b (fzA .and H a.toNat v)) := by
  simp [exec, S.rf, S.rw, S.rh, fzA, Keyproof.aluVal, S.set]
  funext q; by_cases hq0 : q = 0 <;> by_cases hq2 : q = 2 <;> simp_all
theorem fr_cmp0 (v : UInt64) : exec H next (s.rf a b f) (.k (.alu .cmp .d (.reg 0) (.imm v))) =
    (exec H next s (.k (.alu .cmp .d (.reg 0) (.imm v)))).map (fun s' => s'.rf a b (fz .cmp H a.toNat v.toNat)) := by
  frs
theorem fr_test (r : Nat) (hr : r = 0 ∨ r = 2) : exec H next (s.rf a b f) (.k (.alu .test .d (.reg r) (.reg r))) =
    (exec H next s (.k (.alu .test .d (.reg r) (.reg r)))).map (fun s' => s'.rf a b
      (fz .test H (if r = 0 then a else b).toNat (if r = 0 then a else b).toNat)) := by
  rcases hr with rfl | rfl <;> frs
theorem fr_xor (r : Nat) (hr : r = 0 ∨ r = 2) : exec H next (s.rf a b f) (.k (.alu .xor .d (.reg r) (.reg r))) =
    (exec H next s (.k (.alu .xor .d (.reg r) (.reg r)))).map (fun s' => s'.rf (if r = 0 then 0 else a) (if r = 2 then 0 else b)
      (fz .xor H (if r = 0 then a else b).toNat (if r = 0 then a else b).toNat)) := by
  rcases hr with rfl | rfl <;> frs
theorem fr_al (v : UInt8) : exec H next (s.rf a b f) (.movR8 0 v) =
    (exec H next s (.movR8 0 v)).map (fun s' => s'.rf ((a &&& 0xFFFFFFFFFFFFFF00) ||| v.toUInt64) b f) := by
  frs
theorem fr_movzxAl (ha : a &&& 0xFF = s.reg 0 &&& 0xFF) : exec H next (s.rf a b f) (.movzx 12 (.reg 0)) =
    (exec H next s (.movzx 12 (.reg 0))).map (·.rf a b f) := by
  frs
theorem fr_incm (disp : UInt64) : exec H next (s.rf a b f) (.k (.incdec true .q (.mem ⟨none, none, disp, true⟩))) =
    (exec H next s (.k (.incdec true .q (.mem ⟨none, none, disp, true⟩)))).map (fun s' => s'.rf a b { s'.fl with cf := f.cf }) := by
  frs
theorem ex_jcc (cc : Nat) (t : UInt64) :
    exec H next s (.k (.jcc cc t)) = some { s.after [] with rip := if Keyproof.cond s.fl cc then t else next } := by
  simp [exec, Keyproof.exec, isSse, S.kc]; rfl
/-! ## Those that read the host: the MSR, PVALIDATE's code, a shared byte -/

section host
variable {pv : Nat → UInt64} {q : UInt64} {h : Nat → UInt64} {hm : Nat → UInt64 → UInt8}

theorem fr_rdmsr : exec (H.pv pv) next (s.rh q h hm) .rdmsr =
    (exec H next s .rdmsr).map (fun s' => s'.rw (q &&& 0xFFFFFFFF) (q >>> (32 : UInt64)) s'.fl q h hm) := by
  simp only [exec, rh_reg]
  by_cases hc : s.reg 1 &&& 4294967295 = 3221291312
  · simp only [hc, ite_true, Option.map_some, Option.some.injEq, S.set, S.rw, S.rh, S.mk.injEq, and_true, true_and]
    funext r; by_cases h0 : r = 0 <;> by_cases h2 : r = 2 <;> simp_all
  · simp [hc]

theorem fr_vmgexit : exec (H.pv pv) next (s.rh s.msr h hm) .vmgexit =
    (exec H next s .vmgexit).map (fun s' => s'.rh (h s.st.nexit) h hm) := by
  simp [exec, S.rh, Prim.vmgexitMsr]

theorem fr_pvalidate (h0 : H.pvalidate s.npv &&& 0xFFFFFFFF = 0) (h1 : pv s.npv &&& 0xFFFFFFFF = 0) :
    exec (H.pv pv) next (s.rh q h hm) .pvalidate = (exec H next s .pvalidate).map (·.rh q h hm) := by
  simp only [exec, rh_reg, show (s.rh q h hm).st.shared = s.st.shared from rfl, show (s.rh q h hm).st.rmp = s.st.rmp from rfl,
    show (s.rh q h hm).npv = s.npv from rfl, show (H.pv pv).pvalidate = pv from rfl]
  split
  · simp only [h0, h1, ne_eq, not_true_eq_false, ite_false, Option.map_some, Option.some.injEq]
    rfl
  · rfl

/-- PVALIDATE's result: RIP the next, RAX its code. -/
theorem pv_res {H' : Hw} {t t' : S} (h1 : exec H' next t .pvalidate = some t') :
    t'.rip = next ∧ (H'.pvalidate t.npv &&& 0xFFFFFFFF ≠ 0 → t'.reg 0 = H'.pvalidate t.npv &&& 0xFFFFFFFF) := by
  simp only [exec] at h1
  split at h1
  · split at h1
    · rename_i hc; simp only [Option.some.injEq] at h1; subst h1; simp [S.set]
    · rename_i hc; simp only [Option.some.injEq] at h1; subst h1; simp_all [S.set]
  · simp at h1

theorem movld_eq {H' : Hw} {t t' : S} {d : Nat} {m : Keyproof.Addr} (h1 : exec H' next t (.k (.mov .q (.reg d) (.mem m))) = some t') :
    ∃ v, t' = { t.after (ldAt (t.kc.ea next m) 8) with rip := next, reg := fun r => if r = d then .ofNat v else t.reg r } := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, ite_false] at h1
  obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
  simp only [Keyproof.exec] at h2
  obtain ⟨⟨v, e1⟩, hg, h2⟩ := obind_some h2
  obtain ⟨⟨c3, e3⟩, hq, h2⟩ := obind_some h2
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h2
  simp only [Keyproof.C.put, Option.some.injEq, Prod.mk.injEq] at hq
  simp only [Keyproof.C.get] at hg
  have he := ld_ldAt hg
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := hq
  subst he
  refine ⟨v % Keyproof.mask .q, ?_⟩
  simp [Keyproof.C.set, Keyproof.W.bits, S.kc, Keyproof.C.ea]

/-- **A load into RAX of shared bytes**, on twins: everything else stays the same. -/
theorem ag_ldsh {H1 H2 : Hw} {t1 t2 t1' t2' : S} {m : Keyproof.Addr} (hm : m.base = none ∧ m.index = none) (hag : Ag t1 t2)
    (h1 : exec H1 next t1 (.k (.mov .q (.reg 0) (.mem m))) = some t1')
    (h2 : exec H2 next t2 (.k (.mov .q (.reg 0) (.mem m))) = some t2') :
    Ag t1' t2' ∧ t1'.reg 2 = t1.reg 2 ∧ t1'.fl = t1.fl ∧ t2'.reg 2 = t2.reg 2 ∧ t2'.fl = t2.fl := by
  obtain ⟨v1, rfl⟩ := movld_eq h1
  obtain ⟨v2, rfl⟩ := movld_eq h2
  have hea : t2.kc.ea next m = t1.kc.ea next m := by
    simp [Keyproof.C.ea, S.kc, hm.1, hm.2]
  rw [hea]
  refine ⟨⟨rfl, fun r h0 h2' => ?_, hag.xmm, hag.intr, hag.df, hag.tf, hag.cr0, hag.cr2, hag.cr3, hag.cr4, hag.efer, hag.cs, hag.gdtr,
    hag.idtr, hag.tr, hag.nexit, hag.rmp, hag.trace, ?_, hag.shared, by simp [S.after, hag.nload], hag.seen, ?_, hag.npv⟩,
    by simp, rfl, by simp, rfl⟩
  · simp [h0, hag.reg r h0 h2']
  · simp only [S.after]; rw [hag.mem]
  · simp only [S.after, hag.log, hag.rip, hag.shared]


/-- **The twin step through a frame**: a step that maps RAX, RDX and the flags through `A`, `B`, `F`
gives run 2's step from run 1's. -/
theorem tw_step {H : Hw} {pv : Nat → UInt64} {t1 t1' : S} {i : I} {a b : UInt64} {f : Keyproof.Flags}
    {A B : S → UInt64} {F : S → Keyproof.Flags} (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8)
    (hfr : exec H next (t1.rf a b f) i = (exec H next t1 i).map (fun s' => s'.rf (A s') (B s') (F s')))
    (h1 : exec H next t1 i = some t1') (hld : LdP t1 t1') (hn : i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate) :
    exec (H.pv pv) next (t1.rw a b f q h hm) i =
      some (t1'.rw (A t1') (B t1') (F t1') (if i = .wrmsr then (t1'.rf (A t1') (B t1') (F t1')).msr else q) h hm) := by
  rw [h1, Option.map_some] at hfr
  have := exec_rh H pv next q h hm i hfr hld hn
  exact this

end host

end Shim.Proof.C
