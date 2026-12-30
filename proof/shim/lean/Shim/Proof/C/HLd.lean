import Shim.Proof.C.HBase

/-!
# C: which instructions load, and where the next instruction is

`noLoad`: instructions that load nothing (their record has stores only), so their loads are of private bytes trivially
(`ldp_noLoad`).  `isCF`: the instructions that may go elsewhere than the next instruction; for the others RIP is the next
(`rip_next`).
-/

namespace Keyproof
open Shim.Proof.C (obind_some)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

def Opd.isMem : Keyproof.Opd → Bool
  | .mem _ => true
  | _ => false

/-- Keyproof's instructions that load nothing. -/
def kNoLoad : Keyproof.I → Bool
  | .mov _ _ s => !s.isMem
  | .alu _ _ d s => !d.isMem && !s.isMem
  | .shift _ _ d _ => !d.isMem
  | .incdec _ _ d => !d.isMem
  | .pop _ | .ret | .movdquLd _ _ | .movqLd _ _ => false
  | _ => true

def kCF : I → Bool
  | .jcc _ _ | .jmp _ | .call _ | .ret => true
  | _ => false

theorem get_noMem {c : C} {next : UInt64} {w : W} {o : Opd} {v : Nat} {e : List Acc} (h : c.get next w o = some (v, e))
    (hn : o.isMem = false) : e = [] := by
  cases o with
  | reg r => simp only [C.get, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | imm r => simp only [C.get, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | mem a => simp [Opd.isMem] at hn

theorem st_writes {c c' : C} {a : UInt64} {n v : Nat} {e : List Acc} (h : c.st a n v = some (c', e)) : ∀ x ∈ e, x.write = true := by
  unfold C.st at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; rfl
  · simp at h

theorem put_writes {c c' : C} {next : UInt64} {w : W} {d : Opd} {v : Nat} {e : List Acc} (h : c.put next w d v = some (c', e)) :
    ∀ x ∈ e, x.write = true := by
  cases d with
  | reg r => simp only [C.put, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | imm r => simp [C.put] at h
  | mem a => exact st_writes h

/-- **An instruction of keyproof's that loads nothing stores only.** -/
theorem kexec_writes (H : Keyproof.Hw) (next : UInt64) (c : C) (i : I) {c' : C} {e : List Acc}
    (h : exec H next c i = some (c', e)) (hn : kNoLoad i = true) : ∀ x ∈ e, x.write = true := by
  cases i with
  | mov w d s =>
    simp only [exec] at h
    obtain ⟨⟨v, e1⟩, hg, h⟩ := obind_some h
    obtain ⟨⟨c3, e2⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, get_noMem hg (by simpa [kNoLoad] using hn)]
    simpa using put_writes hq
  | lea d a => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | alu k w d s =>
    simp only [kNoLoad, Bool.and_eq_true, Bool.not_eq_true'] at hn
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    obtain ⟨⟨b, eb⟩, hgb, h⟩ := obind_some h
    rw [get_noMem hga hn.1] at h; rw [get_noMem hgb hn.2] at h
    revert h; generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av; obtain ⟨ov, f⟩ := av
    cases ov with
    | none => intro h; simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
    | some v =>
      intro h; obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simpa using put_writes hq
  | shift k w d n =>
    simp only [kNoLoad, Bool.not_eq_true'] at hn
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    rw [get_noMem hga hn] at h
    revert h
    cases w <;> simp only [reduceCtorEq, if_false, if_true] <;>
    · split
      · intro h; obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simpa using put_writes hq
      · intro h; obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simpa using put_writes hq
  | incdec inc w d =>
    simp only [kNoLoad, Bool.not_eq_true'] at hn
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, get_noMem hga hn]; simpa using put_writes hq
  | push s =>
    simp only [exec] at h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact st_writes hq
  | pop d => cases hn
  | call t =>
    simp only [exec] at h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact st_writes hq
  | ret => cases hn
  | jmp t => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | jcc cc t => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | setcc cc d => simp only [exec] at h; exact put_writes h
  | movdquLd d a => cases hn
  | movdquSt a s => simp only [exec] at h; exact st_writes h
  | movqLd d a => cases hn
  | xop k d s imm =>
    cases k <;> (simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp)
  | pslldq d n => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | pmovmskb d s => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp


theorem st_rip {c c' : C} {a : UInt64} {n v : Nat} {e : List Acc} (h : c.st a n v = some (c', e)) : c'.rip = c.rip := by
  unfold C.st at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
  · simp at h

theorem put_rip {c c' : C} {next : UInt64} {w : W} {d : Opd} {v : Nat} {e : List Acc} (h : c.put next w d v = some (c', e)) :
    c'.rip = c.rip := by
  cases d with
  | reg r => simp only [C.put, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; split <;> rfl
  | imm r => simp [C.put] at h
  | mem a => simp only [C.put] at h; exact st_rip h

/-- **Keyproof's instructions but the jumps, calls and returns go on to the next.** -/
theorem kexec_rip (H : Keyproof.Hw) (next : UInt64) (c : C) (i : I) {c' : C} {e : List Acc}
    (h : exec H next c i = some (c', e)) (hn : kCF i = false) : c'.rip = next := by
  cases i with
  | mov w d s =>
    simp only [exec] at h
    obtain ⟨⟨v, e1⟩, hg, h⟩ := obind_some h
    obtain ⟨⟨c3, e2⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, put_rip hq]
  | lea d a => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | alu k w d s =>
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    obtain ⟨⟨b, eb⟩, hgb, h⟩ := obind_some h
    revert h; generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av; obtain ⟨ov, f⟩ := av
    cases ov with
    | none => intro h; simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
    | some v =>
      intro h; obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact put_rip hq
  | shift k w d n =>
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    revert h
    cases w <;> simp only [reduceCtorEq, if_false, if_true] <;>
    · split
      · intro h; obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact put_rip hq
      · intro h; obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact put_rip hq
  | incdec inc w d =>
    simp only [exec] at h
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact put_rip hq
  | push s =>
    simp only [exec] at h
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact st_rip hq
  | pop d =>
    simp only [exec] at h
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | call t => cases hn
  | ret => cases hn
  | jmp t => cases hn
  | jcc cc t => cases hn
  | setcc cc d => simp only [exec] at h; exact put_rip h
  | movdquLd d a =>
    simp only [exec] at h
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | movdquSt a s => simp only [exec] at h; exact st_rip h
  | movqLd d a =>
    simp only [exec] at h
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | xop k d s imm =>
    cases k <;> (simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl)
  | pslldq d n => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | pmovmskb d s => simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl

end Keyproof

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The shim's instructions that load nothing. -/
def noLoad : I → Bool
  | .k i => Keyproof.kNoLoad i
  | .movzx _ (.mem _) => false
  | .lgdt _ | .lidt _ => false
  | .rep k => !k.moves
  | _ => true

/-- Instructions that may not go on to the next. -/
def isCF : I → Bool
  | .k (.jcc _ _) | .k (.jmp _) | .k (.call _) | .k .ret | .jmpR _ | .rep _ => true
  | _ => false

theorem wr_writes {s : S} {a : UInt64} {n v : Nat} {e : List Keyproof.Acc} (h : s.wr a n v = some e) : ∀ x ∈ e, x.write = true := by
  unfold S.wr at h; split at h
  · simp only [Option.some.injEq] at h; rw [← h]; intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; rfl
  · simp at h

/-- The new records of a step: the instruction at `s`'s accesses `e`. -/
theorem ldp_of {s s' : S} {e : List Keyproof.Acc} (hl : s'.log = s.log ++ recs s e)
    (h : ∀ x ∈ e, x.write = false → s.st.shared x.addr = false) : LdP s s' := by
  intro t ht r hr hw
  rw [hl] at ht
  have := List.append_cancel_left ht
  rw [← this] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact h x hx hw

theorem ldp_same {s s' : S} (hl : s'.log = s.log) : LdP s s' := ldp_of (e := []) (by rw [hl]; simp [recs]) (by simp)

theorem ldp_writes {s s' : S} {e : List Keyproof.Acc} (hl : s'.log = s.log ++ recs s e) (h : ∀ x ∈ e, x.write = true) :
    LdP s s' := ldp_of hl fun x hx hw => by rw [h x hx] at hw; cases hw

/-- **An instruction that loads nothing loads no shared byte.** -/
theorem ldp_noLoad (H : Hw) (next : UInt64) {s s' : S} (ins : I) (h : exec H next s ins = some s') (hn : noLoad ins = true) :
    LdP s s' := by
  cases ins with
  | k i =>
    simp only [exec] at h
    split at h
    · simp at h
    · obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ldp_writes rfl (Keyproof.kexec_writes H.k next s.kc i h2 hn)
  | movR8 d v => simp only [exec] at h; split at h <;> simp_all <;> (subst h; exact ldp_same rfl)
  | aluA k w v =>
    simp only [exec] at h
    revert h; generalize Keyproof.aluVal _ _ _ _ _ = av; obtain ⟨res, f⟩ := av
    cases res <;> (intro h; simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl)
  | movzx d o =>
    cases o with
    | reg r => simp only [exec, Option.some.injEq] at h; subst h; exact ldp_same rfl
    | imm r => simp [exec] at h
    | mem a => cases hn
  | rot left d n =>
    simp only [exec] at h; split at h <;> (simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl)
  | storeImm n a v =>
    simp only [exec] at h
    obtain ⟨e, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ldp_writes rfl (wr_writes h2)
  | cli => simp only [exec, Option.some.injEq] at h; subst h; exact ldp_same rfl
  | cld => simp only [exec, Option.some.injEq] at h; subst h; exact ldp_same rfl
  | hlt => simp only [exec, Option.some.injEq] at h; subst h; exact ldp_same rfl
  | rdcr d cr =>
    simp only [exec] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
      · split at h
        · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
        · split at h
          · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
          · simp at h
  | wrcr cr r =>
    simp only [exec] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
      · simp at h
  | lgdt a => cases hn
  | lidt a => cases hn
  | ltr r =>
    simp only [exec] at h
    split at h
    · simp at h
    · split at h
      · obtain ⟨-, h⟩ := ite_none_some h
        obtain ⟨e, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ldp_writes rfl (wr_writes h2)
      · simp at h
  | wrmsr =>
    simp only [exec] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
    · simp at h
  | rdmsr =>
    simp only [exec] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
    · simp at h
  | vmgexit =>
    simp only [exec] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
    · simp at h
  | pvalidate =>
    simp only [exec] at h; split at h
    · split at h <;> (simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl)
    · simp at h
  | jmpR r => simp only [exec, Option.some.injEq] at h; subst h; exact ldp_same rfl
  | rep k =>
    replace hn : k.moves = false := by cases k <;> first | rfl | cases hn
    simp only [exec] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact ldp_same rfl
      · simp only [hn, Bool.false_eq_true, if_false] at h
        obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ldp_writes (e := [] ++ e2) rfl (by simpa using wr_writes h2)

/-- **The shim's instructions but the jumps, calls, returns and REPs go on to the next.** -/
theorem exec_rip (H : Hw) (next : UInt64) {s s' : S} (ins : I) (h : exec H next s ins = some s') (hn : isCF ins = false) :
    s'.rip = next := by
  cases ins with
  | k i =>
    simp only [exec] at h
    split at h
    · simp at h
    · obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Keyproof.kexec_rip H.k next s.kc i h2 (by cases i <;> first | rfl | cases hn)
  | movR8 d v => simp only [exec] at h; split at h <;> simp_all <;> (subst h; rfl)
  | aluA k w v =>
    simp only [exec] at h
    revert h; generalize Keyproof.aluVal _ _ _ _ _ = av; obtain ⟨res, f⟩ := av
    cases res <;> (intro h; simp only [Option.some.injEq] at h; subst h; rfl)
  | movzx d o =>
    cases o with
    | reg r => simp only [exec, Option.some.injEq] at h; subst h; rfl
    | imm r => simp [exec] at h
    | mem a =>
      simp only [exec] at h
      obtain ⟨⟨v, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  | rot left d n =>
    simp only [exec] at h; split at h <;> (simp only [Option.some.injEq] at h; subst h; rfl)
  | storeImm n a v =>
    simp only [exec] at h
    obtain ⟨e, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | cli => simp only [exec, Option.some.injEq] at h; subst h; rfl
  | cld => simp only [exec, Option.some.injEq] at h; subst h; rfl
  | hlt => simp only [exec, Option.some.injEq] at h; subst h; rfl
  | rdcr d cr =>
    simp only [exec] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · simp at h
  | wrcr cr r =>
    simp only [exec] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h
  | lgdt a =>
    simp only [exec] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  | lidt a =>
    simp only [exec] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  | ltr r =>
    simp only [exec] at h
    split at h
    · simp at h
    · split at h
      · obtain ⟨-, h⟩ := ite_none_some h
        obtain ⟨e, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      · simp at h
  | wrmsr =>
    simp only [exec] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  | rdmsr =>
    simp only [exec] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  | vmgexit =>
    simp only [exec] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp at h
  | pvalidate =>
    simp only [exec] at h; split at h
    · split at h <;> (simp only [Option.some.injEq] at h; subst h; rfl)
    · simp at h
  | jmpR r => cases hn
  | rep k => cases hn

end Shim.Proof.C
