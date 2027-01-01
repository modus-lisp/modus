import Shim.Proof.C.HPt

/-!
# C: the host twins, the loads of steps 0 to 5 and of the last step

Each instruction of `ldL` in the blob or the last step loads private bytes only (`LdP`): the handoff block, LOW-IMAGE, the secrets
and CPUID pages, the GDT and IDT words, the pages TAKE has just validated, the stack, the message, the kernel.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

variable {H : Hw} {s0 s s' : S} {next : UInt64}

/-- Narrow a point at a blob offset down to the constructors that are valid there. -/
syntax "ptsel " ident ident : tactic
macro_rules
  | `(tactic| ptsel $hv $ha) => `(tactic| (
      rcases pt_inv $hv $ha with e|⟨_,e,ho⟩|⟨_,e,ho⟩|⟨_,e,ho⟩|⟨_,e,ho⟩|⟨_,e⟩|⟨_,e⟩|⟨_,_,e⟩|⟨_,_,_,e⟩|⟨_,_,_,e,ho⟩|⟨_,_,e⟩|⟨_,_,e⟩|⟨c,_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,_,e⟩ <;>
      subst e <;>
      try (first
        | omega
        | (simp [Pt.valid, mainOffs, pdOffs, zapOffs, ioOffs, exitOffs, termOffs] at $hv:ident; done)
        | (cases c <;> simp [Pt.valid] at $hv:ident; done))))

theorem ldp_two {A B : UInt64} {n m : Nat} (hl : s'.log = s.log ++ recs s (ldAt A n ++ ldAt B m))
    (h1 : ∀ i < n, s.st.shared (A + .ofNat i) = false) (h2 : ∀ i < m, s.st.shared (B + .ofNat i) = false) : LdP s s' :=
  ldp_of hl fun x hx _ => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, e⟩ := ldAt_load hx; rw [e]; exact h1 i hi
    · obtain ⟨i, hi, e⟩ := ldAt_load hx; rw [e]; exact h2 i hi

theorem rep_ldp {k : Str} (h : exec H next s (.rep k) = some s') (hm : k.moves = true)
    (hn : ∀ i < k.size, s.st.shared (s.reg 6 + .ofNat i) = false) : LdP s s' := by
  rcases log_rep h hm with e | ⟨e2, hw, e⟩
  · exact ldp_same e
  · exact ldp_range e hw hn

/-- Of the range [lo, hi), not shared, with `A` in it as the low end of `n` bytes. -/
theorem nshR {A : UInt64} {n a : Nat} (hA : A = .ofNat a) (ha : a + n < 2 ^ 64) {lo hi : Nat} (h1 : lo ≤ a) (h2 : a + n ≤ hi)
    (hh : hi < 2 ^ 64) (h : ∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → s.st.shared x = false) :
    ∀ i < n, s.st.shared (A + .ofNat i) = false :=
  nsh_range (lo := lo) (hi := hi) (by rw [hA, tn (by omega)]; exact h1) (by rw [hA, tn (by omega)]; exact h2) hh h

section
variable (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s)
include hs hI

/-- 0x007, `MOV R15, [RDI+16]`: the handoff block's. -/
theorem ld_007 (hr : s.rip = .ofNat (bA 0x007))
    (hx : exec H next s (.k (.mov .q (.reg 15) (.mem ⟨some 7, none, 16, false⟩))) = some s') : LdP s s' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  have hreg := hI.regs
  simp only [RegsAt, mainRegs] at hreg
  rw [if_pos (by decide)] at hreg
  have hl := log_movld hx
  refine ldp_range hl (by simp) ?_
  have e : s.kc.ea next ⟨some 7, none, 16, false⟩ = .ofNat (Stage0.handoffAt + 16) := by
    simp only [Keyproof.C.ea, S.kc]; simp [hreg]
  rw [e]
  exact nshR rfl (by decide) (lo := 0x800000) (hi := 0xC000000) (by decide) (by decide) (by decide)
    (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

/-- 0x3F, REP MOVSB of LOW-IMAGE. -/
theorem ld_03F (hr : s.rip = .ofNat (bA 0x3F)) (hx : exec H next s (.rep .movsb) = some s') : LdP s s' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i i _
  have hreg := hI.regs
  simp only [RegsAt] at hreg
  have hi : i ≤ 0xA000 := by simpa [Pt.valid] using hv
  refine rep_ldp hx rfl ?_
  rw [hreg.1]
  exact nshR rfl (by simp only [Str.size, blobAt]; omega) (lo := 0x800000) (hi := 0xC000000) (by unfold blobAt; omega)
    (by unfold blobAt; simp [Str.size]; omega) (by decide) (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

/-- 0x93, REP MOVSQ of the secrets page. -/
theorem ld_093 (hr : s.rip = .ofNat (bA 0x93)) (hx : exec H next s (.rep .movsq) = some s') : LdP s s' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i i _
  have hreg := hI.regs
  simp only [RegsAt] at hreg
  have hi : i ≤ 512 := by simpa [Pt.valid] using hv
  refine rep_ldp hx rfl ?_
  rw [hreg.1]
  exact nshR rfl (by simp only [Str.size]; omega) (lo := 0x800000) (hi := 0xC000000) (by omega) (by simp [Str.size]; omega) (by decide)
    (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

/-- 0xB4, REP MOVSQ of the CPUID page. -/
theorem ld_0B4 (hr : s.rip = .ofNat (bA 0xB4)) (hx : exec H next s (.rep .movsq) = some s') : LdP s s' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i i _
  have hreg := hI.regs
  simp only [RegsAt] at hreg
  have hi : i ≤ 512 := by simpa [Pt.valid] using hv
  refine rep_ldp hx rfl ?_
  rw [hreg.1]
  exact nshR rfl (by simp only [Str.size]; omega) (lo := 0x800000) (hi := 0xC000000) (by omega) (by simp [Str.size]; omega) (by decide)
    (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

/-- 0x160 and 0x170, LGDT and LIDT of the words at 0x1A2B0 and 0x1A2C0. -/
theorem ld_lgdt {a : Keyproof.Addr} (hd : a.base = none ∧ a.index = none ∧ a.rel = false ∧ a.disp.toNat < 0x100000)
    (hx : exec H next s (.lgdt a) = some s' ∨ exec H next s (.lidt a) = some s') : LdP s s' := by
  have hl := log_lgdt hx
  have e : s.kc.ea next a = a.disp := by
    obtain ⟨⟨b, i, d, r⟩, -⟩ := (⟨a, rfl⟩ : ∃ x, x = a)
    rcases a with ⟨b, i, d, r⟩
    simp only at hd; obtain ⟨rfl, rfl, rfl, -⟩ := hd
    simp [Keyproof.C.ea, S.kc]
  rw [e] at hl
  have hlt := hd.2.2.2
  refine ldp_two hl ?_ ?_
  · exact nshR (a := a.disp.toNat) (by simp) (by omega) (lo := 0) (hi := 0x600000) (by omega) (by omega) (by decide)
      (fun x _ h2 => nsh_A hs hI (.inl h2))
  · exact nshR (a := a.disp.toNat + 2) (by apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, tn (by omega)]; simp; omega)
      (by omega) (lo := 0) (hi := 0x600000) (by omega) (by omega) (by decide) (fun x _ h2 => nsh_A hs hI (.inl h2))

/-- 0x204 and 0x209, TAKE's two reads of the page it has just validated. -/
theorem ld_take {o : Nat} {d : UInt64} (ho : o = 0x204 ∨ o = 0x209) (hd : d = 0 ∨ d = 4095) (hr : s.rip = .ofNat (bA o))
    (hx : exec H next s (.movzx 0 (.mem ⟨some 12, none, d, false⟩)) = some s') : LdP s s' := by
  have ha := rip_eq hI (by unfold bA blobAt; omega) hr
  obtain ⟨t, k, rfl⟩ := pt_tr hI.valid ha ho
  have hv := hI.valid
  have hkv : k < t.pages := by rcases ho with rfl | rfl <;> simp [Pt.valid] at hv <;> omega
  have hreg := hI.regs
  simp only [RegsAt] at hreg
  have hl := log_movzx hx
  refine ldp_range hl (by simp) ?_
  have e : s.kc.ea next ⟨some 12, none, d, false⟩ = .ofNat (t.lo + 0x1000 * k + d.toNat) := by
    simp only [Keyproof.C.ea, S.kc, hreg.1]
    apply UInt64.toNat_inj.mp
    have hpg := pages_size t
    have hlo : t.hi ≤ 0xA8000000 := by cases t <;> simp [TakeC.hi, ramEnd, blobAt]
    have : t.lo + 0x1000 * k + 0x1000 ≤ t.hi := by
      have := pages_size t; omega
    rcases hd with rfl | rfl <;> simp [UInt64.toNat_add, UInt64.toNat_ofNat'] <;> omega
  rw [e]
  have hdl : d.toNat ≤ 4095 := by rcases hd with rfl | rfl <;> decide
  have hle : t.lo + 0x1000 * k + 0x1000 ≤ t.hi := by have := pages_size t; omega
  have hhi : t.hi ≤ 0xA8000000 := by cases t <;> simp [TakeC.hi, ramEnd, blobAt]
  by_cases htl : t = .low
  · subst htl
    exact nshR rfl (by omega) (lo := 0) (hi := 0x600000) (by omega) (by simp [TakeC.hi] at hle; omega) (by decide)
      (fun x _ h2 => nsh_A hs hI (.inl h2))
  · have hp : 0x15D < posOf (.take t k o) := by cases t <;> simp_all [posOf, TakeC.at]
    exact nshR rfl (by omega) (lo := t.lo) (hi := t.hi) (by omega) (by omega) (by omega)
      (fun x h1 h2 => nsh_A2 hI hp (by
        unfold SharedRegion
        cases t <;> simp_all [TakeC.lo, TakeC.hi, validEnd_eq, kernelAt, blobAt] <;> omega))

/-- A return in steps 0 to 5. -/
theorem ld_ret (hp : p ≠ .main 0) (ht : p.isTail = false) (hx : exec H next s (.k .ret) = some s') : LdP s s' :=
  ldp_range (log_ret hx).1 (by simp) (nsh_stk hs hI hp ht)

/-- 0x29BC, PUTS's `MOVZX EAX, [RSI]`: the message. -/
theorem ld_29BC (hr : s.rip = .ofNat (bA 0x29BC)) (hx : exec H next s (.movzx 0 (.mem ⟨some 6, none, 0, false⟩)) = some s') :
    LdP s s' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  ptsel hv ha
  rename_i n
  have hreg := hI.regs
  simp only [RegsAt] at hreg
  have hn : n ≤ msgLen := by simp [Pt.valid] at hv; omega
  refine ldp_range (log_movzx hx) (by simp) ?_
  have e : s.kc.ea next ⟨some 6, none, 0, false⟩ = .ofNat (blobAt + msgAt + n) := by
    simp only [Keyproof.C.ea, S.kc, hreg.1]; simp
  rw [e]
  exact nshR rfl (by unfold blobAt msgAt msgLen at *; omega) (lo := 0x800000) (hi := 0xC000000) (by unfold blobAt; omega)
    (by unfold blobAt msgAt msgLen at *; omega) (by decide) (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

/-- 0x900F of the last step, REP MOVSB of the kernel. -/
theorem ld_900F (hr : s.rip = .ofNat (low 0x900F)) (hx : exec H next s (.rep .movsb) = some s') : LdP s s' := by
  have ha := rip_eq hI (by decide) hr
  have hv := hI.valid
  obtain ⟨i, rfl⟩ : ∃ i, p = .kmov i := by
    cases p <;> simp only [addrOf, low, blobAt] at ha <;> try omega
    · rename_i o'; obtain rfl : o' = 0x900F := by omega
      simp [Pt.valid, tailOffs] at hv
    · exact ⟨_, rfl⟩
  have hreg := hI.regs
  simp only [RegsAt] at hreg
  have hi : i ≤ kernelSize := by simpa [Pt.valid] using hv
  refine rep_ldp hx rfl ?_
  rw [hreg.1]
  exact nshR rfl (by unfold blobAt kernelSize Bytes.blobSize at *; simp only [Str.size]; omega) (lo := 0x800000) (hi := 0xC000000)
    (by unfold blobAt; omega) (by unfold blobAt kernelSize Bytes.blobSize at *; simp [Str.size]; omega) (by decide)
    (fun x h1 h2 => nsh_A hs hI (.inr ⟨h1, h2⟩))

end

end Shim.Proof.C
