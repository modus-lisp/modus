import Shim.Proof.C.KeysStay

/-!
# C: host twins

`HostIndependent`'s two runs, step by step: the second run's state is the first's but for the host's answers, what it shows in
shared memory, the GHCB's MSR (`S.rh`), and, for a few instructions after a host's answer and at STOP's beginning, RAX, RDX and
the flags (`S.rw`).  `Ag s1 s2`: everything else is the same.

`exec_rh`: an instruction that is not RDMSR, VMGEXIT or PVALIDATE, whose loads are of private bytes (`LdP`), does the same on
twins that differ only in the host and the MSR.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- `s`, but the host's answers, what it shows in shared memory, and the GHCB's MSR. -/
def _root_.Shim.S.rh (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : S :=
  { s with msr := q, st := { s.st with host := h, hostMem := hm } }

/-- And RAX, RDX and the flags. -/
def _root_.Shim.S.rw (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : S :=
  { s.rh q h hm with reg := fun r => if r = 0 then a else if r = 2 then b else s.reg r, fl := f }

/-- **Host twins**: all the same but the host's answers and shared bytes, the MSR, RAX, RDX and the flags. -/
structure Ag (s1 s2 : S) : Prop where
  rip : s2.rip = s1.rip
  reg : ∀ r, r ≠ 0 → r ≠ 2 → s2.reg r = s1.reg r
  xmm : s2.xmm = s1.xmm
  intr : s2.intr = s1.intr
  df : s2.df = s1.df
  tf : s2.tf = s1.tf
  cr0 : s2.cr0 = s1.cr0
  cr2 : s2.cr2 = s1.cr2
  cr3 : s2.cr3 = s1.cr3
  cr4 : s2.cr4 = s1.cr4
  efer : s2.efer = s1.efer
  cs : s2.cs = s1.cs
  gdtr : s2.gdtr = s1.gdtr
  idtr : s2.idtr = s1.idtr
  tr : s2.tr = s1.tr
  nexit : s2.st.nexit = s1.st.nexit
  rmp : s2.st.rmp = s1.st.rmp
  trace : s2.st.trace = s1.st.trace
  mem : s2.st.mem = s1.st.mem
  shared : s2.st.shared = s1.st.shared
  nload : s2.st.nload = s1.st.nload
  seen : s2.st.seen = s1.st.seen
  log : s2.log = s1.log
  npv : s2.npv = s1.npv

theorem ag_rw {s1 s2 : S} (h : Ag s1 s2) :
    s2 = s1.rw (s2.reg 0) (s2.reg 2) s2.fl s2.msr s2.st.host s2.st.hostMem := by
  obtain ⟨rip1, reg1, xmm1, fl1, intr1, df1, tf1, cr01, cr21, cr31, cr41, efer1, cs1, gdtr1, idtr1, tr1, msr1, st1, log1, npv1⟩ := s1
  obtain ⟨rip2, reg2, xmm2, fl2, intr2, df2, tf2, cr02, cr22, cr32, cr42, efer2, cs2, gdtr2, idtr2, tr2, msr2, st2, log2, npv2⟩ := s2
  obtain ⟨host1, nexit1, rmp1, trace1, mem1, shared1, hostMem1, nload1, seen1⟩ := st1
  obtain ⟨host2, nexit2, rmp2, trace2, mem2, shared2, hostMem2, nload2, seen2⟩ := st2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24⟩ := h
  simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  subst e1 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  simp only [S.rw, S.rh, S.mk.injEq, St.mk.injEq, and_true, true_and]
  funext r
  by_cases h0 : r = 0
  · subst h0; simp
  · by_cases h2 : r = 2
    · subst h2; simp
    · simp [h0, h2, e2 r h0 h2]

theorem rw_ag (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    Ag s (s.rw a b f q h hm) := by
  refine ⟨rfl, fun r h0 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  simp [S.rw, h0, h2]

theorem rh_ag (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : Ag s (s.rh q h hm) :=
  ⟨rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- Twins whose RAX, RDX and flags are the same: they differ only in the host and the MSR. -/
theorem ag_rh {s1 s2 : S} (h : Ag s1 s2) (h0 : s2.reg 0 = s1.reg 0) (h2 : s2.reg 2 = s1.reg 2) (hf : s2.fl = s1.fl) :
    s2 = s1.rh s2.msr s2.st.host s2.st.hostMem := by
  have e := ag_rw h
  rw [h0, h2, hf] at e
  rw [e]
  simp only [S.rw, S.rh, S.mk.injEq, and_true, true_and]
  funext r
  by_cases h0 : r = 0
  · subst h0; simp
  · by_cases h2 : r = 2
    · subst h2; simp
    · simp [h0, h2]

@[simp] theorem rw_reg0 (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    (s.rw a b f q h hm).reg 0 = a := by simp [S.rw]
@[simp] theorem rw_reg2 (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    (s.rw a b f q h hm).reg 2 = b := by simp [S.rw]
@[simp] theorem rw_fl (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    (s.rw a b f q h hm).fl = f := rfl
@[simp] theorem rw_msr (s : S) (a b : UInt64) (f : Keyproof.Flags) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    (s.rw a b f q h hm).msr = q := rfl
@[simp] theorem rh_msr (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : (s.rh q h hm).msr = q := rfl
@[simp] theorem rh_reg (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : (s.rh q h hm).reg = s.reg := rfl
@[simp] theorem rh_fl (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : (s.rh q h hm).fl = s.fl := rfl

/-- Twins are at the same instruction with the same requests, pages, tables and private memory. -/
theorem same_of {s1 s2 : S} (h : Ag s1 s2) : Same s1 s2 :=
  ⟨h.rip.symm, h.trace.symm, h.rmp.symm, h.shared.symm, fun a _ => by rw [h.mem]⟩

/-! ## Loads of private bytes -/

/-- The bytes shared at `s`, as a set of addresses. -/
def ShX (s : S) : Nat → Prop := fun n => s.st.shared (.ofNat n) = true

/-- The loads of the step from `s` to `s'` are of bytes not shared. -/
def LdP (s s' : S) : Prop := ∀ t, s'.log = s.log ++ t → ∀ r ∈ t, r.write = false → r.shared = false

theorem ldok_of {s s' : S} {e : List Keyproof.Acc} (hld : LdP s s') (he : s'.log = s.log ++ recs s e) : LdOK (ShX s) e :=
  fun a ha hw => by
    have := hld _ he ⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ (List.mem_map.mpr ⟨a, ha, rfl⟩) hw
    unfold ShX; rw [UInt64.ofNat_toNat]; simp only at this; simp [this]

theorem agr_see (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) : Agr (ShX s) s.see (s.rh q h hm).see := by
  intro a ha
  unfold ShX at ha; rw [UInt64.ofNat_toNat] at ha
  unfold S.see Prim.byteSeen
  simp only [S.rh]
  simp [ha]

theorem kc_rh (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) :
    (s.rh q h hm).kc = { s.kc with mem := (s.rh q h hm).see } := rfl

theorem after_rh (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) (e : List Keyproof.Acc) :
    (s.rh q h hm).after e = (s.after e).rh q h hm := rfl

theorem ld_rh {s : S} (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) {a : UInt64} {n v : Nat} {e : List Keyproof.Acc}
    (h1 : s.ld a n = some (v, e)) (hl : LdOK (ShX s) e) : (s.rh q h hm).ld a n = some (v, e) := by
  unfold S.ld at *; rw [kc_rh]; exact ld_kw (agr_see s q h hm) h1 hl

theorem pword_rh (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) (a : UInt64) :
    (s.rh q h hm).pword a = s.pword a := rfl

theorem wr_rh (s : S) (q : UInt64) (h : Nat → UInt64) (hm : Nat → UInt64 → UInt8) (a : UInt64) (n v : Nat) :
    (s.rh q h hm).wr a n v = s.wr a n v := rfl

/-! ## One instruction on twins that differ in the host -/

/-- The CPU with another code for PVALIDATE's failures. -/
abbrev _root_.Shim.Hw.pv (H : Hw) (pv : Nat → UInt64) : Hw := { H with pvalidate := pv }

/-- **One instruction on host twins**: not RDMSR, VMGEXIT or PVALIDATE, its loads of private bytes. -/
theorem exec_rh (H : Hw) (pv : Nat → UInt64) (next : UInt64) {s s' : S} (q : UInt64) (h : Nat → UInt64)
    (hm : Nat → UInt64 → UInt8) (ins : I) (h1 : exec H next s ins = some s') (hld : LdP s s')
    (hn : ins ≠ .rdmsr ∧ ins ≠ .vmgexit ∧ ins ≠ .pvalidate) :
    exec (H.pv pv) next (s.rh q h hm) ins = some (s'.rh (if ins = .wrmsr then s'.msr else q) h hm) := by
  obtain ⟨hn1, hn2, hn3⟩ := hn
  cases ins with
  | rdmsr => exact absurd rfl hn1
  | vmgexit => exact absurd rfl hn2
  | pvalidate => exact absurd rfl hn3
  | movR8 d v => simp only [exec] at h1 ⊢; split at h1 <;> simp_all <;> (subst h1; rfl)
  | aluA k w v =>
    simp only [exec, rh_reg, show (H.pv pv).undef = H.undef from rfl] at h1 ⊢
    revert h1
    generalize Keyproof.aluVal _ _ _ _ _ = av
    obtain ⟨res, f⟩ := av
    cases res <;> (intro h1; simp only [Option.some.injEq] at h1; subst h1; rfl)
  | movzx d o =>
    cases o with
    | reg r => simp only [exec, Option.some.injEq] at h1 ⊢; subst h1; rfl
    | imm r => simp [exec] at h1
    | mem a =>
      simp only [exec] at h1 ⊢
      obtain ⟨⟨v, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [show (s.rh q h hm).kc.ea next a = s.kc.ea next a from rfl, ld_rh q h hm h2 (ldok_of hld rfl)]
      rfl
  | rot left d n =>
    simp only [exec] at h1 ⊢
    split at h1
    · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
    · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
  | storeImm n a v =>
    simp only [exec] at h1 ⊢
    obtain ⟨e, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
    rw [show (s.rh q h hm).kc.ea next a = s.kc.ea next a from rfl, wr_rh, h2]
    rfl
  | cli => simp only [exec, Option.some.injEq] at h1 ⊢; subst h1; rfl
  | cld => simp only [exec, Option.some.injEq] at h1 ⊢; subst h1; rfl
  | hlt => simp only [exec, Option.some.injEq] at h1 ⊢; subst h1; rfl
  | rdcr d cr =>
    simp only [exec] at h1 ⊢
    split at h1
    · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
    · split at h1
      · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
      · split at h1
        · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
        · split at h1
          · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
          · simp at h1
  | wrcr cr r =>
    simp only [exec, rh_reg, show (s.rh q h hm).cr0 = s.cr0 from rfl, show (s.rh q h hm).cr4 = s.cr4 from rfl] at h1 ⊢
    split at h1
    · rename_i hc; simp only [Option.some.injEq] at h1; subst h1; rw [if_pos hc]; rfl
    · rename_i hc; rw [if_neg hc]; split at h1
      · rename_i hc2; simp only [Option.some.injEq] at h1; subst h1; rw [if_pos hc2]; rfl
      · rename_i hc2; simp at h1
  | lgdt a =>
    simp only [exec] at h1 ⊢
    rw [show (s.rh q h hm).kc.ea next a = s.kc.ea next a from rfl]
    split at h1
    · rename_i lim e1 base e2 h2 h3
      simp only [Option.some.injEq] at h1
      subst h1
      have hk := ldok_of (e := e1 ++ e2) hld rfl
      rw [ld_rh q h hm h2 hk.left, ld_rh q h hm h3 hk.right]
      rfl
    · simp at h1
  | lidt a =>
    simp only [exec] at h1 ⊢
    rw [show (s.rh q h hm).kc.ea next a = s.kc.ea next a from rfl]
    split at h1
    · rename_i lim e1 base e2 h2 h3
      simp only [Option.some.injEq] at h1
      subst h1
      have hk := ldok_of (e := e1 ++ e2) hld rfl
      rw [ld_rh q h hm h2 hk.left, ld_rh q h hm h3 hk.right]
      rfl
    · simp at h1
  | ltr r =>
    simp only [exec] at h1 ⊢
    simp only [rh_reg, pword_rh, wr_rh, show (s.rh q h hm).gdtr = s.gdtr from rfl]
    split at h1
    · simp at h1
    · rename_i hsel
      simp only [hsel, if_false]
      split at h1
      · rename_i lo hi hlo hhi
        obtain ⟨hc, h1⟩ := ite_none_some h1
        simp only [hc, if_false]
        obtain ⟨e, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
        rw [h2]; rfl
      · simp at h1
  | wrmsr =>
    simp only [exec] at h1 ⊢
    split at h1
    · simp only [Option.some.injEq] at h1; subst h1; simp [*]; rfl
    · simp at h1
  | jmpR r => simp only [exec, Option.some.injEq] at h1 ⊢; subst h1; rfl
  | rep k =>
    simp only [exec] at h1 ⊢
    split at h1
    · simp at h1
    · rename_i hdf
      rw [if_neg (show ¬ (s.rh q h hm).df = true from hdf)]
      split at h1
      · rename_i h0
        rw [if_pos (show (s.rh q h hm).reg 1 = 0 from h0)]
        simp only [Option.some.injEq] at h1
        subst h1; rfl
      · rename_i h0
        rw [if_neg (show ¬ (s.rh q h hm).reg 1 = 0 from h0)]
        simp only [rh_reg]
        cases hk : k.moves with
        | true =>
          simp only [hk, if_true] at h1 ⊢
          split at h1
          · rename_i v e1 hv
            obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
            have hkk := ldok_of (e := e1 ++ e2) hld rfl
            rw [ld_rh q h hm hv hkk.left]
            simp only [wr_rh, h2, Option.map_some]
            rfl
          · simp at h1
        | false =>
          simp only [hk, Bool.false_eq_true, if_false] at h1 ⊢
          obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
          simp only [wr_rh, h2, Option.map_some]
          rfl
  | k i =>
    simp only [exec] at h1 ⊢
    simp only [show (s.rh q h hm).sseOn = s.sseOn from rfl]
    split at h1
    · simp at h1
    · rename_i hss
      simp only [hss, if_false]
      obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨m'', h3, -⟩ := exec_kw H.k (agr_see s q h hm) next i h2 (ldok_of hld rfl)
      rw [kc_rh, show (H.pv pv).k = H.k from rfl, h3]
      rfl

end Shim.Proof.C
