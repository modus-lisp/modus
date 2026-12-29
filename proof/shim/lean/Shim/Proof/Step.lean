import Shim.Proof.Entry

/-!
# Stepping the points: fetch, the rule, the next point

The pieces every step of the run needs: the instruction's bytes are the shim's (`fetch_at`) and the guest's alone (`priv_at`), so the
model decodes what `Decoded.lean` says; a rule is then `exec`'s (`known_exec`); and a step that changes only registers and flags
goes from one point to the next (`inv_reg`).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

theorem u64_ofNat_add (a b : Nat) : (UInt64.ofNat a + UInt64.ofNat b) = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']

theorem pageOf_toNat (a : UInt64) : (pageOf a).toNat = a.toNat - a.toNat % 0x1000 := by
  unfold pageOf
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]; exact Nat.mod_le _ _), UInt64.toNat_mod]
  rfl

theorem ghcb_out {x : UInt64} (h : x.toNat < ghcb ∨ ghcb + 0x1000 ≤ x.toNat) : ¬ GhcbPage x := by
  unfold GhcbPage; omega

/-- The shim's bytes at RIP, in the blob. -/
theorem fetch_at {H : Hw} {s0 s : S} {p : Pt} {o : Nat} (hs : SF H s0) (hI : Inv H s0 p s) (hp : posOf p ≤ 0x1DA)
    (hr : s.rip = .ofNat (blobAt + o)) (ho : o + 16 ≤ 0xFFE8) : ∀ i < 16, s.st.mem (s.rip + .ofNat i) = Bytes.byte (o + i) := by
  intro i hi
  rw [hr, u64_ofNat_add]
  have hx : (UInt64.ofNat (blobAt + o + i)).toNat = blobAt + o + i := by
    rw [UInt64.toNat_ofNat']; unfold blobAt; omega
  rw [hI.mem _ (ghcb_out (by rw [hx]; unfold ghcb blobAt; omega)),
    memAt_q (by unfold Quiet; rw [hx]; unfold stkTop blobAt; omega) hI.valid hp, Nat.add_assoc, hs.blob _ (by omega)]

/-- The blob's first 64 KB but the stack are the guest's alone, all through steps 0 to 5. -/
theorem priv_blob {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) {x : UInt64}
    (h1 : blobAt ≤ x.toNat) (h2 : x.toNat < blobAt + 0x10000) : s.priv x = true := by
  unfold S.priv
  have hlt : x.toNat < 2 ^ 32 := by unfold blobAt at h2; omega
  have hsh : s.st.shared x = false := by
    rw [hI.shared]; unfold sharedAt
    split
    · simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; unfold blobAt at *; omega
    · have e : x = .ofNat (blobAt + (x.toNat - blobAt)) := by
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat']; unfold blobAt at *; omega
      rw [e]; exact hs.own _ (by unfold Bytes.blobSize; unfold blobAt at *; omega)
  have hrmp : s.st.rmp (pageOf x) = true := by
    rw [hI.rmp]; unfold rmpAt
    rw [(hs.pages _).mpr (.inr ⟨by rw [pageOf_toNat]; omega, by rw [pageOf_toNat]; unfold blobAt at *; omega,
      by rw [pageOf_toNat, validEnd_eq]; unfold blobAt at *; omega⟩)]
    rfl
  simp [hlt, hsh, hrmp]

theorem priv_at {H : Hw} {s0 s : S} {p : Pt} {o len : Nat} (hs : SF H s0) (hI : Inv H s0 p s)
    (hr : s.rip = .ofNat (blobAt + o)) (ho : o + len ≤ 0x10000) : ∀ k < len, s.priv (s.rip + .ofNat k) = true := by
  intro k hk
  rw [hr, u64_ofNat_add]
  have hx : (UInt64.ofNat (blobAt + o + k)).toNat = blobAt + o + k := by
    rw [UInt64.toNat_ofNat']; unfold blobAt; omega
  exact priv_blob hs hI (by rw [hx]; omega) (by rw [hx]; omega)

/-- The decoding at a point in the blob, from `Decoded.lean`'s lemma for its offset. -/
theorem decode_main {H : Hw} {s0 s : S} {p : Pt} {o : Nat} {i : I} {len : Nat} (hs : SF H s0) (hI : Inv H s0 p s)
    (hp : posOf p ≤ 0x1DA) (hr : s.rip = .ofNat (blobAt + o)) (ho : o + 16 ≤ 0xFFE8)
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) = some (i, len)) : decode s.rip s.fetch = some (i, len) := by
  rw [decode_at (fetch_at hs hI hp hr ho), hr]; exact hdec _

/-- The rule at an instruction that is not a write of CR3 is `exec`'s. -/
theorem known_exec {H : Hw} {s s' : S} {i : I} {len : Nat} (hd : decode s.rip s.fetch = some (i, len))
    (hi : ∀ q, i ≠ .wrcr 3 q) (hk : Known H (.run s) (.run s')) : exec H (s.rip + .ofNat len) s i = some s' := by
  cases hk with
  | step _ hd' _ _ he => rw [hd] at hd'; cases hd'; exact he
  | cr3 _ hd' => rw [hd] at hd'; cases hd'; exact absurd rfl (hi _)

/-- A step that changes only registers and flags (and the host's moment) goes from `p` to `p'`, if the points agree on all
the rest. -/
theorem inv_reg {H : Hw} {s0 s s' : S} {p p' : Pt} (hI : Inv H s0 p s)
    (hst : s'.st.mem = s.st.mem ∧ s'.st.rmp = s.st.rmp ∧ s'.st.shared = s.st.shared ∧ s'.st.trace = s.st.trace ∧
      s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hctl : s'.cr0 = s.cr0 ∧ s'.cr4 = s.cr4 ∧ s'.cr3 = s.cr3 ∧ s'.gdtr = s.gdtr ∧ s'.tr = s.tr ∧ s'.idtr = s.idtr ∧
      s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hlog : ∃ l, s'.log = s.log ++ l ∧ ∀ r ∈ l, r.write = false ∧ ¬ Secret0 r.addr.toNat ∧ ¬ CopyPage r.addr.toNat)
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (stkTop - 8 * depthOf p'))
    (hr15 : 0x7 < posOf p' → posOf p' ≤ 0x1DA → s'.reg 15 = cbit H.cpos)
    (hregs : RegsAt H s0 p' s')
    (hm : memAt H.cpos p' s0.st.mem = memAt H.cpos p s0.st.mem) (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp)
    (hsh : sharedAt p' s0.st.shared = sharedAt p s0.st.shared)
    (hk : kOf p' = kOf p) (he : extraAt p' = extraAt p) (hsec : secAt p' = secAt p)
    (hintr : s'.intr = if 0x5 < posOf p' then false else s0.intr) (hdf : s'.df = if 0x6 < posOf p' then false else s0.df)
    (hpos : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], b < posOf p' ↔ b < posOf p) : Inv H s0 p' s' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hst
  obtain ⟨c1, c2, c3, c4, c5, c6, c9, c10, c11, c12, c13⟩ := hctl
  have t : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], ∀ {α : Type} (u v : α),
      (if b < posOf p' then u else v) = (if b < posOf p then u else v) := fun b hb _ u v => by
    by_cases h1 : b < posOf p <;> simp [h1, (hpos b hb)]
  refine ⟨hv, hrip, hrsp, hr15, hregs, fun x hx => by rw [m1, hm]; exact hI.mem x hx, by rw [m2, hr]; exact hI.rmp,
    by rw [m3, hsh]; exact hI.shared, by rw [m4, hk, he]; exact hI.trace, by rw [m5, m6]; exact hI.host, ?_,
    by rw [c1, t _ (by simp)]; exact hI.cr0, by rw [c2, t _ (by simp)]; exact hI.cr4, by rw [c3, t _ (by simp)]; exact hI.cr3,
    by rw [c4, t _ (by simp)]; exact hI.gdtr, by rw [c5, t _ (by simp)]; exact hI.tr, by rw [c6, t _ (by simp)]; exact hI.idtr,
    hintr, hdf,
    by rw [c9, c10, c11, c12, c13]; exact hI.same, ?_, ?_, ?_⟩
  · intro x hx; rw [m1, c3, m3]; exact hI.mapped x hx
  · obtain ⟨l, e, hl⟩ := hlog
    intro r hr hw
    rw [e] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hI.shStores r h hw
    · rw [(hl r h).1] at hw; cases hw
  · obtain ⟨l, e, hl⟩ := hlog
    obtain ⟨g1, g2, g3⟩ := hI.secrets
    refine ⟨fun r hr hw hs => ?_, fun r hr hw hs => ?_, ?_⟩
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g1 r h hw hs
      · exact absurd hs (hl r h).2.1
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g2 r h hw hs
      · exact absurd hs (hl r h).2.2
    · have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
        List.filter_eq_nil_iff.mpr (fun r h => by simp [(hl r h).2.1])
      rw [e, List.filter_append, hf, List.append_nil]; exact g3
  · obtain ⟨l, e, hl⟩ := hlog
    unfold secLoaded
    have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by simp [(hl r h).2.1])
    rw [e, List.filter_append, hf, List.append_nil, hsec]
    exact hI.secLoads

theorem Inv.intr_false {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) : s.intr = false := by
  rw [hI.intr]; split
  · rfl
  · exact hs.flags.1
theorem Inv.df_false {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) : s.df = false := by
  rw [hI.df]; split
  · rfl
  · exact hs.flags.2.1

theorem intr_goal {H : Hw} {s0 s' : S} {p' : Pt} (hs : SF H s0) (h : s'.intr = false) :
    s'.intr = if 0x5 < posOf p' then false else s0.intr := by
  split
  · exact h
  · rw [h, hs.flags.1]
theorem df_goal {H : Hw} {s0 s' : S} {p' : Pt} (hs : SF H s0) (h : s'.df = false) :
    s'.df = if 0x6 < posOf p' then false else s0.df := by
  split
  · exact h
  · rw [h, hs.flags.2.1]

/-- The simp set that computes a step's `exec`. -/
macro "exec_simp" " at " h:ident : tactic => `(tactic|
  simp [exec, Keyproof.exec, S.kc, Keyproof.C.get, Keyproof.C.put, isSse, Keyproof.C.set, Keyproof.mask, Keyproof.W.bits,
    Keyproof.aluVal, Keyproof.C.flags, S.set, S.ld, S.wr, S.after] at $h:ident)

/-- What `rstep` leaves: registers, from the point before. -/
syntax "rclose" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rclose) => `(tactic| (
      have hR := hI.regs
      have h4 : _ := hI.rsp
      have h15 : _ := hI.r15
      simp only [RegsAt, mainRegs, posOf, depthOf, stkTop] at hR h4 h15 ⊢
      simp at hR h4 h15 ⊢
      try simp [*]))


/-- A step at a point in the blob that changes only registers and flags: `rstep DEC` with `DEC` the decoding (`Decoded.lean`'s
lemma for the offset), `hs : SF H s0`, `hI : Inv H s0 p s`, `hk : Known H (.run s) (.run s')` in context.  Leaves the goals
`inv_reg` asks that are not `rfl`: RIP, RSP, R15, the registers, the thresholds. -/
syntax "rstep " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rstep $hdec) => `(tactic| (
      have hd := decode_main hs hI (by decide) hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      exec_simp at he
      subst he
      refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl
        rfl rfl rfl (intr_goal hs (by first | rfl | (simp [S.after]; done) | (simp [S.after]; exact hI.intr_false hs)))
        (df_goal hs (by first | rfl | (simp [S.after]; done) | (simp [S.after]; exact hI.df_false hs))) (by simp [posOf])
      try first | (rw [hI.rip]; decide) | (dsimp only; decide) | (dsimp only; rw [hI.rip]; decide)
      all_goals try (intro _)
      all_goals try (simp only [posOf, depthOf] at *; omega)
      all_goals try (simp [depthOf, posOf, S.after]; done)
      all_goals rclose))

end Shim.Proof
